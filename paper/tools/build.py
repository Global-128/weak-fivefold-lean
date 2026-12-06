from pathlib import Path
import re,json,subprocess,base64,os
from markdown_it import MarkdownIt
from playwright.sync_api import sync_playwright
build=Path(__file__).resolve().parent
out=build.parent
os.chdir(build)
katex=Path(os.environ.get('KATEX_DIR',build/'node_modules'/'katex')).resolve()
dist=katex/'dist'
katex_version=json.loads((katex/'package.json').read_text(encoding='utf8'))['version']
katex_license=(katex/'LICENSE').read_text(encoding='utf8').strip()
if katex_version!='0.16.22' or '--' in katex_license:
    raise SystemExit('Expected KaTeX 0.16.22 and an HTML-comment-safe license')
license_note=f'<!-- KaTeX {katex_version}\n{katex_license}\n-->\n'
os.environ['KATEX_DIR']=str(katex)
css=(dist/'katex.min.css').read_text(encoding='utf8')
def woff(m):
    return 'src:url(data:font/woff2;base64,'+base64.b64encode((dist/m[1]).read_bytes()).decode()+') format("woff2")'
css=re.sub(r'src:url\((fonts/[^)]+\.woff2)\)[^}]+',woff,css)
css+="""
*{box-sizing:border-box}
:root{--ink:#192c3c;--tone:#106b62;--grey:#506577}
html,body{margin:0;color:var(--ink);background:#f3f6f6}
body{font:16px/1.76 Cambria,"Times New Roman",serif;font-weight:400}
article{margin:24px auto;width:min(98%,860px);background:#fff;padding:4% 6%;border:1px solid #dfe5e6}
section{display:flow-root;padding-bottom:16px}
h1,h2,h3,nav,.running,.folio{font-family:Arial,sans-serif;line-height:1.4}
h1{font-size:1.51em;margin:0 0 .68em;font-weight:700;letter-spacing:.02em}
h2{font-size:1.13em;color:var(--tone);margin:1em 0 .34em}
h3{font-size:1.04em;color:var(--tone);margin:1em 0 .4em}
p{margin:0 0 .56em;text-align:justify}strong{color:#174f50;font-weight:750}
nav{display:flex;flex-wrap:wrap;gap:8px 16px;margin-bottom:1.8em;font-size:.88em}
a{color:var(--tone);text-underline-offset:3px}
ol{margin:.5em 0;padding:0 0 0 1.48em}li{margin:.42em 0}
table{width:100%;border-collapse:collapse;margin:1em auto}th,td{padding:.25em .85em;border-bottom:1px solid #ccdbdb}
th{background:#e8f1ef} .katex{font-size:1.05em}.katex-display{margin:0}.eq{margin:.72em auto;overflow-x:auto;overflow-y:hidden;padding:2px 0}
.label{color:var(--tone);padding-right:.75em}
@media(max-width:600px){article{width:100%;margin:0;padding:6% 4%}body{font-size:15px}table{font-size:.79em}h1{font-size:1.35em}}
@page{size:A4;margin:0}
.print{background:#fff;print-color-adjust:exact;-webkit-print-color-adjust:exact;font-size:14.65px;line-height:1.44}
.print article{margin:0;padding:0;width:100%;border:none}
.print section,.sheet{width:171mm;padding:0;display:flow-root}
.print nav{display:none}
.print .eq{overflow:visible}
.print .eq,.print p,.print li,.print h2,.print h3,.print table{margin:0;padding-top:4.3px;padding-bottom:4.3px}
.print h2,.print h3{line-height:1.23;padding-top:12px;padding-bottom:5px}
.print h1{margin:0;padding:3px 0 10px}.print h1.main{font-size:1.66em}
.sheet{width:210mm;height:296.9mm;padding:18mm 19.5mm 18mm;position:relative;break-after:page}
.sheet:last-child{break-after:auto}
.running,.folio{position:absolute;display:flex;justify-content:space-between;left:19.5mm;right:19.5mm;color:var(--grey);font-size:10.6px;letter-spacing:.085em}
.running{top:8.5mm;border-bottom:1px solid #9bb8b6;padding-bottom:6px}
.folio{bottom:8.2mm;border-top:1px solid #c8d5d7;padding-top:6px}.running b,.folio b{color:var(--tone)}
.print ol{margin:0}
"""
md=MarkdownIt().enable('table')
formula=[]
def maths(m):
    x=m.group().strip()
    disp=x.startswith('$$') or x.startswith(r'\[')
    idx=len(formula)
    formula.append([x[2:-2].strip() if disp or x.startswith('\\') else x[1:-1],disp])
    token=f'MATHPLACEHOLDER{idx}TEX'
    return '\n\n'+token+'\n\n' if disp else token
sections=[]
nav=[]
source=[]
names='Front A B C D E F G End'.split()
for letter,name in zip('0ABCDEFG8',names):
    raw=(out/(name+'.md')).read_text(encoding='utf8').strip()
    title=raw.split('\n')[0][2:]
    if letter.isalpha():
        raw=raw.replace('# '+letter+'. ','# ',1);title=title[3:]
    source.append(raw.replace('# '+title,'# '+(letter+'. ' if letter.isalpha() else '')+title,1))
    part=re.sub(r'\$\$.*?\$\$|\\\[.*?\\\]|\\\(.*?\\\)|\$[^$\n]+?\$',maths,raw,flags=re.S)
    html=md.render(part)
    if letter.isalpha():
        html=html.replace('<h1>',f'<h1><span class="label">{letter}</span>',1)
    if name=='Front':html=html.replace('<h1>','<h1 class="main">',1)
    sections.append(f'<section id="{name}" data-code="{letter}">{html}</section>')
    nav.append(f'<a href="#{name}">{letter+" · " if letter.isalpha() else ""}{title}</a>')
node="""const katex=require(process.env.KATEX_DIR);let arr=JSON.parse(require('fs').readFileSync(0,'utf8'));process.stdout.write(JSON.stringify(arr.map(([s,d])=>katex.renderToString(s,{displayMode:d,throwOnError:true,strict:'ignore',output:'html'}))))"""
eq=json.loads(subprocess.run(['node','-e',node],input=json.dumps(formula,ensure_ascii=False).encode(),stdout=subprocess.PIPE,check=True).stdout)
def insert(m):
    i=int(m[1])
    return '<div class="eq">'+eq[i]+'</div>' if formula[i][1] else eq[i]
body=re.sub('MATHPLACEHOLDER([0-9]+)TEX',insert,''.join(sections)).replace('<p><div class="eq">','<div class="eq">').replace('</div></p>','</div>')
html='<!doctype html><html lang="en"><meta charset="utf-8"><meta name="author" content="Global-128"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Local fivefold symmetry in three-dimensional Delone sets</title>'+license_note+'<style>'+css+'</style><body><article><nav>'+''.join(nav)+'</nav>'+body+'</article></body></html>'
(out/'weak-fivefold.html').write_text(html,encoding='utf8',newline='\n')
(out/'weak-fivefold.md').write_text('\n\n'.join(source).replace(r'\[','$$').replace(r'\]','$$').replace(r'\(','$').replace(r'\)','$')+'\n',encoding='utf8',newline='\n')
print('formulas',len(formula))
if os.environ.get("HTML_ONLY") == "1": raise SystemExit(0)
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=os.environ.get('CHROME_BIN'),headless=True)
    page=browser.new_page(viewport={'width':1000,'height':1250})
    page.goto((out/'weak-fivefold.html').as_uri())
    page.evaluate("document.body.className='print'")
    page.evaluate('document.fonts.ready')
    result=page.evaluate((build/'paginate.js').read_text(encoding='utf8'))
    print(result)
    if result['errors']: raise SystemExit('Page overflow detected')
    page.evaluate('document.fonts.ready')
    toc=page.evaluate("""()=>[...document.querySelectorAll('.sheet')].flatMap((p,i)=>[...p.querySelectorAll('h1,h2')].map(a=>[a.tagName==='H1'?1:2,a.innerText.replace(/^([A-G])(?=[A-Z])/, '$1  '),i+1]))""")
    raw=page.pdf(prefer_css_page_size=True,print_background=True)
    import pymupdf
    doc=pymupdf.open(stream=raw,filetype='pdf')
    doc.set_toc(toc)
    edition=re.search(r'^Public research draft .+$',source[0],re.M).group()
    doc.set_metadata({**doc.metadata,'author':'Global-128',
                      'subject':edition+' · Apache-2.0'})
    doc.save(out/'weak-fivefold.pdf',garbage=3,deflate=True)
    doc.close()
    browser.close()
