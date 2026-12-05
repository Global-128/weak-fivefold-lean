# Rebuild the English manuscript

The nine chapter sources in the parent directory are canonical. Run these commands from the repository root with Node.js and Python available. The mathematical verification runs separately.

```sh
python3 -m pip install -r paper/tools/requirements.txt
python3 -m playwright install chromium
npm install --prefix paper/tools --no-save --no-package-lock katex@0.16.22
python3 paper/tools/build.py
python3 docs/check_proof_dag.py
```

The builder writes the combined Markdown, offline HTML and bookmarked A4 PDF under `paper/`. To use a local browser, set `CHROME_BIN` to its executable. To reuse an existing KaTeX installation, set `KATEX_DIR` to its package folder. Set `HTML_ONLY=1` to skip the PDF. The delivery used local Chrome on Windows. Fonts and browser versions can affect page breaks. The build stops on a detected page overflow. Inspect the rendered pages after rebuilding.

The graph checker compares the current chapter headings with the JSON and the chapter texts with the combined Markdown. Revisit the map whenever proof content changes, even if the heading stays the same.
