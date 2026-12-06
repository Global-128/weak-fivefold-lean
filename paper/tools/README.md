# Rebuild the English manuscript

The nine chapter sources in the parent directory are canonical. Run these commands from the repository root with Node.js and Python available. The mathematical verification runs separately.

```sh
python3 -m pip install -r paper/tools/requirements.txt
python3 -m playwright install chromium
npm install --prefix paper/tools --no-save --no-package-lock katex@0.16.22
python3 paper/tools/build.py
python3 docs/check_proof_dag.py
python3 paper/tools/check_pdf.py
```

The builder writes the combined Markdown, offline HTML and bookmarked A4 PDF under `paper/`. To use a local browser, set `CHROME_BIN` to its executable. To reuse an existing KaTeX installation, set `KATEX_DIR` to its package folder. Set `HTML_ONLY=1` to skip the PDF. The HTML embeds the full MIT license from the pinned KaTeX package in a comment before the style sheet. The delivery used local Chrome on Windows. Fonts and browser versions can affect page breaks. The build stops on a detected page overflow. Inspect the rendered pages after rebuilding.

The graph checker compares the current chapter headings with the JSON and the chapter texts with the combined Markdown. Revisit the map whenever proof content changes, even if the heading stays the same.

To check a distributed PDF without rebuilding, install only the PyMuPDF version in `requirements.txt` and run `python3 paper/tools/check_pdf.py`. This checks the KaTeX license text, project attribution across all three formats, edition, bookmarks, numbered headings, page dimensions, dates, folios, word bounds and external link targets across the three formats. It compares link addresses without contacting the websites. For draft 0.3.1 the output is recorded in [the PDF check log](../../verification/review/pdf-0.3.1.log). Visual inspection is still needed for mathematical typography.
