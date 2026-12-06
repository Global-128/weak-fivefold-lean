"""Check the distributed PDF and HTML against the combined English manuscript."""
from pathlib import Path
import hashlib
import re

import pymupdf

paper = Path(__file__).resolve().parents[1]
source = (paper / "weak-fivefold.md").read_text(encoding="utf-8")
html = (paper / "weak-fivefold.html").read_text(encoding="utf-8")


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def normalized(text):
    return " ".join(text.split())


# In the PDF, the chapter letter is a label with no trailing period.
headings = [
    (len(level), normalized(re.sub(r"^([A-G])\. ", r"\1 ", text)))
    for level, text in re.findall(r"^(#{1,2}) (.+)$", source, flags=re.M)
]
links = set(re.findall(r"\]\((https://[^)]+)\)", source))
check(links and links == set(re.findall(r'href="(https://[^"]+)"', html)), "HTML links differ from source")
check("MATHPLACEHOLDER" not in html and "katex-error" not in html, "Unrendered math in HTML")
license_note = re.search(r"<!-- KaTeX 0\.16\.22\n(.*?)\n-->", html, re.S)
check(license_note and hashlib.sha256(license_note[1].encode("utf-8")).hexdigest() ==
      "d3c8c167dfa0a8a7f2ace9fc23ddfb89e609adc13b113e958bede249592b852d",
      "Missing or altered KaTeX 0.16.22 MIT license in offline HTML")
edition = re.search(r"^Public research draft ([\d.]+) · (\d+ \w+ \d{4}) ·", source, re.M)
check(edition, "Missing draft version and date")
version, date = edition.groups()

with pymupdf.open(paper / "weak-fivefold.pdf") as pdf:
    check(pdf.metadata["author"] == "Global-128" and
          pdf.metadata["subject"] == edition[0] + " Lean 4 and Mathlib · Apache-2.0",
          "Unexpected PDF attribution or edition metadata")
    check('<meta name="author" content="Global-128">' in html and
          "**Global-128** · Project author and maintainer" in source and
          "Global-128 · Project author and maintainer" in normalized(pdf[0].get_text()),
          "Inconsistent project author credit")
    toc = pdf.get_toc()
    check([(level, normalized(name)) for level, name, _ in toc] == headings,
          "PDF bookmarks differ from manuscript headings")
    markers = [m[1] for _, name, _ in toc
               if (m := re.match(r"(?:Lemma|Proposition|Theorem) ([A-G]\d+)\.", name))]
    check(len(markers) == len(set(markers)) == 38, "Expected 38 distinct numbered items")
    check(f"Public research draft {version}" in normalized(pdf[0].get_text()), "Incorrect PDF edition")
    check(links == {entry["uri"] for page in pdf for entry in page.get_links() if "uri" in entry},
          "PDF link targets differ from source")
    records = []
    for number, page in enumerate(pdf, 1):
        text = page.get_text()
        check(f"Weak fivefold symmetry / {date}" in normalized(text), f"Incorrect date on page {number}")
        check(normalized(text).endswith(f"{number:02} / {len(pdf)}"), f"Incorrect folio on page {number}")
        check(abs(page.rect.width - 595) < 1 and abs(page.rect.height - 842) < 1, f"Non-A4 page {number}")
        for x0, y0, x1, y1, word, *_ in page.get_text("words"):
            check(48 <= x0 <= x1 <= page.rect.width - 48 and 15 <= y0 <= y1 <= page.rect.height - 15,
                  f"Word outside page margins on page {number}: {word!r}")
        records.append(f"Page {number}: {len(text)} extracted characters")
    print(f"Draft {version}, {date}. {len(pdf)} pages, {len(toc)} bookmarks, {len(markers)} numbered items.")
    print(f"All {len(links)} distinct external link targets agree across Markdown, HTML and PDF.")
    print("A4 dimensions, dates, page numbers and extracted word bounds passed.")
    print("Global-128 project credit and edition metadata passed. Offline HTML includes the KaTeX 0.16.22 MIT license.")
    print(*records, sep="\n")
