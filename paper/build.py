"""Build both PDFs. Needs the Python package typst (0.13.1) and the fonts Tinos and Shippori Mincho.
Usage: python3 build.py FONT_DIR"""
import os, sys, typst
here = os.path.dirname(os.path.abspath(__file__))
for name in ("paper-en", "paper-ja"):
    src = os.path.join(here, name + ".typ")
    if os.path.exists(src):
        typst.compile(src, output=os.path.join(here, name + ".pdf"), font_paths=sys.argv[1:], pdf_standards=[])
        print("built", name + ".pdf")
