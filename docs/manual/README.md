# Clyc: Tutorial and User Manual

Read [`manual.pdf`](manual.pdf). Its source is LaTeX: `manual.tex`,
`preamble.tex` and one file for each chapter in `chapters/`.

    make            # build manual.pdf (XeLaTeX, Libertinus and DejaVu fonts)
    make examples   # run the examples and write their output into the chapters

An example in a `clyc` environment is real output. After a change to Clyc run
`make examples`; `git diff chapters` then shows what the change did to the
manual. The rules for writing one are at the top of `run-examples.lisp`.

`examples/` has the files the text uses: the tutorial's knowledge as one Lisp
file (`site.lisp`), a Python client (`clyc_client.py`) and two small tables.
