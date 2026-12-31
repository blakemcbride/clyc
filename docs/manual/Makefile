# make           build manual.pdf
# make examples  run the examples and write their output into the chapters
TEX = xelatex -interaction=nonstopmode -halt-on-error

manual.pdf: manual.tex preamble.tex $(wildcard chapters/*.tex)
	mkdir -p build/chapters
	$(TEX) -output-directory=build manual.tex > build/out.txt || (grep -A8 '^!' build/out.txt; exit 1)
	makeindex -q build/manual.idx
	$(TEX) -output-directory=build manual.tex > build/out.txt
	$(TEX) -output-directory=build manual.tex > build/out.txt
	@grep -E 'LaTeX Warning: (Ref|Lab|There)|undefined' build/out.txt || true
	cp build/manual.pdf manual.pdf

examples:
	./run-examples.sh

clean:
	rm -rf build

.PHONY: examples clean
