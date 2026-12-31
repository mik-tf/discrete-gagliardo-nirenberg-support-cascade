PYTHON ?= python3
CC ?= gcc
MDTEXPDF ?= mdtexpdf
PAPER_PDF := discrete-gagliardo-nirenberg-support-cascade.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: results/verify.txt

results/verify.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

c99: code/certify_discrete_gn.c
	@mkdir -p results
	$(CC) -std=c99 -O0 -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin $< -o results/cert_O0
	$(CC) -std=c99 -O2 -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin $< -o results/cert_O2
	$(CC) -std=c99 -O1 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin $< -o results/cert_ubsan
	./results/cert_O0 > results/out_O0.txt
	./results/cert_O2 > results/out_O2.txt
	./results/cert_ubsan > results/out_ubsan.txt
	sha256sum results/out_O0.txt results/out_O2.txt results/out_ubsan.txt
	cmp results/out_O0.txt results/out_O2.txt
	cmp results/out_O0.txt results/out_ubsan.txt
	@fma_cnt=$$(objdump -d results/cert_O2 | grep -E "v?fn?m(add|sub)" | wc -l); echo "FMA=$$fma_cnt"; test "$$fma_cnt" -eq 0
	./results/cert_O2 --selftest
	rm -f results/cert_O0 results/cert_O2 results/cert_ubsan results/out_O0.txt results/out_O2.txt results/out_ubsan.txt

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/DiscreteGN lean/DiscreteGN.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' ! -name '*.mtl' ! -name '*.lint.json' ! -name '*.bak' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
