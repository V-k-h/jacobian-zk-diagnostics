#!/bin/bash
# Same toolchain as the desktop study: cvc5 1.3.1 (static release), Racket 9.2 (CS), Picus 138b151.
set -e
B=${SCRATCH:?}/zk-picus-item9; T=$B/tools; D=$T/dl; mkdir -p $T/bin $D
echo "== cvc5"
if [ ! -x $T/cvc5-1.3.1/bin/cvc5 ]; then
  curl -sSL -o $D/cvc5.zip https://github.com/cvc5/cvc5/releases/download/cvc5-1.3.1/cvc5-Linux-x86_64-static-gpl.zip
  (cd $D && rm -rf cvc5x && mkdir cvc5x && cd cvc5x && unzip -q ../cvc5.zip)
  mkdir -p $T/cvc5-1.3.1 && cp -r $D/cvc5x/*/* $T/cvc5-1.3.1/ && chmod +x $T/cvc5-1.3.1/bin/cvc5
fi
ln -sf $T/cvc5-1.3.1/bin/cvc5 $T/bin/cvc5
$T/bin/cvc5 --version | head -1
printf '(set-logic QF_FF)\n(declare-fun x () (_ FiniteField 17))\n(assert (= (ff.mul x x) #f4m17))\n(check-sat)\n(get-model)\n' > $D/ff.smt2
echo -n "FF smoke: "; $T/bin/cvc5 $D/ff.smt2 | tr '\n' ' '; echo
echo "== racket"
if [ ! -x $T/racket-9.2/bin/racket ]; then
  curl -sSL -o $D/racket.sh https://download.racket-lang.org/installers/9.2/racket-9.2-x86_64-linux-cs.sh
  sh $D/racket.sh --in-place --dest $T/racket-9.2 >/dev/null
fi
export PATH=$T/racket-9.2/bin:$T/bin:$PATH
export PLTUSERHOME=$T/plt-user
racket --version
raco pkg install --auto --batch --skip-installed rosette csv-reading graph 2>&1 | tail -2
echo "== picus"
[ -d $T/picus-upstream ] || git clone -q https://github.com/Veridise/Picus $T/picus-upstream
cd $T/picus-upstream && git checkout -q 138b151 && git log --oneline -1 && raco make picus.rkt && echo "picus compiled"
echo INSTALL-DONE
