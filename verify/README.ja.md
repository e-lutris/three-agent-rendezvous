# 検算

[English](README.md) ・ [論文](../paper/paper-ja.pdf) ・ [リポジトリ](../README.ja.md)

Python 3.10 以降と C コンパイラを用意し，このディレクトリで次を実行する。

~~~sh
sh reproduce.sh
~~~

数秒で終わり，他のパッケージは要らない。

| プログラム | 確かめること | 計算 |
| --- | --- | --- |
| [quantum.py](quantum.py) | 定理1の (b) と (c)，系1の量子の部分。[strategy.json](strategy.json) を読み，すべての測定と，参加者1と2のすべての同時分布を確かめ，出発点の組にわたって足す。 | 有理数と $a+b\sqrt2$ |
| [classical.c](classical.c) | 定理1の (a)。二者の動き $3^{14}$ 組のすべてに，三人目の最良の動きを組み合わせる。対称性は使わない。 | 整数 |
| [classical.py](classical.py) | 定理1の (a) を，168個の対称性で数を減らして再計算する。証明で使うパーマネントの事実も確かめる。 | 整数 |
| [upper_bound.py](upper_bound.py) | 表3。参加者3が古典的な場合の数値的な上界。目安であり，証明ではない。 | 浮動小数点 |

`upper_bound.py` は `reproduce.sh` に含まれない。numpy，scipy，cvxpy が必要で，約10分かかり，数ギガバイトのメモリを使う。[upper_bound.log](upper_bound.log) は論文に使った計算機での出力である。末尾の桁は環境によって変わりうる。

命題1と2，系1の古典の部分（定理1の (a) から短い議論で従う），文献との比較は，プログラムの対象外である。命題1と2，系1と2は [Lean](../lean/README.ja.md) で証明した。
