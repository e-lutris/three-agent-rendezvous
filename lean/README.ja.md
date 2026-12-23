# Lean 4 による形式証明

[English](README.md) ・ [論文](../paper/paper-ja.pdf) ・ [公理の一覧](axioms.txt) ・ [リポジトリ](../README.ja.md)

論文の番号つきの結果（定理1，2，3，第8節の補題，命題1と2，系1と2）をすべて，Lean 4.19.0 と mathlib v4.19.0 で証明した。

## 読む順序

1. [Defs.lean](Rendezvous/Defs.lean) に定義がある。地図，出発点の二つの規則，得点，古典，量子，無信号の振る舞い，交差グラフ，木分解である。定理2と3では `IsOneClassical` と `winProbOf` を使う。論文の第2，7，8，9節に照らして読む。偏りのある出発点の定義は [Biased.lean](Rendezvous/Biased.lean) の先頭にある。
2. [Statements.lean](Rendezvous/Statements.lean) に，補題と，表の最後の行の包含関係を除く，すべての結果の文がある。補題は [Core.lean](Rendezvous/Core.lean)，包含関係は [ClassicalQuantum.lean](Rendezvous/ClassicalQuantum.lean) と [Quantum.lean](Rendezvous/Quantum.lean) にある。
3. [Checks.lean](Rendezvous/Checks.lean) では，小さな例で定義を試す。たとえば，M₇ 上の三者では `NoGain` が偽になること，信号を送る振る舞いが除かれることを確かめた。

| 論文 | 宣言 | 補足 |
| --- | --- | --- |
| 定理1(a) | `card_starts`，`theorem1a`，`theorem1a_prob` | すべての古典の振る舞いの中で，得点の最大値は7，成功確率の最大値は1/30である。 |
| 定理1(b) | `theorem1b` | 得点は317/45。次元が3，3，1であること，成分が実数であること，参加者3が決定的であることも文に含む。 |
| 定理1(c) | `theorem1c` | 得点は (38 + 8√2)/7，成功確率は (19 + 4√2)/735。 |
| 「状態と一つの角度を最適化」 | `Fano.score_family`，`exists_optimal`，`family_le` | 得点の式 (7)，その最大値，族の中にこれを超えるものがないこと。 |
| 定理2 | `theorem2`，`theorem2_prob` | どれか一人の系が1次元である量子戦略を混ぜたもの全体の中で，最大値は (38 + 8√2)/7 である。残る二者の次元は有限なら何でもよく，測定も一般の測定でよい。 |
| 第8節の補題 | `Sos.core_uniform`，`Sos.core_biased` | 期待値についての不等式として述べた。対象は，`Sos.Moments` に挙げた性質をもつすべての関数である。有限次元空間のテンソル積の上の射影からそのような関数が得られることは，[Bipartite.lean](Rendezvous/Bipartite.lean) の `moments` で示した。テンソル積から来ない可換な射影の場合は形式化していない。定理2と3には使わない。 |
| 定理3 | `Fano.sum_biasedStarts`，`theorem3a`，`theorem3b`，`theorem3b_explicit`，`theorem3c` | 古典の最大値は2/9である。44/189は，表1の戦略で α² = 4/7，c² = 6/7 としたときに達成でき，誰か一人が古典的な場合の最大値である。 |
| 系1 | `corollary1_classical`，`corollary1_quantum`，`card_starts_heawood`，`heawood_spec` | グラフは第6節のとおりに定義した。次数，二色，短い閉路がないことも確かめた。 |
| 命題1 | `proposition1`，`NoGain.quantum` | 参加者が1人以上の場合と，両方の規則について成り立つ。 |
| 系2 | `corollary2_cycle`，`corollary2_path` | 道では，どの頂点に自己ループがあってもよい。 |
| 命題2 | `proposition2` | 参加者が2人以上の場合と，両方の規則について成り立つ。 |
| 自己ループのない木 | `no_gain_on_trees` | 森でも成り立つ。 |
| 古典 ⊆ 量子 ⊆ 無信号 | `IsClassical.isQuantum`，`IsQuantum.isNoSignalling` | 第2節で使う包含関係である。 |

## 論文の証明と異なるところ

- 定理1(a)。得点を七つのパーマネントの和で表すところまでは論文と同じである。四つの場合分けは，七つの出発点にわたる枝刈り探索（[Search.lean](Rendezvous/Search.lean)）に置き換えた。Lean のカーネルが約30秒で評価する。したがって，Lean が確かめたのは定理であり，論文の場合分けの一つ一つではない。
- 定理2と3。手順は論文と同じである。参加者3を決定的にし，Naimark の定理（[Dilation.lean](Rendezvous/Dilation.lean)），割り当てと残る場合の配置（[Cases.lean](Rendezvous/Cases.lean)，[FastCheck.lean](Rendezvous/FastCheck.lean)），平方和（[Sos.lean](Rendezvous/Sos.lean)，[SosData.lean](Rendezvous/SosData.lean)）を順に使う。カーネルは，参加者3の2187個の関数の一つ一つに対応する一覧を，対称性を使わずに確かめる。
- 命題1。袋を根からの距離の順に処理し，一段ごとに二つの有限の分布を貼り合わせる。
- 命題2。ランダムな動きを，[0, 1] 上の一つの一様な変数からではなく，出発点を一つずつ加えて作る。
- 定理1(c)。最適な状態と角度を具体的に書き，族の中にこれを超えるものがないことを平方和で示す。論文は大きいほうの固有値と凹性を使う。
- 系2の閉路の場合。木分解を具体的に与える。論文は，交差グラフの次数が2以下であることを使う。
- 自己ループのない木。命題2から導かず，直接証明する。
- 定理1(b)，得点の式 (7)，系1，系2の道の場合は，論文の証明に沿う。

## 確かめ方

[elan](https://github.com/leanprover/elan) を入れ，このディレクトリで次を実行する。

~~~sh
lake exe cache get
lake build
lake env lean Axioms.lean
~~~

一つ目のコマンドは，コンパイル済みの mathlib を取得する。これを省くと，`lake build` が mathlib の必要な部分を先にコンパイルする。4コアの計算機では約40分かかった。その後，この証明のファイルに約4分かかる。最後のコマンドは，各結果が使う公理を表示する。出力は [axioms.txt](axioms.txt) と一致するはずである。

使った公理は，標準的な `propext`，`Classical.choice`，`Quot.sound` だけである。`sorry` と `native_decide` は使っていない。

## 限界

- Lean が確かめるのは，証明が形式的な文を導くことである。定義が論文の意味と合っているかは，人が読んで確かめる必要がある。
- 量子戦略は，有限次元の系，密度行列，一般の測定で定義した。命題1と2は，これらを含むすべての無信号の振る舞いについて成り立つ。
- 重複なしの規則で，頂点の数が参加者の数より少ない地図には，出発点の組がない。このとき得点はすべて0で，命題は自明に成り立つ。
- `IsOneClassical` では，古典的な参加者の系の次元を1とした。その動きはランダムでもよく，混合の成分ごとに別の人が古典的でもよい。
- 閉路と道は，頂点を 0，…，n − 1 として述べた。`heawood_spec` の性質が Heawood グラフを一つに決めることは既知の事実であり，ここでは証明していない。
- 番号つきの結果以外の注意は，上に挙げたものを除いて形式化していない。白色雑音の閾値，得の表し方の比較，状態識別への言い換え，重複ありの規則での値などである。
- 新規性と文献との比較は，形式証明の対象外である。
