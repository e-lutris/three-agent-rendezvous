#import "common.typ": *
#show: doc.with(
  lang: "en",
  title: [Three Agents Can Gain from Entanglement \ in Single-Step Rendezvous on a Graph],
  title-meta: "Three Agents Can Gain from Entanglement in Single-Step Rendezvous on a Graph",
  author: "木次大樹 (Masaki Kitsugi)",
  date-line: [December 23, 2026 · Second draft · Preprint],
  abstract: [
    Several agents are placed on the vertices of a graph. Each makes one move along an edge without communicating, and they succeed if all end at the same vertex. Shared entanglement is known to help two agents on many graphs. Viola and Mironowicz found no graph on which it helps three and left the question open. We give one with seven vertices. It applies to the rule in which the three starting vertices are pairwise distinct and uniformly random, which is our reading of their restricted variant. The best classical winning probability is $1\/30$. An explicit strategy with small integer vectors wins with probability $317\/9450$, and optimizing the state and one angle gives $(19+4 sqrt(2))\/735 approx 0.033547$, a relative gain of $0.64%$. Both bounds are proved by hand. Only two of the agents share entanglement. The Heawood graph, which has no loops, has the same relative gain. We also record two simple conditions under which no gain is possible, even with arbitrary no-signalling resources. They cover all cycles without loops for three or more agents and all trees without loops for two or more. When agents may start at the same vertex, the question for three agents remains open. All numbered results are formally proved in Lean 4.
  ],
)

= Introduction

In the single-step rendezvous task, $r$ agents are placed at random on a known graph. They may agree on a strategy beforehand but cannot communicate afterwards. Each agent crosses one edge, and the team wins if everyone arrives at the same vertex. Mironowicz #C("mir") observed that two agents who share an entangled state can win more often than any classical team, and later work found many such graphs, explicit circuits and further variants #C("vm", "tucker", "weeks").

For three agents the picture was different. Viola and Mironowicz #C("vm") examined a list of graphs and reported no advantage in any of them, with two cases left inconclusive under the restricted starting rule. They wrote that they had no reason to exclude an advantage on larger graphs, and named the three-agent case as a direction for further work. We found no later paper that settles it.

*Result.* We exhibit a graph $M_7$ on seven vertices for which three agents do gain, under the rule that their starting vertices are pairwise distinct (Theorem 1). The proof is short. The classical optimum follows from counting permanents of $3 times 3$ matrices with entries 0 and 1, and the quantum value from the norms of a few vectors in $RR^3 times.circle RR^3$. The gain is small, about $0.64%$ of the winning probability.

*What the example does and does not show.* Two of the agents share an entangled state of two three-level systems. The third moves deterministically and needs no shared resource, so the nonlocality involved is that of two parties. What had to be shown is that no classical team, including one with a different third agent, reaches the same score. The example does not use entanglement among all three agents, and we do not know whether such entanglement does better on $M_7$.

*The meaning of "distinct".* For three agents, the variant of #C("vm") in which the agents "can't start in the same positions" is not given a formula. We read it as: the starting triple is uniform over ordered triples of three different vertices. Our positive result is for this rule only.

*Conditions for no gain.* In @sec-no we state two propositions that help explain why examples are hard to find. Their ingredients are known. The first combines symmetrization with the gluing of consistent marginals along a tree decomposition #C("vorobev", "wj", "barbosa"). It refines the known fact that correlations shared symmetrically by as many parties as there are questions admit a local model #C("tds", "mag"); compare the remark on many provers in #C("kempe"). We have not found either proposition stated for rendezvous.

= Setting <sec-set>

A _map_ is a finite graph in which some vertices may carry a loop. Write $N(v)$ for the set of vertices reachable from $v$ in one move, so $v in N(v)$ exactly when staying at $v$ is allowed. We assume $N(v) != emptyset$. Agents $1, dots, r$ start at $x_1, dots, x_r$ and end at $a_i in N(x_i)$. They win if $a_1 = dots = a_r$.

We consider two rules for the starting positions. Under the _free_ rule they are independent and uniform. Under the _distinct_ rule the tuple $(x_1, dots, x_r)$ is uniform over ordered tuples of pairwise different vertices. A strategy is a family of conditional distributions $P(a_1, dots, a_r | x_1, dots, x_r)$, and its _score_ is
$ S(P) = sum_((x_1, dots, x_r)) sum_a P(a, dots, a | x_1, dots, x_r), $ <score>
with the first sum over the starting tuples that the rule allows. The winning probability is $S$ divided by the number of these tuples.

A strategy is _classical_ if it is a mixture of deterministic strategies $a_i = f_i (x_i)$. It is _quantum_ if $P$ arises from local measurements on a shared quantum state. It is _no-signalling_ if the marginal distribution of any subset of agents does not depend on the starting positions of the others. Every classical strategy is quantum, and every quantum strategy is no-signalling. Since $S$ is linear in $P$, a deterministic strategy attains the classical optimum.

= The map and the main theorem

Let $M_7$ have vertices $0, 1, dots, 6$, with $i$ and $j$ adjacent when
$ i + j mod 7 in {0, 1, 3}. $ <m7>
The case $i = j$ is included, so vertices $0, 4, 5$ carry loops (@fig-map, left). The neighbourhoods are
$ N(0) = {0,1,3}, quad N(1) = {0,2,6}, quad N(2) = {1,5,6}, quad N(3) = {0,4,5}, \ N(4) = {3,4,6}, quad N(5) = {2,3,5}, quad N(6) = {1,2,4}. $ <nbh>
These are the seven lines of a Fano plane whose points are the vertices. We use this in the following form.

#thm("Fact (F)")[Every destination is reachable from exactly three starts. Two different starts have exactly one common destination, and two different destinations have exactly one common start.]

#figure(
  grid(columns: 2, column-gutter: 40pt, map7, heawood),
  caption: [Left: the map $M_7$. Agents may stay only at the looped vertices 0, 4 and 5. Right: the Heawood graph, with black vertex $b_i$ joined to white vertex $w_j$ when $i + j mod 7 in {0,1,3}$.],
) <fig-map>

#thm("Theorem 1")[Consider three agents on $M_7$ under the distinct rule, with $7 dot 6 dot 5 = 210$ starting triples.
+ The largest classical score is $7$, so the best classical winning probability is $1\/30$.
+ There is a quantum strategy with score $317\/45 = 7.0444...$
+ There is a quantum strategy with score $(38+8 sqrt(2))\/7 = 7.0448...$, and hence winning probability $(19+4 sqrt(2))\/735 = 0.033546...$
In (b) and (c) two agents measure a shared state in $RR^3 times.circle RR^3$ and the third agent is deterministic.]

We prove (a) in @sec-cl and (b), (c) in @sec-q. The ratio of the scores in (c) and (a) is $(38+8 sqrt(2))\/49 = 1.00640...$

= The classical optimum <sec-cl>

Let $f_1, f_2, f_3$ be deterministic strategies. For each destination $a$, let $A_a$ be the $3 times 3$ matrix whose rows are the agents and whose columns are the three starts from which $a$ is reachable. The entry of agent $i$ and start $x$ is $1$ if $f_i (x) = a$ and $0$ otherwise. The agents win at $a$ exactly when they start from three different columns, each at an entry equal to $1$. The score is therefore
$ S = sum_a "per" A_a, $ <per>
where per denotes the permanent. Let $s_a$ be the number of ones in $A_a$. Each agent sends each start to one destination, so $sum_a s_a = 21$. For the same reason, for each start $x$ the columns belonging to $x$ in the three matrices of its destinations contain three ones in total.

We use the following facts about a $3 times 3$ matrix $A$ with entries 0 and 1 that has $s$ ones. A column is _full_ if it has three ones.
- (P1) If a column is zero, then $"per" A = 0$. If a column has exactly one $1$, then $"per" A <= 2$. If a column has a zero entry, then $"per" A <= 4$.
- (P2) If $s <= 4$, then $"per" A <= 1$. If $s <= 6$, then $"per" A <= 2$. If $s = 7$, then $"per" A <= 3$.
- (P3) If $"per" A = 1$ and $s = 3$, or if $"per" A = 2$ and $s = 5$, then no column is full.

(P1) follows by expanding along that column. For the rest, order the column sums and assume that none is zero. The sums $(1,1,k)$ give $"per" A <= 1$, as one sees by expanding along the two single ones. This settles $s <= 4$ and, for $s = 5$, leaves only $(1,2,2)$ with permanent $2$, which has no full column. For $s = 6$ and $s = 7$, a column sum of $1$ gives at most $2$ by (P1). The remaining sums are $(2,2,2)$ and $(2,2,3)$. A zero entry excludes two of the six permutations, two zeros in the same row exclude disjoint pairs, and two zeros in different rows and columns exclude one permutation in common. For $(2,2,3)$ this leaves at most $6 - 3 = 3$. For $(2,2,2)$, if the zeros lie in three different rows, two permutations remain, and if two of them share a row, at most $6 - 4 = 2$ remain. Finally, $s = 3$ and permanent $1$ force column sums $(1,1,1)$.

#prf("Proof of Theorem 1(a)")[
Call a destination _dead_ if its matrix has a zero column. By (P1) it contributes nothing. If the column of a start $x$ is full at one of its destinations, then the other two destinations of $x$ are dead.

_Case 1: some $s_a = 9$._ By (F) every other destination shares a start with $a$, so it is dead. Then $S = "per" A_a = 6$.

_Case 2: some $s_a = 8$._ Two columns of $A_a$ are full and kill four destinations. The third start of $a$ sends one more $1$ to one of its other two destinations. That one contributes at most $2$ by (P1), and the other is dead. With (P1), $S <= 4 + 2 = 6$.

_Case 3: some $s_a = 7$._ If the column sums are $(1,3,3)$, then $"per" A_a <= 2$ and four destinations are dead. The third start sends two ones to its other two destinations. Either each of them receives one and contributes at most $2$, or one receives both and contributes at most $4$ while the other is dead. So $S <= 2 + 4 = 6$. If the column sums are $(2,2,3)$, then $"per" A_a <= 3$ and two destinations are dead. Each of the two other starts sends one $1$ elsewhere, so among its other two destinations one is dead and one contributes at most $2$. So $S <= 3 + 2 + 2 = 7$.

_Case 4: all $s_a <= 6$._ All permanents are at most $2$. Suppose $S >= 8$. Let $k$ and $l$ be the numbers of destinations with permanent $2$ and $1$. By (P2) they have $s_a >= 5$ and $s_a >= 3$. So $2k + l >= 8$ and $5k + 3l <= 21$, which gives $k >= 24 - 21 = 3$ and $k <= 4$.

Let $k = 3$. Then $l = 2$, and equality holds throughout: three destinations have $s_a = 5$, two have $s_a = 3$, and two are empty. By (F) the two empty destinations have a common start $x$. All three ones of $x$ go to its third destination, whose matrix then has a full column. This contradicts (P3).

Let $k = 4$. The other three destinations, which we call the rest, contain at most one $1$ in total, so at least two of them are empty. As before, their common start has a full column at its third destination $b$. This $b$ is not in the rest, which has too few ones, so $"per" A_b = 2$. By (P3) $s_b = 6$. Hence the four destinations with permanent $2$ have $s_a = 6, 5, 5, 5$, and all three destinations in the rest are empty. If the three had a common start, its ones would have nowhere to go. So the three pairs in the rest have three different common starts. Their third destinations are different, because two starts have only one common destination and here it lies in the rest. All three have a full column, so by (P3) all three have $s_a = 6$. This is a contradiction.

So $S <= 7$. The strategies $f_1 = (1,2,5,0,4,5,4)$, $f_2 = (0,0,5,4,4,5,2)$, $f_3 = (0,0,1,5,4,2,4)$, listed by start $0, dots, 6$, have score $7$.
]

= The quantum strategy <sec-q>

Let $e_0, e_1, e_2$ be the standard basis of $RR^3$. Agents 1 and 2 share the unit vector
$ Psi = alpha/sqrt(2) (e_0 times.circle e_1 + e_1 times.circle e_0) + beta thin e_2 times.circle e_2, quad alpha^2 + beta^2 = 1. $ <psi>
For an angle with cosine $c$ and sine $s$, put
$ v_plus.minus = (c, 0, plus.minus s), quad w_plus.minus = 1/sqrt(2) (0, 1, plus.minus 1). $ <vw>
Agents 1 and 2 use the same rules, listed in @tab-strat. A rule "$v arrow.r a$, otherwise $b$" means the projective measurement that sends the agent to $a$ on the outcome $v v^top$ and to $b$ on the outcome $I - v v^top$. The vectors $e_0, w_+, w_-$ form an orthonormal basis, so the rule at start 6 is a measurement as well.

#figure(
  table(columns: 3, align: (center, left, center),
    rl(), [Start], [Agents 1 and 2], [Agent 3], rt(),
    [0], [$v_- arrow.r 1$, otherwise $0$], [0],
    [1], [$v_+ arrow.r 2$, otherwise $0$], [0],
    [2], [5], [1],
    [3], [$e_1 arrow.r 4$, otherwise $0$], [5],
    [4], [4], [4],
    [5], [5], [2],
    [6], [$e_0 arrow.r 4$, #h(0.3em) $w_+ arrow.r 2$, #h(0.3em) $w_- arrow.r 1$], [4],
    rl()),
  caption: [The strategy. A single number is a deterministic move.],
) <tab-strat>

#prf("Proof of Theorem 1(b) and (c)")[
Fix the start $z$ of agent 3 and let $a$ be its move. A win requires agents 1 and 2 to start at the other two starts $x, y$ of $a$, in one of the two orders, and both to move to $a$. The state and the rules are symmetric in agents 1 and 2, so both orders have the same probability. @tab-score lists the results.

- $z = 3$: the starts are $2, 5$ and both agents always move to $5$. The contribution is $2$.
- $z = 6$: the starts are $3, 4$. The agent at $4$ always moves to $4$, and the agent at $3$ does so on outcome $e_1$, with probability $alpha^2\/2$. The two orders give $alpha^2$.
- $z = 4$: the starts are $3, 6$. The relevant amplitude is that of $e_1 times.circle e_0$, namely $alpha\/sqrt(2)$. The two orders give $alpha^2$.
- $z = 0$ and $z = 1$: one agent starts at $3$ and must not see $e_1$. The other must not see $v_+$ or $v_-$ respectively. With $R = I - v v^top$ for the relevant $v$, the projected vector is $alpha\/sqrt(2) thin e_0 times.circle e_1 + beta thin e_2 times.circle R e_2$, because $R e_1 = e_1$ and the term with $e_1$ on the first side vanishes. Since $||R e_2||^2 = 1 - s^2 = c^2$, its squared norm is $alpha^2\/2 + beta^2 c^2$. The two orders give $alpha^2 + 2 beta^2 c^2$ for each of the two values of $z$.
- $z = 5$ and $z = 2$: the outcomes are $v_+, w_+$ or $v_-, w_-$. In both cases the amplitude is $alpha c\/2 + beta s\/sqrt(2)$. The two orders give $(alpha c + sqrt(2) beta s)^2\/2$ for each of the two values of $z$.

Adding up and using $alpha^2 + beta^2 = c^2 + s^2 = 1$, we obtain
$ S = 2 + 4 alpha^2 + 4 beta^2 c^2 + (alpha c + sqrt(2) beta s)^2 = alpha^2 (6 + c^2) + beta^2 (4 + 2 c^2) + 2 sqrt(2) thin alpha beta c s. $ <family>

_(b)_ Take $Psi = 1/3 (2 e_0 times.circle e_1 + 2 e_1 times.circle e_0 + e_2 times.circle e_2)$ and $v_plus.minus = (3, 0, plus.minus 1)\/sqrt(10)$. Then $alpha^2 = 8\/9$, $beta^2 = 1\/9$, $c^2 = 9\/10$, $sqrt(2) alpha beta = 4\/9$ and $c s = 3\/10$. So
$ S = 8/9 dot 69/10 + 1/9 dot 58/10 + 2 dot 4/9 dot 3/10 = (552 + 58 + 24)/90 = 317/45. $

_(c)_ For fixed $C = c^2$ and $s >= 0$, the largest value of @family over $alpha$ and $beta$ is the larger eigenvalue of
$ mat(6 + C, sqrt(2) c s; sqrt(2) c s, 4 + 2 C), quad "that is," quad L(C) = 1/2 (10 + 3 C + sqrt(4 + 4 C - 7 C^2)). $ <eig>
At $C = 1$ it equals the classical optimum $7$, with derivative $1/2 (3 - 5) = -1 < 0$. So $L(C) > 7$ for $C$ slightly below $1$. The function $L$ is concave, since it is the sum of a linear function and the square root of a concave quadratic, so a zero of $L'$ is its maximum. Setting $L'(C) = 0$ gives $3 sqrt(4 + 4 C - 7 C^2) = 7 C - 2$, then $7 C^2 - 4 C - 2 = 0$ and $C = (2 + 3 sqrt(2))\/7$. At this point $L(C) = (14 + 8 C)\/3 = (38 + 8 sqrt(2))\/7$.
]

#figure(
  table(columns: 6, align: (center, center, center, left, center, center),
    rl(), [$z$], [Meets at], [Others start at], [Contribution to the score], [in (b)], [in (c)], rt(),
    [0], [0], [1, 3], [$alpha^2 + 2 beta^2 c^2$], [49/45], [1.0848],
    [1], [0], [0, 3], [$alpha^2 + 2 beta^2 c^2$], [49/45], [1.0848],
    [2], [1], [0, 6], [$1/2 (alpha c + sqrt(2) beta s)^2$], [49/90], [0.5458],
    [3], [5], [2, 5], [$2$], [2], [2],
    [4], [4], [3, 6], [$alpha^2$], [8/9], [0.8918],
    [5], [2], [1, 6], [$1/2 (alpha c + sqrt(2) beta s)^2$], [49/90], [0.5458],
    [6], [4], [3, 4], [$alpha^2$], [8/9], [0.8918], rt(),
    [], [], [], [Total], [317/45], [7.0448],
    rl()),
  caption: [Contribution of each start $z$ of agent 3.],
) <tab-score>

*White noise.* Replace $Psi Psi^top$ by $q thin Psi Psi^top + (1 - q) I\/9$. The maximally mixed state scores $46\/9$ with the same measurements. The optimized strategy therefore beats the classical optimum only for $q > 119\/(20 + 72 sqrt(2)) = 0.9768...$ An experiment would need high-quality entanglement and many rounds.

*Normalization.* Viola and Mironowicz #C("vm") report advantages as $(Q - C)\/(C - R)$, where $R$ is the value of uniformly random moves. Here $R = 42\/27$, since $42$ of the $210$ triples have a common destination. In that convention the gain in (c) is $9(8 sqrt(2) - 11)\/343 approx 0.82%$. Our figure of $0.64%$ is $Q\/C - 1$.

= Two equivalent forms

*The Heawood graph.* Take a black vertex $b_i$ and a white vertex $w_i$ for each vertex $i$ of $M_7$, and join $b_i$ to $w_j$ when $j in N(i)$. This is the Heawood graph (@fig-map, right). It has $14$ vertices, is $3$-regular and has no loops.

#thm("Corollary 1")[Under the distinct rule, three agents on the Heawood graph have classical optimum $14$ out of $2184$, and a quantum strategy with score $2(38+8 sqrt(2))\/7 = 14.0896...$]

#prf("Proof")[Starts of different colours have no common destination. The score is therefore the sum of a part with three black starts and a part with three white starts. Each part is the task on $M_7$, because $j in N(i)$ is symmetric in $i$ and $j$. A strategy may be chosen independently for the two colours, so both the classical optimum and the quantum score double. The number of starting triples is $14 dot 13 dot 12 = 2184$.]

*State discrimination.* Three starts of $M_7$ have at most one common destination. The $168$ triples without one are always lost. Up to these, a referee draws a point of the Fano plane uniformly, hands its three lines to the agents in random order, and asks each of them to name the point. This is an instance of local simultaneous state discrimination #C("lssd"), with classical data. Conditional on a triple that can be won, the best classical probability is $1\/6$, and Theorem 1(c) gives $(38+8 sqrt(2))\/294 = 0.16773...$ In the papers on that problem that we read #C("lssd", "lssd2") we found no example with a quantum advantage for three or more parties. For three parties with binary inputs and outputs, a partly numerical result in #C("lssd2") excludes one even for no-signalling resources. We do not claim priority there, because one can always add a third party who receives a copy of another party's input.

= When entanglement cannot help <sec-no>

Both statements below hold for the free rule and for the distinct rule. (A map with fewer than $r$ vertices has no starting tuple under the distinct rule, and we exclude this case.) Given a map, the _intersection graph_ $I$ has the starts as vertices and joins $x != y$ when $N(x) inter N(y) != emptyset$.

#thm("Proposition 1")[If the intersection graph has treewidth at most $r - 1$, then no no-signalling strategy for $r$ agents has a higher score than the best classical strategy.]

#prf("Proof")[
Let $P$ be a no-signalling strategy. The rule and the winning condition are invariant under permutations of the agents, so averaging $P$ over all permutations leaves its score unchanged. We may assume that $P$ is symmetric. Take a tree decomposition of $I$ whose bags have at most $r$ elements. For a bag $B$, give the starts in $B$ to $|B|$ different agents and any starts that the rule allows to the others. The joint distribution $mu_B$ of the $|B|$ moves depends neither on the starts of the others, by no-signalling, nor on which agents were chosen, by symmetry. If $B$ and $B'$ are two bags, $mu_B$ and $mu_(B')$ have the same marginal on $B inter B'$.

Distributions that are consistent in this way along a tree decomposition are the marginals of one distribution $mu$ on functions $f$ with $f(x) in N(x)$. To see this, traverse the tree from a root and draw the values in each new bag conditionally on the values already drawn in its intersection with its parent bag. Only values of positive probability occur as conditions. Let all agents use the same random $f$ drawn from $mu$. This is a classical strategy.

Let $(x_1, dots, x_r)$ be a starting tuple and $a$ a destination. If $a in.not N(x_i)$ for some $i$, both strategies meet at $a$ with probability zero. Otherwise the set $X = {x_1, dots, x_r}$ is a clique of $I$, so it lies in one bag. Choose one agent for each element of $X$. The probability that all agents reach $a$ is at most the probability that the chosen ones do, which is $mu(f(x) = a "for all" x in X)$. This is the probability that the classical strategy meets at $a$. Summing over $a$ and over the tuples gives the claim.
]

The step from local to global distributions is Vorob'ev's theorem for acyclic families #C("vorobev"). In the language of optimization it is the exactness of the Sherali–Adams relaxation at bounded treewidth, stated in #C("wj") for variables with values 0 and 1. Barbosa #C("barbosa") combines it with symmetrization in the study of monogamy, and Ramanathan et al. #C("rama") use it for chordal graphs. When the map has at most $r$ vertices the condition always holds, which is the counterpart for this task of the statements in #C("tds", "mag", "kempe").

#thm("Corollary 2")[On a cycle without loops, and on a path with loops at any set of its vertices, three or more agents gain nothing from entanglement or from any no-signalling resource.]

#prf("Proof")[On a cycle without loops every start has at most two destinations, and every destination is reachable from at most two starts. So every vertex of $I$ has degree at most two, and $I$ is a disjoint union of paths and cycles. Its treewidth is at most two. On a path with vertices $1, dots, n$, two starts with a common destination differ by at most two. So the sets ${x, x+1, x+2}$ are the bags of a tree decomposition of $I$, and its treewidth is again at most two.]

Under the free rule two agents do gain on some of these cycles, for example on the cycle of length three #C("vm", "tucker"). A third player is known to remove the advantage in a different game on odd cycles #C("toner"). For three agents on a cycle under the distinct rule, Corollary 2 is trivial, since no vertex can then be reached by all three. For paths without loops or with loops at both ends it gives a proof of what #C("vm") observed numerically for up to eight vertices. For three agents, cycles of length at least four with a loop at every vertex are not covered. The intersection graph of such a pentagon, one of the two cases that #C("vm") left inconclusive under the restricted rule, is complete on five vertices and has treewidth four.

#thm("Proposition 2")[If the bipartite graph with an edge between start $x$ and destination $a$ for every $a in N(x)$ is a forest, then no no-signalling strategy has a higher score than the best classical strategy, for every number $r >= 2$ of agents.]

#prf("Proof")[
Assume again that $P$ is symmetric, and let $p_x$ be the distribution of the move of one agent who starts at $x$. For each destination $a$ we define random moves $f(x)$ for the starts $x$ with $a in N(x)$. Draw $U$ uniformly from $[0,1]$. If $U <= p_x (a)$, put $f(x) = a$. Otherwise draw $f(x)$ from $p_x$ conditioned on not being $a$, independently for different $x$. Each $f(x)$ has distribution $p_x$, and for every set $X$ of such starts
$ Pr(f(x) = a "for all" x in X) = min_(x in X) p_x (a). $ <min>
The families for two different destinations have at most one start in common, and on it they have the same distribution. Because the bipartite graph is a forest, we can order the destinations so that each new family meets the starts already treated in at most one start: traverse each tree from a root. Draw each new family conditionally on the value at that start. This gives one distribution $mu$ on functions $f$ with the prescribed families as marginals. Let all agents use the same $f$ drawn from $mu$. When the agents start at $x_1, dots, x_r$, the strategy $P$ meets at $a$ with probability at most $min_i p_(x_i) (a)$, and by @min the classical strategy attains this value.
]

A tree without loops satisfies the condition, since the bipartite graph then consists of two copies of the tree. So entanglement never helps on such a tree. The proposition does not follow from Proposition 1: a vertex with many neighbours makes $I$ contain a large clique.

For $M_7$ the intersection graph is complete on seven vertices and has treewidth six, and the bipartite graph is the Heawood graph. Neither condition applies for $r <= 6$.

= Numerical upper bound with a classical third agent <sec-num>

This section reports floating-point computations and proves nothing. Suppose agents 1 and 2 share any quantum state and agent 3 shares only classical randomness with them. By convexity agent 3 can be taken to be deterministic. The $3^7 = 2187$ moves of agent 3 form $18$ orbits under the $168$ symmetries of the Fano plane. For each orbit the score is a two-player Bell expression, and we computed the upper bound of the hierarchy of Navascués, Pironio and Acín #C("npa") at level $1 + A B$ with a semidefinite programming solver.

#figure(
  table(columns: 4, align: (left, center, center, center),
    rl(), [Agent 3 moves from $0, dots, 6$ to], [Orbit size], [Classical], [Upper bound], rt(),
    [0, 0, 1, 5, 4, 2, 4 #h(0.4em) (strategy of @tab-strat)], [84], [7], [7.0448],
    [0, 0, 1, 4, 3, 3, 1], [84], [7], [7.0000],
    [0, 2, 1, 5, 6, 3, 4], [24], [7], [7.0000],
    [0, 0, 1, 4, 3, 5, 2], [168], [6], [6.4142],
    [0, 0, 1, 4, 4, 3, 2], [168], [6], [6.2857],
    [0, 0, 1, 0, 4, 2, 1], [84], [6], [6.1360],
    [the other 12 orbits], [1575], [6], [6.0000],
    rl()),
  caption: [Numerical upper bounds on the score for a fixed deterministic agent 3, rounded to four decimals.],
) <tab-ub>

The largest bound agrees with $(38+8 sqrt(2))\/7 = 7.044815...$ to the accuracy of the solver. This indicates that Theorem 1(c) is optimal when only two agents are entangled. For 15 of the 18 orbits the solver stopped at its reduced accuracy level. The table lists the objective values it returned. They carry errors of order $10^(-5)$ in either direction, and we did not turn them into exact certificates.

= Limitations and open questions

- *The rule.* The gain is proved for pairwise distinct starts. Under the free rule we have neither an example nor a proof that none exists. On $M_7$ itself the classical optimum under the free rule is $43$ of $343$. (By Hölder's inequality identical strategies are optimal there #C("vm"), and enumeration over them gives $43$.) The strategy of @tab-strat scores about $18.5$ under that rule.
- *Size of the gain.* It is $0.64%$. We do not know the quantum value of $M_7$ when all three agents may be entangled, nor whether other maps have a much larger gain.
- *Type of nonlocality.* The advantage uses entanglement of two agents only. An example that needs entanglement among all three would be of separate interest. Lorian and Avron #C("lorian") generalize the magic square game to three or more players who must all agree. They find that a natural generalization of the quantum strategy does worse than the best classical one, and suggest a general limitation. Our example shows that a small advantage is possible in a consensus task. Three-party Bell inequalities built from equality of all outcomes also have known quantum violations #C("faleiro").
- *Smallest map.* We do not know whether seven vertices are necessary.
- *Priority.* We searched the literature by topic and read the papers closest to this one. We found neither the example nor the propositions in this setting. This is not a proof of novelty, and the propositions rest on known methods.

= Verification and use of AI <sec-ver>

The repository contains programs that check the results independently of the proofs above. The program `quantum.py` rebuilds the strategy of Theorem 1(b) from integer vectors, checks that all measurements are projective and all $49$ joint distributions of agents 1 and 2 are normalized, and sums the score over the $210$ starting triples in rational arithmetic. It also verifies formula @family as a polynomial identity and the maximum in $QQ(sqrt(2))$. The programs `classical.c` and `classical.py` find the classical optimum exhaustively, the first over all $3^14$ pairs of deterministic moves of two agents with the best reply of the third, the second after reduction by symmetry. The numbers in @tab-ub come from `upper_bound.py`. 

*Formal verification.* Theorem 1, Propositions 1 and 2 and Corollaries 1 and 2 are formally proved in Lean 4 with the library mathlib, both in version 4.19.0. @tab-lean lists the declarations. The definitions follow @sec-set: a classical strategy is a mixture of legal deterministic strategies, a quantum strategy consists of a density matrix on a tensor product of finite-dimensional spaces and a general measurement for every agent and start, and treewidth is defined by tree decompositions. Lean also proves that classical strategies are quantum, that quantum strategies are no-signalling, that no choice of the state and the angle gives @family a value above $(38+8 sqrt(2))\/7$, and that trees without loops give no gain to two or more agents. The proofs use only the axioms propext, Classical.choice and Quot.sound.

#figure(
  table(columns: 2, align: (left, left),
    rl(), [Result], [Declaration in Statements.lean], rt(),
    [Theorem 1(a)], [`theorem1a`, `theorem1a_prob`],
    [Theorem 1(b), (c)], [`theorem1b`, `theorem1c`],
    [Maximum of @family], [`exists_optimal`, `family_le`],
    [Corollary 1], [`corollary1_classical`, `corollary1_quantum`],
    [Proposition 1], [`proposition1`],
    [Corollary 2], [`corollary2_cycle`, `corollary2_path`],
    [Proposition 2], [`proposition2`],
    [Trees without loops], [`no_gain_on_trees`],
    rl()),
  caption: [Results and their formal counterparts.],
) <tab-lean>

Lean confirms the theorems and not every line of the proofs printed above. For Theorem 1(a) it uses the sum of permanents @per but replaces the four cases by a finite search, evaluated by the Lean kernel. @sec-num, the remarks that are not listed here, such as the noise threshold, the state-discrimination form and the values under the free rule, and the comparison with the literature are outside the scope of the formal proof. That the formal definitions express those of this paper has to be checked by reading them.



Generative AI was used to search for the example, to develop the proofs, to write the verification programs and the formal proofs, to survey the literature, and to write, translate and check the manuscript. Checks made with AI are not peer review.

#heading(numbering: none)[References]
#reference-list
