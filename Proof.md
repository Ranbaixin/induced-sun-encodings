# Encoding satisfying assignments by induced suns in weakly chordal graphs

A formula with $q$ declared variables and $r$ clauses of three literal occurrences each determines a weakly chordal graph on $11q+76r+6$ vertices. The satisfying assignments correspond bijectively to **all vertex sets inducing a sun**. Reading membership at $q$ designated vertices recovers the assignment. A second construction adds two tautologies per clause. It preserves the assignments and makes every induced sun have exactly $3q+43r+3$ centers.

The two comparison targets are `SunCoding.inducedSunCoding` in [SunCoding.lean](SunCoding.lean) and `SunCoding.uniformSunCoding` in [SunTable.lean](SunTable.lean). Both give Boolean adjacency matrices on numbered vertex sets. The second applies the same numbering to an augmented formula and proves that every induced sun has the prescribed number of centers.

| Input to the graph construction | Host vertices | Centers in an induced sun |
|---|---:|---:|
| Original formula $F$ | $11q+76r+6$ | May depend on the model |
| Augmented formula $F^+$ | $11q+228r+6$ | $3q+43r+3$ |

In each graph, the number of vertex subsets inducing a sun equals the number of models of $F$. In particular, there is no such subset when $F$ is unsatisfiable.

## 1. The objects being counted

Write $[n]=\{0,\ldots,n-1\}$. An assignment is a function $\sigma\colon[q]\to\{0,1\}$. A signed literal $(x,v)$ asks for $\sigma(x)=v$. A positive literal has $v=1$ and a negative literal has $v=0$. Negation replaces $v$ by $1-v$.

The formula $F$ is an ordered list of $r$ triples. Each triple is interpreted as a disjunction, and the list as a conjunction. Literal positions may repeat the same variable with the same or opposite signs. Every declared variable contributes a bit, even if it never occurs. We call a satisfying assignment a *model*.

For $k\ge 3$, a **$k$-sun** has distinct centers $c_i$ and distinct tips $t_i$ for $i\in[k]$, with the two sets disjoint. The centers form a clique, the tips form an independent set, and $t_i$ sees exactly $c_i$ and $c_{i+1}$ among the centers, with subscripts taken modulo $k$.

A copy in a graph $H$ is a subset $S\subseteq V(H)$ for which the whole induced subgraph $H[S]$ is a $k$-sun for some $k\ge3$. The pattern has $2k$ vertices. An embedding must preserve edges and nonedges, and its image must equal $S$. Changing its starting point, orientation or witnessing map leaves the counted object unchanged. Distinct vertex subsets count separately even if a graph automorphism exchanges them.

These are the definitions `SunFormula.Satisfies`, `SunCanonical.Embedding`, `SunCanonical.Induces` and `SunCanonical.SunImage`. The last takes only the graph relation and the proposed vertex subset.

## 2. A ring of choices

Use $J=q+r+3$ junctions $u_0,\ldots,u_{J-1}$ in cyclic order. Segment $s$ joins $u_s$ to $u_{s+1\bmod J}$. A *branch* will be a path between these two junctions. The available branches are as follows.

| Segment | Branches | Choice for a model |
|---|---|---|
| $x\in[q]$ | $V_{x,0},V_{x,1}$ | $V_{x,\sigma(x)}$ |
| $q+j$ for $j\in[r]$ | $C_{j,0},C_{j,1},C_{j,2}$ | The first true occurrence in clause $j$ |
| $q+r+h$ for $h\in[3]$ | $P_h$ | $P_h$ |

Thus there are $P=2q+3r+3$ branches. The last three segments ensure that the ring always has at least three junctions. We use the cyclic order to specify coordinates and traversals. All graphs are undirected.

### The forbidden pairs

First list one record $(V_{x,0},V_{x,1})$ for each $x$ in increasing order. Then process the clauses in increasing order. In a fixed clause $j$, abbreviate $C_{j,i}$ to $C_i$ and write its literal at position $i$ as $(x_i,v_i)$. The following table gives its nine records in their actual order. The two columns of branches specify the two sides of a record.

| Offset from $q+9j$ | Left branch | Right branch | Lean constructor |
|---:|---|---|---|
| 0 | $C_0$ | $C_1$ | `clauseBoth` |
| 1 | $C_0$ | $C_2$ | `clauseBoth` |
| 2 | $C_1$ | $C_2$ | `clauseBoth` |
| 3 | $C_0$ | $V_{x_0,1-v_0}$ | `falseAt` |
| 4 | $C_1$ | $V_{x_1,1-v_1}$ | `falseAt` |
| 5 | $C_2$ | $V_{x_2,1-v_2}$ | `falseAt` |
| 6 | $C_1$ | $V_{x_0,v_0}$ | `earlier` |
| 7 | $C_2$ | $V_{x_0,v_0}$ | `earlier` |
| 8 | $C_2$ | $V_{x_1,v_1}$ | `earlier` |

A selection respects a record if it contains at most one of its branches. The first three records prevent simultaneous choices in a clause. The next three force the chosen literal to be true. The last three force every earlier literal to be false. Hence, among selections taking one branch per segment, the allowed ones are precisely the model selections in the table above. In particular a clause with several true occurrences still has just one allowed choice.

The list has $m=q+9r$ records. Two records can name the same pair of branches. Their distinct positions will receive distinct edges. This matters both for the matching and for the length calculation.

See [`SunFormula.compatible_iff` and `SunFormula.bans_length`](SunFormula.lean), and [`SunSelection.paths`, `selected_iff` and `selection_iff`](SunSelection.lean).

## 3. Turning records into pairs of edges

For each branch $b$, let $d_b$ count the records that contain it. Each record contains two different branches. The quantity $d_b$ counts occurrences in a list and has no dependence on the assignment.

Give $b$ length $\ell_b=2d_b+1$. Its consecutive vertices have coordinates $0,\ldots,\ell_b$, with the two junctions at the ends and all interior vertices private to $b$. The edge $(b,n)$ goes from coordinate $n$ to coordinate $n+1$, where $0\le n<\ell_b$. Only these valid edges receive labels. This gives a simple base graph $D$. Every variable or clause branch occurs in at least one exclusion record, so only a compulsory segment can contribute a direct junction edge. Those three edges have distinct endpoint pairs because $J\ge3$.

For each side of a record at position $t$, let $b$ be the branch on that side and let $s$ count earlier records involving $b$. Assign to this occurrence the edge
$$
(b,2s+1).
$$
Its endpoints have coordinates $2s+1$ and $2s+2$, both interior. The next occurrence on $b$ starts at $2s+3$, so assigned edges have disjoint endpoints. An occurrence on a different branch uses different interior vertices. Pair the two assigned edges of each record. Every assigned edge is in just one pair. The first and last edges of a branch are unpaired, and a branch of length one has only its unpaired edge.

A cycle in $D$ is *compatible* if it is simple and contains at most one edge from each pair. Compatibility imposes no chord condition on the base cycle.

**Claim.** The compatible cycle edge sets in $D$ are in bijection with the models of $F$.

*From a model to a cycle.* Take its chosen branches in segment order and traverse each from its first junction to its second. If their lengths are $w_0,\ldots,w_{J-1}$, put $o_0=0$ and $o_{s+1}=o_s+w_s$. For $o_s\le i<o_{s+1}$ use edge $(b_s,i-o_s)$ and its starting vertex. These intervals partition $[o_J]$. The last edge in each interval ends at the next junction, and the final one returns to $u_0$. Every junction occurs once as a starting vertex, and internal vertices belong to just one branch. The resulting cycle is simple. It is compatible because the chosen branches respect every record.

*From a cycle to a model.* At every vertex the number of selected incident edges is zero or two. An interior vertex has exactly two incident base edges, so selection of either forces selection of the other. It follows along a branch that either all its edges or none are selected. A branch of length one already has this property. Two selected branches of the same segment would contain a paired set of edges by the variable or clause exclusion records. Thus at most one branch per segment is selected. At the end of a selected segment the junction needs another selected edge, which must come from the next segment. The cycle is nonempty, so this propagates around the entire ring. There is now exactly one branch in each segment. The forbidden pairs force a satisfying assignment and its unique first true positions. They determine the whole selected edge set.

Here the cycle is in fact chordless. Every edge outside the cycle belongs to an unchosen branch and has at least one private endpoint outside the cycle.

This argument also explains why an alternative orientation or starting junction introduces no multiplicity. The forward traversal is [`SunTraverse.model_compatible` and `traverse_model`](SunTraverse.lean). The reverse argument uses [`SunContract.legal_of_cycle` and `unique_model`](SunContract.lean), [`SunExpand.whole_path` and `edge_set_iff_model`](SunExpand.lean), and [`SunRing.full_of_noLeaves`](SunRing.lean).

## 4. The host and its induced suns

Construct $H$ with a clique $B$ consisting of all vertices of $D$ and a separate vertex $\lambda_e$ for each valid edge $e$ of $D$. Join $\lambda_e$ to the two endpoints of $e$ in $B$. Join $\lambda_e$ to $\lambda_f$ exactly when $e,f$ are paired. These rules specify all adjacencies. In particular the graph on the labels is a matching together with possible isolated vertices.

### Weak chordality

A graph is weakly chordal if neither it nor its loopless complement has an induced cycle of length at least five. The proof uses only that $B$ is a clique and that the subgraph induced by $V(H)\setminus B$ has maximum degree at most one.

An induced cycle in $H$ of length at least five could contain at most two clique vertices, necessarily consecutive if there are two. It would therefore have three consecutive vertices outside $B$. The middle vertex would have two neighbors outside $B$, a contradiction.

Now suppose the complement has an induced cycle of length $h\ge5$. If all its vertices were outside $B$, each would have $h-3\ge2$ neighbors among them in $H$. Rotate the cycle so that position $0$ is in $B$. Its two neighbors at $-1$ and $1$ lie outside $B$ and are adjacent in $H$, already using their one possible outside neighbor. Position $2$ is adjacent to $-1$ in $H$, and position $3$ is adjacent to $1$ in $H$. Both $2$ and $3$ must consequently lie in $B$. They are consecutive in the complement cycle, contradicting that $B$ is a clique.

This is the criterion [`SunWeak.CliqueMatching.weaklyChordal`](SunWeak.lean).

### Why every induced sun comes from a compatible cycle

A center of a $k$-sun has $k-1$ center neighbors and two tip neighbors, giving degree $k+1\ge4$ within the copy. Every label has degree at most three in the whole host. Thus every center belongs to $B$. A tip in $B$ would see all $k$ centers, whereas it must see exactly two. All tips are therefore labels. This recovers the roles even for $k=3$ without imposing them on the embedding.

Read the tips in their witnessing cyclic order. Tip $t_i$ labels an edge with endpoints $c_i,c_{i+1}$. Distinct centers give a simple cycle, and independence of the tips excludes paired edges. Conversely, let $\partial e$ denote the two endpoints of edge $e$. For a compatible cycle edge set $L$, put
$$
S(L)=\{\lambda_e\mid e\in L\}\ \cup\ \bigcup_{e\in L}\partial e.
$$
The endpoints form a clique, the labels are independent, and every label sees exactly the two required centers. Extra base edges between cycle vertices contribute no extra labels to this set. Hence $H[S(L)]$ is an induced sun. Restricting $S(L)$ to its labels recovers $L$, and starting with any sun recovers its entire vertex set.

The formal steps are [`SunCycle.center_inl` and `tip_inr`](SunCycle.lean), [`SunHost.unordered_bijection` and `all_lengths_bijection`](SunHost.lean), and [`SunCanonical.induces_iff`](SunCanonical.lean). Combining the two bijections gives [`SunReduction.bijection`](SunReduction.lean).

## 5. Exact sizes, numbering and projection

Each of the $m$ records contributes one occurrence to each of two branches, so $\sum_b d_b=2m$. Branch $b$ adds $2d_b$ interior vertices and $2d_b+1$ edges. The host contains $b_0=J+4m$ clique vertices and $e_0=P+4m$ labels.

| Quantity | For $F$ | For $F^+$, with $3r$ clauses |
|---|---:|---:|
| Junctions $J$ | $q+r+3$ | $q+3r+3$ |
| Branches $P$ | $2q+3r+3$ | $2q+9r+3$ |
| Forbidden pairs $m$ | $q+9r$ | $q+27r$ |
| Base vertices $b_0$ | $5q+37r+3$ | $5q+111r+3$ |
| Valid base edges $e_0$ | $6q+39r+3$ | $6q+117r+3$ |
| Host vertices $N=b_0+e_0$ | $11q+76r+6$ | $11q+228r+6$ |

As an immediate count from the adjacency rules, the host has $\binom{b_0}{2}+2e_0+m$ edges. The first term alone can be quadratic in $q+r$.

### Numbering the matrix

The following numbering reproduces the construction on $[N]$. Number branches by
$$
\nu(V_{x,v})=2x+v,\qquad
\nu(C_{j,i})=2q+3j+i,\qquad
\nu(P_h)=2q+3r+h.
$$
For record $t$ and side $\varepsilon$ (left $0$, right $1$), let $b$ and $s$ be its branch and earlier occurrence count as in Section 3. Put $a=4t+2\varepsilon+\delta$ for $\delta\in\{0,1\}$.

| Object | Host index |
|---|---:|
| Junction $u_i$ | $i$ |
| Interior vertex of $b$ at coordinate $2s+1+\delta$ | $J+a$ |
| Label of edge $(b,0)$ | $b_0+\nu(b)$ |
| Label of edge $(b,2s+1+\delta)$ | $b_0+P+a$ |

These four disjoint intervals have lengths $J,4m,P,4m$. Each interior coordinate recovers a unique occurrence rank and parity, hence a unique record and side. Conversely the row and side identify the branch and its rank. Thus no indices are skipped. In particular the two labels paired by record $t$ have indices $b_0+P+4t$ and $b_0+P+4t+2$. The internal vertex represented by `.inner b n` has path coordinate $n+1$. It is the starting vertex of the edge $(b,n+1)$.

The Boolean matrix query compares distinct indices in the clique, tests the displayed matching pairs for two labels, and checks edge incidence for a mixed pair. [`SunFinite.hostCode`](SunFinite.lean) and [`SunEnumeration.hostAt`](SunEnumeration.lean) are mutual inverses. `SunEnumeration.exact_sizes` gives the cardinalities. [`SunAdjacency.query_spec` and `renumbering`](SunAdjacency.lean) identify the numbered graph with the host and transport the family of sun images.

### Reading a model

Let $f(\sigma)$ consist of the labels of the chosen edges and all their endpoints. For a total definition on every assignment, the clause choice tests the first two positions in order and returns position $2$ if both fail, even on an all-false clause. This is `SunFormula.firstTrue`.

For each variable $x$ mark the label of the first edge on $V_{x,1}$. Its index is
$$
p_x=b_0+2x+1.
$$
The marks are distinct and fixed independently of the assignment. For any subset $S$ let $g(S)(x)=1$ exactly when $p_x\in S$. For every $\sigma$ we have
$$
p_x\in f(\sigma)\ \Longleftrightarrow\ \sigma(x)=1,
\qquad g(f(\sigma))=\sigma.
$$
A variable absent from all clauses still has both branches and its own marked label. Conversely every sun image $S$ gives a model $g(S)$ with $f(g(S))=S$ by the reverse construction. In particular an assignment that fails a clause cannot map to a sun image. Such an image would decode back to that same assignment and also to a model.

[`SunCoding.bit_iff`, `read_iff`, `bit_inj` and `inverse`](SunCoding.lean) express these facts. In Lean, `SunHost.HasCount` means that a duplicate-free enumeration indexed by $[n]$ covers exactly the objects satisfying a predicate. `SunReduction.common_count` establishes a finite count by considering the $2^q$ possible assignments. The graph construction itself uses only the formula. For every natural number $n$, the models of $F$ have count $n$ if and only if the sun images in the numbered graph have count $n$. Both theorems also give a common finite count at most $2^q$. Each image counts once, regardless of how many embeddings witness it.

## 6. How the number of centers varies

Write $[Q]$ for the indicator of a proposition $Q$. Let $X,Y,Z$ be the truth values of the three literal occurrences of a clause under $\sigma$. The selected clause position, starting at zero, is
$$
p=[\neg X]+[\neg X\land\neg Y].
$$
Count each endpoint of a forbidden record whose branch is selected. The nine records of this clause give the following numbers.

| Records | Selected clause endpoints | Selected variable endpoints |
|---|---:|---:|
| Within the clause | $2$ | $0$ |
| False literal tests | $1$ | $[\neg X]+[\neg Y]+[\neg Z]$ |
| Earlier true literal tests | $p$ | $2[X]+[Y]$ |

The first literal is tested twice as an earlier occurrence and the middle literal once. Adding the entries gives
$$
w(X,Y,Z)=6+[\neg(X\lor Y)]+[\neg Z].
$$
The local identity holds even when all three occurrences are false. Each variable exclusion record contributes one more selected endpoint. For a model the traversal takes one branch per segment, and each selected endpoint increases its branch length by two. Therefore the number of centers is
$$
k(\sigma)=q+r+3+2\left(q+\sum_{j\in[r]}w_j\right).
$$
A satisfied clause has $w_j=6$ or $7$, giving $3q+13r+3\le k(\sigma)\le3q+15r+3$. See [`SunLength.clause_contribution`, `length_local` and `length_bounds`](SunLength.lean).

For example, take a single declared variable $x$ and the clause $(x,\neg x,\neg x)$. Both values satisfy it. When $x=1$, the truth triple is $(1,0,0)$ and $w=7$, giving $k=21$. When $x=0$, the triple is $(0,1,1)$ and $w=6$, giving $k=19$. The same 93-vertex host has exactly two sun images, of sizes 42 and 38. Here $b_0=45$, so vertex $46$ belongs to the larger image and is absent from the smaller one.

## 7. Two tautologies per clause give a common size

For each original triple of signed literals $C=(a,b,c)$ define
$$
T(C)=(a,\neg b,\neg a),\qquad U(C)=(a,\neg a,\neg c).
$$
The formula $F^+$ consists of three consecutive blocks of length $r$. Positions $j,r+j,2r+j$ hold $C_j,T(C_j),U(C_j)$ respectively. Both added clauses contain $a$ and $\neg a$. The declared variables, the set of occurring variables and the set of models are unchanged. First true positions in the original block are also unchanged.

The cost of each group of three clauses is independent of the assignment.

| Clause | Truth values | Cost minus six |
|---|---|---:|
| $C$ | $X,Y,Z$ | $[\neg(X\lor Y)]+[\neg Z]$ |
| $T(C)$ | $X,\neg Y,\neg X$ | $[X]+[\neg X\land Y]=[X\lor Y]$ |
| $U(C)$ | $X,\neg X,\neg Z$ | $[Z]$ |

The last column sums to two, so the three clauses contribute exactly $20$ selected endpoints. This is [`SunEqualize.padded_cost` and `grouped_contribution`](SunEqualize.lean). The identity uses all 27 records with multiplicity. It holds without a satisfaction hypothesis, as does `SunUniform.cost_sum`.

Apply the original construction to $F^+$. A model selects $q+3r+3$ branches with $q+20r$ selected record endpoints. This gives
$$
K=q+3r+3+2(q+20r)=3q+43r+3.
$$
Thus every model produces a $K$-sun. Conversely, every induced sun in this host is the image of a model by the same bijection. If a second embedding presents that image as a $k$-sun, its cardinality is both $2k$ and $2K$. Hence $k=K$. This last step gives uniformity for **every witness of every copy**.

In [`SunUniform`](SunUniform.lean), `model_length` gives the model traversal length, `center_count` uses `SunCanonical.length_unique`, and `role_counts` gives $K$ centers, $K$ tips and $6q+86r+6$ vertices in the image. `fixed_bijection` gives the inverse maps at this one size. If $n$ denotes the number of models, `spectrum` states that the number of induced $k$-sun images is $n$ when $k=K$ and zero for every other $k$. The parameter $K$ varies with the input dimensions.

For the example in Section 6, the augmented host has 245 vertices and two sun images with 49 centers each. Its marked vertex is now $120$. For an empty conjunction there are $2^q$ models and the common center count is $3q+3$. In particular $q=r=0$ leaves a triangle of three compulsory branches and the unique six-vertex sun, as in `SunUniform.empty_case`. There is no well-typed input with $q=0$ and $r>0$, since a literal would need a variable in $[0]$.

## 8. Scope of the formal statements

Both comparison targets use three ordered literal occurrences per clause and allow repetition. The ordinary matrix is `SunAdjacency.query F`. The uniform matrix is `SunAdjacency.query (SunEqualize.padded F)` on $[11q+228r+6]$. In the latter proof, `SunCoding.exact_order` carries any witnessing embedding through `SunEnumeration.hostAt` and applies `SunUniform.embedding_size`. This proves $k=3q+43r+3$ for every induced $k$-sun in the numbered graph. The marked index for variable $x$ is $5q+111r+3+2x+1$. The inverse laws and the count equivalence refer to the original models of $F$.

The decoder for arbitrary proposition-valued subsets uses classical reasoning. For a Boolean membership table, `SunAdjacency.readAssignment` evaluates the marked entries directly. The graph has order linear in $q+r+1$, and a full matrix has $N^2$ entries. The proofs specify the adjacency function and the finite counts. They make no running-time, complexity-class or optimal-size claim. A complexity analysis would need an input encoding that accounts for all declared variables, including those absent from the clauses.
