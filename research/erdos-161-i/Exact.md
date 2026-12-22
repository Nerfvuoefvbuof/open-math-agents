# Exact saturation at a single intermediate scale

**Written consequence for Erdős 161(i).** For every integer $a\ge2^{42}$, take $T$ a positive multiple of $320$, $A=aT^2$ and $N\ge2^A$. Test the dyadic scales $s=6\cdot2^j$ satisfying

$$
\frac{25}{4}\ \le\ \frac{A}{s}\ \le\ \frac{27}{4}. \tag{1}
$$

These scales are inside the [middle interval](Tails.md#3-an-equivalent-middle-interval-test) for $d=1,L=2$. Some sizes have no such dyadic scale. The proof below chooses arbitrarily large sizes where one exists.

At each optimum every position belongs to at most six omitted triples by [the degree bound](Bands.md#2-counting-projections-of-surviving-tuples). Consequently the local average is at most $2T$ in either color.

**Criterion.** No jump at zero is equivalent to the following statement.

> For some fixed integer $a\ge2^{42}$, for all sufficiently large such $T$, every $N\ge 2^A$, every triple coloring and every scale satisfying (1), some color has an optimizer with $q_s<2T$.

A strict inequality suffices, with no prescribed size of the saving. The same criterion holds with $h_s<2T$ in place of $q_s<2T$. One can even ask only that the omitted family of some optimizer differ, up to relabeling, from the union of all triples in $T/5$ disjoint groups of five.

This is a written proof on the original dyadic grid. The [Lean-verified test](Matching.md) uses a different penalty, for which the analogous omitted family is a perfect matching.

## Proof

If there is no jump, let $C$ be a positive integer with $R_3(T,T)\le2^{CT^2}$. Choose $a\ge\max(2^{42},4(C+1))$. The incidence bound gives one color with $s h_s\le1+CT^3$ at every optimum. Since $A/s\le27/4$, this yields $q_s\le h_s<2T$. A union of complete triples on groups of five has exactly $2T$ edges, so the structural condition follows as well.

For the converse suppose there is a jump. Fix any indicated $a$. We give the details for an arbitrary family $H$ of triples on $T$ tags with maximum degree at most six. We will force the omissions to be a relabeling of $H$.

**Choosing the size.** For arbitrarily large $k$ there is a base coloring on $n=2^{B k^2}$ vertices with no monochromatic $k$-set, where $B=4a\cdot 2000^2$. This follows from the failure of the [quadratic bound](README.md#three-equivalent-statements). Take $s$ to be the least allowed number of the form $6\cdot2^j$ greater than or equal to $2a(2000k)^2/13$, using the entire dyadic grid here. Take $T$ to be a nearest multiple of $320$ to $\sqrt{13s/(2a)}$. As $k$ grows we have $A/s\to13/2$, so (1) holds. Also $1900k\le T\le4000k$ for large $k$ and $n\ge2^A$.

**Construction.** In the red half put one copy of the base coloring at each tag. For triples meeting at least two tags, require three distinct tags and a triple of tags outside $H$ for red. Color all other triples meeting multiple tags blue. Make a blue half by reversing colors. For a mixed triple give it the color opposite to the name of the half used twice. There are $N=2Tn$ vertices and the swap of halves reverses colors.

**A cheap pattern.** In red, use every tag of the red half once, in fixed order. The $|H|\le 2T$ triples of $H$ are the only omissions needed, and the probability of this assignment of tags is at least $(2T)^{-T}$. Thus

$$
D_T(s)\le s|H|+T\log_2(2T)\le(8/25+o(1))AT.
$$

Every optimum has at least $T/2$ active positions for large $T$. Every active position is in at most six omissions. Join positions that occur together in any omission. The graph has maximum degree at most twelve. On any $v$ active positions of a satisfying tuple, greedy selection gives a red clique of size at least $v/13$.

**Where these positions lie.** A red clique in the blue half can use at most five tags. Three distinct occupied tags there must make an edge of $H$, and a complete triple system on six tags has degree $10>6$. Each tag contributes fewer than $k$ vertices. At most $65k$ active positions can therefore lie in the blue half. More than $T/4$ lie in the red half, so even one active entry in the blue half would be in more than six wrong triples with pairs in the red half. Hence all active positions use the red half.

If a tag is repeated, every active entry outside that tag makes a wrong triple with the repeated pair. At least $T/2-6$ active entries would then be in one tag, giving a monochromatic $k$-set by the same greedy argument. Thus the active entries all have distinct tags.

**No positions can be discarded.** If $b$ tags are unused by active positions, at most $6b$ edges of $H$ have been removed. The cost is at least

$$
Ab+s(|H|-6b)=s|H|+(A-6s)b.
$$

By (1), $A-6s\ge A/25$. This exceeds $T\log_2(2T)$ for large $T$. Therefore $b=0$. One extra omission would also cost more than $T\log_2(2T)$. For every optimizer and every surviving tuple, the wrong triples are exactly the omissions and form $H$ in the order of the tuple.

Each omitted triple has zero successful replacements satisfying it in addition to the required constraints. Keeping its three entries in their respective tags supplies $n^3$ replacements satisfying the old constraints. Each relaxed count is at most $N^3$, and $(N/n)^3=(2T)^3$ is smaller than both allowed factors in the [local tests](Local.md#1-what-the-tests-measure) for large $T$. Hence $q_s=h_s=|H|$ at every optimum in red and, by symmetry, in blue.

Take $H$ to be the union of the complete triple systems on disjoint groups of five. Every position has degree six and $|H|=2T$. This contradicts each proposed test and proves the equivalences.

**The gap.** The construction uses a hypothetical sequence of base colorings avoiding the quadratic Ramsey bound. The proof supplies no such sequence and does not rule out the indicated group structure in both colors.
