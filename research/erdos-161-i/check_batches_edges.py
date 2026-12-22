"""Integer checks for the conditional coloring in EdgeExample.md.
Run with python check_batches_edges.py. No external dependencies.
"""
from math import comb


def parts(v, top=28):
    if not v:
        yield ()
        return
    for r in range(min(v, top), 0, -1):
        for rest in parts(v-r, r):
            yield (r,) + rest


def minimum_internal(r):
    # At r=4 only one blue triple is guaranteed.
    if r < 5:
        return int(r == 4)
    return (3*comb(r, 3)+9)//10


def test():
    # Ordered target tag loads b,c, repeated source tag load a.
    for a in range(1, 29):
        for b in range(1, 29-a):
            for c in range(1, 29-a-b):
                loss2 = 2*a*b*c - a*b*(max(a, b)-1) - a*c*(max(a, c)-1)
                assert loss2 <= a*(b+c)
                if max(a, b, c) >= 2*(a+b+c-max(a, b, c))+2:
                    assert loss2 <= 0

    tables = {}
    profiles = 0
    for v in range(1, 29):
        table = []
        for r in parts(v):
            profiles += 1
            base = sum(minimum_internal(x)+x*comb(sum(r[i+1:]), 2)
                       for i, x in enumerate(r))
            same = sum(comb(x, 2) for x in r)
            # Check against a count by the number of occupied tags.
            three = comb(v, 3) - sum(comb(x, 3)+comb(x, 2)*(v-x) for x in r)
            two = sum(x*comb(y, 2) for i, x in enumerate(r) for y in r[i+1:])
            assert base == three + two + sum(map(minimum_internal, r))
            loss = (comb(v, 2)-same)//2
            if r[0] >= 2*(v-r[0])+2:
                loss = min(loss, (v-r[0])**2//4)
            table.append((base, same, loss))
        tables[v] = table

    margins = []
    for v in range(15, 29):
        target = max(39*v-582, 78*v-1456)
        single = min(base-loss for base, same, loss in tables[v])
        many = {}
        for w in range(1, v):
            many[w] = min(base+(v-w)*same for base, same, loss in tables[w])

        def value(batch):
            across = comb(v, 3) - sum(comb(x, 3)+comb(x, 2)*(v-x) for x in batch)
            return across + sum(many[x] for x in batch)

        # Allow even more than 20 batches to obtain a lower bound.
        multiple = min(value(batch) for batch in parts(v) if len(batch) > 1)
        margins.append((v, single-target, multiple-target))
    print("Occupancy lists:", profiles)
    print("v, single-batch margin, multiple-batch margin")
    for row in margins:
        print(*row)
    assert all(min(a, b) >= 0 for v, a, b in margins)


if __name__ == "__main__":
    test()
