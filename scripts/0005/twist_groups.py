"""Certify disk and annulus moves using preferred longitudes.

The simplifier is deliberately one-sided. Failure to find a conjugacy or
to eliminate all but one generator is inconclusive.
"""


class Wirtinger:
    def __init__(self, generators):
        self.n = generators
        self.relations = []
        self.longitudes = {}

    def through(self, i, row, x, y):
        """Return outgoing meridians after a circle and fixed crossings."""
        if any(row[:-1]):
            t, u, v = self.n+1, self.n+2, self.n+3
            self.longitudes[i] = (x, y)
            self.relations.extend([(x, y, -v, -u), (t, x, -t, -u),
                                   (t, y, -t, -v)])
            x, y = u, v
            self.n += 3
        for _ in range(abs(row[-1])):
            self.n += 1
            if row[-1] > 0:
                self.relations.append((x, y, -x, -self.n))
                x, y = self.n, x
            else:
                self.relations.append((-y, x, y, -self.n))
                x, y = y, self.n
        return x, y


def inverse(word):
    return tuple(-x for x in reversed(word))


def cyclic(word):
    """Freely and cyclically reduce, then choose a canonical rotation."""
    stack = []
    for x in word:
        if stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    word = tuple(stack)
    while word and word[0] == -word[-1]:
        word = word[1:-1]
    return min((word[i:] + word[:i] for i in range(len(word))), default=())


def add_rules(rules, relator):
    """A block longer than half a relator equals the inverse complement."""
    cut = len(relator)//2 + 1
    for word in (relator, inverse(relator)):
        for j in range(len(word)):
            r = word[j:] + word[:j]
            rules.setdefault(r[0], []).append((r[:cut], inverse(r[cut:])))


def shorten(word, rules):
    """Only the conjugacy class of the word needs to be preserved."""
    while word:
        n = len(word)
        doubled = word + word
        for i, x in enumerate(word):
            for block, other in rules.get(x, ()):
                end = i + len(block)
                if len(block) <= n and doubled[i:end] == block:
                    word = cyclic(other + doubled[end:i+n])
                    break
            else:
                continue
            break
        else:
            break
    return word


def simplify(generators, relations, longitudes):
    """Return a disk (i,i), an annulus (i,j) or the generator count."""
    relations = list(map(cyclic, relations))
    curves = {i: cyclic(word) for i, word in longitudes.items()}
    while True:
        relations = {min(r, cyclic(inverse(r))) for r in relations if r}
        relations = sorted(relations, key=lambda r: (len(r), r))
        while True:
            rules, fixed = {}, []
            for r in relations:
                shorter = shorten(r, rules)
                if shorter:
                    fixed.append(shorter)
                    add_rules(rules, shorter)
            if fixed == relations:
                break
            relations = sorted(fixed, key=lambda r: (len(r), r))

        seen = {}
        for i, word in curves.items():
            word = curves[i] = shorten(word, rules)
            if not word:
                return i, i
            # The unoriented slope is enough for the annulus test.
            word = min(word, cyclic(inverse(word)))
            if word in seen:
                return i, seen[word]
            seen[word] = i

        # Solve a relator for a letter occurring only once in it.
        # Prefer substitutions that keep the total length small.
        counts = {}
        for r in relations:
            for x in r:
                counts[abs(x)] = counts.get(abs(x), 0) + 1
        choices = []
        for r in relations:
            for j, x in enumerate(r):
                if r.count(x) + r.count(-x) != 1:
                    continue
                rest = r[j+1:] + r[:j]
                image = inverse(rest) if x > 0 else rest
                uses = counts[abs(x)]
                cost = (uses-1)*(len(r)-2) - len(r)
                choices.append((cost, len(r), uses, abs(x), image))
        if not choices:
            return generators
        _, _, _, letter, image = min(choices)
        generators -= 1

        def substitute(word):
            result = []
            for x in word:
                if abs(x) == letter:
                    result.extend(image if x > 0 else inverse(image))
                else:
                    result.append(x)
            return cyclic(result)

        relations = list(map(substitute, relations))
        curves = {i: substitute(word) for i, word in curves.items()}


def certify(presentation, twists):
    """Remove trivial circles and merge pairs, then check the knot group.

    The last entry of each row counts fixed half twists. The preceding
    coefficients specify the extra full twists, with zero constant part.
    """
    rows = list(twists)
    while True:
        group = presentation(rows)
        pair = simplify(group.n, group.relations, group.longitudes)
        if isinstance(pair, int):
            return not group.longitudes and pair == 1
        i, j = pair
        a, b = rows[i], rows[j]
        if i != j:
            rows[i] = tuple(x+y for x, y in zip(a[:-1], b[:-1])) + (a[-1],)
        rows[j] = (0,) * (len(b)-1) + (b[-1],)
