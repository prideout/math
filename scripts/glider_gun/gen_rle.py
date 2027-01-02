"""RLE writer for a set of cells."""


def rle(cells) -> str:
    s = set(cells)
    mx, my = min(x for x, _ in s), min(y for _, y in s)
    rows: dict[int, set[int]] = {}
    for x, y in s:
        rows.setdefault(y - my, set()).add(x - mx)
    out, cy = "", 0
    for y in sorted(rows):
        if y > cy:
            out += (str(y - cy) if y - cy > 1 else "") + "$"
            cy = y
        r, x, m = rows[y], 0, max(rows[y]) + 1
        while x < m:
            k = x
            while k < m and ((k in r) == (x in r)):
                k += 1
            out += (str(k - x) if k - x > 1 else "") + ("o" if x in r else "b")
            x = k
    return out + "!"
