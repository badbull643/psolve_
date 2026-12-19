# Step 1 literal encoding (Claude). A04
PARAMS = {"c": 41}
c = param("c")
d, n = var("d"), var("n")
PROBLEM = minimum(n, integers(1, None), n, exists(d, integers(2, n * n + n + c - 1), (n * n + n + c) % d == 0))
