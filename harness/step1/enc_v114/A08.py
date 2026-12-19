# Step 1 literal encoding (Claude). A08
PARAMS = {"k": 24}
k = param("k")
d, n = var("d"), var("n")
PROBLEM = minimum(n, integers(1, None), n, count(d, integers(1, n), n % d == 0) == k)
