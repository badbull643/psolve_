# Step 1 literal encoding (Claude). A16
PARAMS = {"n": 30, "m": 3}
m, n = param("m"), param("n")
S, a = var("S"), var("a")
PROBLEM = count(S, subsets(integers(1, n)), total(a, S, a) % m == 0)
