# Step 1 literal encoding (Claude). A12
PARAMS = {"N": 2026, "m": 5}
N, m = param("N"), param("m")
n = var("n")
PROBLEM = count(n, integers(1, N), (n ** 2 + 1) % m == 0)
