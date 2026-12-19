# Step 1 literal encoding (Claude). A06
PARAMS = {"N": 1000, "p": 2, "q": 3, "r": 5}
N, p, q, r = param("N"), param("p"), param("q"), param("r")
k = var("k")
PROBLEM = count(k, integers(1, N), (k % p != 0) & (k % q != 0) & (k % r != 0))
