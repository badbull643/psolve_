# Step 1 literal encoding (Claude). A11
PARAMS = {"c": 100, "e": 10}
c, e = param("c"), param("e")
n = var("n")
PROBLEM = maximum(n, integers(1, None), n, (n ** 3 + c) % (n + e) == 0)
