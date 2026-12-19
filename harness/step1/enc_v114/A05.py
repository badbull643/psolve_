# Step 1 literal encoding (Claude). A05
PARAMS = {"N": 2024}
N = param("N")
d = var("d")
PROBLEM = total(d, integers(1, N), d, N % d == 0)
