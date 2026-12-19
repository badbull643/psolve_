# Step 1 literal encoding (Claude). A02
PARAMS = {"n": 12}
n = param("n")
i, p = var("i"), var("p")
PROBLEM = count(p, permutations(integers(1, n)), forall(i, integers(1, n), p[i - 1] != i))
