# Step 1 literal encoding (Claude). A10
PARAMS = {"n": 20, "k": 5}
k, n = param("k"), param("n")
S, a = var("S"), var("a")
PROBLEM = count(S, subsets(integers(1, n), k), forall(a, S, ~member(a + 1, S)))
