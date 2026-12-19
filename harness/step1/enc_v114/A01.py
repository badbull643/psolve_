# Step 1 literal encoding (Claude). A01
PARAMS = {"n": 40, "gap": 2}
gap, n = param("gap"), param("n")
S, a = var("S"), var("a")
PROBLEM = count(S, subsets(integers(1, n)), forall(a, S, ~member(a + gap, S)))
