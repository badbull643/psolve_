# Step 1 literal encoding (Claude). A03
PARAMS = {"n": 12}
n = param("n")
i, k, s = var("i"), var("k"), var("s")
PROBLEM = count(s, sequences(integers(0, 1), 2 * n), (count(i, integers(0, 2 * n - 1), s[i] == 0) == n) & forall(k, integers(0, 2 * n), count(i, integers(0, k - 1), s[i] == 1) <= count(i, integers(0, k - 1), s[i] == 0)))
