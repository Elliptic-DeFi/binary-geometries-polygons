Exact checks for “Binary geometries for every polygon with at least four sides”
Patrick S J Loughran | 16 December 2026

The author's graduate work in quantum field theory and string theory drew on the mathematics revisited here. Under the author's direction, AI systems assisted with the construction, developed the proofs and wrote these scripts. The universal statements rely on the proof in Sections 2–4.

From this directory, with Python 3.13 and SymPy 1.14.0, run

    python chain.py
    python direct7.py

Alternatively, with uv, run

    uv run --no-project --python 3.13 --with sympy==1.14.0 python chain.py
    uv run --no-project --python 3.13 --with sympy==1.14.0 python direct7.py

Keep assertions enabled. Both scripts together took about 20 seconds on the test machine including environment startup. Exact output is in the corresponding .log files.

chain.py
For n = 4 through 9 this checks polynomial identities expressing the two outer rows in the middle ideal. It verifies the two maps of Lemma 2 using polynomial arithmetic and a Gröbner basis over the rationals. It computes the dimension from the leading monomials. Expect six PASS lines with dimension 2 and four rejected corruptions. The script uses lowercase a and b for the products called A and B in the paper. Its uppercase A and B are residuals.

direct7.py
The input consists of the seven polynomials on page 1 typed independently. It computes two reduced Gröbner bases over the rationals in graded reverse lexicographic order with u0 through u6 in that order. One input uses all seven rows and the other uses only rows 1 through 5. Expect identical bases of 26 elements, dimension 2 and two rejected corruptions.

These finite computations do not perform primary decomposition or provide a proof-assistant formalisation.
