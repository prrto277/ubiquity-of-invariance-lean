# The Ubiquity of Invariance (Lean 4)

Lean 4 / Mathlib formalization for **"The Ubiquity of Invariance"** by Bacho Kapanadze (`UbiquityInvariance.lean`). Compiles cleanly without `sorry` or custom axioms.

## Contents

- **Section 01 (`rem_ne0`, `C_pow_ne0`, `strata_ne0`, `d_not_ker`, `d_inv`):** Non-vanishing graded remainders and diagonal obstruction in $V^\Pi$.
- **Section 02 (`eps123`, `dn_break`, `db_comm`, `psi`, `e3_mut`):** Harmonic breakdown, dilation commutation $[D, B] = \frac{1}{2}B$, and fractional cusp isomorphism.
- **Section 03 (`fib_eq`, `eh`, `sh_bij`, `sumd_eq`, `w_inv`, `p_comm`, `hw_dims`):** Postnikov fiber self-equivalences, unimodular shear invariance, and Hilton–Milnor dimensions.

## Build

```bash
lake build
