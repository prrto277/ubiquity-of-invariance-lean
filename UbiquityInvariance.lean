import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

universe u

abbrev GV (V : ℕ → Type u) := ∀ j : ℕ, V j

def p0 {V : ℕ → Type u} (x : GV V) : V 0 := x 0

def i0 {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] (v : V 0) : GV V
  | 0 => v
  | _ + 1 => 0

def rem {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] (x : GV V) : GV V :=
  x - i0 (p0 x)

@[simp] lemma p0_rem {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] (x : GV V) :
    p0 (rem x) = 0 := by
  simp [rem, p0, i0]

@[simp] lemma rem_pos {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] (x : GV V) (k : ℕ) :
    rem x (k + 1) = x (k + 1) := by
  simp [rem, i0]

theorem rem_ne0
    {R : Type u} [Ring R]
    {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]
    (S0 : V 0) (C0 : V 0 →ₗ[R] V 2) (hC0 : C0 S0 ≠ 0)
    (Ph : GV V) (h0 : Ph 0 = S0) (h2 : Ph 2 = C0 S0) :
    p0 Ph = S0 ∧ rem Ph ≠ 0 := by
  constructor
  · exact h0
  · intro hz
    have h_2 : rem Ph 2 = 0 := congrFun hz 2
    have h_eq : rem Ph 2 = Ph 2 := rem_pos Ph 1
    rw [h_eq, h2] at h_2
    exact hC0 h_2

def C_pow
    {R : Type u} [Ring R]
    {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]
    (S0 : V 0) (C : ∀ k : ℕ, V k →ₗ[R] V (k + 2)) : (n : ℕ) → V (2 * n)
  | 0 => S0
  | n + 1 => C (2 * n) (C_pow S0 C n)

lemma C_pow_ne0
    {R : Type u} [Ring R]
    {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]
    (S0 : V 0)
    (C : ∀ k : ℕ, V k →ₗ[R] V (k + 2))
    (hC0 : C 0 S0 ≠ 0)
    (hinj : ∀ k : ℕ, Function.Injective (C k)) :
    ∀ n : ℕ, 1 ≤ n → C_pow S0 C n ≠ 0
  | 0, hn => absurd hn (by decide)
  | 1, _ => hC0
  | n + 2, _ => by
    have ih : C_pow S0 C (n + 1) ≠ 0 :=
      C_pow_ne0 S0 C hC0 hinj (n + 1) (by omega)
    change C (2 * (n + 1)) (C_pow S0 C (n + 1)) ≠ 0
    intro hz
    have h0 : C (2 * (n + 1)) 0 = 0 := map_zero (C (2 * (n + 1)))
    rw [← h0] at hz
    exact ih (hinj (2 * (n + 1)) hz)

theorem strata_ne0
    {R : Type u} [Ring R]
    {V : ℕ → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]
    (S0 : V 0)
    (C : ∀ k : ℕ, V k →ₗ[R] V (k + 2))
    (hC0 : C 0 S0 ≠ 0)
    (hinj : ∀ k : ℕ, Function.Injective (C k))
    (Ph : ℕ → GV V)
    (h2n : ∀ n : ℕ, 1 ≤ n → Ph n (2 * n) = C_pow S0 C n) :
    ∀ {n : ℕ}, 1 ≤ n → rem (Ph n) ≠ 0 := by
  intro n hn hz
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have idx : 2 * n = (2 * m + 1) + 1 := by omega
  have h1 : rem (Ph n) (2 * n) = 0 := congrFun hz (2 * n)
  have h2 : rem (Ph n) ((2 * m + 1) + 1) = Ph n ((2 * m + 1) + 1) :=
    rem_pos (Ph n) (2 * m + 1)
  rw [idx] at h1
  rw [h2] at h1
  rw [← idx] at h1
  rw [h2n n hn] at h1
  exact C_pow_ne0 S0 C hC0 hinj n hn h1

@[ext]
structure VP (K1 : Type u) (G : ℕ → Type u) where
  b : K1
  g : ∀ k : ℕ, G k

instance {K1 : Type u} [AddCommGroup K1] {G : ℕ → Type u} [∀ k, AddCommGroup (G k)] :
    AddCommGroup (VP K1 G) where
  add u v := ⟨u.b + v.b, fun k => u.g k + v.g k⟩
  zero := ⟨0, fun _ => 0⟩
  neg u := ⟨-u.b, fun k => -u.g k⟩
  sub u v := ⟨u.b - v.b, fun k => u.g k - v.g k⟩
  nsmul n u := ⟨n • u.b, fun k => n • u.g k⟩
  zsmul z u := ⟨z • u.b, fun k => z • u.g k⟩
  add_assoc a b c :=
    VP.ext (add_assoc a.b b.b c.b) (funext fun k => add_assoc (a.g k) (b.g k) (c.g k))
  zero_add a :=
    VP.ext (zero_add a.b) (funext fun k => zero_add (a.g k))
  add_zero a :=
    VP.ext (add_zero a.b) (funext fun k => add_zero (a.g k))
  neg_add_cancel a :=
    VP.ext (neg_add_cancel a.b) (funext fun k => neg_add_cancel (a.g k))
  add_comm a b :=
    VP.ext (add_comm a.b b.b) (funext fun k => add_comm (a.g k) (b.g k))
  sub_eq_add_neg a b :=
    VP.ext (sub_eq_add_neg a.b b.b) (funext fun k => sub_eq_add_neg (a.g k) (b.g k))
  nsmul_zero a :=
    VP.ext (zero_nsmul a.b) (funext fun k => zero_nsmul (a.g k))
  nsmul_succ n a :=
    VP.ext (succ_nsmul a.b n) (funext fun k => succ_nsmul (a.g k) n)
  zsmul_zero' a :=
    VP.ext (zero_zsmul a.b) (funext fun k => zero_zsmul (a.g k))
  zsmul_succ' n a :=
    VP.ext
      (by
        change (n.succ : ℤ) • a.b = (n : ℤ) • a.b + a.b
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
      (funext fun k => by
        change (n.succ : ℤ) • a.g k = (n : ℤ) • a.g k + a.g k
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a :=
    VP.ext
      (by
        change Int.negSucc n • a.b = -((n.succ : ℤ) • a.b)
        rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
      (funext fun k => by
        change Int.negSucc n • a.g k = -((n.succ : ℤ) • a.g k)
        rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])

def kerN {K1 : Type u} {G : ℕ → Type u} [∀ k, AddCommGroup (G k)]
    (N : ℕ) (v : VP K1 G) : Prop :=
  ∀ k : ℕ, N ≤ k → v.g k = 0

def emb {K1 : Type u} [AddCommGroup K1] {G : ℕ → Type u} [∀ k, AddCommGroup (G k)]
    (k : ℕ) (x : G k) : VP K1 G where
  b := 0
  g j := if h : j = k then h ▸ x else 0

def d_star {K1 : Type u} [AddCommGroup K1] {G : ℕ → Type u}
    (d : ∀ k : ℕ, G k) : VP K1 G where
  b := 0
  g := d

theorem d_not_ker
    {K1 : Type u} [AddCommGroup K1] {G : ℕ → Type u} [∀ k, AddCommGroup (G k)]
    (d : ∀ k : ℕ, G k) (hd : ∀ k : ℕ, d k ≠ 0) :
    d_star (K1 := K1) d ∉ ⋃ N : ℕ, { v : VP K1 G | kerN N v } := by
  rw [Set.mem_iUnion]
  rintro ⟨N, hN⟩
  have h0 : (d_star (K1 := K1) d).g N = 0 := hN N (le_refl N)
  exact hd N h0

theorem d_inv
    {K1 : Type u} [AddCommGroup K1] {G : ℕ → Type u} [∀ k, AddCommGroup (G k)]
    (Ps : VP K1 G → VP K1 G)
    (d : ∀ k : ℕ, G k)
    (hd : ∀ k : ℕ, d k ≠ 0)
    (hm : ∀ k : ℕ, kerN k (Ps (emb k (d k)) - emb k (d k))) :
    (∀ k : ℕ, (Ps (emb k (d k))).g k = d k) ∧
    (d_star (K1 := K1) d ∉ ⋃ N : ℕ, { v : VP K1 G | kerN N v }) := by
  constructor
  · intro k
    have h1 := hm k k (le_refl k)
    change (Ps (emb k (d k))).g k - (emb k (d k)).g k = 0 at h1
    have h2 : (emb (K1 := K1) k (d k)).g k = d k := by
      simp [emb]
    rw [h2] at h1
    exact sub_eq_zero.mp h1
  · exact d_not_ker d hd

-- up to 3n*th (no 4n*th up to eps3)
structure FMode (R : Type*) where
  c0 : R
  a1 : R
  b1 : R
  a2 : R
  b2 : R
  a3 : R
  b3 : R

def dth {R : Type*} [Ring R] (n : R) (f : FMode R) : FMode R where
  c0 := 0
  a1 := n * f.b1
  b1 := -n * f.a1
  a2 := 2 * n * f.b2
  b2 := -2 * n * f.a2
  a3 := 3 * n * f.b3
  b3 := -3 * n * f.a3

def mcos {R : Type*} [Field R] [CharZero R] (f : FMode R) : FMode R where
  c0 := f.a1 / 2
  a1 := f.c0 + f.a2 / 2
  b1 := f.b2 / 2
  a2 := (f.a1 + f.a3) / 2
  b2 := (f.b1 + f.b3) / 2
  a3 := f.a2 / 2
  b3 := f.b2 / 2

def opA {R : Type*} [Field R] [CharZero R] (eta lam n : R) (f : FMode R) : FMode R :=
  let t1 := mcos (dth n f)
  let t2 := mcos f
  { c0 := eta * t1.c0 + lam * t2.c0
    a1 := eta * t1.a1 + lam * t2.a1
    b1 := eta * t1.b1 + lam * t2.b1
    a2 := eta * t1.a2 + lam * t2.a2
    b2 := eta * t1.b2 + lam * t2.b2
    a3 := eta * t1.a3 + lam * t2.a3
    b3 := eta * t1.b3 + lam * t2.b3 }

def r0M {R : Type*} [Ring R] (R0 : R) : FMode R :=
  { c0 := R0, a1 := 0, b1 := 0, a2 := 0, b2 := 0, a3 := 0, b3 := 0 }

theorem eps123 {R : Type*} [Field R] [CharZero R] (eta lam R0 n : R) :
    let e1 := opA eta lam n (r0M R0)
    let e2 := opA eta lam n e1
    let e3 := opA eta lam n e2
    (e1.a1 = lam * R0 ∧ e1.b1 = 0 ∧ e1.c0 = 0) ∧
    (e2.c0 = (lam ^ 2 * R0) / 2 ∧
     e2.a2 = (lam ^ 2 * R0) / 2 ∧
     e2.b2 = -(eta * lam * n * R0) / 2 ∧
     e2.a1 = 0 ∧ e2.b1 = 0) ∧
    (e3.a1 = (lam * R0 / 4) * (3 * lam ^ 2 - 2 * eta ^ 2 * n ^ 2) ∧
     e3.b1 = (lam * R0 / 4) * (-3 * eta * lam * n) ∧
     e3.a3 = (lam * R0 / 4) * (lam ^ 2 - 2 * eta ^ 2 * n ^ 2) ∧
     e3.b3 = (lam * R0 / 4) * (-3 * eta * lam * n) ∧
     e3.c0 = 0 ∧ e3.a2 = 0 ∧ e3.b2 = 0) := by
  dsimp only [opA, mcos, dth, r0M]
  constructor
  · constructor
    · ring
    · constructor <;> ring
  · constructor
    · constructor
      · ring
      · constructor
        · ring
        · constructor
          · ring
          · constructor <;> ring
    · constructor
      · ring
      · constructor
        · ring
        · constructor
          · ring
          · constructor
            · ring
            · constructor
              · ring
              · constructor <;> ring

-- Dihedral axis alignment fails in perturbative regime (eta * n < lam)
theorem dn_break
    (eta lam n : ℚ) (he : 0 < eta) (hl : 0 < lam) (hn : 1 ≤ n)
    (hpert : eta * n < lam) :
    let X1 := 3 * lam ^ 2 - 2 * eta ^ 2 * n ^ 2
    let Y1 := -3 * eta * lam * n
    let X3 := lam ^ 2 - 2 * eta ^ 2 * n ^ 2
    let Y3 := -3 * eta * lam * n
    let cr := Y3 * (X1 ^ 3 - 3 * X1 * Y1 ^ 2) - X3 * (3 * X1 ^ 2 * Y1 - Y1 ^ 3)
    cr ≠ 0 := by
  dsimp only
  have hf :
      (-3 * eta * lam * n) * ((3 * lam ^ 2 - 2 * eta ^ 2 * n ^ 2) ^ 3 -
        3 * (3 * lam ^ 2 - 2 * eta ^ 2 * n ^ 2) * (-3 * eta * lam * n) ^ 2) -
      (lam ^ 2 - 2 * eta ^ 2 * n ^ 2) * (3 * (3 * lam ^ 2 - 2 * eta ^ 2 * n ^ 2) ^ 2 *
        (-3 * eta * lam * n) - (-3 * eta * lam * n) ^ 3) =
      12 * eta ^ 3 * lam * n ^ 3 *
        (9 * lam ^ 4 + 3 * eta ^ 2 * lam ^ 2 * n ^ 2 - 4 * (eta * n) ^ 4) := by
    ring
  rw [hf]
  have h1 : 0 < 12 * eta ^ 3 * lam * n ^ 3 := by positivity
  have h2 : 0 < 9 * lam ^ 4 + 3 * eta ^ 2 * lam ^ 2 * n ^ 2 - 4 * (eta * n) ^ 4 := by
    have h_en : 0 < eta * n := by positivity
    have h_sq : (eta * n) ^ 2 < lam ^ 2 := by nlinarith
    have h_qu : (eta * n) ^ 4 < lam ^ 4 := by nlinarith
    have h4 : 4 * (eta * n) ^ 4 < 4 * lam ^ 4 := by linarith
    have h_t1 : 0 < 3 * eta ^ 2 * lam ^ 2 * n ^ 2 := by positivity
    have h_lam4 : 0 < lam ^ 4 := by positivity
    linarith
  positivity

abbrev WF := ℚ → ℚ

def opD : WF →ₗ[ℚ] WF where
  toFun f w := w * f w
  map_add' f g := by ext w; dsimp; ring
  map_smul' r f := by ext w; dsimp; ring

def sh : WF →ₗ[ℚ] WF where
  toFun f w := f (w - 1 / 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def opB (eta' lam' : ℚ) : WF →ₗ[ℚ] WF :=
  eta' • (sh.comp opD) + lam' • sh

def cusp (c0 c1 c2 : ℚ) : WF :=
  fun w => if w = 0 then c0 else if w = 3 / 2 then c1 else if w = 5 / 2 then c2 else 0

theorem db_comm (eta' lam' : ℚ) :
    opD.comp (opB eta' lam') - (opB eta' lam').comp opD = ((1 / 2 : ℚ)) • opB eta' lam' := by
  ext f w
  simp [opD, sh, opB]
  ring

abbrev C3 := ℚ × ℚ × ℚ

def toCusp : C3 →ₗ[ℚ] WF where
  toFun c := cusp c.1 c.2.1 c.2.2
  map_add' a b := by
    ext w
    dsimp [cusp]
    split_ifs <;> ring
  map_smul' r a := by
    ext w
    dsimp [cusp]
    split_ifs <;> ring

lemma toCusp_inj : Function.Injective toCusp := by
  intro a b h
  have h0 : toCusp a 0 = toCusp b 0 := congrFun h 0
  have h3 : toCusp a (3 / 2) = toCusp b (3 / 2) := congrFun h (3 / 2)
  have h5 : toCusp a (5 / 2) = toCusp b (5 / 2) := congrFun h (5 / 2)
  dsimp [toCusp, cusp] at h0 h3 h5
  norm_num at h0 h3 h5
  ext
  · exact h0
  · exact h3
  · exact h5

noncomputable def psi : C3 ≃ₗ[ℚ] LinearMap.range toCusp :=
  LinearEquiv.ofBijective (toCusp.rangeRestrict)
    ⟨fun _ _ h => toCusp_inj (congrArg Subtype.val h), fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩

theorem e3_mut
    (c : C3) (eta' lam' : ℚ)
    (hc0 : c.1 ≠ 0) (hc1 : c.2.1 ≠ 0) (hc2 : c.2.2 ≠ 0)
    (he : 0 < eta') (hl : 0 < lam') :
    let e2t : WF := (psi c).val
    let e3t : WF := opB eta' lam' e2t
    (e3t (1 / 2) = lam' * c.1 ∧ e3t (1 / 2) ≠ 0) ∧
    (e3t 2 = c.2.1 * (lam' + (3 / 2) * eta') ∧ e3t 2 ≠ 0) ∧
    (e3t 3 = c.2.2 * (lam' + (5 / 2) * eta') ∧ e3t 3 ≠ 0) := by
  have hpsi : (psi c).val = cusp c.1 c.2.1 c.2.2 := rfl
  dsimp only [opB, sh, opD, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpsi]
  have h1 : eta' * ((1 / 2 - 1 / 2) * cusp c.1 c.2.1 c.2.2 (1 / 2 - 1 / 2)) +
      lam' * cusp c.1 c.2.1 c.2.2 (1 / 2 - 1 / 2) = lam' * c.1 := by
    dsimp only [cusp]; norm_num
  have h2 : eta' * ((2 - 1 / 2) * cusp c.1 c.2.1 c.2.2 (2 - 1 / 2)) +
      lam' * cusp c.1 c.2.1 c.2.2 (2 - 1 / 2) = c.2.1 * (lam' + (3 / 2) * eta') := by
    dsimp only [cusp]; norm_num; ring
  have h3 : eta' * ((3 - 1 / 2) * cusp c.1 c.2.1 c.2.2 (3 - 1 / 2)) +
      lam' * cusp c.1 c.2.1 c.2.2 (3 - 1 / 2) = c.2.2 * (lam' + (5 / 2) * eta') := by
    dsimp only [cusp]; norm_num; ring
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩⟩
  · rw [h1]; exact mul_ne_zero (ne_of_gt hl) hc0
  · rw [h2]; exact mul_ne_zero hc1 (ne_of_gt (by linarith))
  · rw [h3]; exact mul_ne_zero hc2 (ne_of_gt (by linarith))

structure Ptd where
  ty : Type u
  pt : ty

structure PEq (X Y : Ptd.{u}) where
  eqv : X.ty ≃ Y.ty
  pt_eq : eqv X.pt = Y.pt

def Fib {X T : Type u} (eta : X → T) (x0 : X) : Ptd.{u} where
  ty := { x : X // eta x = eta x0 }
  pt := ⟨x0, rfl⟩

def fib_eq
    {X : Ptd.{u}} {T : Type u} (eta : X.ty → T)
    (Ph : PEq X X) (tPh : T ≃ T)
    (hsq : ∀ x : X.ty, eta (Ph.eqv x) = tPh (eta x)) :
    PEq (Fib eta X.pt) (Fib eta X.pt) where
  eqv :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨Ph.eqv x, by
          rw [hsq x, hx, ← hsq X.pt, Ph.pt_eq]⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨Ph.eqv.symm y, by
          apply tPh.injective
          rw [← hsq (Ph.eqv.symm y), Equiv.apply_symm_apply, hy, ← hsq X.pt, Ph.pt_eq]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (Ph.eqv.left_inv x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (Ph.eqv.right_inv y) }
  pt_eq := Subtype.ext Ph.pt_eq

theorem eh
    {M : Type*} (e : M) (m1 m2 : M → M → M)
    (h1l : ∀ a, m1 e a = a) (h1r : ∀ a, m1 a e = a)
    (h2l : ∀ a, m2 e a = a) (h2r : ∀ a, m2 a e = a)
    (ic : ∀ a b c d, m2 (m1 a b) (m1 c d) = m1 (m2 a c) (m2 b d)) :
    (∀ a b, m1 a b = m2 a b) ∧ (∀ a b, m1 a b = m1 b a) := by
  have h12 : ∀ a b, m1 a b = m2 a b := by
    intro a b
    have h := ic a e e b
    rw [h1r a, h1l b, h2r a, h2l b] at h
    exact h.symm
  constructor
  · exact h12
  · intro a b
    have h := ic e a b e
    rw [h1l a, h1r b, h2l b, h2r a, ← h12 a b] at h
    exact h

theorem sh_bij
    {A : Type*} [AddCommGroup A] :
    Function.Bijective (fun p : A × A => (p.1 + p.2, p.2)) := by
  constructor
  · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy⟩ := h
    subst hy
    have hx' : x1 = x2 := add_right_cancel hx
    subst hx'
    rfl
  · rintro ⟨u, v⟩
    refine ⟨(u - v, v), ?_⟩
    simp

structure Sumd (E E' : Type u) where
  inc : E → E'
  prj : E' → E
  sec : ∀ x : E, prj (inc x) = x

theorem sumd_eq
    {E E' : Type u} (s : Sumd E E') :
    Function.Injective s.inc ∧
    Function.Surjective s.prj ∧
    (∃ e : E ≃ Set.range s.inc, ∀ x : E, (e x).val = s.inc x) := by
  have hinj : Function.Injective s.inc := by
    intro x1 x2 h
    have h' := congrArg s.prj h
    rwa [s.sec x1, s.sec x2] at h'
  have hsurj : Function.Surjective s.prj := by
    intro x
    exact ⟨s.inc x, s.sec x⟩
  exact ⟨hinj, hsurj, ⟨Equiv.ofInjective s.inc hinj, fun _ => rfl⟩⟩

-- S^3 v S^3 loop action, W(x) = Whitehead terms
theorem w_inv
    {E3 E3' : Type u} [Group E3] [Group E3']
    (s1 s2 : Sumd E3 E3')
    (hmul : ∀ u v : E3', s1.prj (u * v) = s1.prj u * s1.prj v)
    (hk2 : ∀ x : E3, s1.prj (s2.inc x) = 1)
    (W : E3 → E3')
    (hkW : ∀ x : E3, s1.prj (W x) = 1)
    (Ph3 : E3 ≃ E3) (Ph3' : E3' ≃ E3')
    (h1 : ∀ x : E3, Ph3' (s1.inc x) = s1.inc (Ph3 x) * s2.inc (Ph3 x) * W x)
    (h2 : ∀ x : E3, Ph3' (s2.inc x) = s2.inc (Ph3 x)) :
    (∀ x : E3, s1.prj (Ph3' (s1.inc x)) = Ph3 x) ∧
    (∀ x : E3, s2.prj (Ph3' (s2.inc x)) = Ph3 x) ∧
    Nonempty (Set.range s1.inc ≃ E3) ∧
    Nonempty (Set.range s2.inc ≃ E3) := by
  have e1 := (sumd_eq s1).2.2.choose
  have e2 := (sumd_eq s2).2.2.choose
  constructor
  · intro x
    rw [h1 x, hmul, hmul, s1.sec (Ph3 x), hk2 (Ph3 x), hkW x]
    rw [mul_one, mul_one]
  · constructor
    · intro x
      rw [h2 x, s2.sec (Ph3 x)]
    · exact ⟨⟨e1.symm⟩, ⟨e2.symm⟩⟩

theorem p_comm
    {E1 E0 K : Type u} (i : E1 → E0) (q : E0 → K)
    (Ph1 : E1 ≃ E1) (Ph0 : E0 ≃ E0) (KPh : K ≃ K)
    (hi : ∀ x : E1, i (Ph1 x) = Ph0 (i x))
    (hq : ∀ y : E0, q (Ph0 y) = KPh (q y)) :
    (∀ x : E1, q (i (Ph1 x)) = KPh (q (i x))) ∧
    (∀ y : E0, q (Ph0.symm y) = KPh.symm (q y)) := by
  constructor
  · intro x
    rw [hi x, hq (i x)]
  · intro y
    apply KPh.injective
    rw [← hq (Ph0.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

inductive HW : Type
  | x1 : HW
  | x2 : HW
  | br : HW → HW → HW

def HW.len : HW → ℕ
  | .x1 => 1
  | .x2 => 1
  | .br u v => u.len + v.len

def sdim (w : HW) : ℕ :=
  2 * w.len + 1

theorem hw_dims :
    (sdim .x1 = 3 ∧ sdim .x2 = 3) ∧
    (∀ w : HW, 1 ≤ w.len ∧ 3 ≤ sdim w) ∧
    (∀ u v : HW,
      2 ≤ (HW.br u v).len ∧
      5 ≤ sdim (HW.br u v) ∧
      Odd (sdim (HW.br u v))) := by
  have hw : ∀ w : HW, 1 ≤ w.len := by
    intro w
    induction w with
    | x1 => exact le_refl 1
    | x2 => exact le_refl 1
    | br u v hu hv =>
      change 1 ≤ u.len + v.len
      omega
  constructor
  · exact ⟨rfl, rfl⟩
  · constructor
    · intro w
      have h1 : 1 ≤ w.len := hw w
      have h2 : 3 ≤ 2 * w.len + 1 := by omega
      exact ⟨h1, h2⟩
    · intro u v
      have hu : 1 ≤ u.len := hw u
      have hv : 1 ≤ v.len := hw v
      have hb : 2 ≤ (HW.br u v).len := by
        change 2 ≤ u.len + v.len
        omega
      have hd : 5 ≤ sdim (HW.br u v) := by
        change 5 ≤ 2 * (HW.br u v).len + 1
        omega
      have ho : Odd (sdim (HW.br u v)) :=
        ⟨(HW.br u v).len, rfl⟩
      exact ⟨hb, hd, ho⟩
