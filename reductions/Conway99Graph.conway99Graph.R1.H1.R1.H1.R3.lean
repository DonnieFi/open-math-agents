import OMAReductions.R_Conway99Graph_conway99Graph_R1_H1_R1
import Mathlib

/-!
# One convex band for the Conway exterior

Harrison Pedrero, section 1, gives the spectral interval criterion for
an already simple 12-regular graph (also stated with epsilon 0.0001):
https://github.com/harrisonpedrero/conway-99-graph/blob/d867fb0bc52dbcdeaf23a57020d141ae83391b4f/proofs/01_equivalences_84_83_82.md
See also https://requirebuzz.github.io/results/conway-99-graph/ and
the incidence argument in Conway99Graph.conway99Graph.R1.H1.R1.H2.

Instead, H1 asks for a symmetric *integer* matrix with just a lower
bound on the sum of its entries and a single convex quadratic test.
No row, rank, diagonal, sign or entry restrictions are required. The
test is the Schur complement of the bottom block in the linear pencil

    [ 589 I + 84 J - 49 T     49 T ]
    [                49 T     49 I ].

Here J is all ones. In particular on a 12-regular input this allows
t(t+1) ≤ 12 + 1/49 on contrasts, hence even the interval
[-4.0029,3.0029]. Conversely the exact regular quartic has a full
identity of slack (exactMargin). No root-system classification needed.

Road map: testing at 1 forces regularity by parity. H2 uses diagonal
costs and quadratic forms to force simplicity and short moments.
In H3 three kinds of vectors force the codegree bounds for recovering
the labels. H4 uses the equality case of the clique cost to force
the mixed adjacency block; it is not part of the search data.

This is a reduction, not a construction of a feasible integer matrix.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3

open Matrix

/-- A convex constraint with a unit tolerance. There are no prescribed
entries, equality constraints on the eigenvalues, or internal spectrum gaps. -/
def H1 : Prop :=
  ∃ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T ∧ 1008 ≤ (∑ i, ∑ j, T i j) ∧
    let W := (7 : ℤ) • ((12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) - T*T - T) +
      Matrix.of (fun _ _ => (12 : ℤ))
    (((7 : ℤ) • W + 1).map (Int.castRingHom ℝ)).PosSemidef

/-- The band and regularity imply simplicity and exact local moments. -/
def H2 : Prop :=
  ∀ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T*T - T
    (((7 : ℤ) • ((7 : ℤ) • D - Matrix.of (fun _ _ => (2 : ℤ))) + 1).map (Int.castRingHom ℝ)).PosSemidef →
    (∀ i, T i i = 0) ∧ (∀ i j, T i j = 0 ∨ T i j = 1) ∧
    (∀ i, D i i = 2) ∧ (∀ i, (D*D) i i = 26) ∧ (∀ i, (((12 : ℤ) • D + T*D - D*D : Matrix (Fin 84) (Fin 84) ℤ) i i) = 0)

/-- Incidence recognition under one band and short row data, without
a polynomial equation or any assumption on the rank. -/
def H3 : Prop :=
  ∀ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T*T - T
    (((7 : ℤ) • ((7 : ℤ) • D - Matrix.of (fun _ _ => (2 : ℤ))) + 1).map (Int.castRingHom ℝ)).PosSemidef →
    (∀ i, T i i = 0) → (∀ i j, T i j = 0 ∨ T i j = 1) → (∀ i, D i i = 2) → (∀ i, (D*D) i i = 26) →
    (∀ i, (((12 : ℤ) • D + T*D - D*D : Matrix (Fin 84) (Fin 84) ℤ) i i) = 0) →
    ∃ (P : Matrix (Fin 84) (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i j, F i j = F j i) ∧
      (∀ i, ∑ j, F i j = 1) ∧ F*F = 1 ∧ P*Pᵀ = D ∧
      Pᵀ*P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F

/-- The incidence equations alone force the missing rectangular block.
This step does not assume the band or even that T is binary. -/
def H4 : Prop :=
  ∀ T : Matrix (Fin 84) (Fin 84) ℤ, Tᵀ = T → (∀ i, ∑ j, T i j = 12) →
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T*T - T
    ∀ (P : Matrix (Fin 84) (Fin 14) ℤ) (F : Matrix (Fin 14) (Fin 14) ℤ),
      ((∀ i j, P i j = 0 ∨ P i j = 1) ∧ (∀ i, ∑ j, P i j = 2) ∧
      (∀ j, ∑ i, P i j = 12) ∧
      (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i j, F i j = F j i) ∧
      (∀ i, ∑ j, F i j = 1) ∧ F*F = 1 ∧ P*Pᵀ = D ∧
      Pᵀ*P = (11 : ℤ) • (1 : Matrix (Fin 14) (Fin 14) ℤ) +
        Matrix.of (fun _ _ => (1 : ℤ)) - F) →
    T*P = Matrix.of (fun _ _ => (2 : ℤ)) - P - P*F

lemma constantRows {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (a b : ℤ)
    (ha : ∀ i, ∑ j, A i j = a) (hb : ∀ i, ∑ j, B i j = b) (i : Fin n) :
    ∑ j, (A * B) i j = a * b := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hb, ← Finset.sum_mul, ha]

lemma flatRight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a b : ℤ)
    (ha : ∀ i, ∑ j, A i j = a) :
    A * Matrix.of (fun _ _ => b) = Matrix.of (fun _ _ => a*b) := by
  ext i j
  simp only [Matrix.mul_apply, of_apply, ← Finset.sum_mul, ha]

lemma flatLeft {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a b : ℤ)
    (s : Aᵀ = A) (ha : ∀ i, ∑ j, A i j = a) :
    Matrix.of (fun _ _ => b) * A = Matrix.of (fun _ _ => a*b) := by
  have eq := congrArg Matrix.transpose (flatRight A a b ha)
  rw [transpose_mul, s] at eq
  exact eq

lemma defectFacts (T : Matrix (Fin 84) (Fin 84) ℤ) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T*T - T
    Dᵀ = D ∧ (∀ i, ∑ j, D i j = 24) ∧ T*D = D*T := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · simp only [D, transpose_sub, transpose_add, transpose_smul, transpose_one, transpose_mul, s]
    rfl
  · intro i
    simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.one_apply, of_apply, r, constantRows T T 12 12 r r]
    norm_num
  · simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      flatRight T 12 2 r, flatLeft T 12 2 s r]

lemma constProducts (T : Matrix (Fin 84) (Fin 84) ℤ) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12) :
    let J : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => 2)
    T*J = (12 : ℤ) • J ∧ J*T = (12 : ℤ) • J ∧ J*J = (168 : ℤ) • J ∧
    ∀ H : Matrix (Fin 84) (Fin 84) ℤ, J*(T*H) = (12 : ℤ) • (J*H) := by
  intro J
  have u : T*J = (12 : ℤ) • J := flatRight T 12 2 r
  have v : J*T = (12 : ℤ) • J := flatLeft T 12 2 s r
  have z (i) : ∑ j, J i j = 168 := by norm_num [J]
  refine ⟨u, v, flatRight J 168 2 z, ?_⟩
  intro H
  rw [← Matrix.mul_assoc, v, Matrix.smul_mul]

lemma positiveProduct (x : ℤ) : 0 ≤ x * (x - 1) := by
  by_cases h : x ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

lemma colSum (T : Matrix (Fin 84) (Fin 84) ℤ) (t : Tᵀ = T) (k : ℤ) (r : ∀ i, ∑ j, T i j = k) (u : Fin 84 → ℤ) :
    (∑ i, (T *ᵥ u) i) = k * (∑ i, u i) := by
  have h (j) : ∑ i, T i j = k := by
    simpa only [transpose_apply] using (show (∑ i, Tᵀ j i) = k by rw [t, r])
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, ← Finset.mul_sum]

lemma formSquare (T : Matrix (Fin 84) (Fin 84) ℤ) (s : Tᵀ = T) (u : Fin 84 → ℤ) :
    u ⬝ᵥ ((T*T) *ᵥ u) = (T *ᵥ u) ⬝ᵥ (T *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, s]

lemma formFlat (u : Fin 84 → ℤ) :
    u ⬝ᵥ (Matrix.of (fun _ _ => (2 : ℤ)) *ᵥ u) = 2 * (∑ i, u i)^2 := by
  have f : Matrix.of (fun _ _ => (2 : ℤ)) *ᵥ u = (fun _ : Fin 84 => 2 * ∑ i, u i) := by
    ext i
    simp only [Matrix.of_apply, mulVec, dotProduct, ← Finset.mul_sum]
  rw [f, dotProduct, ← Finset.sum_mul]
  ring

lemma colForm {n : Type} (V : Matrix (Fin 84) n ℤ) (T : Matrix (Fin 84) (Fin 84) ℤ) (j : n) :
    (fun i => V i j) ⬝ᵥ (T *ᵥ fun i => V i j) = (Vᵀ*T*V) j j := by
  rw [Matrix.mul_assoc]
  rfl

/-- The integer cost of a clique of size m is (m−12)(m−14).
Thus a clique cannot have size thirteen. At size twelve the
characteristic vector determines a second binary column. -/
lemma saturated (T : Matrix (Fin 84) (Fin 84) ℤ) (s : Tᵀ = T) (r : ∀ i, ∑ j, T i j = 12)
    (u : Fin 84 → ℤ) (b : ∀ i, u i = 0 ∨ u i = 1)
    (m : ℤ) (a : ∑ i, u i = m) (h : u ⬝ᵥ (((12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) +
      Matrix.of (fun _ _ => (2 : ℤ)) - T*T - T) *ᵥ u) = m*(m+1)) :
    0 ≤ m*m - 26*m + 168 ∧
    (m = 12 → ∀ i, let z := (T *ᵥ u) i;
      (u i = 0 ∧ (z = 1 ∨ z = 2)) ∨ (u i = 1 ∧ z = 1)) := by
  let z := T *ᵥ u
  have sum : ∑ i, z i = 12*m := (colSum T s 12 r u).trans (by rw [a])
  have sq : u ⬝ᵥ u = m := by
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro i _
    rcases b i with g|g <;> simp [g]
  have eq : 12*m + 2*m^2 - (z ⬝ᵥ z) - (u ⬝ᵥ z) = m*(m+1) := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul, formFlat, formSquare T s, sq, a] at h
    exact h
  let p := fun i => z i*z i - 3*z i + 2 + u i*z i - u i
  have val : (∑ i, p i) = m*m - 26*m + 168 := by
    simp only [p, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a, sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    change z ⬝ᵥ z - 3*(12*m) + 84*2 + u ⬝ᵥ z - m = _
    linarith only [eq]
  have cases (i) : (u i = 0 ∧ p i = (z i - 1)*(z i - 2)) ∨
      (u i = 1 ∧ p i = (z i - 1)*(z i - 1)) := by
    rcases b i with g|g
    · left; refine ⟨g, ?_⟩; unfold p; rw [g]; ring
    · right; refine ⟨g, ?_⟩; unfold p; rw [g]; ring
  have pos (i) : 0 ≤ p i := by
    rcases cases i with ⟨_,e⟩ | ⟨_,e⟩
    · rw [e]; linarith only [positiveProduct (z i - 1)]
    · rw [e]; exact mul_self_nonneg _
  refine ⟨val ▸ Finset.sum_nonneg (fun i _ => pos i), ?_⟩
  intro me i
  have q : (∑ i, p i) = 0 := by rw [val, me]; norm_num
  have w := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp q i (Finset.mem_univ _)
  rcases cases i with ⟨g,e⟩ | ⟨g,e⟩
  · left
    rw [e] at w
    exact ⟨g, Or.imp sub_eq_zero.mp sub_eq_zero.mp (mul_eq_zero.mp w)⟩
  · right
    rw [e] at w
    exact ⟨g, sub_eq_zero.mp (mul_self_eq_zero.mp w)⟩

open scoped MatrixOrder Matrix.Norms.L2Operator

lemma squarePositive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (s : Aᵀ = A) :
    ((A*A).map (Int.castRingHom ℝ)).PosSemidef := by
  rw [Matrix.map_mul]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map, s] using
    Matrix.posSemidef_conjTranspose_mul_self (A.map (Int.castRingHom ℝ))

lemma sumPositive {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (a : (A.map (Int.castRingHom ℝ)).PosSemidef)
    (b : (B.map (Int.castRingHom ℝ)).PosSemidef) :
    ((A+B).map (Int.castRingHom ℝ)).PosSemidef := by
  have eq : (A+B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) + B.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  rw [eq]
  exact a.add b

lemma scalePositive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {k : ℤ}
    (hk : 0 < k) :
    ((k • A).map (Int.castRingHom ℝ)).PosSemidef ↔ (A.map (Int.castRingHom ℝ)).PosSemidef := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have eq : (k • A).map (Int.castRingHom ℝ) = (k : ℝ) • A.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]
  rw [eq]
  refine ⟨fun h => ?_, fun h => h.smul hp.le⟩
  simpa only [inv_smul_smul₀ hp.ne'] using h.smul (inv_nonneg.mpr hp.le)

/-- Conversely the regular quartic has a positive margin. -/
lemma exactMargin (T : Matrix (Fin 84) (Fin 84) ℤ) (s : Tᵀ = T)
    (r : ∀ i, ∑ j, T i j = 12) :
    let J : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => 2)
    let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) + J - T*T - T
    let W := (7 : ℤ) • D - J
    T*D = D*D - (12 : ℤ) • D → (W.map (Int.castRingHom ℝ)).PosSemidef := by
  intro J D W e
  let G := (12 : ℤ) • D + T*D - D*D
  obtain ⟨u,v,z,p⟩ := constProducts T s r
  change T*J = (12 : ℤ) • J at u
  change J*T = (12 : ℤ) • J at v
  change J*J = (168 : ℤ) • J at z
  change ∀ H, J*(T*H) = (12 : ℤ) • (J*H) at p
  have ws : Wᵀ = W := by
    simp only [W,D,transpose_sub,transpose_add,transpose_mul,transpose_smul,transpose_one,s]
    rfl
  have tw : T*W = W*T := by
    simp only [W,D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, u, v]
  have sym : (W - T*W)ᵀ = W - T*W := by rw [transpose_sub, transpose_mul, ws, s, tw]
  have h : (3360 : ℤ) • W - (W - T*W)*(W - T*W) - (39 : ℤ) • (W*W) =
      (49 : ℤ) • ((T*T - (3 : ℤ) • T + (32 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ))*G) := by
    simp only [W,G,D, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, u, v, z, p]
    module
  have eq : G = 0 := by unfold G; rw [e]; abel
  rw [eq, Matrix.mul_zero, smul_zero] at h
  have cert : (3360 : ℤ) • W = (W - T*W)*(W - T*W) + (39 : ℤ) • (W*W) := by
    linear_combination (norm := module) h
  apply (scalePositive (by decide : (0 : ℤ) < 3360)).mp
  rw [cert]
  exact sumPositive (squarePositive _ sym)
    ((scalePositive (by decide : (0 : ℤ) < 39)).mpr (squarePositive W ws))

lemma totalTest (A : Matrix (Fin 84) (Fin 84) ℤ) (k : ℤ)
    (h : ((k • A + 1).map (Int.castRingHom ℝ)).PosSemidef) :
    (-84 : ℤ) ≤ k * (∑ i, ∑ j, A i j) := by
  have h' : (0 : ℤ) ≤ ∑ i, ∑ j, (k • A + 1) i j := by
    have t := h.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
    simp only [dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one,
      Matrix.map_apply, Int.coe_castRingHom] at t
    exact_mod_cast t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  norm_num at h'
  omega

private lemma gramSum {X : Type} [Fintype X] (A : Matrix X X ℤ) :
    (∑ i, ∑ j, (Aᵀ * A) i j) = ∑ k, (∑ j, A k j)^2 := by
  calc
    _ = ∑ i, ∑ k, A k i * ∑ j, A k j := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, pow_two]

private lemma regular (T : Matrix (Fin 84) (Fin 84) ℤ) (hs : Tᵀ = T) (lo : 1008 ≤ (∑ i, ∑ j, T i j))
    (hi : (-84 : ℤ) ≤ 7 * (∑ i, ∑ j, ((7 : ℤ) • ((12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) - T*T - T) +
      Matrix.of (fun _ _ => (12 : ℤ)) : Matrix (Fin 84) (Fin 84) ℤ) i j)) (i : Fin 84) :
    ∑ j, T i j = 12 := by
  let V : Matrix (Fin 84) (Fin 84) ℤ := (7 : ℤ) • ((12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) - T*T - T) + Matrix.of (fun _ _ => (12 : ℤ))
  change (-84 : ℤ) ≤ 7 * (∑ i, ∑ j, V i j) at hi
  let d := fun i => ∑ j, T i j
  have sq : (∑ i, ∑ j, (T*T) i j) = ∑ i, d i ^ 2 := by
    simpa only [hs] using gramSum T
  have v : (∑ i, ∑ j, V i j) = 7 * (13104 - (∑ i, d i ^ 2) - ∑ i, d i) := by
    simp only [V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sq]
    simp only [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    change 7 * (12 * (84 * 1) - (∑ i, d i ^ 2) - ∑ i, d i) + 84 * (84 * 12) = _
    omega
  have var : (∑ i, (d i - 12)^2) = (∑ i, d i ^ 2) - 24 * (∑ i, d i) + 12096 := by
    simp only [show ∀ t : ℤ, (t - 12)^2 = t^2 - 24*t + 144 by intro; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    norm_num
  change 1008 ≤ (∑ i, d i) at lo
  rw [v] at hi
  have e (j) : ∃ z, d j ^ 2 - d j = z + z := by
    simpa only [Even, pow_two, mul_sub, mul_one] using (Int.even_mul_pred_self (d j))
  choose f hf using e
  have evenSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hf j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at evenSum
  have budget : (∑ i, (d i - 12)^2) ≤ 0 := by omega
  have b := (Finset.single_le_sum (f := fun j => (d j - 12)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans budget
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Conway99Graph_conway99Graph_R1_H1_R1.H1 := by
  intro feasible rows labels transport
  obtain ⟨T, s, lo, hi⟩ := feasible
  have r := regular T s lo (totalTest _ _ hi)
  let J : Matrix (Fin 84) (Fin 84) ℤ := Matrix.of (fun _ _ => 2)
  let D := (12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) + J - T*T - T
  have h : (((7 : ℤ) • ((7 : ℤ) • D - J) + 1).map (Int.castRingHom ℝ)).PosSemidef := by
    have eq : (7 : ℤ) • D - J = (7 : ℤ) • ((12 : ℤ) • (1 : Matrix (Fin 84) (Fin 84) ℤ) - T*T - T) +
        Matrix.of (fun _ _ => (12 : ℤ)) := by
      unfold D
      rw [show (Matrix.of (fun _ _ => (12 : ℤ)) : Matrix (Fin 84) (Fin 84) ℤ) =
        (6 : ℤ) • J by ext i j; norm_num [J]]
      module
    rw [eq]
    exact hi
  obtain ⟨diag, bits, d, n, g⟩ := rows T s r h
  obtain ⟨P, F, f⟩ := labels T s r h diag bits d n g
  have t := transport T s r P F f
  obtain ⟨_, pr, _, _, _, _, _, pp, m⟩ := f
  have left : (Matrix.of (fun _ _ => (2 : ℤ)) : Matrix (Fin 84) (Fin 14) ℤ) * Pᵀ = (2 : ℤ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, ← Finset.mul_sum,
      pr, Matrix.smul_apply, smul_eq_mul, J]
  have right : P * (Matrix.of (fun _ _ => (1 : ℤ)) : Matrix (Fin 14) (Fin 14) ℤ) =
      (Matrix.of (fun _ _ => (2 : ℤ)) :
      Matrix (Fin 84) (Fin 14) ℤ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, pr]
  refine ⟨T, fun i j => congrArg (fun B => B j i) s, diag, bits, r, ?_⟩
  change T*D = D*D - (12 : ℤ) • D
  change P*Pᵀ = D at pp
  rw [← pp, ← Matrix.mul_assoc T, t, ← Matrix.mul_assoc (P*Pᵀ) P Pᵀ,
    Matrix.mul_assoc P Pᵀ P, m, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, right, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.add_mul, Matrix.smul_mul, left]
  module

end OMA.R_Conway99Graph_conway99Graph_R1_H1_R1_H1_R3
