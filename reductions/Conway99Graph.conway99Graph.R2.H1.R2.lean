import OMAReductions.R_Conway99Graph_conway99Graph_R2
import Mathlib

/-
# Deleting seven independent vertices gives a single cubic equation

H1 asks only for a symmetric integral array of order 92. The entries
can be negative or large and the diagonal, degrees, rank, spectrum and
number of edges are not prescribed. With J all ones the equation is
  (I + A)(12 I + 2 J - A - A²) = 2 J (14 I - A).
To see necessity, the neighbors of a point in a Conway graph induce
seven disjoint edges. Delete one endpoint from each edge. If A is the
remaining adjacency matrix and X is the incidence to the deleted set,
the two-walk counts give P = X Xᵀ and (I + A)X = 2J, so H1 holds.

The reverse direction does not assume such a factorization. We prove
the missing row identities using symmetry of P(I+A)P and a scalar
integer obstruction to regularity. H2 is a general completion lemma for
orders N-h, N = 1 + k²/2: if 2h ≤ k one can restore the missing rows
without changing any input entry. Look for a row of deficit one:
its column of P should be the next column of the bordered matrix.

This does not exhibit an array satisfying H1.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R2

/-- A symmetric integral solution of a cubic equation of order 92. -/
def H1 : Prop :=
  ∃ A : Fin 92 → Fin 92 → ℤ,
    let b := fun i => 14 - ∑ j, A i j
    let P := fun i j => (if i = j then (14 : ℤ) - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j
    (∀ i j, A i j = A j i) ∧
    (∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j)

/-- Integral bordering, with the original entries retained on the embedding. -/
def H2 : Prop :=
  ∀ (n h : ℕ) (k : ℤ), 2 ≤ k → 2 * (h : ℤ) ≤ k →
    k * k + 2 = 2 * ((n : ℤ) + h) →
    ∀ A : Fin n → Fin n → ℤ,
    let b := fun i => k - ∑ j, A i j
    let P := fun i j => (if i = j then k - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j
    (∀ i j, A i j = A j i) →
    (∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j) →
    (∀ i, ∑ j, P i j = k * b i) → (∑ i, b i) = k * h →
    ∃ (f : Fin n → Fin (n+h)) (G : Fin (n+h) → Fin (n+h) → ℤ),
      Function.Injective f ∧ (∀ i j, G (f i) (f j) = A i j) ∧
      (∀ i j, G i j = G j i) ∧ (∀ i, ∑ j, G i j = k) ∧
      (∀ i, G i i = 0) ∧ (∀ i j, G i j = 0 ∨ G i j = 1) ∧
      (∀ i j, G i j + (∑ l, G i l * G l j) = (if i = j then k - 2 else 0) + 2)

lemma no_regular_sum (t : ℤ) (bad : (t - 8) * (t - 13) * (t + 23) = 12) : False := by
  have bound (u : ℤ) (h : u ∣ 12) : u.natAbs ≤ 12 :=
    Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr h)
  have u := bound (t - 13) ⟨(t - 8) * (t + 23), by rw [← bad]; ring⟩
  have v := bound (t + 23) ⟨(t - 8) * (t - 13), by rw [← bad]; ring⟩
  omega

lemma normalize_rows {n : ℕ} (hn : (n : ℤ) = 92)
    (A P : Fin n → Fin n → ℤ) (b : Fin n → ℤ)
    (defb : ∀ i, b i = 14 - ∑ j, A i j)
    (defP : ∀ i j, P i j = (if i = j then (14 : ℤ) - 2 else 0) + 2 - A i j -
      ∑ l, A i l * A l j)
    (sym : ∀ i j, A i j = A j i)
    (eq : ∀ i j, P i j + (∑ l, A i l * P l j) = 2 * b j) :
    (∀ i, ∑ j, P i j = 14 * b i) ∧ (∑ i, b i) = 98 := by
  have hi : 0 < n := by omega
  let o : Fin n := ⟨0, hi⟩
  let p := fun i => ∑ j, P i j
  have sy (i j) : P i j = P j i := by
    rw [defP, defP, sym i j]
    simp only [eq_comm (a := i) (b := j)]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [sym i l, sym l j, mul_comm]
  have row (i) : p i = b i + (∑ j, A i j * b j) + 14 * b i - 14 := by
    have s : (∑ j, ∑ l, A i l * A l j) = 14 * (∑ l, A i l) - ∑ l, A i l * b l := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.mul_sum, defb]
      ring
    unfold p
    simp only [defP, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
    rw [s, defb i]
    ring
  have right (i) : p i + (∑ l, A i l * p l) = 2 * ∑ j, b j := by
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq i j)
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j l => A i l * P l j),
      ← Finset.mul_sum] at s
    simpa only [p, Finset.mul_sum] using s
  have vary : ∃ i, b i ≠ b o := by
    by_contra! con
    let t := 14 - b o
    have reg (i) : ∑ j, A i j = t := by unfold t; rw [← con i, defb i]; ring
    have pr (i) : p i = 196 - t - t * t := by
      rw [row, con]
      have s : (∑ l, A i l * b l) = t * b o := by
        rw [← reg i, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun l _ => by rw [con l])
      rw [s]
      unfold t
      ring
    have s := right o
    simp only [pr, con, ← Finset.sum_mul, reg, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn] at s
    have bo : b o = 14 - t := by unfold t; ring
    rw [bo] at s
    apply no_regular_sum t
    linarith
  have balance (i j) : p i * b j = p j * b i := by
    have calc1 (a b' : Fin n) :
        2 * (p a * b b') = (∑ l, P a l * P l b') +
          ∑ l, ∑ m, P a l * A l m * P m b' := by
      change 2 * ((∑ l, P a l) * b b') = _
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      calc
        _ = P a l * (P l b' + ∑ m, A l m * P m b') := by rw [eq]; ring
        _ = _ := by simp only [mul_add, Finset.mul_sum, mul_assoc]
    have u : (∑ l, P i l * P l j) = ∑ l, P j l * P l i :=
      Finset.sum_congr rfl fun l _ => by rw [sy i l, sy l j, mul_comm]
    have v : (∑ l, ∑ m, P i l * A l m * P m j) =
        ∑ l, ∑ m, P j l * A l m * P m i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl
        fun l _ => by rw [sy i l, sym l m, sy m j]; ring)
    linarith only [calc1 i j, calc1 j i, u, v]
  have nz : ∃ i, p i ≠ 0 := by
    by_contra! hz
    have sb := right o
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at sb
    have tot : (∑ i, ∑ j, A i j * b j) = 14 * (∑ j, b j) - ∑ j, b j ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [sym _ j, ← Finset.sum_mul]
      rw [defb j]
      ring
    have sr := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => row i)
    simp only [hz, Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hn, tot] at sr
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (b j))]
  obtain ⟨i, h⟩ := nz
  have link (j) : p i * (b j + (∑ l, A j l * b l)) = (2 * ∑ l, b l) * b i := by
    rw [← right j, mul_add, add_mul, balance i j]
    rw [Finset.mul_sum, Finset.sum_mul (f := fun l => A j l * p l)]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by linear_combination A j l * balance i l)
  have flat (j) : p j - 14 * b j = p o - 14 * b o := by
    have v := mul_left_cancel₀ h ((link j).trans (link o).symm)
    linarith only [row j, row o, v]
  obtain ⟨j, hj⟩ := vary
  have vo : (b j - b o) * (p o - 14 * b o) = 0 := by
    linear_combination balance o j + b o * flat j
  have vz := (mul_eq_zero.mp vo).resolve_left (sub_ne_zero.mpr hj)
  have reg (l) : p l = 14 * b l := by linarith only [flat l, vz]
  refine ⟨reg, ?_⟩
  have s := right o
  have dot : (∑ l, A o l * p l) = 14 * (∑ l, A o l * b l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [reg]; ring
  rw [dot] at s
  linarith only [s, row o, reg o]


-- Conversion to the graph predicates follows our proof for the scale reduction.
lemma graph_of_walk (A : Fin 99 → Fin 99 → ℤ)
    (sym : ∀ i j, A i j = A j i) (reg : ∀ i, ∑ j, A i j = 14) (hd : ∀ i, A i i = 0)
    (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (eq : ∀ i j, A i j + (∑ l, A i l * A l j) = (if i = j then (14 : ℤ) - 2 else 0) + 2) :
    OMA.R_Conway99Graph_conway99Graph_R2.H1 := by
  classical
  let G := SimpleGraph.fromRel fun i j => A i j = 1
  have adj (i j) : G.Adj i j ↔ A i j = 1 := by
    rw [SimpleGraph.fromRel_adj, sym j i, or_self]
    exact and_iff_right_of_imp (fun e h => by subst j; simp [hd] at e)
  have card (S : Set (Fin 99)) (f : Fin 99 → ℤ)
      (hf : ∀ l, f l = if l ∈ S then 1 else 0) : (S.ncard : ℤ) = ∑ l, f l := by
    have filt : Finset.univ.filter (fun l => l ∈ S) = S.toFinset := by ext; simp
    simp only [hf, Set.ncard_eq_toFinset_card', ← Finset.sum_filter, filt,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have common (i j : Fin 99) (ne : i ≠ j) :
      ((G.neighborSet i ∩ G.neighborSet j).ncard : ℤ) + A i j = 2 := by
    rw [card _ (fun l => A i l * A l j)]
    · simpa only [if_neg ne, zero_add, add_comm] using eq i j
    · intro l
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, adj, sym l j]
      rcases bit i l with e | e <;> rcases bit j l with f | f <;> simp [e, f]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    have e : ((G.neighborSet i).ncard : ℤ) = 14 := by
      rw [card _ (A i), reg]
      intro j
      simp only [SimpleGraph.mem_neighborSet, adj]
      rcases bit i j with e | e <;> simp [e]
    omega
  · intro i j e
    have p := common i j e.ne
    rw [(adj i j).mp e] at p
    omega
  · intro i j ne e
    have p := common i j ne
    rw [(bit i j).resolve_right (mt (adj i j).mpr e)] at p
    omega

theorem main : H1 → H2 → OMA.R_Conway99Graph_conway99Graph_R2.H1 := by
  rintro ⟨A, sym, eq⟩ restore
  let b := fun i => 14 - ∑ j, A i j
  let P := fun i j => (if i = j then (14 : ℤ) - 2 else 0) + 2 - A i j -
    ∑ l, A i l * A l j
  obtain ⟨row, total⟩ := normalize_rows (by norm_num : (92 : ℕ) = (92 : ℤ))
    A P b (fun _ => rfl) (fun _ _ => rfl) sym eq
  obtain ⟨_, G, _, _, gs, gr, gd, gb, gw⟩ :=
    restore 92 7 14 (by decide) (by decide) (by decide) A sym eq row total
  exact graph_of_walk G gs gr gd gb gw

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R2
