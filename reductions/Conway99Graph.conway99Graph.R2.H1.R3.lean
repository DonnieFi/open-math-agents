import OMAReductions.R_Conway99Graph_conway99Graph_R2
import Mathlib

/-
# Robust spherical recognition for Conway's 99-graph problem

The search in H1 is a single continuous inequality on unconstrained
real variables, with no prescribed ordering, centering, normalization
or discrete choices. It penalizes squared norms different from 28,
but off the diagonal the entire interval [-8,1] is free. The budget
of 4 is for the whole array, counting ordered pairs.

Conversely, an exact adjacency matrix with adjacency A would give loss zero:
27I + J - 9A has row sums zero and square equal to 63 times itself,
so it is a positive semidefinite Gram matrix of rank 2772 / 63 = 44.
The converse for matrices is proved below by removing one column at a time.

H2 bounds the total rounding error in each row and gives approximate
moment equations. H3 proves exact recognition by integral gaps; it
does not need positivity or any rank bound on its input.
The existence of a low-loss array is left open.
-/

namespace OMA.R_Conway99Graph_conway99Graph_R2_H1_R3

/-- The continuous search. No endpoint constraints on the inner products. -/
def H1 : Prop :=
  ∃ V : Fin 99 → Fin 44 → ℝ,
    let G := fun i j => ∑ a, V i a * V j a
    let loss := fun i j => if i = j then (G i j - 28)^2 + 63 * |G i j - 28|
      else max 0 ((G i j + 8) * (G i j - 1))
    (∑ i, ∑ j, loss i j) ≤ 4

/-- Stability: small loss implies small rounding error, small row sums
and an approximate quadratic equation. -/
def H2 : Prop :=
  ∀ V : Fin 99 → Fin 44 → ℝ,
    let G := fun i j => ∑ a, V i a * V j a
    let loss := fun i j => if i = j then (G i j - 28)^2 + 63 * |G i j - 28|
      else max 0 ((G i j + 8) * (G i j - 1))
    (∑ i, ∑ j, loss i j) ≤ 4 →
    let B := fun i j => if i = j then (28 : ℝ) else if 2 * G i j < -7 then -8 else 1
    (∀ i, ∑ j, |G i j - B i j| ≤ 1) ∧
    (∀ i, |∑ j, G i j| ≤ 6) ∧
    (∀ i j, |(∑ l, G i l * G l j) - 63 * G i j| ≤ 58)

/-- An approximate entrywise certificate forces the exact graph equations.
The row-sum and product tolerances here are slightly wider. -/
def H3 : Prop :=
  ∀ (G : Fin 99 → Fin 99 → ℝ) (A : Fin 99 → Fin 99 → ℤ),
    let B := fun i j => (if i = j then (27 : ℝ) else 0) + 1 - 9 * A i j
    (∀ i j, G i j = G j i) → (∀ i j, A i j = A j i) →
    (∀ i, A i i = 0) → (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ i, ∑ j, |G i j - B i j| ≤ 1) →
    (∀ i, |∑ j, G i j| ≤ 7) →
    (∀ i j, |(∑ l, G i l * G l j) - 63 * G i j| ≤ 63) →
    (∀ i, ∑ j, A i j = 14) ∧
    (∀ i j, A i j + (∑ l, A i l * A l j) = (if i = j then (14 : ℤ) - 2 else 0) + 2)

/-- Factor a scaled symmetric projector by taking out one column direction
at a time. Each step reduces the trace by exactly 63. -/
lemma factor63 {n : ℕ} (d : ℕ) (M : Fin n → Fin n → ℝ)
    (sym : ∀ i j, M i j = M j i)
    (sq : ∀ i j, ∑ l, M i l * M l j = 63 * M i j)
    (tr : (∑ i, M i i) = 63 * d) :
    ∃ V : Fin n → Fin d → ℝ, ∀ i j, ∑ a, V i a * V j a = M i j := by
  induction d generalizing M with
  | zero =>
    have row (i) : ∑ j, M i j ^ 2 = 63 * M i i := by
      rw [← sq i i]
      exact Finset.sum_congr rfl fun j _ => by rw [sym j i, pow_two]
    have pos (i) : 0 ≤ M i i := by
      have p : 0 ≤ ∑ j, M i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [p, row i]
    refine ⟨fun _ _ => 0, ?_⟩
    intro i j
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun k => M k k)
      (fun k _ => pos k) (Finset.mem_univ i)
    have e := Finset.single_le_sum (s := Finset.univ) (f := fun k => M i k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    norm_num at tr
    simp only [mul_zero, Finset.sum_const_zero]
    nlinarith only [row i, tr, h, e, sq_nonneg (M i j)]
  | succ d ih =>
    obtain ⟨p, hp⟩ : ∃ i, 0 < M i i := by
      by_contra! bad
      have e : (∑ i, M i i) ≤ 0 := Finset.sum_nonpos fun i _ => bad i
      rw [tr] at e
      exact (not_lt_of_ge e) (by positivity)
    let r := Real.sqrt (M p p)
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    have hr2 : r * r = M p p := Real.mul_self_sqrt hp.le
    let u := fun i => M i p / r
    have uu : ∑ i, u i * u i = 63 := by
      have e (i) : u i * u i = M p i * M i p / (r * r) := by
        rw [sym p i]
        exact div_mul_div_comm _ _ _ _
      simp only [e, ← Finset.sum_div, sq]
      exact (div_eq_iff (mul_ne_zero hr hr)).mpr (by rw [hr2])
    have mu (i) : ∑ l, M i l * u l = 63 * u i := by
      simp only [u, ← mul_div_assoc, ← Finset.sum_div, sq]
    have um (j) : ∑ l, u l * M l j = 63 * u j := by
      rw [← mu j]
      exact Finset.sum_congr rfl fun l _ => by rw [sym l j, mul_comm]
    let N := fun i j => M i j - u i * u j
    have ns (i j) : N i j = N j i := by unfold N; rw [sym i j, mul_comm]
    have nt : (∑ i, N i i) = 63 * d := by
      simp only [N, Finset.sum_sub_distrib, tr, uu, Nat.cast_succ]
      ring
    have nq (i j) : ∑ l, N i l * N l j = 63 * N i j := by
      have e (l) : N i l * N l j =
          M i l * M l j - (M i l * u l) * u j - u i * (u l * M l j) +
          u i * (u l * u l) * u j := by unfold N; ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, sq, mu, um, uu, N]
      ring
    obtain ⟨V, v⟩ := ih N ns nq nt
    refine ⟨fun i => Fin.cons (u i) (V i), ?_⟩
    intro i j
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, v, N]
    ring

/-- Integer walk errors appear with scale 81 after centering. -/
lemma centered_walk {n : ℕ} (hn : (n : ℝ) = 99)
    (A : Fin n → Fin n → ℤ) (sym : ∀ i j, A i j = A j i)
    (reg : ∀ i, ∑ j, A i j = 14)
    (B : Fin n → Fin n → ℝ)
    (formula : ∀ i j, B i j = (if i = j then 27 else 0) + 1 - 9 * A i j)
    (i j : Fin n) :
    (∑ l, B i l * B l j) - 63 * B i j =
      81 * ((A i j + (∑ l, A i l * A l j) -
        ((if i = j then (14 : ℤ) - 2 else 0) + 2) : ℤ) : ℝ) := by
  let L := fun a b => 1 - 9 * (A a b : ℝ)
  have expansion : (∑ l, B i l * B l j) =
      27 * B i j + L i j * 27 + (∑ l, L i l * L l j) := by
    have e (l) : B i l * B l j =
        (if i = l then 27 * B l j else 0) + (if l = j then L i l * 27 else 0) +
          L i l * L l j := by
      rw [formula i l, formula l j]
      unfold L
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have ll : (∑ l, L i l * L l j) =
      -153 + 81 * ((∑ l, A i l * A l j : ℤ) : ℝ) := by
    have e (l) : L i l * L l j =
        1 - 9 * (A i l : ℝ) - 9 * (A l j : ℝ) + 81 * ((A i l * A l j : ℤ) : ℝ) := by
      simp only [L, Int.cast_mul]; ring
    have col : ∑ l, A l j = 14 := by simp only [sym _ j, reg]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn, ← Finset.mul_sum,
      ← Int.cast_sum, reg, col]
    norm_num
  rw [expansion, ll, formula]
  simp only [L, Int.cast_sub, Int.cast_ofNat, Int.cast_add]
  split_ifs <;> push_cast <;> ring

/-- Conversely the exact integer equations yield a configuration at loss zero.
In particular the relaxed criterion does not require an additional geometric
hypothesis on an exact solution. -/
lemma zero_of_walk (A : Fin 99 → Fin 99 → ℤ)
    (sym : ∀ i j, A i j = A j i) (reg : ∀ i, ∑ j, A i j = 14) (hd : ∀ i, A i i = 0)
    (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (eq : ∀ i j, A i j + (∑ l, A i l * A l j) = (if i = j then (14 : ℤ) - 2 else 0) + 2) :
    ∃ V : Fin 99 → Fin 44 → ℝ,
      let G := fun i j => ∑ a, V i a * V j a
      let loss := fun i j => if i = j then (G i j - 28)^2 + 63 * |G i j - 28|
        else max 0 ((G i j + 8) * (G i j - 1))
      (∑ i, ∑ j, loss i j) = 0 := by
  let B := fun i j => (if i = j then (27 : ℝ) else 0) + 1 - 9 * A i j
  have sy (i j) : B i j = B j i := by simp only [B, eq_comm (a := j), sym j i]
  have sq (i j) : ∑ l, B i l * B l j = 63 * B i j := by
    have gap := centered_walk (by norm_num) A sym reg B (fun _ _ => rfl) i j
    rw [eq, sub_self, Int.cast_zero, mul_zero] at gap
    exact sub_eq_zero.mp gap
  have dg (i) : B i i = 28 := by norm_num [B, hd]
  obtain ⟨V, fact⟩ := factor63 44 B sy sq (by norm_num [dg])
  refine ⟨V, ?_⟩
  dsimp only
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [fact]
  by_cases e : i = j
  · subst j
    norm_num [dg]
  · rcases bit i j with h | h <;> norm_num [B, e, h]

lemma walk_of_loss : H1 → H2 → H3 →
  ∃ A : Fin 99 → Fin 99 → ℤ,
    (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = 14) ∧
    (∀ i, A i i = 0) ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i j, A i j + (∑ l, A i l * A l j) = (if i = j then (14 : ℤ) - 2 else 0) + 2) := by
  rintro ⟨V, ok⟩ stability exactness
  let G := fun i j => ∑ a, V i a * V j a
  have sym (i j) : G i j = G j i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let A := fun i j => if i = j then (0 : ℤ) else if 2 * G i j < -7 then 1 else 0
  have sy (i j) : A i j = A j i := by simp only [A, eq_comm (a := j), sym j i]
  have diag (i) : A i i = 0 := by simp [A]
  have bit (i j) : A i j = 0 ∨ A i j = 1 := by unfold A; split_ifs <;> simp
  obtain ⟨near, row, product⟩ := stability V ok
  have close (i) : ∑ j, |G i j - ((if i = j then (27 : ℝ) else 0) + 1 - 9 * A i j)| ≤ 1 := by
    refine le_trans (le_of_eq ?_) (near i)
    apply Finset.sum_congr rfl
    intro j _
    change _ = |G i j - (if i = j then 28 else if 2 * G i j < -7 then -8 else 1)|
    unfold A
    split_ifs <;> norm_num
  obtain ⟨regular, walk⟩ := exactness G A sym sy diag bit close
    (fun i => (row i).trans (by norm_num))
    (fun i j => (product i j).trans (by norm_num))
  exact ⟨A, sy, regular, diag, bit, walk⟩

/-- If any point in the entire search meets the budget, there is also
a point of loss exactly zero (not necessarily the original point). -/
lemma zero_of_small : H1 → H2 → H3 →
  ∃ V : Fin 99 → Fin 44 → ℝ,
    let G := fun i j => ∑ a, V i a * V j a
    let loss := fun i j => if i = j then (G i j - 28)^2 + 63 * |G i j - 28|
      else max 0 ((G i j + 8) * (G i j - 1))
    (∑ i, ∑ j, loss i j) = 0 := by
  intro small stability exactness
  obtain ⟨A, sy, reg, hd, bit, walk⟩ := walk_of_loss small stability exactness
  exact zero_of_walk A sy reg hd bit walk

-- Conversion to the graph predicates follows our proof for the scale and cubic reductions.
private theorem graph_of_walk (A : Fin 99 → Fin 99 → ℤ)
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

theorem main : H1 → H2 → H3 → OMA.R_Conway99Graph_conway99Graph_R2.H1 := by
  intro small stability exactness
  obtain ⟨A, sy, reg, hd, bit, walk⟩ := walk_of_loss small stability exactness
  exact graph_of_walk A sy reg hd bit walk

end OMA.R_Conway99Graph_conway99Graph_R2_H1_R3
