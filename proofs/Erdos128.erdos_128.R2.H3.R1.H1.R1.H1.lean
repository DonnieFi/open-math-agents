import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H1_R1

/-!
# Sparse halves at the closed third-degree boundary in three colours

We prove the stronger statement three_colour_third, then apply it to
the requested hypothesis. No divisibility, supplied cycle, or minimum
imbalance is needed. This proof does NOT settle the unrestricted graph problem.

1. A directed six-cycle in a saturated three-colouring is rigid at this
degree threshold. Two incomparable neighbourhoods give such a cycle.
On the cycle the half constructions in Large force every two consecutive
twin-class sizes to sum to less than 2n/15.
2. Sort each colour by decreasing out-degree. Form P by aligning each
row to the right and Q by aligning each column to the top. Each envelope
has the original edge count. The extra area of the union comes from tied
degrees and is paid for by the degree deficit on the corresponding
six-cycles, so the union area is strictly below n²/5.
3. Use the union as a periodic staircase. A true edge it misses can be
charged to a spare cell in its row or column. The half-span bound allows
the entire tied row level to choose the same direction, avoiding double
charges. A corner orbit then supplies a sparse half.
4. The colouring-preserving maximal extension transports the conclusion
back to an arbitrary input.

Uses the earlier OMA R2 reductions, notably the corner-orbit argument
by iskamag and the C6 rigidity lemma by trevorm7. Fractional rounding is
adapted from the merged R2.H2.R2.H2.R1 reduction.
-/

section
-- Round
-- Fractional rounding from the merged Erdos128.erdos_128.R2.H2.R2.H2.R1, lines 93–369.
namespace H3Moments
open Finset SimpleGraph
lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤ (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) = f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1; simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2; simp only [δ, if_neg h1, ite_true]; ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V), (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]; nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; linarith
  nlinarith

lemma fractional_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hsum : (∑ x : V, f x) = (Fintype.card V : ℝ) / 2)
    (hquad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∑ x : V, g x) = (Fintype.card V : ℝ) / 2 →
      25 * (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) ≤ (Fintype.card V : ℝ) ^ 2 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 from
    h (Fintype.card V) f (Finset.card_filter_le _ _) hf01 hsum hquad
  intro m
  induction m with
  | zero =>
    intro g hcnt hg01 hgsum hgquad
    have hzero : ∀ x : V, g x = 0 ∨ g x = 1 := by
      intro x
      have hx : x ∉ Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1) := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcnt)]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
      have := hg01 x
      rcases hx with h1 | h2 <;> [left; right] <;> linarith
    let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
    refine ⟨(S : Set V), ?_, ?_⟩
    · have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have h1 : (∑ x : V, g x) = ∑ x ∈ S, (1 : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          · intro x _ hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hzero x with h0 | h1
            · exact h0
            · exact (hx h1).elim
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Set.ncard_coe_finset]
      have h2S : (2 * (S.card : ℝ)) = (Fintype.card V : ℝ) := by linarith
      have h2Sn : 2 * S.card = Fintype.card V := by exact_mod_cast h2S
      omega
    · have h2e := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
      have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
          ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
        rw [h2e, Nat.cast_sum]
        calc
          (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
              = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.card_filter, Nat.cast_sum]
                exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
          _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                · intro x _ _
                  refine Finset.sum_nonneg fun y _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
                · refine Finset.sum_le_sum fun x _ => ?_
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
      have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
        push_cast at hreal ⊢; linarith
      exact_mod_cast h50r
  | succ m ih =>
    intro g hcnt hg01 hgsum hgquad
    let F : Finset V := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)
    by_cases hF1 : F.card ≤ 1
    · let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
      refine ⟨(S : Set V), ?_, ?_⟩
      · have hsum_le : (∑ x : V, g x) < (S.card : ℝ) + 1 := by
          have hdisj : Disjoint S F := by
            rw [Finset.disjoint_left]; intro x hxS hxF
            have := (Finset.mem_filter.mp hxS).2
            have := (Finset.mem_filter.mp hxF).2.2
            linarith
          have hsub : (∑ x : V, g x) = (∑ x ∈ S, g x) + ∑ x ∈ F, g x := by
            rw [← Finset.sum_union hdisj]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_union, S, F, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_and_or, not_lt] at hx
            have := hg01 x
            rcases hx.2 with h0 | h1
            · linarith
            · exfalso; exact hx.1 (by linarith)
          have hSval : ∑ x ∈ S, g x = (S.card : ℝ) := by
            calc ∑ x ∈ S, g x = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = (S.card : ℝ) := by simp
          have hFval : ∑ x ∈ F, g x < 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
            · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
            · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
              rw [hw, Finset.sum_singleton]
              have hwm : w ∈ F := by rw [hw]; simp
              exact (Finset.mem_filter.mp hwm).2.2
          linarith
        rw [Set.ncard_coe_finset]
        have hlt : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by linarith
        have hltn : Fintype.card V < 2 * S.card + 2 := by exact_mod_cast hlt
        omega
      · have h2e := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S
        have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
            ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
          rw [h2e, Nat.cast_sum]
          calc
            (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
                = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.card_filter, Nat.cast_sum]
                  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
            _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                  rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
            _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                  · intro x _ _
                    refine Finset.sum_nonneg fun y _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
                  · refine Finset.sum_le_sum fun x _ => ?_
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
        have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
          push_cast at hreal ⊢; linarith
        exact_mod_cast h50r
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      have ha := (Finset.mem_filter.mp haF).2
      have hb := (Finset.mem_filter.mp hbF).2
      have hor : (∑ y : V, if G.Adj a y then g y else 0) ≤ (∑ y : V, if G.Adj b y then g y else 0) ∨
          (∑ y : V, if G.Adj b y then g y else 0) ≤ (∑ y : V, if G.Adj a y then g y else 0) :=
        le_total _ _
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤ (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases hor with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (1 - g u) (g v)
      have ht_pos : 0 < t := lt_min (by linarith) hv.1
      let g' : V → ℝ := fun x => if x = u then g u + t else if x = v then g v - t else g x
      have hg'01 : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := by
        intro x
        by_cases h1 : x = u
        · subst h1; simp only [g', ite_true]
          have hle1 : t ≤ 1 - g x := min_le_left _ _
          constructor <;> linarith
        · by_cases h2 : x = v
          · subst h2; simp only [g', if_neg h1, ite_true]
            have hle2 : t ≤ g x := min_le_right _ _
            constructor <;> linarith
          · simp only [g', if_neg h1, if_neg h2]; exact hg01 x
      have hg'sum : (∑ x : V, g' x) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) = ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hg'quad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then g' x * g' y else 0) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have hle := quad_shift_le G g u v huv t (le_of_lt ht_pos) hdeg
        linarith
      have hF'sub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst h1; exact huF
          · by_cases h2 : x = v
            · subst h2; exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (1 - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have : u ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact huF
            have hlt := (Finset.mem_filter.mp this).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt; linarith
          · have : v ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact hvF
            have hgt := (Finset.mem_filter.mp this).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt; linarith
      have hcard_lt : (Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1)).card < F.card :=
        Finset.card_lt_card hF'sub
      dsimp only [F] at hcard_lt
      exact ih g' (by omega) hg'01 hg'sum hg'quad
end H3Moments
end

section
-- LargeCosts
/-! Normalized cross-costs, three-block rounding, and sparse pairs. -/
namespace H3Boundary.Large
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {H : SimpleGraph V}

def Heavy (H : SimpleGraph V) : Prop :=
  ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
    50 * (H.induce U).edgeSet.ncard > Fintype.card V ^ 2

def mass (A : Set V) : ℝ := (A.ncard : ℝ) / Fintype.card V

def Avoid (H : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y

variable {A B C : Set V}

omit [Fintype V] in
lemma Avoid.symm (h : Avoid H A B) : Avoid H B A :=
  fun x hx y hy e => h y hy x hx e.symm

omit [Fintype V] in
lemma Avoid.union_left (ha : Avoid H A C) (hb : Avoid H B C) : Avoid H (A ∪ B) C := by
  rintro x (hx|hx)
  · exact ha x hx
  · exact hb x hx

omit [Fintype V] in
lemma Avoid.union_right (ha : Avoid H C A) (hb : Avoid H C B) : Avoid H C (A ∪ B) :=
  (ha.symm.union_left hb.symm).symm

omit [Fintype V] in
lemma Avoid.join (ha : Avoid H A A) (hb : Avoid H B B) (hab : Avoid H A B) :
    Avoid H (A ∪ B) (A ∪ B) :=
  (ha.union_right hab).union_left (hab.symm.union_right hb)

lemma mass_nonneg (A : Set V) : 0 ≤ mass A := by unfold mass; positivity

lemma mass_union (h : Disjoint A B) : mass (A ∪ B) = mass A + mass B := by
  unfold mass
  rw [Set.ncard_union_eq h, Nat.cast_add, add_div]

lemma mass_lt (hn : 0 < (Fintype.card V : ℝ)) (ht : H.CliqueFree 3)
    (hh : Heavy H) (ha : Avoid H A A) : mass A < 2/5 := by
  have h := five_mul_indep_lt_two_mul_card H ht hh A (fun x hx y hy _ => ha x hx y hy)
  have h' : 5 * (A.ncard : ℝ) < 2 * Fintype.card V := by exact_mod_cast h
  rw [mass, div_lt_iff₀ hn]; linarith

def W (A : Set V) (x : V) : ℝ := if x ∈ A then 1 else 0

lemma Wsum (A : Set V) : ∑ x, W A x = (A.ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card']
  simp [W]

omit [Fintype V] in
lemma Wnn (A : Set V) (x : V) : 0 ≤ W A x := by unfold W; split <;> norm_num

def bil (H : SimpleGraph V) (f g : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, if H.Adj x y then f x * g y else 0

def cross (H : SimpleGraph V) (A B : Set V) : ℝ :=
  bil H (W A) (W B) / (Fintype.card V : ℝ)^2

lemma bil_comm (H : SimpleGraph V) (f g : V → ℝ) : bil H f g = bil H g f := by
  unfold bil
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [H.adj_comm, mul_comm]

lemma bil_add (H : SimpleGraph V) (f g h : V → ℝ) :
    bil H (fun x => f x + g x) h = bil H f h + bil H g h := by
  simp only [bil, add_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> simp

lemma bil_mul (H : SimpleGraph V) (p : ℝ) (f g : V → ℝ) :
    bil H (fun x => p * f x) g = p * bil H f g := by
  simp only [bil, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> simp [mul_assoc]

lemma cross_comm (H : SimpleGraph V) (A B : Set V) : cross H A B = cross H B A := by
  unfold cross; rw [bil_comm]

lemma cross_union (H : SimpleGraph V) (h : Disjoint A B) (C : Set V) :
    cross H (A ∪ B) C = cross H A C + cross H B C := by
  have he : W (A ∪ B) = fun x => W A x + W B x := by
    funext x
    by_cases hx : x ∈ A
    · simp [W, hx, Set.disjoint_left.mp h hx]
    · simp [W, hx]
  unfold cross
  rw [he, bil_add, add_div]

lemma Avoid.bil_zero (h : Avoid H A B) : bil H (W A) (W B) = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · simp [h x hx y hy]
    · simp [W, hy]
  · simp [W, hx]

lemma Avoid.zero (h : Avoid H A B) : cross H A B = 0 := by
  rw [cross, h.bil_zero, zero_div]

lemma cross_le (H : SimpleGraph V) (A B : Set V) : cross H A B ≤ mass A * mass B := by
  rw [cross, mass, mass, div_mul_div_comm, ← sq, ← Wsum, ← Wsum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold bil
  rw [Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (Wnn A x) (Wnn B y)

lemma bil_three (H : SimpleGraph V) (f g k z : V → ℝ) (p q : ℝ) :
    bil H (fun x => f x + p * g x + q * k x) z =
    bil H f z + p * bil H g z + q * bil H k z := by
  rw [bil_add, bil_add, bil_mul, bil_mul]

set_option maxHeartbeats 600000 in
lemma heavy_three (hh : Heavy H)
    (ha : Avoid H A A) (hb : Avoid H B B) (hc : Avoid H C C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : mass A + p * mass B + q * mass C = 1/2) :
    1/50 < p * cross H A B + q * cross H A C + p * q * cross H B C := by
  let f := fun x => W A x + p * W B x + q * W C x
  have h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A
    · simp [f, W, hx, Set.disjoint_left.mp hab hx, Set.disjoint_left.mp hac hx]
    by_cases hy : x ∈ B
    · simp [f, W, hx, hy, Set.disjoint_left.mp hbc hy, hp, hp']
    by_cases hz : x ∈ C
    · simp [f, W, hx, hy, hz, hq, hq']
    · simp [f, W, hx, hy, hz]
  have hn : 0 < (Fintype.card V : ℝ) := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg _)
    simp [mass, h0] at hs
  have hsum : ∑ x, f x = (Fintype.card V : ℝ)/2 := by
    simp only [f, sum_add_distrib, ← mul_sum, Wsum]
    unfold mass at hs
    field_simp at hs
    linarith
  have hbil : bil H f f =
      2 * (p * bil H (W A) (W B) + q * bil H (W A) (W C) +
        p * q * bil H (W B) (W C)) := by
    change bil H (fun x => W A x + p * W B x + q * W C x) f = _
    rw [bil_three, bil_comm H _ f, bil_comm H (W B) f, bil_comm H (W C) f]
    unfold f
    rw [bil_three, bil_three, bil_three, ha.bil_zero, hb.bil_zero, hc.bil_zero,
        bil_comm H (W B) (W A), bil_comm H (W C) (W A), bil_comm H (W C) (W B)]
    ring
  by_contra! h
  have hquad : 25 * bil H f f ≤ (Fintype.card V : ℝ)^2 := by
    rw [hbil]
    unfold cross at h
    field_simp at h
    linarith only [h]
  obtain ⟨U, hu, hcost⟩ := H3Moments.fractional_round H f h01 hsum hquad
  exact (hh U hu).not_ge hcost

set_option maxHeartbeats 600000 in
lemma triangle_average (ht : H.CliqueFree 3) (A B C : Set V) :
    cross H A B * mass C + cross H A C * mass B + cross H B C * mass A ≤
      2 * mass A * mass B * mass C := by
  have hpt : ∀ x y z,
      (if H.Adj x y then W A x * W B y else 0) * W C z +
      (if H.Adj x z then W A x * W C z else 0) * W B y +
      (if H.Adj y z then W B y * W C z else 0) * W A x ≤
      2 * W A x * W B y * W C z := by
    intro x y z
    have h := not_adj_of_cliqueFree_three (a:=x) (b:=y) (c:=z) ht
    have hnn := mul_nonneg (mul_nonneg (Wnn A x) (Wnn B y)) (Wnn C z)
    split_ifs <;> first | contradiction | solve_by_elim | linarith only [hnn]
  have hs := Finset.sum_le_sum (s:=univ) fun x _ =>
    Finset.sum_le_sum (s:=univ) fun y _ =>
      Finset.sum_le_sum (s:=univ) fun z _ => hpt x y z
  simp only [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  unfold cross mass bil
  have h' := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ ((Fintype.card V : ℝ)⁻¹)^3 by positivity)
  simp only [← Wsum, div_eq_mul_inv, ← inv_pow]
  convert h' using 1 <;> first | rfl | ring

lemma sparse_pair (ht : H.CliqueFree 3)
    (ha : 0 < mass A) (hb : 0 < mass B) (hc : 0 < mass C) :
    cross H A B ≤ 2/3 * mass A * mass B ∨
    cross H A C ≤ 2/3 * mass A * mass C ∨
    cross H B C ≤ 2/3 * mass B * mass C := by
  by_contra! h
  linarith only [triangle_average ht A B C, mul_lt_mul_of_pos_right h.1 hc,
    mul_lt_mul_of_pos_right h.2.1 hb, mul_lt_mul_of_pos_right h.2.2 ha]
end
end H3Boundary.Large
end

section
-- LargeCycle
/-! Structural consequences of the C₆ rigidity lemma. -/
namespace H3Boundary.Large
open SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1
noncomputable section
variable {V : Type} [Fintype V]

def T (H : SimpleGraph V) (w : Fin 6 → V) (i : Fin 6) : Set V :=
  {x | H.Adj x (w (i-1)) ∧ H.Adj x (w (i+1))}

def R (H : SimpleGraph V) (w : Fin 6 → V) (i : Fin 6) : Set V :=
  {x | H.Adj x (w i) ∧ H.Adj x (w (i+3))}

def t (H : SimpleGraph V) (w : Fin 6 → V) (i : Fin 6) : ℝ := mass (T H w i)

def rot (w : Fin 6 → V) (i j : Fin 6) := w (i+j)

structure Cycle (H : SimpleGraph V) (w : Fin 6 → V) : Prop where
  tf : H.CliqueFree 3
  heavy : Heavy H
  edge : ∀ i, H.Adj (w i) (w (i+1))
  deg : ∀ i, mass (H.neighborSet (w i)) = 1/3
  two : ∀ x, {i : Fin 6 | H.Adj x (w i)}.ncard = 2
  anti : ∀ i, t H w i = t H w (i+3)
  twin : ∀ i, ∀ x ∈ T H w i, ∀ y, H.Adj x y ↔ H.Adj (w i) y

variable {H : SimpleGraph V} {w : Fin 6 → V}

lemma card_pos (w : Fin 6 → V) : (0 : ℝ) < Fintype.card V := by
  have : Nonempty V := ⟨w 0⟩
  positivity

lemma of_c6 (c : H.Coloring (Fin 3)) (ht : H.CliqueFree 3)
    (hmax : ∀ u v, c u ≠ c v → ¬ H.Adj u v → ∃ z, H.Adj u z ∧ H.Adj v z)
    (hcol : ∀ i, c (w i) = Fin.ofNat 3 i.val)
    (he : ∀ i, H.Adj (w i) (w (i+1)))
    (hge : ∀ v, Fintype.card V ≤ 3 * (H.neighborSet v).ncard)
    (hh : Heavy H) : Cycle H w := by
  obtain ⟨hc, hs⟩ := c6_cap_two H c w ht hcol he
  obtain ⟨hd, ht2, ha, hf, _⟩ :=
    exact_third_boundary_c6_structure H c w ht hmax hcol he hc hs hge
  refine ⟨ht, hh, he, ?_, ht2, ?_, fun i x hx => hf i x hx.1 hx.2⟩
  · intro i
    have h : 3 * ((H.neighborSet (w i)).ncard : ℝ) = Fintype.card V := by exact_mod_cast hd i
    rw [mass, div_eq_iff (card_pos w).ne']
    linarith
  · intro i
    have he1 : i+3-1 = i+2 := by fin_cases i <;> decide
    have he2 : i+3+1 = i+4 := by fin_cases i <;> decide
    unfold t mass T
    rw [he1, he2, ha i]

omit [Fintype V] in
lemma Trot (H : SimpleGraph V) (w : Fin 6 → V) (i j : Fin 6) :
    T H (rot w i) j = T H w (i+j) := by
  unfold T rot; rw [← add_sub_assoc, ← add_assoc]

omit [Fintype V] in
lemma Rrot (H : SimpleGraph V) (w : Fin 6 → V) (i j : Fin 6) :
    R H (rot w i) j = R H w (i+j) := by
  unfold R rot; rw [← add_assoc]

lemma trot (H : SimpleGraph V) (w : Fin 6 → V) (i j : Fin 6) :
    t H (rot w i) j = t H w (i+j) := by rw [t, Trot]; rfl

namespace Cycle
variable (d : Cycle H w)
include d

lemma rotate (i : Fin 6) : Cycle H (rot w i) := by
  refine ⟨d.tf, d.heavy, ?_, fun j => d.deg (i+j), ?_, ?_, ?_⟩
  · intro j; unfold rot; rw [← add_assoc]; exact d.edge _
  · intro x
    obtain ⟨a,b,hab,h⟩ := Set.ncard_eq_two.mp (d.two x)
    refine Set.ncard_eq_two.mpr ⟨a-i,b-i,by intro he; apply hab; rw [← sub_add_cancel a i, he, sub_add_cancel],?_⟩
    ext j
    change H.Adj x (w (i+j)) ↔ _
    have hj := Set.ext_iff.mp h (i+j)
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢
    rw [hj, eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm j i]
  · intro j; rw [trot, trot, ← add_assoc]; exact d.anti _
  · intro j x hx y; rw [Trot] at hx; exact d.twin _ x hx y

lemma sig {x : V} {a b : Fin 6} (hne : a ≠ b)
    (ha : H.Adj x (w a)) (hb : H.Adj x (w b)) (j : Fin 6) :
    H.Adj x (w j) ↔ j = a ∨ j = b := by
  have he : ({a,b} : Set (Fin 6)) = {i | H.Adj x (w i)} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro i (rfl|hi)
      · exact ha
      · rw [Set.mem_singleton_iff] at hi; subst i; exact hb
    · rw [Set.ncard_pair hne, d.two]
  simpa using (Set.ext_iff.mp he j).symm

lemma sigT {x : V} {i : Fin 6} (hx : x ∈ T H w i) (j : Fin 6) :
    H.Adj x (w j) ↔ j = i-1 ∨ j = i+1 :=
  d.sig (by fin_cases i <;> decide) hx.1 hx.2 j

lemma sigR {x : V} {i : Fin 6} (hx : x ∈ R H w i) (j : Fin 6) :
    H.Adj x (w j) ↔ j = i ∨ j = i+3 :=
  d.sig (by fin_cases i <;> decide) hx.1 hx.2 j

lemma dTT (i j : Fin 6) (h : i ≠ j) : Disjoint (T H w i) (T H w j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h₀ : ∀ i j : Fin 6, (i-1 = j-1 ∨ i-1 = j+1) → (i+1 = j-1 ∨ i+1 = j+1) →
      i = j := by decide
  exact h (h₀ i j ((d.sigT hj _).mp hi.1) ((d.sigT hj _).mp hi.2))

lemma dTR (i j : Fin 6) : Disjoint (T H w i) (R H w j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h₀ : ∀ i j : Fin 6, (i-1 = j ∨ i-1 = j+3) → (i+1 = j ∨ i+1 = j+3) →
      False := by decide
  exact h₀ i j ((d.sigR hj _).mp hi.1) ((d.sigR hj _).mp hi.2)

lemma dRR (i j : Fin 6) (h : ¬(i = j ∨ i = j+3)) : Disjoint (R H w i) (R H w j) :=
  Set.disjoint_left.mpr fun _ hi hj => h ((d.sigR hj _).mp hi.1)

lemma TT (i j : Fin 6) (h : ¬(i = j-1 ∨ i = j+1)) : Avoid H (T H w i) (T H w j) :=
  fun x hx y hy e => h ((d.sigT hy _).mp ((d.twin i x hx y).mp e).symm)

lemma TR (i j : Fin 6) (h : ¬(i = j ∨ i = j+3)) : Avoid H (T H w i) (R H w j) :=
  fun x hx y hy e => h ((d.sigR hy _).mp ((d.twin i x hx y).mp e).symm)

lemma IT (i : Fin 6) : Avoid H (T H w i) (T H w i) := d.TT i i (by fin_cases i <;> decide)
lemma IR (i : Fin 6) : Avoid H (R H w i) (R H w i) :=
  fun _ hx _ hy => not_adj_of_cliqueFree_three d.tf hx.1 hy.1.symm

lemma mR0 : mass (R H w 0) = 1/3 - t H w 1 - t H w 2 := by
  have he : H.neighborSet (w 0) = T H w 1 ∪ T H w 5 ∪ R H w 0 := by
    ext x
    change H.Adj (w 0) x ↔ _
    constructor
    · intro hx
      have hother : ∃ i : Fin 6, i ≠ 0 ∧ H.Adj x (w i) := by
        by_contra! h
        have hsub : {i : Fin 6 | H.Adj x (w i)} ⊆ ({0} : Set (Fin 6)) := by
          intro i hi; exact Set.mem_singleton_iff.mpr (by by_contra hne; exact h i hne hi)
        have hl := Set.ncard_le_ncard hsub
        rw [d.two, Set.ncard_singleton] at hl
        omega
      obtain ⟨i,hi,ha⟩ := hother
      fin_cases i
      · exact (hi rfl).elim
      · exact (not_adj_of_cliqueFree_three d.tf hx.symm (d.edge 0) ha).elim
      · exact Or.inl (Or.inl ⟨hx.symm, ha⟩)
      · exact Or.inr ⟨hx.symm, ha⟩
      · exact Or.inl (Or.inr ⟨ha, hx.symm⟩)
      · exact (not_adj_of_cliqueFree_three d.tf ha (d.edge 5) hx.symm).elim
    · rintro ((h|h)|h)
      · exact h.1.symm
      · exact h.2.symm
      · exact h.1.symm
  have h := d.deg 0
  rw [he, mass_union (Set.disjoint_union_left.mpr ⟨d.dTR 1 0, d.dTR 5 0⟩),
    mass_union (d.dTT 1 5 (by decide))] at h
  have ha : mass (T H w 2) = mass (T H w 5) := d.anti 2
  unfold t
  linarith

lemma mR (i : Fin 6) : mass (R H w i) = 1/3 - t H w (i+1) - t H w (i+2) := by
  have h := (d.rotate i).mR0
  rw [Rrot, add_zero, trot, trot] at h
  exact h

lemma total : t H w 0 + t H w 2 + t H w 4 < 2/5 := by
  have ha := ((d.IT 0).join (d.IT 2) (d.TT 0 2 (by decide))).join (d.IT 4)
    ((d.TT 0 4 (by decide)).union_left (d.TT 2 4 (by decide)))
  have h := mass_lt (card_pos w) d.tf d.heavy ha
  rw [mass_union (Set.disjoint_union_left.mpr ⟨d.dTT 0 4 (by decide),d.dTT 2 4 (by decide)⟩),
      mass_union (d.dTT 0 2 (by decide))] at h
  exact h

lemma range_aux (i j : Fin 6) (hne : i ≠ j) (h : ¬(i = j-1 ∨ i = j+1))
    (hi : ¬(i = 0 ∨ i = 0+3)) (hj : ¬(j = 0 ∨ j = 0+3)) :
    t H w i + t H w j + (1/3 - t H w 1 - t H w 2) < 2/5 := by
  have ha := ((d.IT i).join (d.IT j) (d.TT i j h)).join (d.IR 0)
    ((d.TR i 0 hi).union_left (d.TR j 0 hj))
  have hh := mass_lt (card_pos w) d.tf d.heavy ha
  rw [mass_union (Set.disjoint_union_left.mpr ⟨d.dTR i 0,d.dTR j 0⟩),
    mass_union (d.dTT i j hne), d.mR0] at hh
  exact hh

lemma diff (i : Fin 6) :
    t H w (i+1) - t H w (i+2) < 1/15 ∧ t H w (i+2) - t H w (i+1) < 1/15 := by
  have a := (d.rotate i).range_aux 1 4 (by decide) (by decide) (by decide) (by decide)
  have b := (d.rotate i).range_aux 2 5 (by decide) (by decide) (by decide) (by decide)
  have c : t H (rot w i) 1 = t H (rot w i) 4 := (d.rotate i).anti 1
  have e : t H (rot w i) 2 = t H (rot w i) 5 := (d.rotate i).anti 2
  rw [← c] at a
  rw [← e] at b
  simp only [trot] at a b
  constructor <;> linarith

end Cycle
end
end H3Boundary.Large
end

section
-- Orbit
/-! Periodic corner orbit with a per-position error budget. Adapted from
@iskamag, Erdos128.erdos_128.R2.andrasfai_corner_orbit_contra, PR 1798. -/
namespace H3Boundary
open Finset OMA.R_Erdos128_erdos_128_R2
set_option maxHeartbeats 1200000 in
lemma paid_orbit
    {n k eF : ℕ} (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h5e : 5 * eF < n ^ 2)
    (f D : ℤ → ℤ) (good : ℤ → Prop) (first : good 0)
    (move : ∀ t h : ℤ, t < h →
      (∀ x : ℤ, t ≤ x → x < h → f x < t + k) → t + k ≤ f h → good h)
    (hD : ∀ x : ℤ, D (x + n) = D x)
    (hf_per : ∀ x : ℤ, f (x + n) = f x + n)
    (hf_gt : ∀ x : ℤ, x < f x)
    (hf_le : ∀ x : ℤ, f x ≤ x + k - 1)
    (hE_bound : 2 * (∑ i : Fin n, ((i.val : ℤ) + k - f i.val + D i.val)) + (n : ℤ) ≤ 2 * (eF : ℤ))
    (hArc_gt : ∀ t : ℤ, good t → ∀ h_t : ℤ, t < h_t →
      (∀ x : ℤ, t ≤ x → x < h_t → f x < t + k) → t + k ≤ f h_t →
      (n : ℤ) ^ 2 < 50 * ∑ j ∈ Finset.range (h_t - t).toNat, (t + k - f (t + (j : ℤ)) + D (t + (j : ℤ)))) :
    False := by
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by omega
  let g : ℤ → ℤ := fun x => x + k - f x + D x
  have hg_per : ∀ x : ℤ, g (x + n) = g x := by intro x; dsimp only [g]; rw [hf_per,hD]; ring
  have hex_h : ∀ t : ℤ, ∃ j : ℕ, t + k ≤ f (t + (j : ℤ)) := fun t => ⟨k, by have := hf_gt (t + k); omega⟩
  let h : ℤ → ℤ := fun t => t + (Nat.find (hex_h t) : ℤ)
  have hh_spec : ∀ t : ℤ, t + k ≤ f (h t) := fun t => Nat.find_spec (hex_h t)
  have hh_min : ∀ t x : ℤ, t ≤ x → x < h t → f x < t + k := by
    intro t x htx hxh
    have hlt_find : (x - t).toNat < Nat.find (hex_h t) := by dsimp only [h] at hxh; omega
    have hnot := Nat.find_min (hex_h t) hlt_find
    rw [show t + ((x - t).toNat : ℤ) = x by omega] at hnot; omega
  have hh_gt : ∀ t : ℤ, t < h t := by
    intro t
    have h0 : ¬ (t + k ≤ f (t + (0 : ℕ))) := by simp only [Nat.cast_zero, add_zero]; have := hf_le t; omega
    have hpos : 0 < Nat.find (hex_h t) := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ Nat.find_spec (hex_h t)))
    dsimp only [h]; omega
  let iter : ℕ → ℤ := fun j => Nat.iterate h j 0
  have hiter_succ : ∀ j : ℕ, iter (j + 1) = h (iter j) := fun j => Function.iterate_succ_apply' h j 0
  have hgood (j : ℕ) : good (iter j) := by
    cases j with
    | zero => exact first
    | succ j =>
      rw [hiter_succ]
      exact move _ _ (hh_gt _) (hh_min _) (hh_spec _)
  have hiter_mono : ∀ a b : ℕ, a < b → iter a < iter b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rw [hiter_succ]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hh_gt _
      · exact (ih hlt).trans (hh_gt _)
  let modFn : Fin (n + 1) → Fin n := fun j =>
    ⟨(iter j.val % (n : ℤ)).toNat, by
      have := Int.emod_nonneg (iter j.val) (by omega : (n : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (iter j.val) hn_pos_z; omega⟩
  have hnot_inj : ¬ Function.Injective modFn := by
    intro hinj; have hcard := Fintype.card_le_of_injective modFn hinj; simp at hcard
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨j₁, j₂, hmod_eq, hjne⟩ := hnot_inj
  have hex_ab : ∃ a b : ℕ, a < b ∧ iter a % (n : ℤ) = iter b % (n : ℤ) := by
    have heq_m : iter j₁.val % (n : ℤ) = iter j₂.val % (n : ℤ) := by
      have h1 := congrArg Fin.val hmod_eq
      have h2 := Int.emod_nonneg (iter j₁.val) (by omega : (n : ℤ) ≠ 0)
      have h3 := Int.emod_nonneg (iter j₂.val) (by omega : (n : ℤ) ≠ 0)
      dsimp only [modFn] at h1; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · exact ⟨j₁.val, j₂.val, hlt, heq_m⟩
    · exact ⟨j₂.val, j₁.val, hgt, heq_m.symm⟩
  obtain ⟨a, b, hab, hmod_ab⟩ := hex_ab
  set m := b - a
  have hm1 : 1 ≤ m := by omega
  let s : ℕ → ℤ := fun r => iter (a + r)
  have hs_succ : ∀ r : ℕ, s (r + 1) = h (s r) := fun r => by
    dsimp only [s]; rw [show a + (r + 1) = (a + r) + 1 by omega, hiter_succ]
  have hs_diff_pos : ∀ r : ℕ, 1 ≤ s (r + 1) - s r := fun r => by rw [hs_succ]; have := hh_gt (s r); omega
  have hdvd_sm : (n : ℤ) ∣ (s m - s 0) := by
    have hsm : s m = iter b := by dsimp only [s]; congr 1; omega
    have hs0 : s 0 = iter a := by simp [s]
    rw [hsm, hs0]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_ab, sub_self, Int.zero_emod])
  obtain ⟨p, hp_eq⟩ := hdvd_sm
  have hp_pos : (1 : ℤ) ≤ p := by
    have hsm_gt : s 0 < s m := by
      have h1 : s m = iter b := by dsimp only [s]; congr 1; omega
      have h2 : s 0 = iter a := by simp [s]
      rw [h1, h2]; exact hiter_mono a b hab
    nlinarith only [hp_eq, hsm_gt, hn_pos_z]
  let Δ : Fin m → ℤ := fun r => s (r.val + 1) - s r.val
  have hΔ_sum : ∑ r : Fin m, Δ r = p * (n : ℤ) := by
    have htele : ∀ l : ℕ, ∑ r ∈ Finset.range l, (s (r + 1) - s r) = s l - s 0 := by
      intro l; induction l with | zero => simp | succ l ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun r => s (r + 1) - s r), htele m, hp_eq]; ring
  let eA : Fin m → ℤ := fun r =>
    ∑ j ∈ Finset.range (Δ r).toNat, (s r.val + k - f (s r.val + (j : ℤ)) + D (s r.val + (j : ℤ)))
  have heA_gt : ∀ r : Fin m, (n : ℤ) ^ 2 < 50 * eA r := by
    intro r
    have hΔ_eq : h (s r.val) - s r.val = Δ r := by dsimp only [Δ]; rw [hs_succ]
    have h1 := hArc_gt (s r.val) (hgood (a+r.val)) (h (s r.val)) (hh_gt _) (hh_min _) (hh_spec _)
    rwa [hΔ_eq] at h1
  have htele_eA : 2 * (∑ r : Fin m, eA r) =
      p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hper_r : ∀ r : Fin m, 2 * eA r =
        2 * (∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ))) - (Δ r) * (Δ r - 1) := by
      intro r
      dsimp only [eA]
      have hsplit : ∀ j ∈ Finset.range (Δ r).toNat,
          s r.val + k - f (s r.val + (j : ℤ)) + D (s r.val + (j : ℤ)) = g (s r.val + (j : ℤ)) - (j : ℤ) := fun _ _ => by dsimp only [g]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, mul_sub]
      congr 1
      have hsum_j : 2 * ∑ j ∈ Finset.range (Δ r).toNat, (j : ℤ) =
          ((Δ r).toNat : ℤ) * (((Δ r).toNat : ℤ) - 1) := by
        have hnat : 2 * ∑ j ∈ Finset.range (Δ r).toNat, j = (Δ r).toNat * ((Δ r).toNat - 1) := by
          have := Finset.sum_range_id (Δ r).toNat
          have hmul := congrArg (2 * ·) this
          have hdiv : 2 * ((Δ r).toNat * ((Δ r).toNat - 1) / 2) = (Δ r).toNat * ((Δ r).toNat - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
          linarith only [hmul, hdiv]
        have hcast : ((2 * ∑ j ∈ Finset.range (Δ r).toNat, j : ℕ) : ℤ) =
            (((Δ r).toNat * ((Δ r).toNat - 1) : ℕ) : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hcast
        have hposΔ := hs_diff_pos r.val
        have hsub1 : (((Δ r).toNat - 1 : ℕ) : ℤ) = ((Δ r).toNat : ℤ) - 1 := by dsimp only [Δ]; omega
        rw [hsub1] at hcast; exact hcast
      have hposΔ := hs_diff_pos r.val
      have htoNat : ((Δ r).toNat : ℤ) = Δ r := by dsimp only [Δ]; omega
      rw [hsum_j, htoNat]
    have hsum_r : 2 * ∑ r : Fin m, eA r =
        2 * (∑ r : Fin m, ∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ))) -
        ∑ r : Fin m, (Δ r) * (Δ r - 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun r _ => hper_r r), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcont : ∑ r : Fin m, ∑ j ∈ Finset.range (Δ r).toNat, g (s r.val + (j : ℤ)) =
        ∑ x ∈ Finset.range (p.toNat * n), g (s 0 + (x : ℤ)) := by
      have hgen : ∀ l : ℕ, l ≤ m →
          ∑ r ∈ Finset.range l, ∑ j ∈ Finset.range (s (r + 1) - s r).toNat, g (s r + (j : ℤ)) =
          ∑ x ∈ Finset.range (s l - s 0).toNat, g (s 0 + (x : ℤ)) := by
        intro l _; induction l with
        | zero => simp
        | succ l ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hpos_l : 0 ≤ s l - s 0 := by
            clear ih; induction l with | zero => simp | succ l' ih' => have := hs_diff_pos l'; omega
          have hpos_step := hs_diff_pos l
          have hadd_len : (s (l + 1) - s 0).toNat = (s l - s 0).toNat + (s (l + 1) - s l).toNat := by omega
          rw [hadd_len, Finset.sum_range_add]; congr 1
          apply Finset.sum_congr rfl; intro j _; congr 1; omega
      have h1 := hgen m (le_refl m)
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ Finset.range (s (r + 1) - s r).toNat, g (s r + (j : ℤ)))] at h1
      have hlen_pm : (s m - s 0).toNat = p.toNat * n := by
        rw [hp_eq]
        have heq : (n : ℤ) * p = ((p.toNat * n : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
        rw [heq, Int.toNat_natCast]
      rw [hlen_pm] at h1; exact h1
    have hper_block : ∀ q : ℕ, ∑ x ∈ Finset.range (q * n), g (s 0 + (x : ℤ)) =
        (q : ℤ) * ∑ i : Fin n, g i.val := by
      intro q
      have h1block : ∀ y : ℤ, ∑ x ∈ Finset.range n, g (y + (x : ℤ)) = ∑ i : Fin n, g i.val := by
        intro y
        have hstep : ∀ x : ℕ, g (y + (x : ℤ)) = g ((y + (x : ℤ)) % (n : ℤ)) := by
          intro x
          have hdiv := Int.mul_ediv_add_emod (y + (x : ℤ)) (n : ℤ)
          have hg_mul : ∀ t c : ℤ, g (t + c * (n : ℤ)) = g t := by
            intro t c
            induction c using Int.induction_on with
            | zero => simp
            | succ c ih => rw [show t + (↑c + 1) * (n : ℤ) = (t + ↑c * (n : ℤ)) + n by ring, hg_per, ih]
            | pred c ih =>
              have hback : g (t + (-(↑c : ℤ) - 1) * (n : ℤ)) = g ((t + (-(↑c : ℤ) - 1) * (n : ℤ)) + n) := (hg_per _).symm
              rw [hback, show t + (-(↑c : ℤ) - 1) * (n : ℤ) + n = t + (-(↑c : ℤ)) * (n : ℤ) by ring]; exact ih
          have heq : y + (x : ℤ) = (y + (x : ℤ)) % (n : ℤ) + ((y + (x : ℤ)) / (n : ℤ)) * (n : ℤ) := by linarith
          conv_lhs => rw [heq]; exact hg_mul _ _
        rw [← Fin.sum_univ_eq_sum_range (fun x => g (y + (x : ℤ)))]
        let sh : Fin n ≃ Fin n :=
          { toFun := fun x => ⟨((y + (x.val : ℤ)) % (n : ℤ)).toNat, by
              have := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos (y + x.val) hn_pos_z; omega⟩
            invFun := fun z => ⟨(((z.val : ℤ) - y) % (n : ℤ)).toNat, by
              have := Int.emod_nonneg ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos ((z.val : ℤ) - y) hn_pos_z; omega⟩
            left_inv := fun x => Fin.ext (by
              dsimp only
              have hx := x.isLt
              have h1 := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0)
              have h3 : ((((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) - y) % (n : ℤ) = (x.val : ℤ) := by
                rw [show (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ) = (y + (x.val : ℤ)) % (n : ℤ) by omega,
                  Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
              rw [h3, Int.toNat_natCast])
            right_inv := fun z => Fin.ext (by
              dsimp only
              have hz := z.isLt
              have h1 := Int.emod_nonneg ((z.val : ℤ) - y) (by omega : (n : ℤ) ≠ 0)
              have h3 : (y + ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ)) % (n : ℤ) = (z.val : ℤ) := by
                rw [show ((((z.val : ℤ) - y) % (n : ℤ)).toNat : ℤ) = ((z.val : ℤ) - y) % (n : ℤ) by omega,
                  Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
              rw [h3, Int.toNat_natCast]) }
        refine Fintype.sum_equiv sh _ _ (fun x => ?_)
        rw [hstep x.val]; congr 1
        show (y + (x.val : ℤ)) % (n : ℤ) = (((y + (x.val : ℤ)) % (n : ℤ)).toNat : ℤ)
        have := Int.emod_nonneg (y + x.val) (by omega : (n : ℤ) ≠ 0); omega
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have htail : ∑ x ∈ Finset.range n, g (s 0 + ((q * n + x : ℕ) : ℤ)) = ∑ i : Fin n, g i.val := by
          have : ∀ x : ℕ, s 0 + ((q * n + x : ℕ) : ℤ) = (s 0 + (q * n : ℕ)) + (x : ℤ) := fun _ => by push_cast; ring
          simp_rw [this]; exact h1block _
        rw [htail]; push_cast; ring
    rw [hsum_r, hcont, hper_block p.toNat]
    have hp_toNat : (p.toNat : ℤ) = p := by omega
    rw [hp_toNat]
    have hΔ_expand : ∑ r : Fin m, (Δ r) * (Δ r - 1) = (∑ r : Fin m, (Δ r) ^ 2) - p * (n : ℤ) := by
      have h1 : ∀ r : Fin m, (Δ r) * (Δ r - 1) = (Δ r) ^ 2 - Δ r := fun _ => by ring
      simp_rw [h1]; rw [Finset.sum_sub_distrib, hΔ_sum]
    rw [hΔ_expand]; ring
  set S_eA : ℤ := ∑ r : Fin m, eA r
  set eFz : ℤ := (eF : ℤ)
  have h1 : 2 * S_eA ≤ 2 * p * eFz - ∑ r : Fin m, (Δ r) ^ 2 := by
    have hmul : p * (2 * (∑ i : Fin n, g i.val) + (n : ℤ)) ≤ p * (2 * eFz) :=
      mul_le_mul_of_nonneg_left hE_bound (by omega)
    dsimp only [S_eA]; linarith only [htele_eA, hmul]
  have hcs : (p * (n : ℤ)) ^ 2 ≤ (m : ℤ) * ∑ r : Fin m, (Δ r) ^ 2 := by
    rw [← hΔ_sum]; exact sq_sum_le_card_mul_sum_sq_int Δ
  have h2 : 2 * (m : ℤ) * S_eA ≤ 2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg m)
    linarith only [hmul, hcs]
  have h3 : 2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA ≤ (m : ℤ) ^ 2 * eFz ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℤ))
    have hsq : (m : ℤ) ^ 2 * eFz ^ 2 - (n : ℤ) ^ 2 * (2 * (m : ℤ) * p * eFz - (p * (n : ℤ)) ^ 2) =
        (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := by ring
    have hsq0 : (0 : ℤ) ≤ (p * (n : ℤ) ^ 2 - (m : ℤ) * eFz) ^ 2 := sq_nonneg _
    linarith only [hmul, hsq, hsq0]
  have h4 : 50 * (n : ℤ) ^ 2 * S_eA < (m : ℤ) * (n : ℤ) ^ 4 := by
    have h5e_z : 5 * eFz < (n : ℤ) ^ 2 := by dsimp only [eFz]; exact_mod_cast h5e
    have heF_nn : (0 : ℤ) ≤ eFz := Int.natCast_nonneg _
    have h5e_sq : (5 * eFz) ^ 2 < ((n : ℤ) ^ 2) ^ 2 := by nlinarith only [h5e_z, heF_nn]
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hmul50 : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) < (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by
      have hL : (m : ℤ) * (50 * (n : ℤ) ^ 2 * S_eA) = 25 * (2 * (m : ℤ) * (n : ℤ) ^ 2 * S_eA) := by ring
      have hR : 25 * ((m : ℤ) ^ 2 * eFz ^ 2) = (m : ℤ) ^ 2 * (5 * eFz) ^ 2 := by ring
      have hm2 : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos hm_pos
      have hlt := mul_lt_mul_of_pos_left h5e_sq hm2
      have hR2 : (m : ℤ) ^ 2 * ((n : ℤ) ^ 2) ^ 2 = (m : ℤ) * ((m : ℤ) * (n : ℤ) ^ 4) := by ring
      linarith only [h3, hL, hR, hlt, hR2]
    exact lt_of_mul_lt_mul_left hmul50 hm_pos.le
  have hsum_gt : (m : ℤ) * (n : ℤ) ^ 2 < 50 * S_eA := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun r _ => heA_gt r)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hlt
    exact hlt
  have hcontra : (m : ℤ) * (n : ℤ) ^ 4 < 50 * (n : ℤ) ^ 2 * S_eA := by
    have hn2_pos : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_pos hn_pos_z
    have hmul := mul_lt_mul_of_pos_left hsum_gt hn2_pos
    have hL : (n : ℤ) ^ 2 * ((m : ℤ) * (n : ℤ) ^ 2) = (m : ℤ) * (n : ℤ) ^ 4 := by ring
    have hR : (n : ℤ) ^ 2 * (50 * S_eA) = 50 * (n : ℤ) ^ 2 * S_eA := by ring
    linarith only [hmul, hL, hR]
  linarith only [h4, hcontra]



lemma small_payment (a b c n : ℝ) (h0 : 0 ≤ a+b+c) (h : 5*(a+b+c) < n) :
    15*(a*b+b*c+c*a) ≤ n*(a+b+c) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h.le),sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

lemma large_sum (s : ℝ) (lo : 2/15 ≤ s) (hi : s ≤ 1/6) :
    s^2/2 + (1/6-s)/3 ≤ 1/50 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

lemma large_pair (h x y : ℝ) (lo : 1/10 ≤ h) (hi : h ≤ 7/50)
    (hx : 0 ≤ x) (xu : x ≤ h) (xl : h-7/75 ≤ x) (yl : h-7/75 ≤ y) :
    (h-x)*(1/6-x)+x*(1/6-y)+(2/3)*(h-x)*x ≤ 1/50 := by
  let l := h-7/75
  have hl : 0 ≤ l := by unfold l; linarith
  have h1 : 0 ≤ x*(y-l) := mul_nonneg hx (by unfold l; linarith)
  have h2 : 0 ≤ (x-l)*(2*l+h-x) := mul_nonneg (by unfold l; linarith) (by linarith)
  have h3 : h/6-1/50 ≤ l*l+7*l/225 := by
    dsimp [l]
    nlinarith [sq_nonneg (h-7/50)]
  dsimp only [l] at h1 h2 h3
  linarith only [h1,h2,h3]

end H3Boundary
end

section
-- LargeBig
/-! Exclude the case where all three pairs have mass greater than 6/25. -/
namespace H3Boundary.Large
open SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] {H : SimpleGraph V} {w : Fin 6 → V}

lemma no_big_blocks {A B C : Set V} (hh : Heavy H)
    (ha : Avoid H A A) (hb : Avoid H B B) (hc : Avoid H C C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    {h : ℝ} (hA : mass A = 1/2 - h) (lo : 1/10 ≤ h) (hi : h ≤ 7/50)
    (hB : mass B ≤ 7/75) (hC : mass C ≤ 7/75) (hroom : h ≤ mass B + mass C)
    (ab : cross H A B ≤ mass B * (1/6 - (h - mass B)))
    (ac : cross H A C ≤ mass C * (1/6 - (h - mass C)))
    (bc : cross H B C ≤ 2/3 * mass B * mass C) : False := by
  let x := h - mass B
  let y := h - mass C
  let q := x / mass C
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hxh : x ≤ h := sub_le_self _ (mass_nonneg _)
  have hxl : h - 7/75 ≤ x := by dsimp [x]; linarith
  have hyl : h - 7/75 ≤ y := by dsimp [y]; linarith
  have pos : 0 < mass C := by linarith
  have hq : 0 ≤ q := div_nonneg hx pos.le
  have hq' : q ≤ 1 := (div_le_one pos).mpr (by dsimp [x]; linarith)
  have he : q * mass C = x := div_mul_cancel₀ _ pos.ne'
  have he' : mass B = h - x := by dsimp [x]; ring
  have hs : mass A + 1 * mass B + q * mass C = 1/2 := by rw [he,hA,he']; ring
  have bad := heavy_three hh ha hb hc hab hac hbc zero_le_one le_rfl hq hq' hs
  have h1 := mul_le_mul_of_nonneg_left ac hq
  rw [← mul_assoc, he] at h1
  have h2 := mul_le_mul_of_nonneg_left bc hq
  rw [mul_left_comm q, he] at h2
  have ok := large_pair h x y lo hi hx hxh hxl hyl
  rw [← he'] at ok
  dsimp only [x,y] at ok h1 h2
  linarith only [bad, ab, h1, h2, ok]

def J (H : SimpleGraph V) (w : Fin 6 → V) := T H w 0 ∪ T H w 2 ∪ T H w 4

namespace Cycle
variable (d : Cycle H w)
include d

lemma indJ : Avoid H (J H w) (J H w) :=
  ((d.IT 0).join (d.IT 2) (d.TT 0 2 (by decide))).join (d.IT 4)
    ((d.TT 0 4 (by decide)).union_left (d.TT 2 4 (by decide)))

lemma dJR (i : Fin 6) : Disjoint (J H w) (R H w i) :=
  Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨d.dTR 0 i, d.dTR 2 i⟩,d.dTR 4 i⟩

lemma massJ : mass (J H w) = t H w 0 + t H w 2 + t H w 4 := by
  rw [J, mass_union (Set.disjoint_union_left.mpr ⟨d.dTT 0 4 (by decide),d.dTT 2 4 (by decide)⟩),
      mass_union (d.dTT 0 2 (by decide))]
  rfl

lemma mRJ (i : Fin 6) (hi : i = 0 ∨ i = 2 ∨ i = 4) :
    mass (R H w i) = 1/3 - mass (J H w) + t H w i := by
  rw [d.massJ]
  have h0 : t H w 0 = t H w 3 := d.anti 0
  have h1 : t H w 1 = t H w 4 := d.anti 1
  have h2 : t H w 2 = t H w 5 := d.anti 2
  rcases hi with rfl|rfl|rfl
  · linarith [d.mR0]
  · have h : mass (R H w 2) = 1/3 - t H w 3 - t H w 4 := d.mR 2
    linarith
  · have h : mass (R H w 4) = 1/3 - t H w 5 - t H w 0 := d.mR 4
    linarith

lemma jrCost (i : Fin 6) (hi : i = 0 ∨ i = 2 ∨ i = 4) :
    cross H (J H w) (R H w i) ≤ mass (R H w i) *
      (1/6 - ((1/2 - mass (J H w)) - mass (R H w i))) := by
  have he : 1/6 - ((1/2 - mass (J H w)) - mass (R H w i)) = t H w i :=
    by linarith [d.mRJ i hi]
  rw [he, J, cross_union H (Set.disjoint_union_left.mpr
    ⟨d.dTT 0 4 (by decide),d.dTT 2 4 (by decide)⟩), cross_union H (d.dTT 0 2 (by decide))]
  have a := cross_le H (T H w i) (R H w i)
  rw [mul_comm] at a
  unfold t
  rcases hi with rfl|rfl|rfl
  · rw [(d.TR 2 0 (by decide)).zero, (d.TR 4 0 (by decide)).zero]; simpa
  · rw [(d.TR 0 2 (by decide)).zero, (d.TR 4 2 (by decide)).zero]; simpa
  · rw [(d.TR 0 4 (by decide)).zero, (d.TR 2 4 (by decide)).zero]; simpa

set_option maxHeartbeats 600000 in
lemma no_big (a : 6/25 < t H w 2 + t H w 4) (b : 6/25 < t H w 0 + t H w 4)
    (c : 6/25 < t H w 0 + t H w 2) : False := by
  have hl : 1/10 ≤ 1/2 - mass (J H w) := by rw [d.massJ]; linarith [d.total]
  have hu : 1/2 - mass (J H w) ≤ 7/50 := by rw [d.massJ]; linarith
  have e0 := d.mRJ 0 (by decide)
  have e2 := d.mRJ 2 (by decide)
  have e4 := d.mRJ 4 (by decide)
  have ej := d.massJ
  have h0 : mass (R H w 0) ≤ 7/75 := by linarith
  have h2 : mass (R H w 2) ≤ 7/75 := by linarith
  have h4 : mass (R H w 4) ≤ 7/75 := by linarith
  have p0 : 0 < mass (R H w 0) := by linarith
  have p2 : 0 < mass (R H w 2) := by linarith
  have p4 : 0 < mass (R H w 4) := by linarith
  have bad : ∀ i j : Fin 6, (i = 0 ∨ i = 2 ∨ i = 4) → (j = 0 ∨ j = 2 ∨ j = 4) →
      ¬(i = j ∨ i = j+3) → mass (R H w i) ≤ 7/75 → mass (R H w j) ≤ 7/75 →
      1/2 - mass (J H w) ≤ mass (R H w i) + mass (R H w j) →
      cross H (R H w i) (R H w j) ≤ 2/3 * mass (R H w i) * mass (R H w j) → False := by
    intro i j hi hj hne hi' hj' room cost
    exact no_big_blocks d.heavy d.indJ (d.IR i) (d.IR j) (d.dJR i) (d.dJR j) (d.dRR i j hne)
      (by ring) hl hu hi' hj' room (d.jrCost i hi) (d.jrCost j hj) cost
  rcases sparse_pair d.tf p0 p2 p4 with h|h|h
  · exact bad 0 2 (by decide) (by decide) (by decide) h0 h2 (by linarith) h
  · exact bad 0 4 (by decide) (by decide) (by decide) h0 h4 (by linarith) h
  · exact bad 2 4 (by decide) (by decide) (by decide) h2 h4 (by linarith) h

end Cycle
end
end H3Boundary.Large
end

section
-- LargeMiddle
/-! Exclude all pairs of normalized twin masses in [2/15, 6/25]. -/
namespace H3Boundary.Large
open SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] {H : SimpleGraph V} {w : Fin 6 → V}

lemma cross_union_right (H : SimpleGraph V) {A B : Set V} (h : Disjoint A B) (C : Set V) :
    cross H C (A ∪ B) = cross H C A + cross H C B := by
  rw [cross_comm, cross_union H h, cross_comm H A C, cross_comm H B C]

lemma no_medium_blocks {A B C : Set V} (hh : Heavy H)
    (ha : Avoid H A A) (hb : Avoid H B B) (hc : Avoid H C C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hA : mass A = 1/3)
    (lo : 2/15 ≤ mass B) (hi : mass B ≤ 6/25)
    (hC : 1/6 - mass B ≤ mass C)
    (ab : cross H A B ≤ (mass B)^2/2)
    (acbc : cross H A C + cross H B C ≤ mass C / 3) : False := by
  by_cases hg : 1/6 ≤ mass B
  · let p := (1/6) / mass B
    have pos : 0 < mass B := by linarith
    have hp : 0 ≤ p := by unfold p; positivity
    have hp' : p ≤ 1 := (div_le_one pos).mpr hg
    have he : p * mass B = 1/6 := div_mul_cancel₀ _ pos.ne'
    have hs : mass A + p * mass B + 0 * mass C = 1/2 := by rw [he, hA]; norm_num
    have h := heavy_three hh ha hb hc hab hac hbc hp hp' le_rfl zero_le_one hs
    have h2 : p * mass B * mass B = (1/6) * mass B := by rw [he]
    linarith only [h, mul_le_mul_of_nonneg_left ab hp, hi, h2]
  · let q := (1/6 - mass B) / mass C
    have pos : 0 < mass C := by linarith
    have hq : 0 ≤ q := div_nonneg (by linarith) pos.le
    have hq' : q ≤ 1 := (div_le_one pos).mpr hC
    have he : q * mass C = 1/6 - mass B := div_mul_cancel₀ _ pos.ne'
    have hs : mass A + 1 * mass B + q * mass C = 1/2 := by rw [he,hA]; ring
    have h := heavy_three hh ha hb hc hab hac hbc zero_le_one le_rfl hq hq' hs
    have h2 := large_sum (mass B) lo (by linarith)
    linarith only [h, h2, he, ab, mul_le_mul_of_nonneg_left acbc hq]

/-- Neighbourhood of vertex 0. -/
def P (H : SimpleGraph V) (w : Fin 6 → V) := T H w 1 ∪ T H w 5 ∪ R H w 0
/-- Additional twins on the opposite side. -/
def Q (H : SimpleGraph V) (w : Fin 6 → V) := T H w 2 ∪ T H w 4

namespace Cycle
variable (d : Cycle H w)
include d

lemma massP : mass (P H w) = 1/3 := by
  rw [P, mass_union (Set.disjoint_union_left.mpr ⟨d.dTR 1 0, d.dTR 5 0⟩),
    mass_union (d.dTT 1 5 (by decide)), d.mR0]
  have h : t H w 2 = t H w 5 := d.anti 2
  unfold t at *
  linarith

lemma massQ : mass (Q H w) = t H w 2 + t H w 4 := mass_union (d.dTT 2 4 (by decide))

lemma indP : Avoid H (P H w) (P H w) :=
  ((d.IT 1).join (d.IT 5) (d.TT 1 5 (by decide))).join (d.IR 0)
    ((d.TR 1 0 (by decide)).union_left (d.TR 5 0 (by decide)))

lemma indQ : Avoid H (Q H w) (Q H w) :=
  (d.IT 2).join (d.IT 4) (d.TT 2 4 (by decide))

lemma dPQ : Disjoint (P H w) (Q H w) := by
  simp only [P,Q, Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨⟨d.dTT 1 2 (by decide),d.dTT 5 2 (by decide)⟩,(d.dTR 2 0).symm⟩,
    ⟨⟨d.dTT 1 4 (by decide),d.dTT 5 4 (by decide)⟩,(d.dTR 4 0).symm⟩⟩

lemma pqCost : cross H (P H w) (Q H w) ≤ (mass (Q H w))^2/2 := by
  rw [d.massQ, P, Q, cross_union H (Set.disjoint_union_left.mpr ⟨d.dTR 1 0, d.dTR 5 0⟩),
    cross_union H (d.dTT 1 5 (by decide)),
    ((d.TR 2 0 (by decide)).union_left (d.TR 4 0 (by decide))).symm.zero,
    cross_union_right H (d.dTT 2 4 (by decide)),
    cross_union_right H (d.dTT 2 4 (by decide)), (d.TT 1 4 (by decide)).zero,
    (d.TT 5 2 (by decide)).zero]
  have h1 : mass (T H w 1) = mass (T H w 4) := d.anti 1
  have h2 : mass (T H w 2) = mass (T H w 5) := d.anti 2
  have a := cross_le H (T H w 1) (T H w 2)
  have b := cross_le H (T H w 5) (T H w 4)
  rw [h1] at a
  rw [← h2] at b
  unfold t
  linarith only [a,b,sq_nonneg (mass (T H w 2) - mass (T H w 4))]

lemma fillerCost (i : Fin 6) (hi : i = 2 ∨ i = 4)
    (h : 2 * t H w i ≤ t H w 2 + t H w 4) :
    cross H (P H w) (R H w i) + cross H (Q H w) (R H w i) ≤ mass (R H w i)/3 := by
  rw [P, Q, cross_union H (Set.disjoint_union_left.mpr ⟨d.dTR 1 0,d.dTR 5 0⟩),
    cross_union H (d.dTT 1 5 (by decide)), cross_union H (d.dTT 2 4 (by decide))]
  have a := cross_le H (R H w 0) (R H w i)
  rw [d.mR0] at a
  have h1 : t H w 1 = t H w 4 := d.anti 1
  have h2 : t H w 2 = t H w 5 := d.anti 2
  have he := mul_le_mul_of_nonneg_right h (mass_nonneg (R H w i))
  rw [h1] at a
  unfold t at a he h1 h2
  rcases hi with rfl|rfl
  · rw [(d.TR 1 2 (by decide)).zero, (d.TR 4 2 (by decide)).zero]
    have b := cross_le H (T H w 5) (R H w 2)
    rw [← h2] at b
    linarith only [a,b,he,cross_le H (T H w 2) (R H w 2)]
  · rw [(d.TR 5 4 (by decide)).zero, (d.TR 2 4 (by decide)).zero]
    have b := cross_le H (T H w 1) (R H w 4)
    rw [h1] at b
    linarith only [a,b,he,cross_le H (T H w 4) (R H w 4)]

lemma fillerSize (i : Fin 6) (hi : i = 2 ∨ i = 4) :
    1/6 - mass (Q H w) ≤ mass (R H w i) := by
  rw [d.massQ]
  have h0 : t H w 0 = t H w 3 := d.anti 0
  have h1 : t H w 1 = t H w 4 := d.anti 1
  have h2 : t H w 2 = t H w 5 := d.anti 2
  rcases hi with rfl|rfl
  · have h : mass (R H w 2) = 1/3 - t H w 3 - t H w 4 := d.mR 2
    have e : t H w 3 - t H w 2 < 1/15 := (d.diff 1).2
    linarith
  · have h : mass (R H w 4) = 1/3 - t H w 5 - t H w 0 := d.mR 4
    have e : t H w 0 - t H w 1 < 1/15 := (d.diff 5).1
    linarith

/-- The smaller twin side supplies an independent residual block with enough
room to top up the half even when the three twin masses sum to less than 1/6. -/
lemma no_medium (lo : 2/15 ≤ t H w 2 + t H w 4) (hi : t H w 2 + t H w 4 ≤ 6/25) :
    False := by
  obtain ⟨i, h, hm⟩ : ∃ i : Fin 6, (i = 2 ∨ i = 4) ∧
      2 * t H w i ≤ t H w 2 + t H w 4 := by
    rcases le_total (t H w 2) (t H w 4) with he|he
    · exact ⟨2, Or.inl rfl, by linarith⟩
    · exact ⟨4, Or.inr rfl, by linarith⟩
  have h0 : ¬(0 = i ∨ 0 = i+3) := by rcases h with rfl|rfl <;> decide
  have dp : Disjoint (P H w) (R H w i) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨d.dTR 1 i, d.dTR 5 i⟩, d.dRR 0 i h0⟩
  have dq : Disjoint (Q H w) (R H w i) :=
    Set.disjoint_union_left.mpr ⟨d.dTR 2 i,d.dTR 4 i⟩
  rw [← d.massQ] at lo hi
  exact no_medium_blocks d.heavy d.indP d.indQ (d.IR i) d.dPQ dp dq
    d.massP lo hi (d.fillerSize i h) d.pqCost (d.fillerCost i h hm)

end Cycle
end
end H3Boundary.Large
end

section
-- Large
/-! Strict adjacent-pair bound for cycle twins in a putative heavy-halves graph. -/
namespace H3Boundary
open SimpleGraph
variable {V : Type} [Fintype V] {H : SimpleGraph V} {w : Fin 6 → V}

namespace Large.Cycle

lemma small0 (d : Cycle H w) : t H w 0 + t H w 1 < 2/15 := by
  by_contra! h
  have h0 : t H w 0 = t H w 3 := d.anti 0
  have h1 : t H w 1 = t H w 4 := d.anti 1
  have b : 6/25 < t H w 0 + t H w 4 := by
    have bad : 2/15 ≤ t H w 4 + t H w 0 → t H w 4 + t H w 0 ≤ 6/25 → False := by
      have z := (d.rotate 2).no_medium
      simp only [trot] at z
      exact z
    exact lt_of_not_ge fun e => bad (by linarith) (by linarith)
  have a : 6/25 < t H w 2 + t H w 4 := by
    have e : t H w 3 - t H w 2 < 1/15 := (d.diff 1).2
    exact lt_of_not_ge (d.no_medium (by linarith))
  have c : 6/25 < t H w 0 + t H w 2 := by
    have e : t H w 1 - t H w 2 < 1/15 := (d.diff 0).1
    have bad : 2/15 ≤ t H w 0 + t H w 2 → t H w 0 + t H w 2 ≤ 6/25 → False := by
      have z := (d.rotate 4).no_medium
      simp only [trot] at z
      exact z
    exact lt_of_not_ge (bad (by linarith))
  exact d.no_big a b c

lemma small (d : Cycle H w) (i : Fin 6) :
    15 * ((T H w i).ncard + (T H w (i+1)).ncard) < 2 * Fintype.card V := by
  have h := (d.rotate i).small0
  rw [trot, add_zero, trot] at h
  unfold t mass at h
  rw [← add_div, div_lt_iff₀ (card_pos w)] at h
  have h' : 15 * (((T H w i).ncard : ℝ) + (T H w (i+1)).ncard) < 2 * Fintype.card V :=
    by linarith
  exact_mod_cast h'

lemma small_total (d : Cycle H w) (i : Fin 6) :
    5 * ((T H w i).ncard + (T H w (i+1)).ncard + (T H w (i+2)).ncard) <
      Fintype.card V := by
  have h0 := (d.rotate i).small0
  have h1 := (d.rotate (i+1)).small0
  have h2 := (d.rotate (i+2)).small0
  have e1 : i+1+1 = i+2 := by fin_cases i <;> decide
  have e2 : i+2+1 = i+3 := by fin_cases i <;> decide
  simp only [trot, add_zero, e1, e2, ← d.anti i] at h0 h1 h2
  have h : t H w i + t H w (i+1) + t H w (i+2) < 1/5 := by linarith
  unfold t mass at h
  rw [← add_div, ← add_div, div_lt_iff₀ (card_pos w)] at h
  have h' : 5 * (((T H w i).ncard : ℝ) + (T H w (i+1)).ncard + (T H w (i+2)).ncard) <
      Fintype.card V := by linarith
  exact_mod_cast h'

lemma payment (d : Cycle H w) (i : Fin 6) :
    let a := (T H w i).ncard
    let b := (T H w (i+1)).ncard
    let c := (T H w (i+2)).ncard
    15 * (a*b + b*c + c*a) ≤ Fintype.card V * (a+b+c) := by
  intro a b c
  have h : 5 * ((a : ℝ) + b + c) < Fintype.card V := by exact_mod_cast d.small_total i
  exact_mod_cast small_payment a b c (Fintype.card V) (by positivity) h

end Large.Cycle

/-- A saturated properly three-coloured graph at minimum degree ≥ n/3
with all floor-halves heavy can have no adjacent pair of twin blocks of
total size ≥ 2n/15 on a directed six-cycle. -/
theorem large_component_bound (H : SimpleGraph V) (c : H.Coloring (Fin 3)) (w : Fin 6 → V)
    (ht : H.CliqueFree 3)
    (hmax : ∀ u v, c u ≠ c v → ¬ H.Adj u v → ∃ z, H.Adj u z ∧ H.Adj v z)
    (hcol : ∀ i, c (w i) = Fin.ofNat 3 i.val)
    (he : ∀ i, H.Adj (w i) (w (i+1)))
    (hge : ∀ v, Fintype.card V ≤ 3 * (H.neighborSet v).ncard)
    (hh : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    ∀ i : Fin 6, 15 * ({x : V | H.Adj x (w (i-1)) ∧ H.Adj x (w (i+1))}.ncard +
      {x : V | H.Adj x (w ((i+1)-1)) ∧ H.Adj x (w ((i+1)+1))}.ncard) < 2 * Fintype.card V :=
  (Large.of_c6 c ht hmax hcol he hge hh).small

end H3Boundary
end

section
-- Relate
/-!
# Same-colour order at the triangle-free third-degree boundary

Edges point from colour `i` to `i+1`. For vertices of a fixed colour, out-neighbourhood
inclusion is exactly reverse in-neighbourhood inclusion. Incomparability yields a
directed six-cycle, so the exact-third rigidity lemma controls the two vertices.
-/

namespace H3Boundary

open SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1

variable {V : Type}

def outS (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (x : V) : Set V :=
  {y | c y = c x + 1 ∧ G.Adj x y}

def inS (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (x : V) : Set V :=
  {y | c y = c x - 1 ∧ G.Adj x y}

variable {G : SimpleGraph V} {c : G.Coloring (Fin 3)} {x y : V}

private lemma col_cases : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a - 1 := by decide
private lemma plus_ne : ∀ a : Fin 3, a ≠ a + 1 := by decide
private lemma minus_ne : ∀ a : Fin 3, a ≠ a - 1 := by decide
private lemma plus_ne_minus : ∀ a : Fin 3, a + 1 ≠ a - 1 := by decide

lemma neighborSet_split (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (x : V) :
    G.neighborSet x = outS G c x ∪ inS G c x := by
  ext u
  constructor
  · intro hu
    rcases col_cases _ _ (c.valid ((G.mem_neighborSet x u).mp hu)) with h | h
    · exact Or.inl ⟨h, hu⟩
    · exact Or.inr ⟨h, hu⟩
  · rintro (h | h) <;> exact h.2

lemma degree_split [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (x : V) :
    (G.neighborSet x).ncard = (outS G c x).ncard + (inS G c x).ncard := by
  rw [neighborSet_split G c x]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun _ ha hb =>
    plus_ne_minus _ (ha.1.symm.trans hb.1))

section Ordered

variable (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)

include hmax in
/-- A failed inclusion produces a directed path of length three. -/
lemma path_of_outS_not_subset (hc : c x = c y) (hn : ¬ outS G c x ⊆ outS G c y) :
    ∃ a b, a ∈ outS G c x ∧ G.Adj a b ∧ b ∈ inS G c y := by
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp hn
  have hca : c a = c y + 1 := ha.1.trans (congrArg (· + 1) hc)
  obtain ⟨b, hyb, hab⟩ := hmax y a (by rw [hca]; exact plus_ne _)
    (fun h => ha' ⟨hca, h⟩)
  refine ⟨a, b, ha, hab, ?_, hyb⟩
  exact fin3_third (plus_ne _) (minus_ne _) (plus_ne_minus _) (c.valid hyb).symm
    (by rw [← hca]; exact (c.valid hab).symm)

include hTF hmax in
lemma outS_subset_iff_inS_subset (hc : c x = c y) :
    outS G c x ⊆ outS G c y ↔ inS G c y ⊆ inS G c x := by
  constructor
  · intro h b hb
    have hcb : c b = c x - 1 := hb.1.trans (congrArg (· - 1) hc.symm)
    refine ⟨hcb, ?_⟩
    by_contra hn
    obtain ⟨a, hxa, hba⟩ := hmax x b (by rw [hcb]; exact minus_ne _) hn
    have hca : c a = c x + 1 :=
      fin3_third (minus_ne _) (plus_ne _) (plus_ne_minus _).symm (c.valid hxa).symm
        (by rw [← hcb]; exact (c.valid hba).symm)
    exact not_adj_of_cliqueFree_three hTF hb.2 hba (h ⟨hca, hxa⟩).2
  · intro h
    by_contra hn
    obtain ⟨a, b, ha, hab, hb⟩ := path_of_outS_not_subset hmax hc hn
    exact not_adj_of_cliqueFree_three hTF ha.2 hab (h hb).2

include hTF hmax in
lemma outS_eq_iff_twin (hc : c x = c y) :
    outS G c x = outS G c y ↔ ∀ u, G.Adj x u ↔ G.Adj y u := by
  constructor
  · intro heq
    have hi : inS G c x = inS G c y := Set.Subset.antisymm
      ((outS_subset_iff_inS_subset hTF hmax hc.symm).mp heq.symm.subset)
      ((outS_subset_iff_inS_subset hTF hmax hc).mp heq.subset)
    have hn : G.neighborSet x = G.neighborSet y := by
      rw [neighborSet_split G c x, neighborSet_split G c y, heq, hi]
    exact Set.ext_iff.mp hn
  · intro h
    ext u
    simp only [outS, Set.mem_ofPred_eq, hc, h u]

end Ordered

/-- A directed cycle in the original colouring; the starting colour is not fixed. -/
structure DirectedC6 (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V) : Prop where
  col : ∀ i : Fin 6, c (w i) = c (w 0) + Fin.ofNat 3 i.val
  adj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1))

lemma directedC6_of_incomparable
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hc : c x = c y) (hxy : ¬ outS G c x ⊆ outS G c y) (hyx : ¬ outS G c y ⊆ outS G c x) :
    ∃ w : Fin 6 → V, w 0 = x ∧ w 3 = y ∧ DirectedC6 G c w := by
  obtain ⟨a, b, ha, hab, hb⟩ := path_of_outS_not_subset hmax hc hxy
  obtain ⟨d, e, hd, hde, he⟩ := path_of_outS_not_subset hmax hc.symm hyx
  have h2 : ∀ i : Fin 3, i - 1 = i + 2 := by decide
  let w : Fin 6 → V := ![x, a, b, y, d, e]
  refine ⟨w, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (add_zero (c x)).symm
    · exact ha.1
    · change c b = c x + 2
      rw [hb.1, ← hc, h2]
    · exact hc.symm.trans (add_zero (c x)).symm
    · change c d = c x + 1
      rw [hd.1, hc]
    · exact he.1.trans (h2 _)
  · intro i
    fin_cases i
    · exact ha.2
    · exact hab
    · exact hb.2.symm
    · exact hd.2
    · exact hde
    · exact he.2.symm

variable {w : Fin 6 → V}

lemma DirectedC6.injective (hw : DirectedC6 G c w) (hTF : G.CliqueFree 3) :
    Function.Injective w := by
  intro i j hij
  have hcol : Fin.ofNat 3 i.val = Fin.ofNat 3 j.val :=
    add_left_cancel ((hw.col i).symm.trans ((congrArg c hij).trans (hw.col j)))
  have cases : ∀ k l : Fin 6, Fin.ofNat 3 k.val = Fin.ofNat 3 l.val → k = l ∨ l = k + 3 :=
    by decide
  rcases cases i j hcol with h | rfl
  · exact h
  have he : G.Adj (w (i + 1 + 1)) (w i) := by
    have h := hw.adj (i + 1 + 1)
    rw [show i + 1 + 1 + 1 = i + 3 by fin_cases i <;> decide, ← hij] at h
    exact h
  exact (not_adj_of_cliqueFree_three hTF (hw.adj i) (hw.adj (i + 1)) he.symm).elim

lemma DirectedC6.next_col (hw : DirectedC6 G c w) (i : Fin 6) :
    c (w (i + 1)) = c (w i) + 1 := by
  rw [hw.col (i + 1), hw.col i, add_assoc]
  congr 1
  fin_cases i <;> decide

lemma DirectedC6.opp_col (hw : DirectedC6 G c w) (i : Fin 6) :
    c (w (i + 3)) = c (w i) := by
  rw [hw.col (i + 3), hw.col i]
  congr 1
  fin_cases i <;> decide

/-- The twin class at a cycle position, as a common neighbourhood. -/
def cycleT (G : SimpleGraph V) (w : Fin 6 → V) (i : Fin 6) : Set V :=
  {u | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}

variable [Fintype V]

/-- Exact-third consequences, in the original colour coordinates. -/
structure BoundaryC6 (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V) : Prop
    extends DirectedC6 G c w where
  tf : G.CliqueFree 3
  max : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z
  deg : ∀ i : Fin 6, 3 * (G.neighborSet (w i)).ncard = Fintype.card V
  two : ∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2
  symm : ∀ i, (cycleT G w i).ncard = (cycleT G w (i + 3)).ncard
  twin : ∀ i u, u ∈ cycleT G w i → ∀ v, G.Adj u v ↔ G.Adj (w i) v

lemma DirectedC6.boundary (hw : DirectedC6 G c w) (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) :
    BoundaryC6 G c w := by
  let f : Fin 3 → Fin 3 := fun i => i - c (w 0)
  let c' : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk (fun v => f (c v))
    (fun {u v} h he => c.valid h (sub_left_inj.mp he))
  have hmax' : ∀ u v : V, c' u ≠ c' v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z :=
    fun u v hn => hmax u v (fun he => hn (congrArg f he))
  have hcol : ∀ i : Fin 6, c' (w i) = Fin.ofNat 3 i.val := by
    intro i
    change c (w i) - c (w 0) = _
    rw [hw.col i, add_sub_cancel_left]
  obtain ⟨hcap, hsum⟩ := c6_cap_two G c' w hTF hcol hw.adj
  obtain ⟨hdeg, htwo, hsymm, htwin, _⟩ :=
    exact_third_boundary_c6_structure G c' w hTF hmax' hcol hw.adj hcap hsum hge
  refine ⟨hw, hTF, hmax, hdeg, htwo, ?_, fun i u hu => htwin i u hu.1 hu.2⟩
  intro i
  unfold cycleT
  rw [show i + 3 - 1 = i + 2 by fin_cases i <;> decide,
      show i + 3 + 1 = i + 4 by fin_cases i <;> decide]
  exact hsymm i

lemma boundaryC6_of_incomparable (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (hc : c x = c y) (hxy : ¬ outS G c x ⊆ outS G c y) (hyx : ¬ outS G c y ⊆ outS G c x) :
    ∃ w : Fin 6 → V, w 0 = x ∧ w 3 = y ∧ BoundaryC6 G c w := by
  obtain ⟨w, hx, hy, hw⟩ := directedC6_of_incomparable hmax hc hxy hyx
  exact ⟨w, hx, hy, hw.boundary hTF hmax hge⟩

namespace BoundaryC6

variable (hw : BoundaryC6 G c w)
include hw

private lemma force_pair (u : V) {k l : Fin 6} (hne : k ≠ l)
    (h : ∀ j : Fin 6, G.Adj u (w j) → j = k ∨ j = l) :
    G.Adj u (w k) ∧ G.Adj u (w l) := by
  have hsub : {j : Fin 6 | G.Adj u (w j)} ⊆ {k, l} := fun j hj => h j hj
  have he := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne, hw.two])
  have mem : ∀ j : Fin 6, j ∈ ({k, l} : Set (Fin 6)) → G.Adj u (w j) := he.symm.subset
  exact ⟨mem k (by simp), mem l (by simp)⟩

/-- The part of the forward neighbourhood not shared with the opposite vertex
is precisely the next cycle twin class. -/
lemma outS_sdiff (i : Fin 6) :
    outS G c (w i) \ outS G c (w (i + 3)) = cycleT G w (i + 1) := by
  have h12 : G.Adj (w (i + 1)) (w (i + 2)) := by
    rw [← show i + 1 + 1 = i + 2 by fin_cases i <;> decide]
    exact hw.adj _
  have h23 : G.Adj (w (i + 2)) (w (i + 3)) := by
    rw [← show i + 2 + 1 = i + 3 by fin_cases i <;> decide]
    exact hw.adj _
  have h50 : G.Adj (w (i + 5)) (w i) := by
    have h := hw.adj (i + 5)
    rw [show i + 5 + 1 = i by fin_cases i <;> decide] at h
    exact h
  unfold cycleT
  rw [add_sub_cancel_right, show i + 1 + 1 = i + 2 by fin_cases i <;> decide]
  ext u
  constructor
  · rintro ⟨hu, hn⟩
    have h1 : c u = c (w (i + 1)) := hu.1.trans (hw.next_col i).symm
    have h4 : c u = c (w (i + 4)) := by
      rw [← show i + 1 + 3 = i + 4 by fin_cases i <;> decide, hw.opp_col, h1]
    apply hw.force_pair u (by fin_cases i <;> decide)
    intro j hj
    have cases : ∀ a b : Fin 6, b = a ∨ b = a + 1 ∨ b = a + 2 ∨
        b = a + 3 ∨ b = a + 4 ∨ b = a + 5 := by decide
    rcases cases i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (c.valid hj h1).elim
    · exact Or.inr rfl
    · exact (hn ⟨by rw [hw.opp_col]; exact hu.1, hj.symm⟩).elim
    · exact (c.valid hj h4).elim
    · exact (not_adj_of_cliqueFree_three hw.tf hj h50 hu.2.symm).elim
  · rintro ⟨h0, h2⟩
    have hcol : c u = c (w (i + 1)) :=
      fin3_third (by
        have h := hw.next_col (i + 1)
        rw [show i + 1 + 1 = i + 2 by fin_cases i <;> decide, hw.next_col] at h
        rw [h]; exact (show ∀ a : Fin 3, a ≠ a + 1 + 1 by decide) _)
        (c.valid (hw.adj i)) (c.valid h12.symm) (c.valid h0) (c.valid h2)
    exact ⟨⟨hcol.trans (hw.next_col i), h0.symm⟩,
      fun ha => not_adj_of_cliqueFree_three hw.tf h2 h23 ha.2.symm⟩

lemma outS_ncard_eq (i : Fin 6) :
    (outS G c (w i)).ncard = (outS G c (w (i + 3))).ncard := by
  have h := hw.outS_sdiff (i + 3)
  rw [show i + 3 + 3 = i by fin_cases i <;> decide,
    show i + 3 + 1 = i + 1 + 3 by fin_cases i <;> decide] at h
  rw [Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff, hw.outS_sdiff, h]
  exact hw.symm (i + 1)

lemma inS_ncard_eq (i : Fin 6) :
    (inS G c (w i)).ncard = (inS G c (w (i + 3))).ncard := by
  have h := hw.deg i
  have h' := hw.deg (i + 3)
  rw [degree_split G c, hw.outS_ncard_eq i] at h
  rw [degree_split G c] at h'
  omega

lemma cycleT_eq_twins (i : Fin 6) :
    cycleT G w i = {u | ∀ v, G.Adj u v ↔ G.Adj (w i) v} := by
  ext u
  constructor
  · exact hw.twin i u
  · intro h
    have he := hw.adj (i - 1)
    rw [sub_add_cancel] at he
    exact ⟨(h _).mpr he.symm, (h _).mpr (hw.adj i)⟩

private lemma sees_zero (u : V) (h1 : ¬ G.Adj u (w 1)) (h2 : ¬ G.Adj u (w 2))
    (h4 : ¬ G.Adj u (w 4)) (h5 : ¬ G.Adj u (w 5)) : G.Adj u (w 0) := by
  refine (hw.force_pair u (k := 0) (l := 3) (by decide) ?_).1
  intro j hj
  fin_cases j
  · exact Or.inl rfl
  · exact (h1 hj).elim
  · exact (h2 hj).elim
  · exact Or.inr rfl
  · exact (h4 hj).elim
  · exact (h5 hj).elim

/-- There are only two twin classes at the same out-degree in this colour.
Seeing both positions 1 and 4 forces an upper bound on the in-set; seeing
both 2 and 5 forces an upper bound on the out-set. Either would force equality
with the set of position 0, which is impossible outside its twin class. -/
lemma same_level_mem {u : V} (hc : c u = c (w 0))
    (hs : (outS G c u).ncard = (outS G c (w 0)).ncard) :
    u ∈ cycleT G w 0 ∨ u ∈ cycleT G w 3 := by
  by_contra hn
  have hne : outS G c u ≠ outS G c (w 0) := by
    intro he
    apply hn
    left
    rw [hw.cycleT_eq_twins]
    exact (outS_eq_iff_twin hw.tf hw.max hc).mp he
  have h0 : ¬ G.Adj u (w 0) := fun h => c.valid h hc
  have h3 : ¬ G.Adj u (w 3) := fun h => c.valid h (hc.trans (hw.opp_col 0).symm)
  by_cases h : G.Adj u (w 1) ∨ G.Adj u (w 4)
  · have h2 : ¬ G.Adj u (w 2) := by
      intro he
      rcases h with h1 | h4
      · exact not_adj_of_cliqueFree_three hw.tf h1 (hw.adj 1) he
      · exact hn (Or.inr ⟨he, h4⟩)
    have h5 : ¬ G.Adj u (w 5) := by
      intro he
      rcases h with h1 | h4
      · exact hn (Or.inl ⟨he, h1⟩)
      · exact not_adj_of_cliqueFree_three hw.tf h4 (hw.adj 4) he
    obtain ⟨h1, h4⟩ := hw.force_pair u (k := 1) (l := 4) (by decide) (by
      intro j hj
      fin_cases j
      · exact (h0 hj).elim
      · exact Or.inl rfl
      · exact (h2 hj).elim
      · exact (h3 hj).elim
      · exact Or.inr rfl
      · exact (h5 hj).elim)
    apply hne
    symm
    apply Set.eq_of_subset_of_ncard_le _ hs.le
    apply (outS_subset_iff_inS_subset hw.tf hw.max hc.symm).mpr
    intro b hb
    have hcb : c b = c (w 0) - 1 := hb.1.trans (congrArg (· - 1) hc)
    have hcb2 : c b = c (w 2) := by
      rw [hcb, hw.col 2]
      exact (show ∀ i : Fin 3, i - 1 = i + 2 by decide) _
    refine ⟨hcb, (hw.sees_zero b ?_ ?_ ?_ ?_).symm⟩
    · exact not_adj_of_cliqueFree_three hw.tf hb.2.symm h1
    · exact fun he => c.valid he hcb2
    · exact not_adj_of_cliqueFree_three hw.tf hb.2.symm h4
    · exact fun he => c.valid he (hcb2.trans (hw.opp_col 2).symm)
  · push Not at h
    obtain ⟨h2, h5⟩ := hw.force_pair u (k := 2) (l := 5) (by decide) (by
      intro j hj
      fin_cases j
      · exact (h0 hj).elim
      · exact (h.1 hj).elim
      · exact Or.inl rfl
      · exact (h3 hj).elim
      · exact (h.2 hj).elim
      · exact Or.inr rfl)
    apply hne
    apply Set.eq_of_subset_of_ncard_le _ hs.ge
    intro a ha
    have hca : c a = c (w 0) + 1 := ha.1.trans (congrArg (· + 1) hc)
    have hca1 : c a = c (w 1) := hca.trans (hw.next_col 0).symm
    refine ⟨hca, (hw.sees_zero a ?_ ?_ ?_ ?_).symm⟩
    · exact fun he => c.valid he hca1
    · exact not_adj_of_cliqueFree_three hw.tf ha.2.symm h2
    · exact fun he => c.valid he (hca1.trans (hw.opp_col 1).symm)
    · exact not_adj_of_cliqueFree_three hw.tf ha.2.symm h5

lemma same_level_twins {u : V} (hc : c u = c (w 0))
    (hs : (outS G c u).ncard = (outS G c (w 0)).ncard) :
    (∀ v, G.Adj u v ↔ G.Adj (w 0) v) ∨ (∀ v, G.Adj u v ↔ G.Adj (w 3) v) :=
  (hw.same_level_mem hc hs).imp (hw.twin 0 u) (hw.twin 3 u)

end BoundaryC6

section Order

variable (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)

include hTF hmax hge

/-- Incomparable same-colour vertices have the same directed degrees and exact
total degree. They occupy opposite positions of a directed six-cycle, and every
same-colour vertex at this level is a full twin of one of them. -/
theorem outS_incomparable (hc : c x = c y)
    (hxy : ¬ outS G c x ⊆ outS G c y) (hyx : ¬ outS G c y ⊆ outS G c x) :
    (outS G c x).ncard = (outS G c y).ncard ∧
    (inS G c x).ncard = (inS G c y).ncard ∧
    3 * (G.neighborSet x).ncard = Fintype.card V ∧
    3 * (G.neighborSet y).ncard = Fintype.card V ∧
    (∀ u, c u = c x → (outS G c u).ncard = (outS G c x).ncard →
      (∀ v, G.Adj u v ↔ G.Adj x v) ∨ (∀ v, G.Adj u v ↔ G.Adj y v)) ∧
    ∃ w : Fin 6 → V, w 0 = x ∧ w 3 = y ∧ BoundaryC6 G c w ∧ Function.Injective w ∧
      outS G c x \ outS G c y = cycleT G w 1 ∧
      outS G c y \ outS G c x = cycleT G w 4 := by
  obtain ⟨w, rfl, rfl, hw⟩ := boundaryC6_of_incomparable hTF hmax hge hc hxy hyx
  exact ⟨hw.outS_ncard_eq 0, hw.inS_ncard_eq 0, hw.deg 0, hw.deg 3,
    fun _ => hw.same_level_twins, w, rfl, rfl, hw, hw.injective hTF,
    hw.outS_sdiff 0, hw.outS_sdiff 3⟩

lemma outS_ncard_lt_iff_ssubset (hc : c x = c y) :
    (outS G c x).ncard < (outS G c y).ncard ↔ outS G c x ⊂ outS G c y := by
  refine ⟨fun h => ?_, fun h => Set.ncard_lt_ncard h⟩
  have hyx : ¬ outS G c y ⊆ outS G c x := fun he => h.not_ge (Set.ncard_le_ncard he)
  refine ⟨?_, hyx⟩
  by_contra hxy
  exact h.ne (outS_incomparable hTF hmax hge hc hxy hyx).1

lemma outS_subset_of_ncard_lt (hc : c x = c y)
    (h : (outS G c x).ncard < (outS G c y).ncard) : outS G c x ⊆ outS G c y :=
  ((outS_ncard_lt_iff_ssubset hTF hmax hge hc).mp h).1

lemma outS_ncard_lt_iff_inS_ncard_lt (hc : c x = c y) :
    (outS G c x).ncard < (outS G c y).ncard ↔ (inS G c y).ncard < (inS G c x).ncard := by
  rw [outS_ncard_lt_iff_ssubset hTF hmax hge hc, Set.ssubset_def,
    outS_subset_iff_inS_subset hTF hmax hc, outS_subset_iff_inS_subset hTF hmax hc.symm]
  constructor
  · intro h
    exact Set.ncard_lt_ncard h
  · intro h
    have hxy : ¬ inS G c x ⊆ inS G c y := fun he => h.not_ge (Set.ncard_le_ncard he)
    refine ⟨?_, hxy⟩
    intro a ha
    by_contra hn
    have hyx : ¬ inS G c y ⊆ inS G c x := fun he => hn (he ha)
    exact h.ne (outS_incomparable hTF hmax hge hc.symm
      (mt (outS_subset_iff_inS_subset hTF hmax hc.symm).mp hxy)
      (mt (outS_subset_iff_inS_subset hTF hmax hc).mp hyx)).2.1

lemma outS_ncard_eq_iff_inS_ncard_eq (hc : c x = c y) :
    (outS G c x).ncard = (outS G c y).ncard ↔ (inS G c x).ncard = (inS G c y).ncard := by
  have h := outS_ncard_lt_iff_inS_ncard_lt hTF hmax hge hc
  have h' := outS_ncard_lt_iff_inS_ncard_lt hTF hmax hge hc.symm
  omega

end Order
end H3Boundary
end

section
-- Layout
/-! Ranks in an ordered proper three-colouring and its two Ferrers envelopes. -/
open SimpleGraph Finset H3Boundary
namespace H3Layout
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}
def co (c : G.Coloring (Fin 3)) (i : Fin 3) := {x | c x = i}
noncomputable def od (c : G.Coloring (Fin 3)) (x : V) := (outS G c x).ncard
noncomputable def idg (c : G.Coloring (Fin 3)) (x : V) := (inS G c x).ncard

structure Rank (c : G.Coloring (Fin 3)) where
  pre : V → ℕ
  post : V → ℕ
  size (x : V) : pre x + post x + 1 = (co c (c x)).ncard
  inj {x y : V} : c x = c y → pre x = pre y → x = y
  onto (i : Fin 3) (r : ℕ) : r < (co c i).ncard → ∃ x : V, c x = i ∧ pre x = r
  ord {x y : V} : c x = c y → pre x < pre y → od c y ≤ od c x ∧ idg c x ≤ idg c y

namespace Rank
variable (l : Rank c)
def P (x y : V) := c y = c x + 1 ∧ l.post y < od c x
def Q (x y : V) := c y = c x + 1 ∧ l.pre x < idg c y
def row (x : V) : Set V := {y | l.P x y ∨ l.Q x y}
noncomputable def area := ∑ x : V, (l.row x).ncard
def span : Prop := ∀ z b : V, l.P z b → ¬ G.Adj z b →
    ∀ a : V, c a = c z → od c a = od c z →
    l.post a + 1 + l.pre b + 1 ≤ Fintype.card V / 2
def align : Prop := ∀ x a y : V, c x = c a → l.pre a < l.pre x →
    G.Adj x y → c y = c x + 1 → ¬ G.Adj a y → od c a = od c x

structure Lift (l : Rank c) where
  v : ℤ → V
  L : ℤ → ℤ
  M : ℤ → ℤ
  U : ℤ → ℤ
  rep : Fin (Fintype.card V) ≃ V
  repr (i : Fin (Fintype.card V)) : v i.val = rep i
  period (x : ℤ) : v (x+Fintype.card V) = v x
  einj {x y : ℤ} : v x = v y → x < y + Fintype.card V → y < x + Fintype.card V → x = y
  atX (x : ℤ) : L x + l.pre (v x) = x ∧ M x = x + 1 + l.post (v x)
  sizeU (x : ℤ) : U x = M x + (co c (c (v x)+1)).ncard
  bound (x : ℤ) : U x ≤ L x + Fintype.card V
  here {x y : ℤ} : L x ≤ y → y < M x → c (v y) = c (v x) ∧ L y = L x ∧ M y = M x ∧ U y = U x
  next {x y : ℤ} : M x ≤ y → y < U x → c (v y) = c (v x)+1 ∧ L y = M x ∧ M y = U x ∧ U y = L x + Fintype.card V
  prev {x y : ℤ} : U y - Fintype.card V ≤ x → x < L y → c (v y) = c (v x)+1 ∧ L y = M x ∧ M y = U x ∧ U y = L x + Fintype.card V
  across (x : ℤ) (b : V) : c b = c (v x)+1 → ∃ y, M x ≤ y ∧ y < U x ∧ v y = b
  before (y : ℤ) (a : V) : c (v y) = c a+1 → ∃ x, U y - Fintype.card V ≤ x ∧ x < L y ∧ v x = a
end Rank
def small (G : SimpleGraph V) (c : G.Coloring (Fin 3)) : Prop :=
   ∀ (w : Fin 6 → V), BoundaryC6 G c w → ∀ i : Fin 6,
     15*((cycleT G w i).ncard+(cycleT G w (i+1)).ncard) < 2*Fintype.card V
end H3Layout
end

section
-- Span
/-!
# Alignment and half-span of the ordered colouring

A gap in the forward envelope produces a boundary six-cycle. The same-colour
suffix and following-colour prefix fit in the two directed neighbourhoods
of position 2, apart from one twin class each.
-/

open SimpleGraph H3Boundary

namespace H3Layout

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

theorem align_of_tf (l : Rank c) (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) : l.align := by
  intro x a y hc hlt hxy hy hn
  refine ((l.ord hc.symm hlt).1.eq_or_lt.resolve_right ?_).symm
  intro h
  exact hn (outS_subset_of_ncard_lt hTF hmax hge hc h (show y ∈ outS G c x from ⟨hy, hxy⟩)).2

omit [Fintype V] in
/-- The nonedge consumes a slot in the suffix, forcing a strictly earlier neighbour. -/
private lemma earlier (l : Rank c) {z b : V} (hp : l.P z b) (hn : ¬ G.Adj z b) :
    ∃ b' : V, c b' = c b ∧ l.pre b' < l.pre b ∧ G.Adj z b' := by
  by_contra he
  have hcnt : (outS G c z).ncard ≤ (Set.Ico (l.pre b + 1) (co c (c b)).ncard).ncard := by
    apply Set.ncard_le_ncard_of_injOn l.pre
    · intro u hu
      have hc : c u = c b := hu.1.trans hp.1.symm
      have hs := l.size u
      rw [hc] at hs
      refine ⟨?_, by omega⟩
      have hne : l.pre u ≠ l.pre b := fun h => hn ((l.inj hc h) ▸ hu.2)
      have hle : ¬ l.pre u < l.pre b := fun h => he ⟨u, hc, h, hu.2⟩
      omega
    · intro u hu v hv h
      exact l.inj (hu.1.trans hv.1.symm) h
  rw [Set.ncard_Ico_nat, ← l.size b] at hcnt
  have hlt : l.post b < (outS G c z).ncard := hp.2
  omega

/-- An inversion in the two-colour incidence matrix locates the gap at 0,4. -/
private lemma gap_cycle (l : Rank c) (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    {z b : V} (hp : l.P z b) (hn : ¬ G.Adj z b) :
    ∃ w : Fin 6 → V, w 0 = z ∧ BoundaryC6 G c w ∧ b ∈ cycleT G w 4 := by
  obtain ⟨d, hd, hlt, hzd⟩ := earlier l hp hn
  have hz : z ∈ inS G c d := ⟨by rw [hd, hp.1, add_sub_cancel_right], hzd.symm⟩
  have hns : ¬ inS G c b ⊆ inS G c d := by
    intro h
    have he := Set.eq_of_subset_of_ncard_le h (l.ord hd hlt).2
    exact hn (he.symm.subset hz).2.symm
  obtain ⟨x, hxb, hxd⟩ := Set.not_subset.mp hns
  have hc : c x = c z := by rw [hxb.1, hp.1, add_sub_cancel_right]
  have hb : b ∈ outS G c x := ⟨by rw [hc, hp.1], hxb.2.symm⟩
  have hd' : d ∈ outS G c z := ⟨hd.trans hp.1, hzd⟩
  have hzx : ¬ outS G c z ⊆ outS G c x := fun h =>
    hxd ⟨hxb.1.trans (congrArg (· - 1) hd.symm), (h hd').2.symm⟩
  have hxz : ¬ outS G c x ⊆ outS G c z := fun h => hn (h hb).2
  obtain ⟨w, rfl, rfl, hw⟩ := boundaryC6_of_incomparable hTF hmax hge hc.symm hzx hxz
  refine ⟨w, rfl, hw, ?_⟩
  have he : outS G c (w 3) \ outS G c (w 0) = cycleT G w 4 := hw.outS_sdiff 3
  exact he.subset ⟨hb, fun h => hn h.2⟩

private lemma rank_bound (l : Rank c) (i : Fin 3) (m n : ℕ) (s : Set V)
    (hn : n ≤ (co c i).ncard)
    (hs : ∀ u : V, c u = i → m ≤ l.pre u → l.pre u < n → u ∈ s) :
    n - m ≤ s.ncard := by
  have him : Set.Ico m n ⊆ l.pre '' s := by
    intro r hr
    obtain ⟨u, hu, he⟩ := l.onto i r (hr.2.trans_le hn)
    exact ⟨u, hs u hu (he.symm ▸ hr.1) (he.symm ▸ hr.2), he⟩
  rw [← Set.ncard_Ico_nat]
  exact (Set.ncard_le_ncard him).trans Set.ncard_image_le

omit [Fintype V] in
private lemma od_le (l : Rank c) {x y : V} (hc : c x = c y) (hp : l.pre x ≤ l.pre y) :
    od c y ≤ od c x := by
  rcases hp.lt_or_eq with h | h
  · exact (l.ord hc h).1
  · rw [l.inj hc h]

variable {w : Fin 6 → V}

/-- Later rows are covered by the out-neighbours of position 2 or the twins of 0. -/
private lemma row_cover (hw : BoundaryC6 G c w)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    {u : V} (hc : c u = c (w 0)) (ho : od c u ≤ od c (w 0)) :
    u ∈ outS G c (w 2) ∪ cycleT G w 0 := by
  have hc3 : c u = c (w 3) := hc.trans (hw.opp_col 0).symm
  have hc2 : c u = c (w 2) + 1 := hc3.trans (hw.next_col 2)
  rcases ho.lt_or_eq with hlt | heq
  · have h3 : od c (w 0) = od c (w 3) := hw.outS_ncard_eq 0
    have hs := (outS_subset_iff_inS_subset hw.tf hw.max hc3).mp
      (outS_subset_of_ncard_lt hw.tf hw.max hge hc3 (hlt.trans_eq h3))
    have hmem : w 2 ∈ inS G c (w 3) :=
      ⟨by rw [show c (w 3) = c (w 2) + 1 from hw.next_col 2, add_sub_cancel_right],
        (hw.adj 2).symm⟩
    exact Or.inl ⟨hc2, (hs hmem).2.symm⟩
  · rcases hw.same_level_mem hc heq with h0 | h3
    · exact Or.inr h0
    · exact Or.inl ⟨hc2, h3.1.symm⟩

/-- Earlier columns are covered by the in-neighbours of position 2 or the twins of 4. -/
private lemma col_cover (hw : BoundaryC6 G c w)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    {u : V} (hc : c u = c (w 1)) (ho : od c (w 1) ≤ od c u) :
    u ∈ inS G c (w 2) ∪ cycleT G w 4 := by
  have hc2 : c u = c (w 2) - 1 := by
    rw [hc, show c (w 2) = c (w 1) + 1 from hw.next_col 1, add_sub_cancel_right]
  rcases ho.lt_or_eq with hlt | heq
  · have hs := outS_subset_of_ncard_lt hw.tf hw.max hge hc.symm hlt
    have hmem : w 2 ∈ outS G c (w 1) := ⟨hw.next_col 1, hw.adj 1⟩
    exact Or.inl ⟨hc2, (hs hmem).2.symm⟩
  · let v : Fin 6 → V := fun i => w (i + 1)
    have hv : DirectedC6 G c v := by
      constructor
      · intro i
        change c (w (i + 1)) = c (w (0 + 1)) + Fin.ofNat 3 i.val
        rw [hw.next_col i, hw.next_col 0, hw.col i, add_right_comm]
      · intro i
        exact hw.adj (i + 1)
    have hmem : u ∈ cycleT G w 1 ∨ u ∈ cycleT G w 4 :=
      (hv.boundary hw.tf hw.max hge).same_level_mem hc heq.symm
    rcases hmem with h1 | h4
    · exact Or.inl ⟨hc2, h1.2.symm⟩
    · exact Or.inr h4

theorem span_of_small (l : Rank c) (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (sm : small G c) : l.span := by
  intro z b hp hn a ha hoa
  obtain ⟨w, rfl, hw, hb⟩ := gap_cycle l hTF hmax hge hp hn
  have hc1 : c b = c (w 1) := hp.1.trans (hw.next_col 0).symm
  have hc4 : c b = c (w 4) := hc1.trans (hw.opp_col 1).symm
  have hob : od c (w 1) = od c b := by
    have he := (outS_eq_iff_twin hw.tf hw.max hc4).mpr (hw.twin 4 b hb)
    exact (hw.outS_ncard_eq 1).trans (congrArg Set.ncard he.symm)
  have hrow := rank_bound l (c a) (l.pre a) (co c (c a)).ncard
      (outS G c (w 2) ∪ cycleT G w 0) le_rfl (by
    intro u hu hpre _
    exact row_cover hw hge (hu.trans ha) ((od_le l hu.symm hpre).trans_eq hoa))
  have hcol := rank_bound l (c b) 0 (l.pre b + 1)
      (inS G c (w 2) ∪ cycleT G w 4) (by rw [← l.size b]; omega) (by
    intro u hu _ hpre
    exact col_cover hw hge (hu.trans hc1) (hob.trans_le (od_le l hu (by omega))))
  have hrow' := hrow.trans (Set.ncard_union_le _ _)
  have hcol' := hcol.trans (Set.ncard_union_le _ _)
  rw [← l.size a] at hrow'
  have hd := hw.deg 2
  rw [degree_split G c] at hd
  have hs : 15 * ((cycleT G w 0).ncard + (cycleT G w 1).ncard) < 2 * Fintype.card V :=
    sm w hw 0
  have he : (cycleT G w 1).ncard = (cycleT G w 4).ncard := hw.symm 1
  omega

end H3Layout
end

section
-- Stair
/-! A certificate for sparse halves in arbitrary finite graphs.  The row and
column reserves may overlap: an entire row class chooses the same direction.
Only the single period budget and the local span test are needed globally. -/
open Finset SimpleGraph
namespace H3Stair

section
variable {ι : Type} {κ : Type}

lemma split_count (A : Finset ι) (B : Finset κ) (bad free : ι → κ → Prop)
    [∀ i j, Decidable (bad i j)] [∀ i j, Decidable (free i j)] (row : ι → Prop) [DecidablePred row]
    (payR : ∀ i ∈ A, row i → #(B.filter (bad i)) ≤ #(B.filter (free i)))
    (payC : ∀ j ∈ B, #(A.filter fun i => ¬ row i ∧ bad i j) ≤
      #(A.filter fun i => ¬ row i ∧ free i j)) :
    ∑ i ∈ A, #(B.filter (bad i)) ≤ ∑ i ∈ A, #(B.filter (free i)) := by
  have eq (p : ι → κ → Prop) [∀ i j, Decidable (p i j)] :
      ∑ i ∈ A, #(B.filter (p i)) = (∑ i ∈ A.filter row, #(B.filter (p i))) +
        ∑ j ∈ B, #(A.filter fun i => ¬ row i ∧ p i j) := by
    rw [← sum_filter_add_sum_filter_not A row]
    congr 1
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hr : row i <;> simp [hr]
  rw [eq bad,eq free]
  exact Nat.add_le_add (sum_le_sum fun i hi =>
    payR i (mem_filter.mp hi).1 (mem_filter.mp hi).2) (sum_le_sum payC)
end

variable {α : Type} (E : ℤ → ℤ → Prop) [DecidableRel E] (f : ℤ → ℤ)
    (k : ℕ) (key : ℤ → α) (R C : ℤ → Finset ℤ)

def holes (x y : ℤ) := x < y ∧ E x y ∧ y < f x
def slots (x y : ℤ) := f x ≤ y ∧ ¬ E x y
instance holes_dec : DecidableRel (holes E f) := fun x y => by unfold holes; infer_instance
instance slots_dec : DecidableRel (slots E f) := fun x y => by unfold slots; infer_instance

structure Local : Prop where
  rcount (x : ℤ) : #((Ioo x (x+k)).filter (holes E f x)) ≤ #(R x)
  ccount (y : ℤ) : #((Ioo (y-k) y).filter fun x => holes E f x y) ≤ #(C y)
  rok (x : ℤ) : ∀ b ∈ R x, slots E f x b
  cok (y : ℤ) : ∀ a ∈ C y, slots E f a y
  span (x y : ℤ) : holes E f x y → y < x+k →
    ∀ a ∈ C y, ∀ z, key z = key x → ∀ b ∈ R z, key a = key x ∧ (b ≤ y ∨ b < a+k)

def count (t : ℤ) : ℕ := ∑ x ∈ Ico t (t+k), #((Ico t (t+k)).filter fun y => x < y ∧ E x y)
def budget (t : ℤ) : ℕ := ∑ x ∈ Ico t (t+k), #((Ico t (t+k)).filter fun y => f x ≤ y)

lemma pay (data : Local E f k key R C) (hf : ∀ x, x < f x) (t : ℤ) :
    count E k t ≤ budget f k t := by
  classical
  let A := Ico t (t+k)
  let good := fun x y => f x ≤ y ∧ E x y
  let row := fun x => ∀ z, key z = key x → ∀ b ∈ R z, b < t+k
  have less : ∑ x ∈ A, #(A.filter (holes E f x)) ≤ ∑ x ∈ A, #(A.filter (slots E f x)) := by
    apply split_count _ _ _ _ row
    · intro x hx hr
      refine le_trans (card_le_card ?_) ((data.rcount x).trans (card_le_card ?_))
      · intro y hy
        obtain ⟨ha,h⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨h.1,by
          have := (mem_Ico.mp hx).1;have := (mem_Ico.mp ha).2; omega⟩,h⟩
      · intro b hb
        have h := data.rok x b hb
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨le_trans (mem_Ico.mp hx).1 ((hf x).le.trans h.1),
          hr x rfl b hb⟩,h⟩
    · intro y hy
      by_cases h : ∃ x ∈ A, ¬ row x ∧ holes E f x y
      · obtain ⟨x,hx,hn,he⟩ := h
        refine le_trans (card_le_card ?_) ((data.ccount y).trans (card_le_card ?_))
        · intro i hi
          obtain ⟨ha,_,hg⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by
            have := (mem_Ico.mp hy).2; have := (mem_Ico.mp ha).1; omega,hg.1⟩,hg⟩
        · intro a ha
          unfold row at hn
          push Not at hn
          obtain ⟨z,hz,b,hb,hb'⟩ := hn
          have hk : y < x+k := by have := (mem_Ico.mp hy).2;have := (mem_Ico.mp hx).1;omega
          obtain ⟨heq,hh⟩ := data.span x y he hk a ha z hz b hb
          have hu := data.cok y a ha
          have hay := (hf a).trans_le hu.1
          have hyt := (mem_Ico.mp hy).2
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
            fun hr => (not_lt.mpr hb') (hr z (hz.trans heq.symm) b hb),hu⟩
      · have hz : (A.filter fun i => ¬ row i ∧ holes E f i y) = ∅ := by
          ext x; simp only [mem_filter,notMem_empty,iff_false]
          exact fun a => h ⟨x,a⟩
        rw [hz, card_empty]; exact Nat.zero_le _
  have sp (x : ℤ) : #(A.filter fun y => x < y ∧ E x y) =
      #(A.filter (holes E f x)) + #(A.filter (good x)) := by
    have a : (A.filter fun y => x < y ∧ E x y) =
        A.filter (holes E f x) ∪ A.filter (good x) := by
      ext y
      simp only [mem_filter, mem_union,holes,good]
      constructor
      · rintro ⟨ha,hx,h⟩
        exact (lt_or_ge y (f x)).elim (fun hy => .inl ⟨ha,hx,h,hy⟩) (fun hy => .inr ⟨ha,hy,h⟩)
      · rintro (⟨ha,hx,h,_⟩|⟨ha,hy,h⟩)
        · exact ⟨ha,hx,h⟩
        · exact ⟨ha,(hf x).trans_le hy,h⟩
    rw [a, card_union_of_disjoint]
    exact disjoint_left.mpr fun _ h l => not_lt.mpr (mem_filter.mp l).2.1 (mem_filter.mp h).2.2.2
  have sq (x : ℤ) : #(A.filter fun y => f x ≤ y) =
      #(A.filter (slots E f x)) + #(A.filter (good x)) := by
    unfold slots
    dsimp only [good]
    rw [← filter_filter, ← filter_filter,add_comm,card_filter_add_card_filter_not]
  change ∑ x ∈ A, #(A.filter fun y => x < y ∧ E x y) ≤ ∑ x ∈ A, #(A.filter fun y => f x ≤ y)
  simp_rw [sp,sq,sum_add_distrib]
  exact Nat.add_le_add_right less _
end H3Stair
end

section
-- StairRoute
/-! A finite graph with a locally paid periodic layout has a sparse half. -/
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
namespace H3Stair

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : ℤ → V) (k : ℕ)

/-- The cost on the ordered interval counts each induced edge just once. -/
lemma cost (t : ℤ) (inj : Set.InjOn v (↑(Ico t (t+k)) : Set ℤ)) :
    (G.induce (↑((Ico t (t+k)).image v) : Set V)).edgeSet.ncard =
      count (fun x y => G.Adj (v x) (v y)) k t := by
  let I := Ico t (t+k)
  let A := I.image v
  have he := two_mul_induce_edgeSet_ncard G A
  have h (i : ℤ) : #(A.filter (G.Adj (v i))) =
      #(I.filter fun j => i < j ∧ G.Adj (v i) (v j)) +
      #(I.filter fun j => j < i ∧ G.Adj (v j) (v i)) := by
    have h1 : #(A.filter (G.Adj (v i))) = #(I.filter fun j => G.Adj (v i) (v j)) := by
      dsimp [A]
      rw [filter_image, card_image_of_injOn]
      exact inj.mono (filter_subset _ _)
    have eq : (I.filter fun j => G.Adj (v i) (v j)) =
        (I.filter fun j => i < j ∧ G.Adj (v i) (v j)) ∪
        (I.filter fun j => j < i ∧ G.Adj (v j) (v i)) := by
      ext j; simp only [mem_filter,mem_union]
      constructor
      · rintro ⟨hj,ha⟩
        rcases lt_trichotomy i j with h|rfl|h
        · exact .inl ⟨hj,h,ha⟩
        · exact (G.loopless.irrefl _ ha).elim
        · exact .inr ⟨hj,h,ha.symm⟩
      · rintro (⟨hj,_,ha⟩|⟨hj,_,ha⟩)
        · exact ⟨hj,ha⟩
        · exact ⟨hj,ha.symm⟩
    rw [h1,eq,card_union_of_disjoint]
    exact disjoint_left.mpr fun j a b => (mem_filter.mp a).2.1.not_ge (mem_filter.mp b).2.1.le
  have sym : ∑ i ∈ I, #(I.filter fun j => j < i ∧ G.Adj (v j) (v i)) =
      ∑ i ∈ I, #(I.filter fun j => i < j ∧ G.Adj (v i) (v j)) := by
    simp_rw [card_filter]; rw [sum_comm]
  have r : ∑ u ∈ A, #(A.filter (G.Adj u)) = ∑ i ∈ I, #(A.filter (G.Adj (v i))) := sum_image inj
  rw [r, sum_congr rfl (fun i _ => h i),sum_add_distrib,sym,← two_mul] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

lemma integral (f : ℤ → ℤ) (hf : ∀ x, x < f x) (mono : Monotone f)
    {t h : ℤ} (ht : t < h) (hmin : ∀ x, t ≤ x → x < h → f x < t+k) (hs : t+k ≤ f h) :
    (budget f k t : ℤ) = ∑ i ∈ range (h-t).toNat, (t+k - f (t+i)) := by
  have hh : h ≤ t+k := by
    by_contra! hp
    have := hmin (t+k) (by omega) hp; have := hf (t+k); omega
  let b := fun x : ℤ => #((Ico t (t+k)).filter fun y => f x ≤ y)
  have hb (x : ℤ) (hx : t ≤ x) : (b x : ℤ) = max (t+k-f x) 0 := by
    have hset : ((Ico t (t+k)).filter fun y => f x ≤ y) = Ico (f x) (t+k) := by
      ext y; simp only [mem_filter,mem_Ico];have := hf x; omega
    dsimp only [b]; rw [hset, Int.card_Ico]; omega
  have cut : (budget f k t : ℤ) = ∑ x ∈ Ico t h, (b x : ℤ) := by
    unfold budget
    rw [Nat.cast_sum]
    symm
    apply sum_subset (Ico_subset_Ico_right hh)
    intro i him hn
    obtain ⟨ha,hb'⟩ := mem_Ico.mp him
    have he : h ≤ i := by simp only [mem_Ico] at hn; omega
    have h1 := hb i ha
    have h2 := hs.trans (mono he)
    change (b i : ℤ) = 0
    omega
  rw [cut]
  symm
  refine sum_bij (fun i _ => t+(i:ℤ)) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Ico]; omega
  · intro i _ j _ he; omega
  · intro i hi
    rw [mem_Ico] at hi
    refine ⟨(i-t).toNat, mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [mem_range] at hi
    have hm := hmin (t+i) (by omega) (by omega)
    rw [hb _ (by omega)]; omega

/-- No degree or colouring assumptions. The remaining task for a graph is to exhibit
a periodic ordering and a frontier passing the reserve, span and total budget checks. -/
theorem sparse_of_layout {n e : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hk : k = n/2)
    (inj : ∀ t : ℤ, Set.InjOn v (↑(Ico t (t+k)) : Set ℤ))
    (f : ℤ → ℤ) (hf : ∀ x, x < f x) (mono : Monotone f)
    (per : ∀ x, f (x+n) = f x + n)
    (tot : 2 * (∑ i : Fin n, ((i.val : ℤ) + k - f i.val)) + (n : ℤ) ≤ 2*(e : ℤ))
    (low : 5*e < n^2)
    {α : Type} (key : ℤ → α) (R C : ℤ → Finset ℤ)
    (data : Local (fun x y => G.Adj (v x) (v y)) f k key R C) :
    ∃ U : Set V, U.ncard = Fintype.card V / 2 ∧ 50*(G.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! dense
  have heavy (t : ℤ) : (n:ℤ)^2 < 50 * (budget f k t : ℤ) := by
    let U := (Ico t (t+k)).image v
    have hu : (↑U : Set V).ncard = Fintype.card V / 2 := by
      rw [Set.ncard_coe_finset, card_image_of_injOn (inj t), Int.card_Ico]; omega
    have hit := dense (↑U) hu
    rw [hn, cost G v k t (inj t)] at hit
    have hh := hit.trans_le (Nat.mul_le_mul_left 50 (pay _ _ k _ _ _ data hf t))
    exact_mod_cast hh
  have strict (t : ℤ) : f t ≤ t+k-1 := by
    by_contra! ht
    have zero : budget f k t = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have h := mono (mem_Ico.mp hx).1
      apply card_eq_zero.mpr
      ext y; simp only [mem_filter,mem_Ico,notMem_empty,iff_false]; omega
    have := heavy t; rw [zero, Nat.cast_zero, mul_zero] at this; exact not_lt.mpr (sq_nonneg _) this
  apply H3Boundary.paid_orbit (n := n) (k := k) hn2 (by omega) (by omega) low f
    (fun _ => 0) (fun _ => True) trivial (by intros; trivial) (by intros; rfl)
    per hf strict (by simpa using tot)
  intro t _ h ht hmin hs
  simpa only [integral k f hf mono ht hmin hs,add_zero] using heavy t

end H3Stair
end

section
-- Frontier
/-! The ordered neighbourhoods from the two shores give a monotone frontier. -/
open Finset SimpleGraph H3Boundary
namespace H3Layout.Rank.Lift
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}
    {l : Rank c} (h : l.Lift)
open scoped Classical
noncomputable section

lemma lm (x : ℤ) : h.L x ≤ x ∧ x < h.M x := by have := h.atX x; omega
lemma mu (x : ℤ) : h.M x ≤ h.U x := by have := h.sizeU x; omega
lemma mper (x : ℤ) : h.M (x+Fintype.card V) = h.M x + Fintype.card V := by
  rw [(h.atX _).2,h.period,(h.atX _).2]; omega
lemma uper (x : ℤ) : h.U (x+Fintype.card V) = h.U x + Fintype.card V := by
  rw [h.sizeU,h.period,h.mper,h.sizeU x]; omega

def patch (x : ℤ) : Finset ℤ := (Ico (h.M x) (h.U x)).filter fun y => h.v y ∈ l.row (h.v x)
def f (x : ℤ) : ℤ := (insert (h.U x) (h.patch x)).min' (insert_nonempty _ _)

lemma between (x : ℤ) : h.M x ≤ h.f x ∧ h.f x ≤ h.U x := by
  have hc : h.f x ∈ insert (h.U x) (h.patch x) := min'_mem _ _
  refine ⟨?_,min'_le _ _ (mem_insert_self _ _)⟩
  rcases mem_insert.mp hc with he|hm
  · exact he.ge.trans' (h.mu x)
  · exact (mem_Ico.mp (mem_filter.mp hm).1).1

lemma right {x y z : ℤ} (hy : h.M x ≤ y) (hyz : y ≤ z) (hz : z < h.U x)
    (he : h.v y ∈ l.row (h.v x)) : h.v z ∈ l.row (h.v x) := by
  rcases hyz.eq_or_lt with rfl | hlt
  · exact he
  obtain ⟨cy,ly,my,_⟩ := h.next hy (hlt.trans hz)
  obtain ⟨cz,lz,mz,_⟩ := h.next (hy.trans hlt.le) hz
  have ey := h.atX y; have ez := h.atX z
  have dd := l.ord (cy.trans cz.symm) (by omega)
  rcases he with ⟨_,hy⟩|⟨_,hy⟩
  · exact Or.inl ⟨cz,by omega⟩
  · exact Or.inr ⟨cz,hy.trans_le dd.2⟩

lemma iff_f (x y : ℤ) : h.f x ≤ y ↔ h.U x ≤ y ∨
    (h.M x ≤ y ∧ h.v y ∈ l.row (h.v x)) := by
  constructor
  · intro hle
    by_cases hu : h.U x ≤ y
    · exact .inl hu
    have hm := (h.between x).1
    have hc : h.f x ∈ insert (h.U x) (h.patch x) := min'_mem _ _
    rcases mem_insert.mp hc with he | hn
    · omega
    exact .inr ⟨hm.trans hle,h.right hm hle (lt_of_not_ge hu) (mem_filter.mp hn).2⟩
  · rintro (hu|⟨hy,he⟩)
    · exact (h.between x).2.trans hu
    by_cases hu : h.U x ≤ y
    · exact (h.between x).2.trans hu
    exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨hy,lt_of_not_ge hu⟩,he⟩))

lemma fper (x : ℤ) : h.f (x+Fintype.card V) = h.f x + Fintype.card V := by
  have hx (y : ℤ) : h.f (x+Fintype.card V) ≤ y + Fintype.card V ↔ h.f x ≤ y := by
    rw [h.iff_f, h.iff_f x, h.mper, h.uper, h.period, h.period,add_le_add_iff_right,
      add_le_add_iff_right]
  have := hx (h.f x)
  have := hx (h.f (x+Fintype.card V) - Fintype.card V)
  omega

lemma fmono : Monotone h.f := by
  apply monotone_int_of_le_succ
  intro x
  by_cases he : h.U x ≤ h.f (x+1)
  · exact (h.between x).2.trans he
  apply (h.iff_f x _).mpr
  have hx := h.lm x
  have ha := h.between (x+1)
  have ha' := h.lm (x+1)
  have hc : x+1 < h.M x := by
    by_contra! hx'
    have := h.next hx' (show x+1 < h.U x by omega)
    omega
  obtain ⟨c1,l1,m1,u1⟩ := h.here (show h.L x ≤ x+1 by omega) hc
  have he' := (h.iff_f (x+1) _).mp (le_refl (h.f (x+1)))
  have d := l.ord c1.symm (by have := h.atX x; have := h.atX (x+1); omega)
  right
  refine ⟨by omega,?_⟩
  rcases he' with he' | ⟨_,⟨cb,hb⟩|⟨cb,hb⟩⟩
  · omega
  · exact .inl ⟨cb.trans (by rw [c1]),hb.trans_le d.1⟩
  · exact .inr ⟨cb.trans (by rw [c1]),by have := h.atX x; have := h.atX (x+1); omega⟩

lemma patch_card (x : ℤ) : #(h.patch x) = (l.row (h.v x)).ncard := by
  have hh : (h.patch x).image h.v = (l.row (h.v x)).toFinset := by
    ext b
    rw [mem_image,Set.mem_toFinset]
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (mem_filter.mp hy).2
    · intro hb
      have col : c b = c (h.v x) + 1 := hb.elim And.left And.left
      obtain ⟨y,hy,hu,rfl⟩ := h.across x b col
      exact ⟨y,mem_filter.mpr ⟨mem_Ico.mpr ⟨hy,hu⟩,hb⟩,rfl⟩
  rw [Set.ncard_eq_toFinset_card',← hh,card_image_of_injOn]
  intro a ha b hb he
  have := mem_Ico.mp (mem_filter.mp ha).1
  have := mem_Ico.mp (mem_filter.mp hb).1
  have := h.bound x; have := h.lm x
  exact h.einj he (by omega) (by omega)

lemma f_eq (x : ℤ) : h.f x = h.U x - (l.row (h.v x)).ncard := by
  have hp : h.patch x = Ico (h.f x) (h.U x) := by
    ext y; simp only [patch,mem_filter,mem_Ico,h.iff_f]
    by_cases hy : y < h.U x
    · simp [hy,not_le.mpr hy]
    · simp [hy]
  rw [← h.patch_card,hp,Int.card_Ico]
  have := h.between x; omega

end
end H3Layout.Rank.Lift
end

section
-- Reserves
/-! Local compensation for missing positions in the two Ferrers envelopes. -/
namespace H3Layout.Rank.Lift
open SimpleGraph Finset H3Boundary H3Stair
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}
    {l : Rank c} (h : l.Lift)

def out (x : ℤ) := (Ico (h.M x) (h.U x)).filter fun y => G.Adj (h.v x) (h.v y)
def ins (y : ℤ) := (Ico (h.U y - (Fintype.card V)) (h.L y)).filter fun x => G.Adj (h.v x) (h.v y)
def p (x : ℤ) := Ico (h.U x - od c (h.v x)) (h.U x)
def q (y : ℤ) := Ico (h.U y - (Fintype.card V)) (h.U y - (Fintype.card V) + idg c (h.v y))
def rsv (x : ℤ) := h.p x \ h.out x
def csv (y : ℤ) := h.q y \ h.ins y
def tag (x : ℤ) := (h.M x,od c (h.v x))

lemma outcard (x : ℤ) : #(h.out x) = od c (h.v x) := by
  have hh : (h.out x).image h.v = (outS G c (h.v x)).toFinset := by
    ext b; rw [mem_image,Set.mem_toFinset]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨ha,hb⟩ := mem_filter.mp hy
      obtain ⟨hs,he⟩ := mem_Ico.mp ha
      exact ⟨(h.next hs he).1,hb⟩
    · intro hb
      obtain ⟨y,hy,hu,rfl⟩ := h.across x b hb.1
      exact ⟨y,mem_filter.mpr ⟨mem_Ico.mpr ⟨hy,hu⟩,hb.2⟩,rfl⟩
  unfold od
  rw [Set.ncard_eq_toFinset_card',← hh,card_image_of_injOn]
  intro a ha b hb he
  have := mem_Ico.mp (mem_filter.mp ha).1
  have := mem_Ico.mp (mem_filter.mp hb).1
  have := h.bound x; have := h.lm x
  exact h.einj he (by omega) (by omega)

lemma incard (y : ℤ) : #(h.ins y) = idg c (h.v y) := by
  have hh : (h.ins y).image h.v = (inS G c (h.v y)).toFinset := by
    ext a; rw [mem_image,Set.mem_toFinset]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      obtain ⟨hs,he⟩ := mem_Ico.mp ha
      exact ⟨eq_sub_iff_add_eq.mpr (h.prev hs he).1.symm,hb.symm⟩
    · intro ha
      obtain ⟨x,hx,hu,rfl⟩ := h.before y a (eq_sub_iff_add_eq.mp ha.1).symm
      exact ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨hx,hu⟩,ha.2.symm⟩,rfl⟩
  unfold idg
  rw [Set.ncard_eq_toFinset_card',← hh,card_image_of_injOn]
  intro a ha b hb he
  have := mem_Ico.mp (mem_filter.mp ha).1
  have := mem_Ico.mp (mem_filter.mp hb).1
  have := h.mu y; have := h.lm y
  exact h.einj he (by omega) (by omega)

lemma locP {x y : ℤ} (hp : y ∈ h.p x) :
    h.M x ≤ y ∧ y < h.U x ∧ l.P (h.v x) (h.v y) := by
  have h0 := card_le_card (show h.out x ⊆ Ico (h.M x) (h.U x) from filter_subset _ _)
  rw [h.outcard,Int.card_Ico] at h0
  obtain ⟨ha,hb⟩ := mem_Ico.mp hp
  have hmx : h.M x ≤ y := by have := h.mu x; omega
  obtain ⟨hc,_,hm,_⟩ := h.next hmx hb
  exact ⟨hmx,hb,hc,by have := h.atX y; omega⟩

lemma locQ {x y : ℤ} (hq : x ∈ h.q y) :
    h.U y - (Fintype.card V) ≤ x ∧ x < h.L y ∧ l.Q (h.v x) (h.v y) := by
  have h0 := card_le_card (show h.ins y ⊆ Ico (h.U y-(Fintype.card V)) (h.L y) from filter_subset _ _)
  rw [h.incard,Int.card_Ico] at h0
  obtain ⟨ha,hb⟩ := mem_Ico.mp hq
  have hly : x < h.L y := by have := h.bound y; omega
  obtain ⟨hc,_,_,hu⟩ := h.prev ha hly
  exact ⟨ha,hly,hc,by have := h.atX x; omega⟩

lemma miss {x y : ℤ} (hbad : holes (fun x y => G.Adj (h.v x) (h.v y)) h.f x y) :
    y ∈ h.out x ∧ y ∉ h.p x ∧ x ∈ h.ins y ∧ x ∉ h.q y := by
  obtain ⟨hlt,he,hs⟩ := hbad
  have hm : h.M x ≤ y := by
    by_contra! ht
    have hc := (h.here (le_trans (h.lm x).1 hlt.le) ht).1
    exact c.valid he hc.symm
  have hu : y < h.U x := hs.trans_le (h.between x).2
  obtain ⟨hc,hl,hm',hu'⟩ := h.next hm hu
  have nrow := fun (hr : h.v y ∈ l.row (h.v x)) => hs.not_ge ((h.iff_f x y).mpr (.inr ⟨hm,hr⟩))
  have := h.lm x
  exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hm,hu⟩,he⟩,
    fun hq => nrow (.inl (h.locP hq).2.2),
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,he⟩,
    fun hq => nrow (.inr (h.locQ hq).2.2)⟩

lemma swapcount {A B : Finset ℤ} (he : #A = #B) : #(A \ B) = #(B \ A) := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

lemma cert (sp : l.span) (al : l.align) :
    Local (fun x y => G.Adj (h.v x) (h.v y)) h.f ((Fintype.card V) / 2) h.tag h.rsv h.csv := by
  constructor
  · intro x
    have sz : #(h.p x) = #(h.out x) := by rw [h.outcard,p,Int.card_Ico]; omega
    unfold rsv; rw [swapcount sz]
    apply card_le_card
    intro y hy
    have hh := h.miss (mem_filter.mp hy).2
    exact mem_sdiff.mpr ⟨hh.1,hh.2.1⟩
  · intro y
    have sz : #(h.q y) = #(h.ins y) := by rw [h.incard,q,Int.card_Ico]; omega
    unfold csv; rw [swapcount sz]
    apply card_le_card
    intro x hx
    exact mem_sdiff.mpr (h.miss (mem_filter.mp hx).2).2.2
  · intro x b hb
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hb
    obtain ⟨hl,hu,he⟩ := h.locP hp
    exact ⟨(h.iff_f x b).mpr (.inr ⟨hl,.inl he⟩),fun e =>
      hn (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,e⟩)⟩
  · intro y a ha
    obtain ⟨hq,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hl,hu,he⟩ := h.locQ hq
    obtain ⟨_,hl',hm',hu'⟩ := h.prev hl hu
    exact ⟨(h.iff_f a y).mpr (.inr ⟨by have := h.lm y; omega,.inr he⟩),fun e =>
      hn (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,e⟩)⟩
  · intro x y bad _ a ha z hz b hb
    obtain ⟨_,_,hx,hnx⟩ := h.miss bad
    obtain ⟨hix,he⟩ := mem_filter.mp hx
    obtain ⟨xl,xu⟩ := mem_Ico.mp hix
    obtain ⟨xcol,xl',_,xpos⟩ := h.prev xl xu
    obtain ⟨aq,an⟩ := mem_sdiff.mp ha
    obtain ⟨alow,ahigh,aq'⟩ := h.locQ aq
    obtain ⟨acol,al',_,apos⟩ := h.prev alow ahigh
    have ha' : ¬ G.Adj (h.v a) (h.v y) :=
      fun he => an (mem_filter.mpr ⟨mem_Ico.mpr ⟨alow,ahigh⟩,he⟩)
    have ca : c (h.v x) = c (h.v a) := add_right_cancel (xcol.symm.trans acol)
    have px : l.pre (h.v a) < l.pre (h.v x) := by
      have := h.atX a; have := h.atX x
      unfold q at hnx aq; rw [mem_Ico] at hnx aq; omega
    have d := al (h.v x) (h.v a) (h.v y) ca px he xcol ha'
    have em : h.M z = h.M x := congrArg Prod.fst hz
    have ed : od c (h.v z) = od c (h.v x) := congrArg Prod.snd hz
    have cz : c (h.v z) = c (h.v x) := by
      have := h.lm x; have := h.lm z
      rcases le_total x z with hle|hle
      · exact (h.here (x := x) (y := z) (by omega) (by omega)).1
      · exact (h.here (x := z) (y := x) (by omega) (by omega)).1.symm
    obtain ⟨bp,bn⟩ := mem_sdiff.mp hb
    obtain ⟨bl,bu,bp'⟩ := h.locP bp
    have hbn : ¬ G.Adj (h.v z) (h.v b) :=
      fun he => bn (mem_filter.mpr ⟨mem_Ico.mpr ⟨bl,bu⟩,he⟩)
    have small := sp _ _ bp' hbn _ (cz.trans ca).symm (d.trans ed.symm)
    have rel := (h.next bl bu).2.1
    have := h.atX a; have := h.atX b
    exact ⟨Prod.ext (al'.symm.trans xl') d,.inr (by omega)⟩
end
end H3Layout.Rank.Lift
end

section
-- Period
/-! Counting within a colour and across consecutive colours pays for one period. -/
namespace H3Layout.Rank
open SimpleGraph Finset H3Boundary H3Stair
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)} (l : Rank c)

lemma front (x : V) : #(univ.filter fun y => c y = c x ∧ l.pre y < l.pre x) = l.pre x := by
  refine (card_bij (fun y _ => l.pre y) ?_ ?_ ?_).trans (card_range (l.pre x))
  · intro y hy; exact mem_range.mpr (mem_filter.mp hy).2.2
  · intro y hy z hz he
    exact l.inj ((mem_filter.mp hy).2.1.trans (mem_filter.mp hz).2.1.symm) he
  · intro i hi
    have ih := mem_range.mp hi
    obtain ⟨y,hc,he⟩ := l.onto (c x) i (by have := l.size x; omega)
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hc,by omega⟩,he⟩

lemma back (x : V) : #(univ.filter fun y => c x = c y ∧ l.pre x < l.pre y) = l.post x := by
  refine (card_bij (fun y _ => l.pre y - (l.pre x + 1)) ?_ ?_ ?_).trans (card_range _)
  · intro y hy
    obtain ⟨_,he,hh⟩ := mem_filter.mp hy
    have hs := l.size y;rw [← he] at hs
    exact mem_range.mpr (by have := l.size x; omega)
  · intro y hy z hz he
    obtain ⟨_,cy,py⟩ := mem_filter.mp hy
    obtain ⟨_,cz,pz⟩ := mem_filter.mp hz
    exact l.inj (cy.symm.trans cz) (by omega)
  · intro i hi
    have ih := mem_range.mp hi
    obtain ⟨y,hc,he⟩ := l.onto (c x) (i+l.pre x+1) (by have := l.size x; omega)
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hc.symm,by omega⟩,by omega⟩

lemma same_sum : ∑ x, l.pre x = ∑ x, l.post x := by
  calc
    _ = ∑ x, #(univ.filter fun y => c y = c x ∧ l.pre y < l.pre x) :=
      sum_congr rfl fun x _ => (l.front x).symm
    _ = ∑ x, #(univ.filter fun y => c x = c y ∧ l.pre x < l.pre y) := by
      simp_rw [card_filter]; rw [sum_comm]
    _ = _ := sum_congr rfl fun x _ => l.back x

lemma co_eq (c : G.Coloring (Fin 3)) (i : Fin 3) : (co c i).ncard =
    #(univ.filter fun y => c y = i) := by
  have e : co c i = (↑(univ.filter fun y => c y = i) : Set V) := by ext; simp [co]
  rw [e,Set.ncard_coe_finset]

lemma diff_sum (c : G.Coloring (Fin 3)) :
    ∑ x, (co c (c x + 1)).ncard = ∑ x, (co c (c x - 1)).ncard := by
  simp_rw [co_eq,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [eq_sub_iff_add_eq,eq_comm]

lemma three_cols (c : G.Coloring (Fin 3)) (x : V) :
    (co c (c x)).ncard + (co c (c x+1)).ncard + (co c (c x-1)).ncard = (Fintype.card V) := by
  have facts : ∀ i j : Fin 3, (if i=j then 1 else 0) + (if i=j+1 then 1 else 0) +
      (if i=j-1 then 1 else 0) = 1 := by decide
  simp_rw [co_eq,card_filter,← sum_add_distrib,facts]
  simp

lemma layout_size : 2 * (∑ x, (1 + l.post x + (co c (c x+1)).ncard)) = (Fintype.card V)*(Fintype.card V) + (Fintype.card V) := by
  have t := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => three_cols c x)
  simp_rw [← l.size, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at t
  rw [l.same_sum,diff_sum c] at t
  simp_rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  rw [diff_sum c]
  omega

namespace Lift
variable {l : Rank c} (h : l.Lift)

lemma total :
    2 * (∑ i : Fin (Fintype.card V), ((i.val : ℤ) + (↑((Fintype.card V)/2) : ℤ) - h.f i.val)) + ((Fintype.card V) : ℤ) ≤ 2*(l.area : ℤ) := by
  let price (x : V) := 1 + l.post x + (co c (c x+1)).ncard
  have one (i : Fin (Fintype.card V)) : ((i.val : ℤ) + (↑((Fintype.card V)/2) : ℤ) - h.f i.val) =
      (↑((Fintype.card V)/2) : ℤ) - (price (h.rep i) : ℤ) + (l.row (h.rep i)).ncard := by
    rw [h.f_eq, h.sizeU, (h.atX i.val).2, h.repr]
    dsimp only [price]; push_cast; ring
  have tr : 2 * (∑ x, (price x : ℤ)) = ((Fintype.card V):ℤ)*(Fintype.card V) + (Fintype.card V) := by
    exact_mod_cast (show 2 * (∑ x, price x) = (Fintype.card V)*(Fintype.card V)+(Fintype.card V) from l.layout_size)
  have rate := mul_le_mul_of_nonneg_left
    (show 2 * (↑((Fintype.card V)/2) : ℤ) ≤ (Fintype.card V) by omega) (Int.natCast_nonneg (Fintype.card V))
  have un (b : V → ℤ) : ∑ i, b (h.rep i) = ∑ x, b x := Equiv.sum_comp h.rep b
  simp_rw [one,sum_add_distrib, sum_sub_distrib]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    un (fun x => (price x : ℤ)), un (fun x => ((l.row x).ncard : ℤ))]
  unfold area
  rw [Nat.cast_sum]
  linarith only [tr,rate]

include h in
theorem sparse (hn : 2 ≤ (Fintype.card V)) (sp : l.span) (al : l.align) (a : 5*l.area < (Fintype.card V)^2) :
    ∃ U : Set V, U.ncard = (Fintype.card V) / 2 ∧ 50*(G.induce U).edgeSet.ncard ≤ (Fintype.card V) ^ 2 := by
  apply sparse_of_layout G h.v ((Fintype.card V)/2) rfl hn rfl _
    h.f (fun x => (h.lm x).2.trans_le (h.between x).1) h.fmono h.fper h.total a
    h.tag h.rsv h.csv (h.cert sp al)
  intro t x hx y hy e
  have := mem_Ico.mp hx; have := mem_Ico.mp hy
  exact h.einj e (by omega) (by omega)
end Lift
end
end H3Layout.Rank
end

section
-- Finish
/-! From an arbitrary properly three-coloured graph to the ordered case.
No prescribed cycle, divisibility condition, or connectedness is needed. -/
open SimpleGraph H3Boundary OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1
namespace H3Layout
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

lemma global_small (hge : ∀ v, (Fintype.card V) ≤ 3*(G.neighborSet v).ncard) (dense : Large.Heavy G) :
    small G c := by
  intro w hw
  let f : Fin 3 → Fin 3 := fun i => i - c (w 0)
  let c' : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk (fun v => f (c v))
    (fun {u v} h he => c.valid h (sub_left_inj.mp he))
  have hmax' : ∀ u v : V, c' u ≠ c' v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z :=
    fun u v hn => hw.max u v (fun he => hn (congrArg f he))
  have hcol : ∀ i : Fin 6, c' (w i) = Fin.ofNat 3 i.val := by
    intro i
    change c (w i) - c (w 0) = _
    rw [hw.col i, add_sub_cancel_left]
  exact large_component_bound G c' w hw.tf hmax' hcol hw.adj hge dense

lemma super_heavy (dense : Large.Heavy G) (H : SimpleGraph V) (gh : G ≤ H) :
    Large.Heavy H := by
  classical
  intro U hu
  have hm : (G.induce U).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard := by
    have h1 := two_mul_induce_edgeSet_ncard G U.toFinset
    have h2 := two_mul_induce_edgeSet_ncard H U.toFinset
    rw [Set.coe_toFinset] at h1 h2
    have hle : ∑ u ∈ U.toFinset, (U.toFinset.filter (G.Adj u)).card ≤
        ∑ u ∈ U.toFinset, (U.toFinset.filter (H.Adj u)).card :=
      Finset.sum_le_sum (fun u _ => Finset.card_le_card (fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv'.1, gh hv'.2⟩))
    omega
  exact (dense U hu).trans_le (Nat.mul_le_mul_left _ hm)

def HasOrder (G : SimpleGraph V) (c : G.Coloring (Fin 3)) : Prop :=
  ∃ l : Rank c, Nonempty l.Lift ∧ 5*l.area < (Fintype.card V)^2

lemma contradiction (hTF : G.CliqueFree 3) (hge : ∀ v, (Fintype.card V) ≤ 3*(G.neighborSet v).ncard)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (dense : Large.Heavy G) (ho : HasOrder G c) : False := by
  obtain ⟨l,⟨h⟩,low⟩ := ho
  have hn := twelve_le_card G hTF dense
  obtain ⟨U,hs,hu⟩ := h.sparse (by omega)
    (span_of_small l hTF hmax hge (global_small hge dense)) (align_of_tf l hTF hmax hge) low
  exact hu.not_gt (dense U (by omega))

lemma allcols (c : G.Coloring (Fin 3)) (ht : G.CliqueFree 3) (hh : Large.Heavy G) :
    ∀ i : Fin 3, ∃ v, c v = i := by
  intro i
  have h1 := three_col_class_gt G ht hh c i
  have hp : 0 < {v : V | c v = i}.ncard := by omega
  by_contra! hempty
  have he : {v : V | c v = i} = ∅ := by ext v; simp [hempty v]
  rw [he,Set.ncard_empty] at hp; omega

lemma saturate (col : G.Colorable 3) (ht : G.CliqueFree 3)
    (hg : ∀ v, (Fintype.card V) ≤ 3*(G.neighborSet v).ncard) (hh : Large.Heavy G) :
    ∃ (H : SimpleGraph V) (d : H.Coloring (Fin 3)), H.CliqueFree 3 ∧
      (∀ u v : V, d u ≠ d v → ¬ H.Adj u v → ∃ z : V, H.Adj u z ∧ H.Adj v z) ∧
      (∀ v, (Fintype.card V) ≤ 3*(H.neighborSet v).ncard) ∧ Large.Heavy H := by
  obtain ⟨cc⟩ := col
  obtain ⟨H,hgh,htf,hc,hm⟩ :=
    exists_maximal_threeColorable_triangleFree G ht (fun v => cc v) (fun _ _ he => cc.valid he)
  let d : H.Coloring (Fin 3) := SimpleGraph.Coloring.mk (fun v => cc v) (fun {u v} he => hc u v he)
  refine ⟨H,d,htf,hm,?_,super_heavy hh H hgh⟩
  intro v
  exact (hg v).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (show G.neighborSet v ⊆ H.neighborSet v
    from fun _ h => hgh h)))
end H3Layout
end

section
-- LiftRank
/-! # A degree ordering on each colour class -/

open SimpleGraph H3Boundary OMA.R_Erdos128_erdos_128_R2

namespace H3Layout

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

/-- Sorting by descending out-degree also sorts by ascending in-degree. -/
theorem exists_rank (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) :
    Nonempty (Rank c) := by
  classical
  let _ : (i : Fin 3) → Fintype (co c i) := fun _ => Fintype.ofFinite _
  have card (i : Fin 3) : Fintype.card (co c i) = (co c i).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let key (i : Fin 3) (x : co c i) := Fintype.card V - od c x.val
  choose e he using fun i => exists_sorted_equiv (key i)
  let pre (x : V) := ((e (c x)).symm ⟨x, rfl⟩).val
  have hp (i : Fin 3) (x : co c i) : pre x.val = ((e i).symm x).val := by
    rcases x with ⟨x, hx⟩
    change c x = i at hx
    subst i
    rfl
  refine ⟨⟨pre, fun x => (co c (c x)).ncard - pre x - 1, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have h : pre x < Fintype.card (co c (c x)) := ((e (c x)).symm ⟨x, rfl⟩).isLt
    rw [card] at h
    omega
  · intro x y h heq
    let a : co c (c y) := ⟨x, h⟩
    let b : co c (c y) := ⟨y, rfl⟩
    change pre a.val = pre b.val at heq
    rw [hp _ a, hp _ b] at heq
    exact congrArg Subtype.val ((e (c y)).symm.injective (Fin.ext heq))
  · intro i r hr
    rw [← card] at hr
    let j : Fin (Fintype.card (co c i)) := ⟨r, hr⟩
    refine ⟨(e i j).val, (e i j).property, ?_⟩
    rw [hp i (e i j), Equiv.symm_apply_apply]
  · intro x y h hlt
    let a : co c (c y) := ⟨x, h⟩
    let b : co c (c y) := ⟨y, rfl⟩
    change pre a.val < pre b.val at hlt
    rw [hp _ a, hp _ b] at hlt
    have hk := he (c y) ((e (c y)).symm a) ((e (c y)).symm b) hlt.le
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hk
    change Fintype.card V - od c x ≤ Fintype.card V - od c y at hk
    have hy : od c y ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    have hdeg : od c y ≤ od c x := by omega
    exact ⟨hdeg, le_of_not_gt fun hh =>
      hdeg.not_gt ((outS_ncard_lt_iff_inS_ncard_lt hTF hmax hge h).mpr hh)⟩

end H3Layout
end

section
-- Lift
/-! # The periodic order of a ranked three-colouring

Concatenate the colour classes in order 0, 1, 2 to get one period. The origin
of a block is determined modulo the period by its colour. This gives a common
lookup rule for the current block and its two neighbours.
-/

open SimpleGraph

namespace H3Layout

variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

namespace Rank

private def off (w : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  ![0, w 0, w 0 + w 1] i

private lemma off_le (w : Fin 3 → ℕ) (i : Fin 3) :
    off w i + w i ≤ w 0 + w 1 + w 2 := by
  fin_cases i <;> simp [off]; omega

private lemma off_unique (w : Fin 3 → ℕ) (i j : Fin 3) (a b : ℕ)
    (ha : a < w i) (hb : b < w j) (he : off w i + a = off w j + b) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [off] at * <;> omega

private lemma off_step (w : Fin 3 → ℕ) (i : Fin 3) :
    (off w i : ℤ) + w i ≡ (off w (i+1) : ℤ) [ZMOD ↑(w 0 + w 1 + w 2)] := by
  rw [Int.modEq_iff_dvd]
  fin_cases i <;> simp [off]
  exact ⟨-1, by ring⟩

private lemma sum_three (w : Fin 3 → ℕ) (i : Fin 3) :
    w i + w (i+1) + w (i+1+1) = w 0 + w 1 + w 2 := by
  fin_cases i <;> simp <;> omega

private lemma card_three (c : G.Coloring (Fin 3)) :
    (co c 0).ncard + (co c 1).ncard + (co c 2).ncard = Fintype.card V := by
  classical
  let _ : (i : Fin 3) → Fintype (co c i) := fun _ => Fintype.ofFinite _
  let e : (Σ i : Fin 3, ↥(co c i)) ≃ V := Equiv.sigmaFiberEquiv (fun x => c x)
  have h := Fintype.card_congr e
  rw [Fintype.card_sigma, Fin.sum_univ_three] at h
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using h

private lemma coordinates (l : Rank c) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ a : V,
      (e a).val = off (fun i => (co c i).ncard) (c a) + l.pre a := by
  let w (i : Fin 3) := (co c i).ncard
  have ht : w 0 + w 1 + w 2 = Fintype.card V := card_three c
  have hpre (a : V) : l.pre a < w (c a) := by
    change l.pre a < (co c (c a)).ncard
    rw [← l.size a]
    omega
  let f (a : V) : Fin (Fintype.card V) :=
    ⟨off w (c a) + l.pre a, by
      have := off_le w (c a)
      have := hpre a
      omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h : off w (c a) + l.pre a = off w (c b) + l.pre b := congrArg Fin.val hab
    have hc := off_unique w _ _ _ _ (hpre a) (hpre b) h
    rw [hc] at h
    exact l.inj hc (Nat.add_left_cancel h)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, (Fintype.card_fin _).symm⟩), fun _ => rfl⟩

private lemma periodic [Nonempty V] (e : V ≃ Fin (Fintype.card V)) :
    ∃ v : ℤ → V, ∀ x : ℤ, ((e (v x)).val : ℤ) = x % Fintype.card V := by
  have hpos : 0 < (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos
  let idx (x : ℤ) : Fin (Fintype.card V) :=
    ⟨(x % Fintype.card V).toNat, by
      have := Int.emod_lt_of_pos x hpos
      omega⟩
  refine ⟨fun x => e.symm (idx x), fun x => ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x hpos.ne')

/-- Any ranking can be lifted to a periodic order on the integers. -/
theorem nonempty_lift [Nonempty V] (l : Rank c) : Nonempty l.Lift := by
  let n : ℤ := Fintype.card V
  let w (i : Fin 3) := (co c i).ncard
  have ht : w 0 + w 1 + w 2 = Fintype.card V := card_three c
  have step (i : Fin 3) : (off w i : ℤ) + w i ≡ (off w (i+1) : ℤ) [ZMOD n] := by
    have h := off_step w i
    rw [ht] at h
    exact h
  have total (i : Fin 3) : (w i : ℤ) + w (i+1) + w (i+1+1) = n := by
    dsimp only [n]
    exact_mod_cast (sum_three w i).trans ht
  obtain ⟨e, he⟩ := coordinates l
  obtain ⟨v, hv⟩ := periodic e
  change ∀ x : ℤ, ((e (v x)).val : ℤ) = x % n at hv
  have index (x : ℤ) : x ≡ (e (v x)).val [ZMOD n] := by
    rw [hv x]
    exact (Int.mod_modEq x n).symm
  have hit (x : ℤ) (b : V) (h : x ≡ (e b).val [ZMOD n]) : v x = b := by
    apply e.injective
    apply Fin.ext
    have hb : ((e b).val : ℤ) < n := by
      dsimp only [n]
      exact_mod_cast (e b).isLt
    change x % n = ((e b).val : ℤ) % n at h
    rw [Int.emod_eq_of_lt (by positivity) hb] at h
    have := hv x
    omega
  let L (x : ℤ) := x - l.pre (v x)
  let M (x : ℤ) := L x + w (c (v x))
  let U (x : ℤ) := M x + w (c (v x)+1)
  have end_eq (x : ℤ) : U x + w (c (v x)+1+1) = L x + n := by
    dsimp only [U, M]
    have := total (c (v x))
    omega
  have prev_end (x : ℤ) : U x - n + w (c (v x)+1+1) = L x := by
    have := end_eq x
    omega
  have baseL (x : ℤ) : L x ≡ (off w (c (v x)) : ℤ) [ZMOD n] := by
    have h := index x
    rw [he, Nat.cast_add] at h
    simpa only [L, add_sub_cancel_right] using h.sub_right (l.pre (v x) : ℤ)
  have baseM (x : ℤ) : M x ≡ (off w (c (v x)+1) : ℤ) [ZMOD n] :=
    ((baseL x).add_right (w (c (v x)) : ℤ)).trans (step _)
  have baseP (x : ℤ) : U x - n ≡ (off w (c (v x)+1+1) : ℤ) [ZMOD n] := by
    have h : U x - n ≡ U x [ZMOD n] := Int.sub_emod_right _ _
    exact h.trans (((baseM x).add_right (w (c (v x)+1) : ℤ)).trans (step _))
  -- An integer block origin congruent to the offset of colour i locates
  -- every vertex of that colour and every position in its interval.
  have spot {s : ℤ} {i : Fin 3} (hs : s ≡ (off w i : ℤ) [ZMOD n])
      (b : V) (hb : c b = i) :
      s ≤ s + l.pre b ∧ s + l.pre b < s + w i ∧ v (s + l.pre b) = b := by
    have hsize : l.pre b + l.post b + 1 = w i := by rw [← hb]; exact l.size b
    refine ⟨by omega, by omega, hit _ _ ?_⟩
    rw [he, hb, Nat.cast_add]
    exact hs.add_right _
  have visit {s : ℤ} {i : Fin 3} (hs : s ≡ (off w i : ℤ) [ZMOD n])
      (y : ℤ) (hy : s ≤ y) (hy' : y < s + w i) : c (v y) = i ∧ L y = s := by
    obtain ⟨b, hb, hr⟩ := l.onto i (y-s).toNat (by change (y-s).toNat < w i; omega)
    have hvy := (spot hs b hb).2.2
    rw [show s + l.pre b = y by omega] at hvy
    dsimp only [L]
    rw [hvy]
    exact ⟨hb, by omega⟩
  refine ⟨⟨v, L, M, U, e.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    apply hit
    rw [e.apply_symm_apply]
  · intro x
    apply hit
    exact (show x+n ≡ x [ZMOD n] from Int.add_emod_right x n).trans (index x)
  · intro x y h h₁ h₂
    have hxy := index x
    rw [h] at hxy
    have hd := Int.modEq_iff_dvd.mp (hxy.trans (index y).symm)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by dsimp only [n]; omega)
    omega
  · intro x
    have hs : l.pre (v x) + l.post (v x) + 1 = w (c (v x)) := l.size _
    dsimp only [M, L]
    omega
  · intro x
    rfl
  · intro x
    change U x ≤ L x + n
    have := end_eq x
    omega
  · intro x y h₁ h₂
    obtain ⟨hc, hl⟩ := visit (baseL x) y h₁ h₂
    refine ⟨hc, hl, ?_, ?_⟩ <;> dsimp only [U, M] <;> rw [hc, hl]
  · intro x y h₁ h₂
    obtain ⟨hc, hl⟩ := visit (baseM x) y h₁ h₂
    have hm : M y = U x := by dsimp only [M]; rw [hc, hl]
    refine ⟨hc, hl, hm, ?_⟩
    dsimp only [U]
    rw [hm, hc]
    exact end_eq x
  · intro x y h₁ h₂
    rw [← prev_end y] at h₂
    obtain ⟨hc, hl⟩ := visit (baseP y) x h₁ h₂
    have hcol : c (v y) = c (v x)+1 := by
      rw [hc, (show ∀ i : Fin 3, i+1+1+1 = i by decide)]
    have hm : M x = L y := by dsimp only [M]; rw [hl, hc, prev_end]
    refine ⟨hcol, hm.symm, ?_, ?_⟩
    · dsimp only [U]
      rw [hm, ← hcol]
    · rw [hl]
      exact (sub_add_cancel _ _).symm
  · intro x b hb
    exact ⟨_, spot (baseM x) b hb⟩
  · intro y a ha
    have hcol : c a = c (v y)+1+1 := by
      rw [ha, (show ∀ i : Fin 3, i+1+1+1 = i by decide)]
    rw [← prev_end y]
    exact ⟨_, spot (baseP y) a hcol⟩

end Rank

/-- The boundary-degree and maximality hypotheses supply the ordering.
A vertex of colour zero suffices to ensure a positive period. -/
theorem exists_lift (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (hc : ∀ i : Fin 3, ∃ v : V, c v = i) : ∃ l : Rank c, Nonempty l.Lift := by
  obtain ⟨v, _⟩ := hc 0
  have : Nonempty V := ⟨v⟩
  obtain ⟨l⟩ := exists_rank hTF hmax hge
  exact ⟨l, l.nonempty_lift⟩

end H3Layout
end

section
-- AreaQuota
/-! Quotas of the two Ferrers envelopes and their relation to degree levels. -/

open SimpleGraph H3Boundary
namespace H3Layout.AreaProof
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

def pr (l : Rank c) (x : V) : Set V := {y | l.P x y}
def qr (l : Rank c) (x : V) : Set V := {y | l.Q x y}
def pc (l : Rank c) (x : V) : Set V := {y | l.P y x}
def qc (l : Rank c) (x : V) : Set V := {y | l.Q y x}

variable (l : Rank c)

/-- The last outdegree-many vertices of the next colour. -/
lemma pr_card (x : V) : (pr l x).ncard = od c x := by
  have hd : od c x ≤ (co c (c x + 1)).ncard :=
    Set.ncard_le_ncard (show outS G c x ⊆ co c (c x + 1) from fun _ h => h.1)
  refine Eq.trans ?_ (Set.ncard_Iio_nat (od c x))
  apply Set.ncard_congr (fun y _ => l.post y)
  · exact fun _ hy => hy.2
  · intro y z hy hz he
    have hc : c y = c z := hy.1.trans hz.1.symm
    apply l.inj hc
    have sy := l.size y
    rw [hc] at sy
    have sz := l.size z
    omega
  · intro b hb
    change b < od c x at hb
    obtain ⟨y, hy, ey⟩ := l.onto (c x + 1) ((co c (c x + 1)).ncard - (b + 1)) (by omega)
    have sy := l.size y
    rw [hy] at sy
    have hpost : l.post y = b := by omega
    exact ⟨y, ⟨hy, hpost ▸ hb⟩, hpost⟩

/-- The first indegree-many vertices of the previous colour. -/
lemma qc_card (x : V) : (qc l x).ncard = idg c x := by
  have hd : idg c x ≤ (co c (c x - 1)).ncard :=
    Set.ncard_le_ncard (show inS G c x ⊆ co c (c x - 1) from fun _ h => h.1)
  refine Eq.trans ?_ (Set.ncard_Iio_nat (idg c x))
  apply Set.ncard_congr (fun y _ => l.pre y)
  · exact fun _ hy => hy.2
  · intro y z hy hz he
    exact l.inj (add_right_cancel (hy.1.symm.trans hz.1)) he
  · intro b hb
    change b < idg c x at hb
    obtain ⟨y, hy, ey⟩ := l.onto (c x - 1) b (by omega)
    exact ⟨y, ⟨(eq_sub_iff_add_eq.mp hy).symm, ey ▸ hb⟩, ey⟩

omit [Fintype V] in
lemma post_rev {y z : V} (hc : c y = c z) (h : l.post y < l.post z) :
    l.pre z < l.pre y := by
  have sy := l.size y
  rw [hc] at sy
  have sz := l.size z
  omega

omit [Fintype V] in
/-- Both row slices are final segments. -/
lemma row_nested (x : V) : pr l x ⊆ qr l x ∨ qr l x ⊆ pr l x := by
  by_cases h : pr l x ⊆ qr l x
  · exact .inl h
  obtain ⟨y, hy, hn⟩ := Set.not_subset.mp h
  have hpre : idg c y ≤ l.pre x := le_of_not_gt fun h' => hn ⟨hy.1, h'⟩
  right
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra! hpost
  have hc : c y = c z := hy.1.trans hz.1.symm
  exact (not_lt_of_ge hpre) (lt_of_lt_of_le hz.2
    (l.ord hc.symm (post_rev l hc (lt_of_lt_of_le hy.2 hpost))).2)

omit [Fintype V] in
/-- Both column slices are initial segments. -/
lemma col_nested (x : V) : qc l x ⊆ pc l x ∨ pc l x ⊆ qc l x := by
  by_cases h : qc l x ⊆ pc l x
  · exact .inl h
  obtain ⟨y, hy, hn⟩ := Set.not_subset.mp h
  have hpost : od c y ≤ l.post x := le_of_not_gt fun h' => hn ⟨hy.1, h'⟩
  right
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra! hpre
  have hc : c y = c z := add_right_cancel (hy.1.symm.trans hz.1)
  exact (not_lt_of_ge hpost) (lt_of_lt_of_le hz.2
    (l.ord hc (lt_of_lt_of_le hy.2 hpre)).1)

private lemma swap_witness {s t : Set V} (h : s.ncard = t.ncard) {x : V}
    (hx : x ∈ s) (hn : x ∉ t) : ∃ y, y ∈ t ∧ y ∉ s := by
  apply Set.not_subset.mp
  intro hts
  exact hn ((Set.eq_of_subset_of_ncard_le hts h.le).symm.subset hx)

/-- A mismatch between a quota and the actual neighbourhood can be exchanged
for a mismatch in the opposite direction on the very same level. -/
private lemma exchange {s t : Set V} (h : s.ncard = t.ncard) {α : Type} (f : V → α)
    (hpair : ∀ a b, a ∈ s → a ∉ t → b ∈ t → b ∉ s → f a = f b) (x : V) :
    ∃ u, f u = f x ∧ (x ∈ s ↔ u ∈ t) := by
  by_cases hs : x ∈ s
  · by_cases ht : x ∈ t
    · exact ⟨x, rfl, iff_of_true hs ht⟩
    obtain ⟨y, hy, hn⟩ := swap_witness h hs ht
    exact ⟨y, (hpair x y hs ht hy hn).symm, iff_of_true hs hy⟩
  · by_cases ht : x ∈ t
    · obtain ⟨y, hy, hn⟩ := swap_witness h.symm ht hs
      exact ⟨y, hpair y x hy hn ht hs, iff_of_false hs hn⟩
    exact ⟨x, rfl, iff_of_false hs ht⟩

omit [Fintype V] in
lemma dual {x y : V} : x ∈ inS G c y ↔ y ∈ outS G c x :=
  ⟨fun h => ⟨(eq_sub_iff_add_eq.mp h.1).symm, h.2.symm⟩,
   fun h => ⟨eq_sub_iff_add_eq.mpr h.1.symm, h.2.symm⟩⟩

variable (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)

include hTF hmax hge

lemma qr_transfer (x y : V) :
    ∃ u, c u = c x ∧ od c u = od c x ∧ (y ∈ qr l x ↔ y ∈ outS G c u) := by
  have he : (qc l y).ncard = (inS G c y).ncard := qc_card l y
  have pair : ∀ a b, a ∈ qc l y → a ∉ inS G c y → b ∈ inS G c y → b ∉ qc l y →
      (c a, od c a) = (c b, od c b) := by
    intro a b ha ha' hb hb'
    have hby := dual.mp hb
    have hc : c a = c b := add_right_cancel (ha.1.symm.trans hby.1)
    have hbpre : idg c y ≤ l.pre b := le_of_not_gt fun h => hb' ⟨hby.1, h⟩
    have hod := (l.ord hc (lt_of_lt_of_le ha.2 hbpre)).1
    refine Prod.ext hc (le_antisymm (le_of_not_gt ?_) hod)
    intro h
    exact ha' (dual.mpr (outS_subset_of_ncard_lt hTF hmax hge hc.symm h hby))
  obtain ⟨u, hu, h⟩ := exchange he (fun a => (c a, od c a)) pair x
  exact ⟨u, (Prod.mk.inj hu).1, (Prod.mk.inj hu).2, h.trans dual⟩

lemma pc_transfer (x y : V) :
    ∃ u, c u = c x ∧ od c u = od c x ∧ (y ∈ pc l x ↔ y ∈ inS G c u) := by
  have he : (pr l y).ncard = (outS G c y).ncard := pr_card l y
  have pair : ∀ a b, a ∈ pr l y → a ∉ outS G c y → b ∈ outS G c y → b ∉ pr l y →
      (c a, od c a) = (c b, od c b) := by
    intro a b ha ha' hb hb'
    have hc : c a = c b := ha.1.trans hb.1.symm
    have hbpost : od c y ≤ l.post b := le_of_not_gt fun h => hb' ⟨hb.1, h⟩
    have hod := (l.ord hc.symm (post_rev l hc (lt_of_lt_of_le ha.2 hbpost))).1
    refine Prod.ext hc (le_antisymm hod (le_of_not_gt ?_))
    intro h
    have hsub := outS_subset_of_ncard_lt hTF hmax hge hc h
    exact ha' (dual.mp ((outS_subset_iff_inS_subset hTF hmax hc).mp hsub (dual.mpr hb)))
  obtain ⟨u, hu, h⟩ := exchange he (fun a => (c a, od c a)) pair x
  exact ⟨u, (Prod.mk.inj hu).1, (Prod.mk.inj hu).2, h.trans dual.symm⟩

end H3Layout.AreaProof
end

section
-- AreaLocal
/-! Bounding the row and column costs charged to each vertex. -/

open SimpleGraph H3Boundary OMA.R_Erdos128_erdos_128_R2
namespace H3Layout.AreaProof
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

/-- For nested slices A, B, the excess of twice the union size over the sum
of sizes is the absolute difference of their sizes. If B is between the
intersection and union of two candidates S, T of size |A|, then this excess
is at most |S \ T|. -/
lemma slice_cost {A B S T : Set V} (hnest : A ⊆ B ∨ B ⊆ A)
    (ha : A.ncard = S.ncard) (ht : T.ncard = S.ncard)
    (hm : ∀ y, (y ∈ B ↔ y ∈ S) ∨ (y ∈ B ↔ y ∈ T)) :
    2 * (A ∪ B).ncard ≤ A.ncard + B.ncard + (S \ T).ncard := by
  have hub : B ⊆ S ∪ T := by
    intro y hy
    exact (hm y).imp (fun h => h.mp hy) (fun h => h.mp hy)
  have hlb : S ∩ T ⊆ B := by
    intro y hy
    exact (hm y).elim (fun h => h.mpr hy.1) (fun h => h.mpr hy.2)
  have hs : S ∪ T ⊆ (S \ T) ∪ T := by
    intro y hy
    by_cases h : y ∈ T
    · exact .inr h
    · exact .inl ⟨hy.resolve_right h, h⟩
  have h := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  rcases hnest with ha' | hb'
  · rw [Set.union_eq_self_of_subset_left ha']
    have := Set.ncard_le_ncard hub
    omega
  · rw [Set.union_eq_self_of_subset_right hb']
    have := Set.ncard_le_ncard hlb
    have hi := Set.ncard_union_add_ncard_inter S T
    omega

/-- At the two opposite vertices the unshared incoming neighbours of the
first vertex are in the preceding twin class. -/
lemma inS_diff_le {w : Fin 6 → V} (hw : BoundaryC6 G c w) :
    (inS G c (w 0) \ inS G c (w 3)).ncard ≤ (cycleT G w 5).ncard := by
  refine Set.ncard_le_ncard ?_
  rintro u ⟨hu, hn⟩
  have hc : c u = c (w 2) := by
    rw [hu.1, hw.col 2]
    exact (show ∀ i : Fin 3, i - 1 = i + 2 by decide) _
  have h3 : ¬ G.Adj u (w 3) := by
    intro h
    have h0 : c (w 3) = c (w 0) := hw.opp_col 0
    exact hn ⟨by rw [h0]; exact hu.1, h.symm⟩
  have hsub : {j : Fin 6 | G.Adj u (w j)} ⊆ ({0, 4} : Set (Fin 6)) := by
    intro j hj
    change G.Adj u (w j) at hj
    fin_cases j
    · exact Or.inl rfl
    · exact (not_adj_of_cliqueFree_three hw.tf hu.2.symm (hw.adj 0) hj).elim
    · exact (c.valid hj hc).elim
    · exact (h3 hj).elim
    · exact Or.inr rfl
    · exact (c.valid hj (hc.trans (hw.opp_col 2).symm)).elim
  have he := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_pair (by decide : (0 : Fin 6) ≠ 4), hw.two])
  have h4 : G.Adj u (w 4) := he.symm.subset (by simp : (4 : Fin 6) ∈ ({0,4} : Set (Fin 6)))
  exact ⟨h4, hu.2.symm⟩

variable (l : Rank c) (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)

include hTF hmax hge

/-- Charge only the two one-sided differences at a level, even when its
two twin classes are interleaved in the ordering. -/
lemma paired_bound (x z : V) (hc : c z = c x) (hd : od c z = od c x)
    (htwin : ∀ u, c u = c x → od c u = od c x →
        (∀ y, G.Adj u y ↔ G.Adj x y) ∨ (∀ y, G.Adj u y ↔ G.Adj z y)) :
    2 * (l.row x).ncard + 2 * (qc l x ∪ pc l x).ncard ≤
      (G.neighborSet x).ncard + (qr l x).ncard + (pc l x).ncard +
        (outS G c x \ outS G c z).ncard + (inS G c x \ inS G c z).ncard := by
  have hrow := slice_cost (row_nested l x) (S := outS G c x) (T := outS G c z)
    (pr_card l x) hd (by
      intro y
      obtain ⟨u, hu, hd', he⟩ := qr_transfer l hTF hmax hge x y
      rcases htwin u hu hd' with ht | ht
      · left
        rw [he, (outS_eq_iff_twin hTF hmax hu).mpr ht]
      · right
        rw [he, (outS_eq_iff_twin hTF hmax (hu.trans hc.symm)).mpr ht])
  have hi := (outS_ncard_eq_iff_inS_ncard_eq hTF hmax hge hc).mp hd
  have hcol := slice_cost (col_nested l x) (S := inS G c x) (qc_card l x) hi (by
      intro y
      obtain ⟨u, hu, hd', he⟩ := pc_transfer l hTF hmax hge x y
      rcases htwin u hu hd' with ht | ht
      · left
        simp only [he, inS, Set.mem_ofPred_eq, hu, ht y]
      · right
        simp only [he, inS, Set.mem_ofPred_eq, hu, hc, ht y])
  change 2 * (pr l x ∪ qr l x).ncard + _ ≤ _
  rw [pr_card] at hrow
  rw [qc_card] at hcol
  rw [degree_split G c x]
  unfold od at hrow
  unfold idg at hcol
  omega

lemma vertex_bound (sm : small G c)
    (hdeg : ∀ v, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V) (x : V) :
    5 * (2 * (l.row x).ncard + 2 * (qc l x ∪ pc l x).ncard + (G.neighborSet x).ncard) <
      4 * Fintype.card V + 5 * ((qr l x).ncard + (pc l x).ncard) := by
  by_cases h : ∀ u, c u = c x → od c u = od c x → outS G c u = outS G c x
  · have hb := paired_bound l hTF hmax hge x x rfl rfl (fun u hu hd =>
      Or.inl ((outS_eq_iff_twin hTF hmax hu).mp (h u hu hd)))
    simp only [Set.sdiff_self, Set.ncard_empty, add_zero] at hb
    have := hdeg x
    omega
  push Not at h
  obtain ⟨z, hc, hd, hne⟩ := h
  have hzx : ¬ outS G c z ⊆ outS G c x :=
    fun hsub => hne (Set.eq_of_subset_of_ncard_le hsub hd.ge)
  have hxz : ¬ outS G c x ⊆ outS G c z :=
    fun hsub => hne (Set.eq_of_subset_of_ncard_le hsub hd.le).symm
  obtain ⟨_, _, hthird, _, htwin, w, h0, h3, hw, _, h1, _⟩ :=
    outS_incomparable hTF hmax hge hc.symm hxz hzx
  have hb := paired_bound l hTF hmax hge x z hc hd htwin
  rw [h1] at hb
  have hi := inS_diff_le hw
  rw [h0, h3] at hi
  have he : (cycleT G w 1).ncard = (cycleT G w 4).ncard := hw.symm 1
  have hs : 15 * ((cycleT G w 4).ncard + (cycleT G w 5).ncard) < 2 * Fintype.card V :=
    sm w hw 4
  omega

end H3Layout.AreaProof
end

section
-- Area
/-! The double count for the union of the two Ferrers envelopes. -/

open SimpleGraph Finset H3Boundary
namespace H3Layout
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 3)}

namespace AreaProof

lemma count_flip (R : V → V → Prop) :
    ∑ x : V, {y | R x y}.ncard = ∑ y : V, {x | R x y}.ncard := by
  classical
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  exact Finset.sum_comm

lemma col_sum (l : Rank c) :
    ∑ x : V, (qc l x ∪ pc l x).ncard = l.area := by
  simp_rw [Set.union_comm (qc l _) (pc l _)]
  exact count_flip (fun x y => l.P y x ∨ l.Q y x)

lemma pc_sum (l : Rank c) :
    ∑ x : V, (pc l x).ncard = ∑ x : V, od c x := by
  simp_rw [← pr_card l]
  exact count_flip (fun x y => l.P y x)

lemma qr_sum (l : Rank c) :
    ∑ x : V, (qr l x).ncard = ∑ x : V, idg c x := by
  simp_rw [← qc_card l]
  exact count_flip l.Q

end AreaProof

open AreaProof

/-- In the small-cycle case the union envelope has area strictly below n²/5. -/
theorem area_lt (l : Rank c) (hTF : G.CliqueFree 3)
    (hmax : ∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (sm : small G c) (hdeg : ∀ v, 5 * (G.neighborSet v).ncard < 2 * Fintype.card V)
    (hn : 0 < Fintype.card V) : 5 * l.area < Fintype.card V ^ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun x _ => vertex_bound l hTF hmax hge sm hdeg x)
  have hd : ∑ x : V, (G.neighborSet x).ncard = (∑ x : V, od c x) + ∑ x : V, idg c x := by
    simp only [degree_split G c, od, idg, sum_add_distrib]
  have hn' : Fintype.card V * (4 * Fintype.card V) = 4 * Fintype.card V ^ 2 := by ring
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, hn'] at h
  simp only [sum_add_distrib, ← mul_sum, col_sum, hd, qr_sum, pc_sum] at h
  unfold Rank.area at *
  omega

end H3Layout
end

section
-- Conclusion
/-! Resolution of the exact-third three-colour step. -/
namespace H3Layout
open SimpleGraph H3Boundary OMA.R_Erdos128_erdos_128_R2

/-- The one-third threshold here is closed, not open. -/
theorem three_colour_third {V : Type} [Fintype V] (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (hc : G.Colorable 3)
    (hg : ∀ v, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  by_contra! heavy
  obtain ⟨H,d,ht,hm,hd,hh⟩ := saturate hc tf hg heavy
  obtain ⟨l,hl⟩ := exists_lift ht hm hd (allcols d ht hh)
  have ha := area_lt l ht hm hd (global_small hd hh)
    (five_mul_deg_lt_two_mul_card H ht hh) (by have := twelve_le_card H ht hh; omega)
  exact contradiction ht hd hm hh ⟨l,hl,ha⟩
end H3Layout
end

theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1.H1 := by
  intro V _ G c w hn hdiv conn hmax hbalance hcol hadj hge
    deq cdeg opp twin cross lo hi indep cut classes sq pent heavy tf
  obtain ⟨S,hcard,hs⟩ := H3Layout.three_colour_third G tf ⟨c⟩ hge
  exact hs.not_gt (heavy S hcard)
