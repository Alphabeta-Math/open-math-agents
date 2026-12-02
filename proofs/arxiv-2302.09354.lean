import OMAStatements.S_arxiv_2302_09354

/-!
Compatibility port of the checked native all-size counterexample proof.
The closed target retains every positive size and one common Jones unit.
Only the actual finite proof closure and its Mathlib-only Fock and matching
suppliers are copied; no unproved positive main value is used.

The four YoungDiagram compatibility lemmas below are copied from Mathlib
65d730f7150f21fdfa32f3e73a3f549c1f96a0e9, Young/YoungDiagram.lean
and Enumerative/Partition/YoungDiagram.lean. Copyright (c) 2022 Jake Levinson;
Copyright (c) 2026 Kevin Gomez. Released under the Apache 2.0 license.
The source statement already supplies the identical ofPartition definition.
-/

open scoped BigOperators

namespace YoungDiagram
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp]
theorem card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  simp [transpose, YoungDiagram.card]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp]
theorem sum_rowLens_eq_card (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  have hf : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := by
    intro c hc
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
  have hr : ∀ i ∈ Finset.range (μ.colLen 0), ({c ∈ μ.cells | c.1 = i}).card = μ.rowLen i := by
    intro i _hi
    rw [YoungDiagram.rowLen_eq_card, row]
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hf, Finset.sum_congr rfl hr,
    YoungDiagram.rowLens, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp]
theorem rowLens_ofPartition_eq_sort_parts {n : ℕ} (p : Nat.Partition n) :
    (ofPartition p).rowLens = p.parts.sort (· ≥ ·) := by
  grind [ofPartition, rowLens_ofRowLens_eq_self, Multiset.mem_sort]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp]
theorem card_ofPartition {n : ℕ} (p : Nat.Partition n) :
    (ofPartition p).card = n := by
  rw [← sum_rowLens_eq_card, rowLens_ofPartition_eq_sort_parts, ← Multiset.sum_coe,
    Multiset.sort_eq, p.parts_sum]
end YoungDiagram


namespace NgeCanonicalFock

open scoped BigOperators
open Finset

noncomputable section

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Creator (J : Type*) := J × PNat
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Fock (K J : Type*) [CommRing K] := MvPolynomial (Creator J) K

variable {K : Type*} [CommRing K] {J : Type*}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def complete (j : J) (m : Int) : Fock K J :=
  if hm : 0 < m.toNat then MvPolynomial.X (j, ⟨m.toNat, hm⟩)
  else if m = 0 then 1 else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem complete_zero (j : J) : complete (K := K) j 0 = 1 := by
  simp [complete]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem complete_pnat (v : Creator J) :
    complete (K := K) v.1 (v.2.val : Int) = MvPolynomial.X v := by
  obtain ⟨j, ⟨m, hm⟩⟩ := v
  simp [complete, hm]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def shiftFactor {n : Nat} (t : Kˣ) (i j : Fin n) (r : Nat) : K :=
  if i = j then
    ∑ a ∈ range (r + 1), (((t ^ (-(r : Int) + 2 * (a : Int))) : Kˣ) : K)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    if r ≤ 1 then 1 else 0
  else if r = 0 then 1 else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem shiftFactor_zero {n : Nat} (t : Kˣ) (i j : Fin n) :
    shiftFactor t i j 0 = 1 := by
  simp [shiftFactor]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def shift (c : J → J → Nat → K) (i : J) : Fock K J →ₐ[K] Polynomial (Fock K J) :=
  MvPolynomial.aeval (fun v : Creator J =>
    ∑ r ∈ range (v.2.val + 1), Polynomial.monomial r
      (c i v.1 r • complete v.1 ((v.2.val : Int) - (r : Int))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def annihilator (c : J → J → Nat → K) (i : J) (a : Nat) : Fock K J →ₗ[K] Fock K J :=
  ((Polynomial.lcoeff (Fock K J) a).restrictScalars K).comp (shift c i).toLinearMap

section ShiftIdentities

variable (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
include hc

-- Appendix A, Lemma 8, first paragraph. Use the actual generating-series
-- substitution on the positive creators, with the vacuum as its m = 0 case.
-- For Nge p. 82 the finite shifted sum is used: at r = 1 it gives t + t⁻¹,
-- whereas the printed rational shorthand omits the endpoint shift and gives 1.
-- The adjacent coefficient at r = 1 is positive as in Definition 4.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem coeff_shift_complete (i j : J) (m r : Nat) :
    (shift c i (complete j (m : Int))).coeff r =
      if r ≤ m then c i j r • complete j ((m : Int) - (r : Int)) else 0 := by
  cases m with
  | zero =>
    by_cases hr : r = 0
    · subst r
      simp [complete_zero, hc]
    · simp [complete_zero, hr, Polynomial.coeff_one]
  | succ m =>
    let v : Creator J := (j, ⟨m + 1, Nat.succ_pos m⟩)
    have hv : complete (K := K) j (↑(m + 1) : Int) = MvPolynomial.X v :=
      complete_pnat v
    rw [hv, shift, MvPolynomial.aeval_X, Polynomial.finsetSum_coeff]
    change (∑ a ∈ range (m + 1 + 1), (Polynomial.monomial a
      (c i j a • complete j (↑(m + 1) - ↑a))).coeff r) = _
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp only [mem_range, Nat.lt_succ_iff]

omit hc in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem annihilator_one (i : J) (a : Nat) :
    annihilator c i a 1 = if a = 0 then 1 else 0 := by
  change (shift c i 1).coeff a = _
  rw [map_one, Polynomial.coeff_one]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem annihilator_zero (i : J) (f : Fock K J) : annihilator c i 0 f = f := by
  let F := Fock K J
  let constant : F →+* F := Polynomial.constantCoeff.comp (shift c i).toRingHom
  have heq : constant = RingHom.id F := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (shift c i (MvPolynomial.C r)).coeff 0 = MvPolynomial.C r
      rw [shift, MvPolynomial.aeval_C]
      exact Polynomial.coeff_C_zero
    · intro v
      change (shift c i (MvPolynomial.X v)).coeff 0 = MvPolynomial.X v
      rw [← complete_pnat v, coeff_shift_complete c hc, if_pos (Nat.zero_le _)]
      simp [hc, complete_pnat]
  change constant f = f
  rw [heq, RingHom.id_apply]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem recurrence_full (i j : J) (a m : Nat) (f : Fock K J) :
    annihilator c i a (complete j (m : Int) * f) =
      ∑ r ∈ range (a + 1), if r ≤ m then
        c i j r • (complete j ((m : Int) - (r : Int)) * annihilator c i (a - r) f)
      else 0 := by
  change (shift c i (complete j (m : Int) * f)).coeff a = _
  rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s => (shift c i (complete j (m : Int))).coeff r * (shift c i f).coeff s)]
  apply Finset.sum_congr rfl
  intro r _
  rw [coeff_shift_complete c hc]
  split_ifs
  · exact smul_mul_assoc _ _ _
  · exact zero_mul _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem recurrence (i j : J) (a m : Nat) (f : Fock K J) :
    annihilator c i a (complete j (m : Int) * f) =
      ∑ r ∈ range (min a m + 1),
        c i j r • (complete j ((m : Int) - (r : Int)) * annihilator c i (a - r) f) := by
  rw [recurrence_full c hc]
  have hsub : range (min a m + 1) ⊆ range (a + 1) := by
    intro r hr
    simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hr ⊢
    exact hr.1
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro r hr
    have hm : r ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hr)).trans (min_le_right _ _)
    simp [hm]
  · intro r hr hsmall
    have hm : ¬ r ≤ m := by
      simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hr hsmall
      exact fun h => hsmall ⟨hr, h⟩
    simp [hm]

-- Appendix A, Lemma 8, second paragraph. Compare the two-variable
-- compositions coefficientwise. Induction adjoins one creation generator;
-- the common summation region on that generator is r + s ≤ m.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem composition_on_creator (i j k : J) (a b m : Nat) (f : Fock K J) :
    annihilator c i a (annihilator c j b (complete k (m : Int) * f)) =
      ∑ s ∈ range (b + 1), ∑ r ∈ range (a + 1), if r + s ≤ m then
        (c i k r * c j k s) •
          (complete k ((m : Int) - (r : Int) - (s : Int)) *
            annihilator c i (a - r) (annihilator c j (b - s) f))
      else 0 := by
  rw [recurrence_full c hc j, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ≤ m
  · have hs' : ((m - s : Nat) : Int) = (m : Int) - (s : Int) := by omega
    rw [if_pos hs, map_smul, ← hs', recurrence_full c hc i, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ≤ m - s
    · have hrs : r + s ≤ m := by omega
      have he : ((m - s : Nat) : Int) - (r : Int) = (m : Int) - (r : Int) - (s : Int) := by omega
      rw [if_pos hr, if_pos hrs, smul_smul, mul_comm (c j k s), he]
    · have hrs : ¬ r + s ≤ m := by omega
      simp [hr, hrs]
  · rw [if_neg hs, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hrs : ¬ r + s ≤ m := by omega
    simp [hrs]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem annihilator_comm (i j : J) (f : Fock K J) :
    ∀ a b, annihilator c i a (annihilator c j b f) =
      annihilator c j b (annihilator c i a f) := by
  induction f using MvPolynomial.induction_on with
  | C x =>
    intro a b
    have hx : MvPolynomial.C x = x • (1 : Fock K J) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
    rw [hx, map_smul, map_smul, map_smul, map_smul]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [annihilator_one, ha, hb]
  | add f g hf hg =>
    intro a b
    simp only [map_add, hf a b, hg a b]
  | mul_X f v hf =>
    intro a b
    rw [mul_comm f, ← complete_pnat v,
      composition_on_creator c hc i j, composition_on_creator c hc j i, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    have he : (v.2.val : Int) - (s : Int) - (r : Int) =
        (v.2.val : Int) - (r : Int) - (s : Int) := by omega
    rw [hf (a - s) (b - r), Nat.add_comm s r, mul_comm (c i v.1 s), he]

end ShiftIdentities

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def degree (K J : Type*) [CommRing K] (d : Nat) : Submodule K (Fock K J) :=
  MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator J => v.2.val) d

-- Appendix A, Lemma 8, third paragraph. Integer weights let the same
-- invariant express both a homogeneous coefficient and a forced zero.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private def signedDegree (K J : Type*) [CommRing K] (d : Int) : Submodule K (Fock K J) :=
  MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator J => (v.2.val : Int)) d

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem weight_cast (e : Creator J →₀ Nat) :
    Finsupp.weight (fun v : Creator J => (v.2.val : Int)) e =
      (Finsupp.weight (fun v : Creator J => v.2.val) e : Int) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem signedDegree_nat (d : Nat) :
    signedDegree K J (d : Int) = degree K J d := by
  ext f
  simp only [signedDegree, degree, MvPolynomial.mem_weightedHomogeneousSubmodule,
    MvPolynomial.IsWeightedHomogeneous, weight_cast, Int.natCast_inj]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem signedDegree_neg {d : Int} (hd : d < 0) :
    signedDegree K J d = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hf
  intro e
  rw [weight_cast]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem signedDegree_shift (a d : Nat) :
    signedDegree K J ((d : Int) - (a : Int)) =
      if a ≤ d then degree K J (d - a) else ⊥ := by
  by_cases h : a ≤ d
  · rw [if_pos h, ← Int.ofNat_sub h, signedDegree_nat]
  · rw [if_neg h, signedDegree_neg (by omega)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem complete_degree (j : J) (d : Int) :
    complete j d ∈ signedDegree K J d := by
  by_cases hp : 0 < d.toNat
  · have hd : (d.toNat : Int) = d := by omega
    rw [complete, dif_pos hp]
    let v : Creator J := (j, ⟨d.toNat, hp⟩)
    change MvPolynomial.X v ∈ signedDegree K J d
    rw [← hd]
    exact MvPolynomial.isWeightedHomogeneous_X K (fun v : Creator J => (v.2.val : Int)) v
  · rw [complete, dif_neg hp]
    by_cases hz : d = 0
    · subst d
      simp only [ite_true]
      exact MvPolynomial.isWeightedHomogeneous_one K _
    · rw [if_neg hz]
      exact Submodule.zero_mem _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private def GradedSeries (d : Int) (p : Polynomial (Fock K J)) : Prop :=
  ∀ a : Nat, p.coeff a ∈ signedDegree K J (d - (a : Int))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem graded_C (x : K) :
    GradedSeries 0 (Polynomial.C (MvPolynomial.C x : Fock K J)) := by
  intro a
  cases a with
  | zero =>
    rw [Polynomial.coeff_C_zero, Nat.cast_zero, sub_zero]
    exact MvPolynomial.isWeightedHomogeneous_C (fun v : Creator J => (v.2.val : Int)) x
  | succ a => simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem graded_mul {d e : Int} {p q : Polynomial (Fock K J)}
    (hp : GradedSeries d p) (hq : GradedSeries e q) : GradedSeries (d + e) (p * q) := by
  intro a
  rw [Polynomial.coeff_mul]
  apply Submodule.sum_mem
  intro r hr
  have hr' : r.1 + r.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
  have he : d - (r.1 : Int) + (e - (r.2 : Int)) = d + e - (a : Int) := by omega
  rw [← he]
  exact MvPolynomial.IsWeightedHomogeneous.mul (hp r.1) (hq r.2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem graded_prod {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial (Fock K J)) (d : ι → Int)
    (hp : ∀ x ∈ s, GradedSeries (d x) (p x)) :
    GradedSeries (∑ x ∈ s, d x) (∏ x ∈ s, p x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (graded_C (J := J) (1 : K))
  | insert x s hx ih =>
    simp only [sum_insert hx, prod_insert hx]
    exact graded_mul (hp x (mem_insert_self _ _))
      (ih fun y hy => hp y (mem_insert_of_mem hy))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem graded_pow {d : Int} {p : Polynomial (Fock K J)}
    (hp : GradedSeries d p) (n : Nat) : GradedSeries ((n : Int) * d) (p ^ n) := by
  induction n with
  | zero => simpa using (graded_C (J := J) (1 : K))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using graded_mul ih hp

section ShiftDegrees

variable (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
include hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem graded_shift_creator (i : J) (v : Creator J) :
    GradedSeries (v.2.val : Int) (shift c i (MvPolynomial.X v)) := by
  intro a
  rw [← complete_pnat v, coeff_shift_complete c hc]
  split_ifs with h
  · exact Submodule.smul_mem _ _ (complete_degree _ _)
  · exact Submodule.zero_mem _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem graded_shift (i : J) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) : GradedSeries d (shift c i f) := by
  change MvPolynomial.IsWeightedHomogeneous (fun v : Creator J => (v.2.val : Int)) f d at hf
  refine hf.induction_on (motive := fun p _ => GradedSeries d (shift c i p)) ?_ ?_ ?_
  · intro a
    simp
  · intro f g _ _ hf hg a
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (hf a) (hg a)
  · intro e x he
    have hprod := graded_prod e.support (fun v => (shift c i (MvPolynomial.X v)) ^ e v)
      (fun v => (e v : Int) * (v.2.val : Int))
      (fun v _ => graded_pow (graded_shift_creator c hc i v) (e v))
    have total : (∑ v ∈ e.support, (e v : Int) * (v.2.val : Int)) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using he
    have hmul := graded_mul (graded_C (J := J) x) hprod
    rw [zero_add, total] at hmul
    simpa only [shift, MvPolynomial.aeval_X, MvPolynomial.aeval_monomial,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Finsupp.prod] using hmul

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def annihilatorInt (c : J → J → Nat → K) (i : J) (a : Int) :
    Fock K J →ₗ[K] Fock K J :=
  if 0 ≤ a then annihilator c i a.toNat else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem annihilator_degree (i : J) (a : Nat) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    annihilator c i a f ∈ signedDegree K J (d - (a : Int)) :=
  graded_shift c hc i hf a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem annihilatorInt_degree (i : J) (a : Int) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    annihilatorInt c i a f ∈ signedDegree K J (d - a) := by
  by_cases ha : 0 ≤ a
  · rw [annihilatorInt, if_pos ha, ← Int.toNat_of_nonneg ha]
    exact annihilator_degree c hc i a.toNat hf
  · simp [annihilatorInt, ha]


end ShiftDegrees

-- Nge, printed p. 83, has an unbound j in λ_j − k + l. For example,
-- using a fixed first-row length for λ = (2,1) gives weight 4 instead
-- of 3. Definition 4 uses the row k, which is used throughout here.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def jtIndex (μ : YoungDiagram) (a b : Nat) : Int :=
  (μ.rowLen a : Int) - (a : Int) + (b : Int)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def schur (j : J) (μ : YoungDiagram) : Fock K J :=
  Matrix.det (fun a b : Fin μ.rowLens.length => complete j (jtIndex μ a.val b.val))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sum_jtIndex (μ : YoungDiagram) (π : Equiv.Perm (Fin μ.rowLens.length)) :
    (∑ a, jtIndex μ a.val (π a).val) = (μ.card : Int) := by
  have hrows : (∑ a : Fin μ.rowLens.length, μ.rowLen a.val) = μ.card := by
    calc
      _ = (List.ofFn fun a : Fin μ.rowLens.length => μ.rowLen a.val).sum := List.sum_ofFn.symm
      _ = μ.rowLens.sum := by
        congr 1
        conv_rhs => rw [← List.ofFn_get μ.rowLens]
        congr 1
        funext a
        exact YoungDiagram.get_rowLens.symm
      _ = μ.card := μ.sum_rowLens_eq_card
  have hperm := Equiv.sum_comp π (fun a : Fin μ.rowLens.length => (a.val : Int))
  simp only [jtIndex, Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm,
    sub_add_cancel, ← Nat.cast_sum, hrows]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem schur_degree (j : J) (μ : YoungDiagram) :
    schur (K := K) j μ ∈ signedDegree K J (μ.card : Int) := by
  let M : Matrix (Fin μ.rowLens.length) (Fin μ.rowLens.length) (Fock K J) :=
    fun a b => complete j (jtIndex μ a.val b.val)
  change M.det ∈ signedDegree K J (μ.card : Int)
  rw [Matrix.det_apply M]
  apply Submodule.sum_mem
  intro π _
  have hindex : (∑ a, jtIndex μ (π a).val a.val) = (μ.card : Int) := by
    calc
      _ = ∑ a, jtIndex μ a.val (π.symm a).val := by
        simpa using Equiv.sum_comp π
          (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π.symm a).val)
      _ = _ := sum_jtIndex μ π.symm
  have h := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun a : Fin μ.rowLens.length => complete (K := K) j (jtIndex μ (π a).val a.val))
    (fun a => jtIndex μ (π a).val a.val) (fun _ _ => complete_degree _ _)
  rw [hindex] at h
  rw [Units.smul_def]
  exact zsmul_mem h _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def annihilate (c : J → J → Nat → K) (i : J) (μ : YoungDiagram) :
    Fock K J →ₗ[K] Fock K J :=
  ∑ π : Equiv.Perm (Fin μ.rowLens.length),
    ((Equiv.Perm.sign π : Int) : K) •
      (List.ofFn (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π a).val)).foldr
        (fun a L => (annihilatorInt c i a).comp L) LinearMap.id

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fold_annihilate_apply (c : J → J → Nat → K) (i : J) (l : List Int)
    (f : Fock K J) :
    (l.foldr (fun a L => (annihilatorInt c i a).comp L) LinearMap.id) f =
      l.foldr (fun a g => annihilatorInt c i a g) f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, LinearMap.comp_apply, ih]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem annihilate_apply (c : J → J → Nat → K) (i : J) (μ : YoungDiagram) (f : Fock K J) :
    annihilate c i μ f =
      ∑ π : Equiv.Perm (Fin μ.rowLens.length),
        ((Equiv.Perm.sign π : Int) : K) •
          (List.ofFn (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π a).val)).foldr
            (fun a g => annihilatorInt c i a g) f := by
  simp only [annihilate, LinearMap.sum_apply, LinearMap.smul_apply, fold_annihilate_apply]

section SchurIdentities

variable (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
include hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem fold_annihilate_degree (i : J) (l : List Int) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    l.foldr (fun a g => annihilatorInt c i a g) f ∈ signedDegree K J (d - l.sum) := by
  induction l with
  | nil => simpa using hf
  | cons a l ih =>
    simp only [List.foldr_cons, List.sum_cons]
    have h := annihilatorInt_degree c hc i a ih
    rwa [show d - l.sum - a = d - (a + l.sum) by omega] at h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem annihilate_degree (i : J) (μ : YoungDiagram) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    annihilate c i μ f ∈ signedDegree K J (d - (μ.card : Int)) := by
  rw [annihilate_apply]
  apply Submodule.sum_mem
  intro π _
  apply Submodule.smul_mem
  have hsum : (List.ofFn (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π a).val)).sum =
      (μ.card : Int) := List.sum_ofFn.trans (sum_jtIndex μ π)
  rw [← hsum]
  exact fold_annihilate_degree c hc i _ hf

end SchurIdentities

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def durfee (μ : YoungDiagram) : Nat :=
  ((range μ.rowLens.length).filter (fun a : Nat => (a, a) ∈ μ.cells)).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def statistic (μ : YoungDiagram) : Int :=
  let r := durfee μ
  2 * (∑ a ∈ range r, (μ.rowLen a : Int)) - (μ.card : Int) -
    (r : Int) ^ (2 : Nat) + (r : Int)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def sigma (t : Kˣ) (c : J → J → Nat → K) (n : Nat) (i : J) :
    Fock K J →ₗ[K] Fock K J :=
  ∑ m ∈ range (n + 1), ∑ partition : Nat.Partition m,
    let μ := YoungDiagram.ofPartition partition
    let d := statistic μ
    (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
      (LinearMap.mulLeft K (schur i μ)).comp (annihilate c i μ.transpose)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem sigma_apply (t : Kˣ) (c : J → J → Nat → K) (n : Nat) (i : J) (f : Fock K J) :
    sigma t c n i f =
      ∑ m ∈ range (n + 1), ∑ partition : Nat.Partition m,
        let μ := YoungDiagram.ofPartition partition
        let d := statistic μ
        (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) • (schur i μ * annihilate c i μ.transpose f) := by
  simp only [sigma, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sigma_degree (t : Kˣ) (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
    (n : Nat) (i : J) (f : Fock K J) (hf : f ∈ degree K J n) :
    sigma t c n i f ∈ degree K J n := by
  rw [sigma_apply, ← signedDegree_nat] at *
  apply Submodule.sum_mem
  intro m _
  apply Submodule.sum_mem
  intro p _
  let μ := YoungDiagram.ofPartition p
  apply Submodule.smul_mem
  have ha := annihilate_degree c hc i μ.transpose hf
  rw [YoungDiagram.card_transpose] at ha
  have h := MvPolynomial.IsWeightedHomogeneous.mul (schur_degree (K := K) i μ) ha
  have he : (μ.card : Int) + ((n : Int) - (μ.card : Int)) = (n : Int) := by omega
  rwa [he] at h


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Point (n : Nat) := Fin (2 * n)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Node (n : Nat) := Fin (2 * n - 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Matching (n : Nat) := {c : Point n → Point n //
  Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
    ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Arc {n : Nat} (c : Matching n) := {a : Point n // a < c.val a}

-- Every point is the left or right endpoint of exactly one arc.
-- This is the arc count used in Lemma 8's multipartition argument.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private def arcEndpoints {n : Nat} (c : Matching n) : Arc c × Bool ≃ Point n where
  toFun p := if p.2 then c.val p.1.val else p.1.val
  invFun a := if h : a < c.val a then (⟨a, h⟩, false) else
    (⟨c.val a, by
      rw [c.property.1 a]
      exact lt_of_le_of_ne (le_of_not_gt h) (c.property.2.1 a)⟩, true)
  left_inv := by
    rintro ⟨a, b⟩
    cases b
    · simp [a.property]
    · have hnot : ¬ c.val a.val < c.val (c.val a.val) := by
        rw [c.property.1 a.val]
        exact not_lt_of_ge a.property.le
      simp only [ite_true, dif_neg hnot, Prod.mk.injEq, and_true]
      exact Subtype.ext (c.property.1 a.val)
  right_inv := by
    intro a
    by_cases ha : a < c.val a
    · simp [ha]
    · simpa [ha] using c.property.1 a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem arc_card {n : Nat} (c : Matching n) : Fintype.card (Arc c) = n := by
  have he := Fintype.card_congr (arcEndpoints c)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Point] at he
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev covers {n : Nat} (c : Matching n) (v : Arc c) (j : Node n) : Prop :=
  v.val.val ≤ j.val ∧ j.val < (c.val v.val).val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def content {n : Nat} (c : Matching n) (α : Arc c → Node n) (j : Node n) : Nat := by
  classical
  exact (Finset.filter (fun v : Arc c => α v = j) Finset.univ).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def contents {n : Nat} (c : Matching n) : Finset (Node n → Nat) := by
  classical
  exact (Finset.filter (fun α : Arc c → Node n => ∀ v, covers c v (α v))
    Finset.univ).image (content c)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sum_content {n : Nat} (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) : ∑ j, k j = n := by
  classical
  obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hk
  have he := Finset.card_eq_sum_card_fiberwise
    (f := α) (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ (α x))
  exact he.symm.trans (arc_card c)

-- The depth and both word/tableau generating functions are K-scalars.
-- Their explicit values are immaterial to this homogeneous-degree claim.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem vector_degree {n : Nat} (c : Matching n)
    (coefficient : (Node n → Nat) → K) (tableau : YoungDiagram → K) :
    (∑ k ∈ contents c, coefficient k •
      ∑ partitions : (j : Node n) → Nat.Partition (k j),
        ∏ j, tableau (YoungDiagram.ofPartition (partitions j)) •
          schur j (YoungDiagram.ofPartition (partitions j))) ∈ degree K (Node n) n := by
  rw [← signedDegree_nat]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro p _
  have htotal : (∑ j : Node n, (k j : Int)) = (n : Int) := by
    rw [← Nat.cast_sum, sum_content c k hk]
  rw [← htotal]
  apply MvPolynomial.IsWeightedHomogeneous.prod
  intro j _
  apply Submodule.smul_mem (signedDegree K (Node n) (k j : Int))
  simpa only [YoungDiagram.card_ofPartition] using
    (schur_degree (K := K) j (YoungDiagram.ofPartition (p j)))

end
end NgeCanonicalFock

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem CanonicalAllSizeFockShiftIdentities : (
show Prop from by
  classical
  exact
    ∀ (K : Type*) [CommRing K] [Nontrivial K] [Algebra Complex K]
      (t _A : Kˣ) (ε : {e : Nat // e = 1 ∨ e = 2}) (n : Nat), 0 < n →
    let Point := Fin (2 * n)
    let Node := Fin (2 * n - 1)
    let Match := {c : Point → Point //
      Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
        ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
    let Arc := fun c : Match => {a : Point // a < c.val a}
    let covers := fun (c : Match) (v : Arc c) (j : Node) =>
      v.val.val ≤ j.val ∧ j.val < (c.val v.val).val
    let below := fun (c : Match) (w v : Arc c) =>
      v.val < w.val ∧ c.val w.val < c.val v.val
    let children := fun (c : Match) (v : Arc c) =>
      Finset.filter (fun w : Arc c =>
        below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) Finset.univ
    let direct := fun (c : Match) (v : Arc c) (j : Node) =>
      covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j
    let content := fun (c : Match) (α : Arc c → Node) (j : Node) =>
      (Finset.filter (fun v : Arc c => α v = j) Finset.univ).card
    let contents := fun c : Match =>
      (Finset.filter (fun α : Arc c → Node => ∀ v, covers c v (α v))
        Finset.univ).image (content c)
    let subtreeSize := fun (c : Match) (v : Arc c) =>
      (Finset.filter (fun w : Arc c => w = v ∨ below c w v) Finset.univ).card
    let surplus := fun (c : Match) (k : Node → Nat) (v : Arc c) =>
      (Finset.sum (Finset.filter (covers c v) Finset.univ) k) - subtreeSize c v
    let height := fun (c : Match) (j : Node) =>
      (Finset.filter (fun v : Arc c => covers c v j) Finset.univ).card
    let strictPairs := fun c : Match =>
      (Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) Finset.univ).card
    let depth := fun (c : Match) (k : Node → Nat) =>
      (Finset.sum Finset.univ (fun j : Node => (k j : Int) * (height c j : Int)))
        - (n : Int) - (strictPairs c : Int)
    -- A child role is labeled by its left column. Unused columns have multiplicity zero.
    let multiplicity := fun (c : Match) (k : Node → Nat) (v : Arc c) (j : Node) =>
      (if direct c v j then k j else 0) +
        Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)
    let originWords := fun (c : Match) (k : Node → Nat) (v : Arc c) =>
      Finset.filter (fun ω : Fin (surplus c k v + 1) → Node =>
        ∀ j : Node, (Finset.filter (fun a => ω a = j) Finset.univ).card =
          multiplicity c k v j) Finset.univ
    let inv := fun (m : Nat) (ω : Fin m → Node) =>
      (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
        Finset.univ).card
    let phi := fun (c : Match) (k : Node → Nat) (z : K) =>
      Finset.prod Finset.univ (fun v : Arc c =>
        Finset.sum (originWords c k v) (fun ω => z ^ inv (surplus c k v + 1) ω))
    let tableaux := fun μ : YoungDiagram =>
      Finset.filter (fun T : Fin μ.card ≃ ↥μ.cells =>
        ∀ x y : ↥μ.cells,
          ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
            (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
        Finset.univ
    let maj := fun (μ : YoungDiagram) (T : Fin μ.card ≃ ↥μ.cells) =>
      Finset.sum (Finset.filter (fun a : Fin μ.card =>
        ∃ b : Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
        Finset.univ) (fun a => a.val + 1)
    let theta := fun (μ : YoungDiagram) (z : K) =>
      Finset.sum (tableaux μ) (fun T => z ^ maj μ T)
    let Creator := Node × PNat
    let P := MvPolynomial Creator K
    let deg := fun d : Nat =>
      MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator => v.2.val) d
    let h : Node → Int → P := fun j m =>
      if hm : 0 < m.toNat then
        MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator)
      else if m = 0 then (1 : P) else 0
    let cShift := fun (i j : Node) (r : Nat) =>
      if i = j then
        Finset.sum (Finset.range (r + 1))
          (fun a => (((t ^ (-(r : Int) + 2 * (a : Int))) : Kˣ) : K))
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        if r ≤ 1 then (1 : K) else 0
      else if r = 0 then (1 : K) else 0
    let Q : Node → (P →ₐ[K] Polynomial P) := fun i =>
      MvPolynomial.aeval (R := K) (fun v : Creator =>
        Finset.sum (Finset.range (v.2.val + 1)) (fun r =>
          Polynomial.monomial r
            (cShift i v.1 r • h v.1 ((v.2.val : Int) - (r : Int)))))
    let q := fun (i : Node) (a : Nat) (f : P) =>
      Polynomial.lcoeff P a (Q i f)
    let qInt : Node → Int → P → P := fun i a f =>
      if 0 ≤ a then q i a.toNat f else 0
    let jt := fun (μ : YoungDiagram) (a b : Nat) =>
      (μ.rowLen a : Int) - (a : Int) + (b : Int)
    let schur : Node → YoungDiagram → P := fun j μ =>
      Matrix.det (fun a b : Fin μ.rowLens.length => h j (jt μ a.val b.val))
    let annihilate : Node → YoungDiagram → P → P := fun i μ f =>
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin μ.rowLens.length)))
        (fun π =>
          ((Equiv.Perm.sign π : Int) : K) •
            (List.ofFn (fun a : Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
              (qInt i) f)
    let durfee := fun μ : YoungDiagram =>
      (Finset.filter (fun a : Nat => (a, a) ∈ μ.cells)
        (Finset.range μ.rowLens.length)).card
    let statistic := fun μ : YoungDiagram =>
      let r := durfee μ
      2 * (Finset.sum (Finset.range r) (fun a => (μ.rowLen a : Int))) -
        (μ.card : Int) - (r : Int) ^ (2 : Nat) + (r : Int)
    let sigma := fun (i : Node) (f : P) =>
      Finset.sum (Finset.range (n + 1)) (fun m =>
        Finset.sum Finset.univ (fun partition : Nat.Partition m =>
          let μ := YoungDiagram.ofPartition partition
          let d := statistic μ
          (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
            (schur i μ * annihilate i μ.transpose f)))
    let vector := fun c : Match =>
      Finset.sum (contents c) (fun k =>
        ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : Nat))) •
          Finset.sum Finset.univ (fun partitions : (j : Node) → Nat.Partition (k j) =>
            Finset.prod Finset.univ (fun j : Node =>
              let μ := YoungDiagram.ofPartition (partitions j)
              theta μ ((t : K) ^ ε.val) • schur j μ)))
    (∀ (i : Node) (a : Nat), ∃ L : P →ₗ[K] P, ∀ f, L f = q i a f) ∧
    (∀ (i j : Node) (a b : Nat) (f : P), q i a (q j b f) = q j b (q i a f)) ∧
    (∀ i : Node, q i 0 = (id : P → P)) ∧
    (∀ (i : Node) (a : Nat), 0 < a → q i a 1 = 0) ∧
    (∀ (i j : Node) (a m : Nat) (f : P),
      q i a (h j (m : Int) * f) =
        Finset.sum (Finset.range (min a m + 1)) (fun r =>
          cShift i j r • (h j ((m : Int) - (r : Int)) * q i (a - r) f))) ∧
    (∀ (i : Node) (a d : Nat) (f : P), f ∈ deg d →
      q i a f ∈ (if a ≤ d then deg (d - a) else ⊥)) ∧
    (∀ (i : Node) (μ : YoungDiagram) (d : Nat) (f : P), f ∈ deg d →
      schur i μ * f ∈ deg (d + μ.card) ∧
        annihilate i μ f ∈ (if μ.card ≤ d then deg (d - μ.card) else ⊥)) ∧
    (∀ c : Match, vector c ∈ deg n) ∧
    (∀ i : Node, ∃ L : (deg n) →ₗ[K] (deg n),
      ∀ f : deg n, (L f : P) = sigma i (f : P))

) :=
(open NgeCanonicalFock in
by
  classical
  -- The reviewed type has an outer local let from its type-as-term elaboration.
  intro _endpoint K _ _ _ t _A ε n _hn
    Point Node Match Arc covers below children direct content contents
    subtreeSize surplus height strictPairs depth multiplicity originWords inv phi tableaux maj theta
    Creator P deg h cShift Q q qInt jt schur annihilate durfee statistic sigma vector
  -- The finite Laurent proof SpecifiedDegreeTwoBraidOperator motivates the
  -- coefficient reindexing. The helpers here establish the all-node identities
  -- over K directly, with no extension or specialization hypothesis.
  let c0 : Node → Node → Nat → K := shiftFactor t
  have hc0 : ∀ i j, c0 i j 0 = 1 := shiftFactor_zero t
  have hq (i : Node) (a : Nat) (f : P) : q i a f = annihilator c0 i a f := rfl
  have hqInt (i : Node) (a : Int) (f : P) :
      qInt i a f = annihilatorInt c0 i a f := by
    by_cases ha : 0 ≤ a <;> simp [qInt, annihilatorInt, hq, ha]
  have han (i : Node) (μ : YoungDiagram) (f : P) :
      annihilate i μ f = NgeCanonicalFock.annihilate c0 i μ f := by
    rw [annihilate_apply]
    simp only [annihilate, jtIndex, jt, ← hqInt]
  have hsig (i : Node) (f : P) : sigma i f = NgeCanonicalFock.sigma t c0 n i f := by
    rw [sigma_apply]
    simp only [sigma, han]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    exact ⟨annihilator c0 i a, fun f => (hq i a f).symm⟩
  · intro i j a b f
    simp only [hq]
    exact annihilator_comm c0 hc0 i j f a b
  · intro i
    funext f
    exact (hq i 0 f).trans (annihilator_zero c0 hc0 i f)
  · intro i a ha
    rw [hq, annihilator_one, if_neg (Nat.ne_of_gt ha)]
  · intro i j a m f
    simp only [hq]
    exact recurrence c0 hc0 i j a m f
  · intro i a d f hf
    have hf' : f ∈ signedDegree K Node (d : Int) := by
      rw [signedDegree_nat]
      exact hf
    have hh := annihilator_degree c0 hc0 i a hf'
    rw [signedDegree_shift] at hh
    rw [hq]
    exact hh
  · intro i μ d f hf
    have hf' : f ∈ signedDegree K Node (d : Int) := by
      rw [signedDegree_nat]
      exact hf
    constructor
    · have hh : NgeCanonicalFock.schur i μ * f ∈ signedDegree K Node
          ((μ.card : Int) + (d : Int)) :=
        MvPolynomial.IsWeightedHomogeneous.mul (schur_degree (K := K) i μ) hf'
      rw [add_comm, ← Nat.cast_add, signedDegree_nat] at hh
      exact hh
    · have hh := annihilate_degree c0 hc0 i μ hf'
      rw [signedDegree_shift] at hh
      rw [han]
      exact hh
  · intro c
    have hcontents : contents c = NgeCanonicalFock.contents c := by
      rfl
    simp only [vector, hcontents]
    exact vector_degree c
      (fun k => (((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : Nat)))
      (fun μ => theta μ ((t : K) ^ ε.val))
  · intro i
    refine ⟨(NgeCanonicalFock.sigma t c0 n i).restrict
      (sigma_degree t c0 hc0 n i), ?_⟩
    intro f
    exact (hsig i f.val).symm)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem FourEndpointCrossinglessMatchings : (
∀ M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)),
  (SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : Fin 4, a < b → b < c → c < d →
      ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d))) ↔
  (SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 1, Sym2.mk 2 3} ∨
    SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 3, Sym2.mk 1 2})
) :=
(by
  intro M
  have allVertices (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    fin_cases v <;> decide
  have adjOfEdgeSet {a b c d i j : Fin 4}
      (h : M.edgeSet = {Sym2.mk a b, Sym2.mk c d}) :
      M.Adj i j ↔ (i = a ∧ j = b ∨ i = b ∧ j = a) ∨
        (i = c ∧ j = d ∨ i = d ∧ j = c) := by
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    -- Sym2.eq_iff expresses unordered edge equality in endpoint coordinates.
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨perfect, noncrossing⟩
    -- Alphabeta Math, proof verification item 1 and manuscript §3.
    -- Vertices 0 through 3 encode the ordered boundary points 1 through 4.
    have partners := SimpleGraph.Subgraph.isPerfectMatching_iff.mp perfect
    have unique {a b c : Fin 4} (hab : M.Adj a b) (hac : M.Adj a c) : b = c := by
      obtain ⟨p, _, hp⟩ := partners a
      exact (hp _ hab).trans (hp _ hac).symm
    -- Once a–b is used, the remaining two vertices c and d must pair.
    have remaining {a b c d : Fin 4} (hab : M.Adj a b) (hca : c ≠ a) (hcb : c ≠ b)
        (cover : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) : M.Adj c d := by
      obtain ⟨v, hcv, _⟩ := partners c
      rcases cover v with rfl | rfl | rfl | rfl
      · exact (hcb (unique hcv.symm hab)).elim
      · exact (hca (unique hcv.symm hab.symm)).elim
      · exact (M.loopless.irrefl _ hcv).elim
      · exact hcv
    -- Uniqueness of partners upgrades the two forced adjacencies to edge-set equality.
    have edges {a b c d : Fin 4} (hab : M.Adj a b) (hcd : M.Adj c d)
        (cover : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) :
        M.edgeSet = {Sym2.mk a b, Sym2.mk c d} := by
      ext e
      refine Sym2.inductionOn e fun i j => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · intro hij
        rcases cover i with rfl | rfl | rfl | rfl
        · left
          rw [unique hij hab]
        · left
          rw [unique hij hab.symm, Sym2.eq_swap]
        · right
          rw [unique hij hcd]
        · right
          rw [unique hij hcd.symm, Sym2.eq_swap]
      · intro h
        apply SimpleGraph.Subgraph.mem_edgeSet.mp
        rcases h with h | h
        · rw [h]
          exact SimpleGraph.Subgraph.mem_edgeSet.mpr hab
        · rw [h]
          exact SimpleGraph.Subgraph.mem_edgeSet.mpr hcd
    obtain ⟨p, h0p, _⟩ := partners 0
    rcases allVertices p with rfl | rfl | rfl | rfl
    · exact (M.loopless.irrefl 0 h0p).elim
    · exact Or.inl (edges h0p (remaining h0p (by decide) (by decide) allVertices) allVertices)
    · have cover (v : Fin 4) : v = 0 ∨ v = 2 ∨ v = 1 ∨ v = 3 := by
        fin_cases v <;> decide
      have h13 : M.Adj 1 3 := remaining h0p (by decide) (by decide) cover
      exact (noncrossing 0 1 2 3 (by decide) (by decide) (by decide) ⟨h0p, h13⟩).elim
    · have cover (v : Fin 4) : v = 0 ∨ v = 3 ∨ v = 1 ∨ v = 2 := by
        fin_cases v <;> decide
      exact Or.inr (edges h0p (remaining h0p (by decide) (by decide) cover) cover)
  · intro listed
    -- The reverse implication of the Lean equivalence checks the partner table
    -- and reads the first and third positions of the only increasing quadruple.
    constructor
    · apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
      intro v
      rcases listed with h | h <;>
        fin_cases v <;>
        simp +decide [adjOfEdgeSet h, ExistsUnique]
    · intro a b c d hab hbc hcd crossing
      have ha : a = 0 := by omega
      have hc : c = 2 := by omega
      have h02 : M.Adj 0 2 := ha ▸ hc ▸ crossing.1
      rcases listed with h | h <;>
        simp +decide [adjOfEdgeSet h] at h02)

namespace FockCounterexample.AllSizeSource

open scoped Classical

universe u

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def Mode := {e : _root_.Nat // e = 1 ∨ e = 2}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def Mode.displayed : Mode := ⟨1, Or.inl rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def Mode.worked : Mode := ⟨2, Or.inr rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Point (n : _root_.Nat) := _root_.Fin (2 * n)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Node (n : _root_.Nat) := _root_.Fin (2 * n - 1)

/- Points and columns are indexed from zero. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def Matching (n : _root_.Nat) := {c : Point n → Point n //
  _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
    ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Arc {n : _root_.Nat} (c : Matching n) := {a : Point n // a < c.val a}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev covers {n : _root_.Nat} (c : Matching n) (v : Arc c) (j : Node n) : Prop :=
  v.val.val ≤ j.val ∧ j.val < (c.val v.val).val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def interval {n : _root_.Nat} (c : Matching n) (v : Arc c) :
    _root_.Finset (Node n) :=
  _root_.Finset.filter (covers c v) _root_.Finset.univ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev below {n : _root_.Nat} (c : Matching n) (w v : Arc c) : Prop :=
  v.val < w.val ∧ c.val w.val < c.val v.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def children {n : _root_.Nat} (c : Matching n) (v : Arc c) :
    _root_.Finset (Arc c) :=
  _root_.Finset.filter (fun w : Arc c =>
    below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) _root_.Finset.univ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev direct {n : _root_.Nat} (c : Matching n) (v : Arc c) (j : Node n) : Prop :=
  covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def content {n : _root_.Nat} (c : Matching n)
    (α : Arc c → Node n) (j : Node n) : _root_.Nat :=
  (_root_.Finset.filter (fun v : Arc c => α v = j) _root_.Finset.univ).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def contents {n : _root_.Nat} (c : Matching n) :
    _root_.Finset (Node n → _root_.Nat) :=
  (_root_.Finset.filter (fun α : Arc c → Node n => ∀ v, covers c v (α v))
    _root_.Finset.univ).image (content c)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def subtreeSize {n : _root_.Nat} (c : Matching n) (v : Arc c) : _root_.Nat :=
  (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def surplus {n : _root_.Nat} (c : Matching n)
    (k : Node n → _root_.Nat) (v : Arc c) : _root_.Nat :=
  (_root_.Finset.sum (interval c v) k) - subtreeSize c v

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def height {n : _root_.Nat} (c : Matching n) (j : Node n) : _root_.Nat :=
  (_root_.Finset.filter (fun v : Arc c => covers c v j) _root_.Finset.univ).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def strictPairs {n : _root_.Nat} (c : Matching n) : _root_.Nat :=
  (_root_.Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) _root_.Finset.univ).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def depth {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat) :
    _root_.Int :=
  (_root_.Finset.sum _root_.Finset.univ (fun j : Node n =>
    (k j : _root_.Int) * (height c j : _root_.Int))) - (n : _root_.Int) -
      (strictPairs c : _root_.Int)

/- A child role is labeled by its left column. Unused columns have multiplicity zero. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def multiplicity {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat)
    (v : Arc c) (j : Node n) : _root_.Nat :=
  (if direct c v j then k j else 0) +
    _root_.Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def originWords {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat)
    (v : Arc c) : _root_.Finset (_root_.Fin (surplus c k v + 1) → Node n) :=
  _root_.Finset.filter (fun ω : _root_.Fin (surplus c k v + 1) → Node n =>
    ∀ j : Node n, (_root_.Finset.filter (fun a => ω a = j) _root_.Finset.univ).card =
      multiplicity c k v j) _root_.Finset.univ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def inversionCount {n m : _root_.Nat} (ω : _root_.Fin m → Node n) :
    _root_.Nat :=
  (_root_.Finset.filter
    (fun p : _root_.Fin m × _root_.Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
    _root_.Finset.univ).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def localGaussian {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (c : Matching n) (k : Node n → _root_.Nat) (v : Arc c) (z : K) : K :=
  _root_.Finset.sum (originWords c k v) (fun ω => z ^ inversionCount ω)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def phi {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (c : Matching n) (k : Node n → _root_.Nat) (z : K) : K :=
  _root_.Finset.prod _root_.Finset.univ (fun v : Arc c => localGaussian c k v z)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev PaidWordTuple {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat) :=
  (v : Arc c) → ↥(originWords c k v)

/- Closing endpoints give left-to-right postorder in the interval forest. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def postorder {n : _root_.Nat} (c : Matching n) : _root_.List (Arc c) :=
  (_root_.Finset.univ : _root_.Finset (Arc c)).toList.mergeSort
    (fun v w => @_root_.Decidable.decide (c.val v.val ≤ c.val w.val) inferInstance)

/- Each stored list consists of the assigned color followed by the ordered surplus. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def paidPostorder {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat)
    (words : PaidWordTuple c k) : Arc c → _root_.List (Node n) :=
  (postorder c).foldl (fun outputs v =>
    let word := (words v).val
    let colors := _root_.List.ofFn (fun i : _root_.Fin (surplus c k v + 1) =>
      let j := word i
      let earlier := (_root_.Finset.filter (fun a => a < i ∧ word a = j)
        _root_.Finset.univ).card
      let queue :=
        if direct c v j then _root_.List.replicate (k j) j
        else
          match (children c v).toList.find? (fun w => @_root_.Decidable.decide (w.val.val = j.val) inferInstance) with
          | some w => (outputs w).tail
          | none => []
      queue[earlier]?)
    _root_.Function.update outputs v (colors.filterMap (fun color => color)))
    (fun _ => [])

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def tableaux (μ : _root_.YoungDiagram) :
    _root_.Finset (_root_.Fin μ.card ≃ ↥μ.cells) :=
  _root_.Finset.filter (fun T : _root_.Fin μ.card ≃ ↥μ.cells =>
    ∀ x y : ↥μ.cells,
      ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
        (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
    _root_.Finset.univ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def majorIndex (μ : _root_.YoungDiagram)
    (T : _root_.Fin μ.card ≃ ↥μ.cells) : _root_.Nat :=
  _root_.Finset.sum (_root_.Finset.filter (fun a : _root_.Fin μ.card =>
    ∃ b : _root_.Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
    _root_.Finset.univ) (fun a => a.val + 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def theta {K : Type u} [_root_.CommRing K] (μ : _root_.YoungDiagram)
    (z : K) : K :=
  _root_.Finset.sum (tableaux μ) (fun T => z ^ majorIndex μ T)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev Creator (n : _root_.Nat) := Node n × _root_.PNat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev P (K : Type u) [_root_.CommSemiring K] (n : _root_.Nat) := _root_.MvPolynomial (Creator n) K

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def degreeSlice (K : Type u) [_root_.CommRing K] (n d : _root_.Nat) :
    _root_.Submodule K (P K n) :=
  _root_.MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator n => v.2.val) d

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def h {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (j : Node n) (m : _root_.Int) : P K n :=
  if hm : 0 < m.toNat then
    _root_.MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator n)
  else if m = 0 then 1 else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def cShift {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i j : Node n) (r : _root_.Nat) : K :=
  if i = j then
    _root_.Finset.sum (_root_.Finset.range (r + 1))
      (fun a => (((t ^ (-(r : _root_.Int) + 2 * (a : _root_.Int))) : Kˣ) : K))
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    if r ≤ 1 then 1 else 0
  else if r = 0 then 1 else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def Q {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) : P K n →ₐ[K] _root_.Polynomial (P K n) :=
  _root_.MvPolynomial.aeval (R := K) (fun v : Creator n =>
    _root_.Finset.sum (_root_.Finset.range (v.2.val + 1)) (fun r =>
      _root_.Polynomial.monomial r
        (cShift (n := n) t i v.1 r • h (n := n) v.1 ((v.2.val : _root_.Int) - (r : _root_.Int)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def q {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (a : _root_.Nat) (f : P K n) : P K n :=
  _root_.Polynomial.lcoeff (P K n) a (Q (n := n) t i f)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def qInt {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (a : _root_.Int) (f : P K n) : P K n :=
  if 0 ≤ a then q (n := n) t i a.toNat f else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def jt (μ : _root_.YoungDiagram) (a b : _root_.Nat) : _root_.Int :=
  (μ.rowLen a : _root_.Int) - (a : _root_.Int) + (b : _root_.Int)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def schur {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (j : Node n) (μ : _root_.YoungDiagram) : P K n :=
  _root_.Matrix.det (fun a b : _root_.Fin μ.rowLens.length => h (n := n) j (jt μ a.val b.val))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def annihilate {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (μ : _root_.YoungDiagram) (f : P K n) : P K n :=
  _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Equiv.Perm (_root_.Fin μ.rowLens.length)))
    (fun π =>
      ((_root_.Equiv.Perm.sign π : _root_.Int) : K) •
        (_root_.List.ofFn (fun a : _root_.Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
          (qInt (n := n) t i) f)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def durfee (μ : _root_.YoungDiagram) : _root_.Nat :=
  (_root_.Finset.filter (fun a : _root_.Nat => (a, a) ∈ μ.cells)
    (_root_.Finset.range μ.rowLens.length)).card

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def statistic (μ : _root_.YoungDiagram) : _root_.Int :=
  let r := durfee μ
  2 * (_root_.Finset.sum (_root_.Finset.range r) (fun a => (μ.rowLen a : _root_.Int))) -
    (μ.card : _root_.Int) - (r : _root_.Int) ^ (2 : _root_.Nat) + (r : _root_.Int)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def sigma {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (f : P K n) : P K n :=
  _root_.Finset.sum (_root_.Finset.range (n + 1)) (fun m =>
    _root_.Finset.sum _root_.Finset.univ (fun partition : _root_.Nat.Partition m =>
      let μ := _root_.YoungDiagram.ofPartition partition
      let d := statistic μ
      (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
        (schur (n := n) i μ * annihilate (n := n) t i μ.transpose f)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def vector {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (mode : Mode) (c : Matching n) : P K n :=
  _root_.Finset.sum (contents c) (fun k =>
    ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : _root_.Nat))) •
      _root_.Finset.sum _root_.Finset.univ (fun partitions : (j : Node n) → _root_.Nat.Partition (k j) =>
        _root_.Finset.prod _root_.Finset.univ (fun j : Node n =>
          let μ := _root_.YoungDiagram.ofPartition (partitions j)
          theta μ ((t : K) ^ mode.val) • schur (n := n) j μ)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev F (K : Type u) [_root_.CommRing K] (n : _root_.Nat) := degreeSlice K n n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def W {K : Type u} [_root_.CommRing K] (n : _root_.Nat)
    (t : Kˣ) (mode : Mode) : _root_.Submodule K (F K n) :=
  _root_.Submodule.comap (_root_.Submodule.subtype (F K n))
    (_root_.Submodule.span K (_root_.Set.range (vector (n := n) t mode)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def iota {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (mode : Mode) : W n t mode →ₗ[K] F K n :=
  _root_.Submodule.subtype (W n t mode)

/- The complete positive assertion of Definition 9 in a fixed context. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def FullInheritedTLClaim (K : Type u) [_root_.CommRing K] [_root_.Nontrivial K]
    [_root_.Algebra _root_.Complex K] (t A : Kˣ) (mode : Mode) : Prop :=
  let delta : K := -(((A ^ (2 : _root_.Int) : Kˣ) : K) + ((A ^ (-2 : _root_.Int) : Kˣ) : K))
  ∀ n : _root_.Nat, 1 ≤ n →
    let Span := W n t mode
    let inclusion := iota (n := n) t mode
    let embed := _root_.Submodule.subtype (F K n)
    ∃ U : Node n → _root_.Module.End K Span,
      (∀ i : Node n, _root_.LinearMap.comp (U i) (U i) = delta • U i) ∧
      (∀ i j : Node n, j.val = i.val + 1 →
        _root_.LinearMap.comp (U i) (_root_.LinearMap.comp (U j) (U i)) = U i ∧
        _root_.LinearMap.comp (U j) (_root_.LinearMap.comp (U i) (U j)) = U j) ∧
      (∀ i j : Node n, i.val + 1 < j.val ∨ j.val + 1 < i.val →
        _root_.LinearMap.comp (U i) (U j) = _root_.LinearMap.comp (U j) (U i)) ∧
      (∀ (i : Node n) (w : Span),
        sigma (n := n) t i (embed (inclusion w)) =
          embed (inclusion (((A : K) • U i + ((A⁻¹ : Kˣ) : K) •
            (_root_.LinearMap.id : _root_.Module.End K Span)) w)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
abbrev R := _root_.LaurentPolynomial _root_.Complex

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def formalT : Rˣ where
  val := _root_.LaurentPolynomial.T 1
  inv := _root_.LaurentPolynomial.T (-1)
  val_inv := (_root_.LaurentPolynomial.T_add 1 (-1)).symm.trans _root_.LaurentPolynomial.T_zero
  inv_val := (_root_.LaurentPolynomial.T_add (-1) 1).symm.trans _root_.LaurentPolynomial.T_zero

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def matchingGraph {n : Nat} (c : Matching n) :
    SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n)) where
  verts := Set.univ
  Adj a b := c.val a = b
  adj_sub := by
    intro a b h
    change a ≠ b
    rintro rfl
    exact c.property.2.1 _ h
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    constructor
    intro a b h
    exact h ▸ c.property.1 a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem graph_perfect {n : Nat} (c : Matching n) : (matchingGraph c).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro a
  exact ⟨c.val a, rfl, fun b h => Eq.symm h⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem graph_crossingless {n : Nat} (c : Matching n) (a b e d : Point n)
    (hab : a < b) (hbe : b < e) (hed : e < d) :
    ¬ ((matchingGraph c).Adj a e ∧ (matchingGraph c).Adj b d) := by
  rintro ⟨ha, hb⟩
  change c.val a = e at ha
  change c.val b = d at hb
  exact c.property.2.2 a b ⟨hab, ha.symm ▸ hbe, ha.symm ▸ hb.symm ▸ hed⟩

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource
namespace Finite

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def cA : Matching 2 :=
  ⟨![1,0,3,2], by unfold Function.Involutive; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def cB : Matching 2 :=
  ⟨![3,2,1,0], by unfold Function.Involutive; decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def kA : Node 2 → Nat := ![1,0,1]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def kL : Node 2 → Nat := ![1,1,0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def kM : Node 2 → Nat := ![0,2,0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def kR : Node 2 → Nat := ![0,1,1]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem contentsA : contents cA = {kA} := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem contentsB : contents cB = {kL,kM,kR} := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem depthA : depth cA kA = 0 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem depthL : depth cB kL = 0 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem depthM : depth cB kM = 1 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem depthR : depth cB kR = 0 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem wordsA : ∀ v : Arc cA, ∃ j : Node 2, originWords cA kA v = {fun _ => j} := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem wordsL : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kL v = {fun _ => j} := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem wordsM : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kM v = {fun _ => j} := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem wordsR : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kR v = {fun _ => j} := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem matchingCases (c : Matching 2) : c = cA ∨ c = cB := by
  obtain h | h := FourEndpointCrossinglessMatchings (matchingGraph c)
    |>.mp ⟨graph_perfect c, graph_crossingless c⟩
  · left
    apply Subtype.ext
    funext a
    change (matchingGraph c).Adj a (cA.val a)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    fin_cases a <;> simp [cA]
  · right
    apply Subtype.ext
    funext a
    change (matchingGraph c).Adj a (cB.val a)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    fin_cases a <;> simp [cB]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem gaussianOne {K : Type*} [CommRing K] {n : Nat} (c : Matching n)
    (k : Node n → Nat) (z : K)
    (h : ∀ v : Arc c, ∃ j : Node n, originWords c k v = {fun _ => j}) :
    phi c k z = 1 := by
  classical
  unfold phi
  apply Finset.prod_eq_one
  intro v _
  obtain ⟨j, hj⟩ := h v
  rw [localGaussian, hj, Finset.sum_singleton]
  simp [inversionCount]

end Finite
end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped BigOperators

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def d0 : YoungDiagram := YoungDiagram.ofRowLens [] (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def d1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def dR : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def dC : YoungDiagram := YoungDiagram.ofRowLens [1,1] (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def p0 : Nat.Partition 0 := Nat.Partition.indiscrete 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def p1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def pR : Nat.Partition 2 := Nat.Partition.indiscrete 2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def pC : Nat.Partition 2 := Nat.Partition.ofSums 2 ([1,1] : List Nat) rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem parts2 : (Finset.univ : Finset (Nat.Partition 2)) = {pR,pC} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨l, h⟩ := Quotient.exists_rep p.parts
  have hsum : l.sum = 2 := by
    rw [← Multiset.sum_coe, show (↑l : Multiset Nat) = p.parts from h]
    exact p.parts_sum
  have hpos (a : Nat) (ha : a ∈ l) : 0 < a := p.parts_pos (by rw [← show (↑l : Multiset Nat) = p.parts from h]; exact Multiset.mem_coe.mpr ha)
  cases l with
  | nil => simp at hsum
  | cons a tl =>
    have ha := hpos a (by simp)
    cases tl with
    | nil =>
      left
      have he : a = 2 := by simpa using hsum
      subst a
      exact Nat.Partition.ext h.symm
    | cons b tl =>
      have hb := hpos b (by simp)
      cases tl with
      | nil =>
        right
        simp only [List.sum_cons, List.sum_nil] at hsum
        have he : a = 1 ∧ b = 1 := by omega
        obtain ⟨rfl, rfl⟩ := he
        exact Nat.Partition.ext h.symm
      | cons c tl =>
        have hc := hpos c (by simp)
        simp only [List.sum_cons] at hsum
        omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem distinctParts : pR ≠ pC := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem dia0 : YoungDiagram.ofPartition p0 = d0 := by
  unfold YoungDiagram.ofPartition d0
  have hp : p0.parts = ([] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem dia1 : YoungDiagram.ofPartition p1 = d1 := by
  unfold YoungDiagram.ofPartition d1
  have hp : p1.parts = ([1] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem diaR : YoungDiagram.ofPartition pR = dR := by
  unfold YoungDiagram.ofPartition dR
  have hp : pR.parts = ([2] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem diaC : YoungDiagram.ofPartition pC = dC := by
  unfold YoungDiagram.ofPartition dC
  have hp : pC.parts = ([1,1] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem trans0 : d0.transpose = d0 := by
  apply YoungDiagram.ext
  decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem trans1 : d1.transpose = d1 := by
  apply YoungDiagram.ext
  decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem transR : dR.transpose = dC := by
  apply YoungDiagram.ext
  decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem transC : dC.transpose = dR := by
  apply YoungDiagram.ext
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem rows0 : d0.rowLens = [] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem rows1 : d1.rowLens = [1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem rowsR : dR.rowLens = [2] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem rowsC : dC.rowLens = [1,1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def standard {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) : Prop :=
  ∀ x y : ↥μ.cells,
    ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
      (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y

local instance standardDec {μ : YoungDiagram} : DecidablePred (@standard μ) := fun T => by
  unfold standard
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def ranks (μ : YoungDiagram) : Finset (Fin μ.card ≃ ↥μ.cells) :=
  Finset.univ.filter standard

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def descends {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) (a : Fin μ.card) : Prop :=
  ∃ b : Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1

local instance descendsDec {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) :
    DecidablePred (descends T) := fun _ => by unfold descends; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
def rankMaj {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) : Nat :=
  (Finset.univ.filter (descends T)).sum (fun a => a.val + 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rank_bridge (μ : YoungDiagram) : tableaux μ = ranks μ := by
  unfold tableaux ranks
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, standard]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem major_bridge {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) :
    majorIndex μ T = rankMaj T := by
  unfold majorIndex rankMaj
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, descends]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rankCard0 : (ranks d0).card = 1 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rankCard1 : (ranks d1).card = 1 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rankCardR : (ranks dR).card = 1 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rankCardC : (ranks dC).card = 1 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem maj0 : ∀ T ∈ ranks d0, rankMaj T = 0 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem maj1 : ∀ T ∈ ranks d1, rankMaj T = 0 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem majR : ∀ T ∈ ranks dR, rankMaj T = 0 := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem majC : ∀ T ∈ ranks dC, rankMaj T = 1 := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem theta_pow {K : Type*} [CommRing K] (μ : YoungDiagram) (z : K) (m : Nat)
    (hc : (ranks μ).card = 1) (hm : ∀ T ∈ ranks μ, rankMaj T = m) :
    theta μ z = z ^ m := by
  classical
  unfold theta
  rw [rank_bridge]
  calc
    _ = ∑ _T ∈ ranks μ, z ^ m := Finset.sum_congr rfl (fun T hT => by rw [major_bridge, hm T hT])
    _ = z ^ m := by simp [hc]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem theta0 {K : Type*} [CommRing K] (z : K) : theta d0 z = 1 := by
  simpa using theta_pow d0 z 0 rankCard0 maj0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem theta1 {K : Type*} [CommRing K] (z : K) : theta d1 z = 1 := by
  simpa using theta_pow d1 z 0 rankCard1 maj1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem thetaR {K : Type*} [CommRing K] (z : K) : theta dR z = 1 := by
  simpa using theta_pow dR z 0 rankCardR majR
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem thetaC {K : Type*} [CommRing K] (z : K) : theta dC z = z := by
  simpa using theta_pow dC z 1 rankCardC majC

variable {K : Type*} [CommRing K] {n : Nat}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def schurRows (j : Node n) (rows : List Nat) : P K n :=
  Matrix.det (fun a b : Fin rows.length => h (n := n) j (↑rows[a] - (a.val : Int) + (b.val : Int)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem schur_eq_rows (j : Node n) (μ : YoungDiagram) :
    schur (K := K) (n := n) j μ = schurRows j μ.rowLens := by
  unfold schur schurRows
  congr 1
  funext a b
  change h (n := n) j (jt μ a.val b.val) = h (n := n) j (↑(μ.rowLens[a.val]) - (a.val : Int) + (b.val : Int))
  rw [YoungDiagram.get_rowLens]
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem hZero (j : Node n) : h (K := K) (n := n) j 0 = 1 := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem schur0 (j : Node n) : schur (K := K) (n := n) j d0 = 1 := by
  rw [schur_eq_rows, rows0]
  exact Matrix.det_fin_zero

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem schur1 (j : Node n) : schur (K := K) (n := n) j d1 = h (n := n) j 1 := by
  rw [schur_eq_rows, rows1]
  exact Matrix.det_fin_one _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem schurR (j : Node n) : schur (K := K) (n := n) j dR = h (n := n) j 2 := by
  rw [schur_eq_rows, rowsR]
  exact Matrix.det_fin_one _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem schurC (j : Node n) :
    schur (K := K) (n := n) j dC = h (n := n) j 1 ^ 2 - h (n := n) j 2 := by
  rw [schur_eq_rows, rowsC]
  unfold schurRows
  let M : Matrix (Fin 2) (Fin 2) (P K n) := fun a b =>
    h (K := K) (n := n) j (↑([1,1][a.val]) - (a.val : Int) + (b.val : Int))
  change M.det = _
  rw [Matrix.det_fin_two, pow_two]
  change h (n := n) j 1 * h (n := n) j 1 - h (n := n) j 2 * h (n := n) j 0 = _
  rw [hZero, mul_one]

end FockCounterexample.AllSizeSource.Finite

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators

variable {K : Type*} [CommRing K] [Nontrivial K] [Algebra Complex K]

/- The construction lands in weight n and the source shift is a linear endomorphism there.
The other projections identify the coefficient operations used at degree two. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem sourceFockIdentities (t : Kˣ) (mode : Mode) (n : Nat) (hn : 0 < n) :
    (∀ i : Node n, q (n := n) t i 0 = id) ∧
    (∀ (i : Node n) (a : Nat), 0 < a → q (n := n) t i a 1 = 0) ∧
    (∀ (i j : Node n) (a m : Nat) (f : P K n),
      q (n := n) t i a (h (n := n) j (m : Int) * f) =
        ∑ r ∈ Finset.range (min a m + 1),
          cShift (n := n) t i j r • (h (n := n) j ((m : Int) - (r : Int)) * q (n := n) t i (a-r) f)) ∧
    (∀ c : Matching n, vector t mode c ∈ F K n) ∧
    (∀ i : Node n, ∃ L : Module.End K (F K n),
      ∀ f : F K n, (L f : P K n) = sigma (n := n) t i f) := by
  obtain ⟨_, _, h0, h1, hr, _, _, hv, hs⟩ :=
    CanonicalAllSizeFockShiftIdentities K t 1 mode n hn
  exact ⟨h0, h1, hr, hv, hs⟩

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem univSingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (i : ι) :
    (Finset.univ : Finset ι) = {i} := by
  ext j
  simp [Subsingleton.elim j i]

variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable abbrev x : P K 2 := h (n := 2) 0 1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable abbrev y : P K 2 := h (n := 2) 1 1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable abbrev z : P K 2 := h (n := 2) 2 1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable abbrev H : P K 2 := h (n := 2) 1 2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable abbrev E : P K 2 := y ^ 2 - H

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def partitionSum {n : Nat} (j : Node n) (m : Nat) (a : K) : P K n :=
  ∑ p : Nat.Partition m, theta (YoungDiagram.ofPartition p) a • schur (n := n) j (YoungDiagram.ofPartition p)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem partitionSum0 {n : Nat} (j : Node n) (a : K) : partitionSum j 0 a = 1 := by
  unfold partitionSum
  rw [univSingleton p0, Finset.sum_singleton]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem partitionSum1 {n : Nat} (j : Node n) (a : K) :
    partitionSum j 1 a = h (n := n) j 1 := by
  unfold partitionSum
  rw [univSingleton p1, Finset.sum_singleton]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem partitionSum2 {n : Nat} (j : Node n) (a : K) :
    partitionSum j 2 a = h (n := n) j 2 + a • (h (n := n) j 1 ^ 2 - h (n := n) j 2) := by
  unfold partitionSum
  rw [parts2, Finset.sum_insert (by simpa using distinctParts), Finset.sum_singleton]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem vector_terms {n : Nat} (t : Kˣ) (mode : Mode) (c : Matching n) :
    vector t mode c = ∑ k ∈ contents c, (((t ^ (-depth c k) : Kˣ) : K) * phi c k ((t : K) ^ 2)) •
      ∏ j : Node n, partitionSum j (k j) ((t : K) ^ mode.val) := by
  unfold vector
  simp only [partitionSum, Fintype.prod_sum]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem prod_node (f : Node 2 → P K 2) : (∏ j, f j) = f 0 * f 1 * f 2 := by
  exact Fin.prod_univ_three _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem vectorA (t : Kˣ) (mode : Mode) : vector t mode cA = x * z := by
  rw [vector_terms, contentsA, Finset.sum_singleton, depthA, gaussianOne cA kA _ wordsA]
  simp [prod_node, kA]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem vectorB (t : Kˣ) (mode : Mode) :
    vector t mode cB = x*y + y*z + ((t⁻¹ : Kˣ) : K) • H +
      (((t⁻¹ : Kˣ) : K) * (t : K)^mode.val) • E := by
  have hL : kL ∉ ({kM,kR} : Finset (Node 2 → Nat)) := by decide
  have hM : kM ∉ ({kR} : Finset (Node 2 → Nat)) := by decide
  rw [vector_terms, contentsB, Finset.sum_insert hL, Finset.sum_insert hM, Finset.sum_singleton,
    depthL, depthM, depthR, gaussianOne cB kL _ wordsL, gaussianOne cB kM _ wordsM,
    gaussianOne cB kR _ wordsR]
  simp [prod_node, kL, kM, kR, smul_add, smul_smul]
  abel

end FockCounterexample.AllSizeSource.Finite

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators

variable {K : Type*} [CommRing K]

/- Read the permutation formula directly on the finite list of row lengths. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def annRows {n : Nat} (t : Kˣ) (i : Node n) (rows : List Nat) (f : P K n) : P K n :=
  ∑ π : Equiv.Perm (Fin rows.length), ((Equiv.Perm.sign π : Int) : K) •
    (List.ofFn (fun a : Fin rows.length => ↑rows[a.val] - (a.val : Int) + ((π a).val : Int))).foldr
      (qInt (n := n) t i) f

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem ann_eq_rows {n : Nat} (t : Kˣ) (i : Node n) (μ : YoungDiagram) (f : P K n) :
    annihilate (n := n) t i μ f = annRows t i μ.rowLens f := by
  unfold annihilate annRows
  apply Finset.sum_congr rfl
  intro π _
  simp only [YoungDiagram.get_rowLens, jt]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem qIntNat {n : Nat} (t : Kˣ) (i : Node n) (a : Nat) (f : P K n) :
    qInt (n := n) t i (a : Int) f = q (n := n) t i a f := by
  simp [qInt]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem ann0 {n : Nat} (t : Kˣ) (i : Node n) (f : P K n) :
    annihilate t i d0 f = f := by
  rw [ann_eq_rows, rows0]
  unfold annRows
  change (∑ π : Equiv.Perm (Fin 0), ((Equiv.Perm.sign π : Int) : K) • f) = _
  rw [univSingleton (1 : Equiv.Perm (Fin 0))]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem annSingleRow {n : Nat} (t : Kˣ) (i : Node n) (m : Nat) (f : P K n) :
    annRows t i [m] f = q (n := n) t i m f := by
  unfold annRows
  change (∑ π : Equiv.Perm (Fin 1), ((Equiv.Perm.sign π : Int) : K) •
    (List.ofFn (fun a : Fin 1 => (m : Int) - (a.val : Int) + ((π a).val : Int))).foldr
      (qInt (n := n) t i) f) = _
  rw [univSingleton (1 : Equiv.Perm (Fin 1)), Finset.sum_singleton]
  simpa using qIntNat t i m f

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem permTwo : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem annC {n : Nat} (t : Kˣ) (i : Node n) (f : P K n)
    (h0 : ∀ f : P K n, q (n := n) t i 0 f = f) :
    annihilate t i dC f =
      q (n := n) t i 1 (q (n := n) t i 1 f) - q (n := n) t i 2 f := by
  rw [ann_eq_rows, rowsC]
  unfold annRows
  let term (π : Equiv.Perm (Fin 2)) :=
    ((Equiv.Perm.sign π : Int) : K) •
      (List.ofFn (fun a : Fin 2 => (1 : Int) - (a.val : Int) + ((π a).val : Int))).foldr
        (qInt (n := n) t i) f
  change (∑ π : Equiv.Perm (Fin 2), term π) = _
  have hneq : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset _) := by decide
  rw [permTwo, Finset.sum_insert hneq, Finset.sum_singleton]
  have e1 : term 1 = q (n := n) t i 1 (q (n := n) t i 1 f) := by
    unfold term
    simp only [map_one, Units.val_one, Int.cast_one, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil]
    change (1 : K) • qInt (n := n) t i 1 (qInt (n := n) t i 1 f) = _
    simp only [one_smul, ← Int.ofNat_one, qIntNat]
  have es : term (Equiv.swap 0 1) = -(q (n := n) t i 2 f) := by
    unfold term
    simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil]
    change (-1 : K) • qInt (n := n) t i 2 (qInt (n := n) t i 0 f) = _
    rw [show (2 : Int) = (↑(2 : Nat) : Int) from rfl, qIntNat,
      show (0 : Int) = (↑(0 : Nat) : Int) from rfl, qIntNat, h0, neg_one_smul]
  rw [e1, es, sub_eq_add_neg]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem stat0 : statistic d0 = 0 := by
  have hr : durfee d0 = 0 := by
    unfold durfee
    rw [rows0]
    decide
  unfold statistic
  simp only [hr]
  have hcard : d0.card = 0 := by decide
  norm_num [hcard]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem stat1 : statistic d1 = 1 := by
  have hr : durfee d1 = 1 := by
    unfold durfee
    rw [rows1]
    decide
  unfold statistic
  simp only [hr]
  have hrow : d1.rowLen 0 = 1 := by
    rw [← YoungDiagram.get_rowLens (h := by rw [rows1]; decide)]
    simp [rows1]
  rw [Finset.sum_range_one, hrow]
  have hcard : d1.card = 1 := by decide
  norm_num [hcard]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem statR : statistic dR = 2 := by
  have hr : durfee dR = 1 := by
    unfold durfee
    rw [rowsR]
    decide
  unfold statistic
  simp only [hr]
  have hrow : dR.rowLen 0 = 2 := by
    rw [← YoungDiagram.get_rowLens (h := by rw [rowsR]; decide)]
    simp [rowsR]
  rw [Finset.sum_range_one, hrow]
  have hcard : dR.card = 2 := by decide
  norm_num [hcard]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
@[simp] theorem statC : statistic dC = 0 := by
  have hr : durfee dC = 1 := by
    unfold durfee
    rw [rowsC]
    decide
  unfold statistic
  simp only [hr]
  have hrow : dC.rowLen 0 = 1 := by
    rw [← YoungDiagram.get_rowLens (h := by rw [rowsC]; decide)]
    simp [rowsC]
  rw [Finset.sum_range_one, hrow]
  have hcard : dC.card = 2 := by decide
  norm_num [hcard]

section Contractions

-- The same-node formula from Nge p. 82 has a typo in its rational shorthand:
-- at r = 1 that shorthand gives 1, while the finite definition gives t⁻¹+t.
-- The adjacent case used here is the source's positive coefficient 1.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem adjacent_shifts [Nontrivial K] [Algebra Complex K] (t : Kˣ) :
    q (n := 2) t 1 1 (x*z) = x+z ∧
    q (n := 2) t 1 2 (x*z) = 1 ∧
    q (n := 2) t 1 1 (x+z) = 2 := by
  obtain ⟨hzero, hone, hr, _, _⟩ := sourceFockIdentities t Mode.displayed 2 (by decide)
  have h0 (f : P K 2) : q (n := 2) t 1 0 f = f := congrFun (hzero 1) f
  have hunit1 := hone 1 1 (by decide)
  have hunit2 := hone 1 2 (by decide)
  have cl0 : cShift (n := 2) t 1 0 0 = 1 := by simp [cShift]
  have cl1 : cShift (n := 2) t 1 0 1 = 1 := by simp [cShift]
  have cr0 : cShift (n := 2) t 1 2 0 = 1 := by simp [cShift]
  have cr1 : cShift (n := 2) t 1 2 1 = 1 := by simp [cShift]
  have hz1 : q (n := 2) t 1 1 z = 1 := by
    change q (n := 2) t 1 1 (h (n := 2) 2 (↑(1 : Nat) : Int)) = 1
    rw [← mul_one (h (n := 2) 2 (↑(1 : Nat) : Int)), hr]
    simp [Finset.sum_range_succ, cr0, cr1, hunit1, h0, hZero]
  have hz2 : q (n := 2) t 1 2 z = 0 := by
    change q (n := 2) t 1 2 (h (n := 2) 2 (↑(1 : Nat) : Int)) = 0
    rw [← mul_one (h (n := 2) 2 (↑(1 : Nat) : Int)), hr]
    simp [Finset.sum_range_succ, cr0, cr1, hunit1, hunit2, hZero]
  have hx1 : q (n := 2) t 1 1 x = 1 := by
    change q (n := 2) t 1 1 (h (n := 2) 0 (↑(1 : Nat) : Int)) = 1
    rw [← mul_one (h (n := 2) 0 (↑(1 : Nat) : Int)), hr]
    simp [Finset.sum_range_succ, cl0, cl1, hunit1, h0, hZero]
  refine ⟨?_, ?_, ?_⟩
  · change q (n := 2) t 1 1 (h (n := 2) 0 (↑(1 : Nat) : Int) * z) = _
    rw [hr]
    simp [Finset.sum_range_succ, cl0, cl1, hz1, h0, hZero, x]
  · change q (n := 2) t 1 2 (h (n := 2) 0 (↑(1 : Nat) : Int) * z) = _
    rw [hr]
    simp [Finset.sum_range_succ, cl0, cl1, hz1, hz2, hZero]
  · unfold q
    rw [map_add, map_add]
    change q (n := 2) t 1 1 x + q (n := 2) t 1 1 z = _
    rw [hx1, hz1, one_add_one_eq_two]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem sumFourParts {S : Type*} [AddCommMonoid S] (f : (m : Nat) → Nat.Partition m → S) :
    (∑ m ∈ Finset.range 3, ∑ p : Nat.Partition m, f m p) =
      f 0 p0 + f 1 p1 + (f 2 pR + f 2 pC) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    univSingleton p0, Finset.sum_singleton, univSingleton p1, Finset.sum_singleton,
    parts2, Finset.sum_insert (by simpa using distinctParts), Finset.sum_singleton]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private noncomputable def sigmaTerm (t : Kˣ) (m : Nat) (p : Nat.Partition m) : P K 2 :=
  let μ := YoungDiagram.ofPartition p
  let d := statistic μ
  ((↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d))) : K) •
    (schur (n := 2) 1 μ * annihilate (n := 2) t 1 μ.transpose (x*z))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sigmaTerm0 (t : Kˣ) : sigmaTerm t 0 p0 = x*z := by
  simp [sigmaTerm, ann0]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sigmaTerm1 (t : Kˣ)
    (hq : q (n := 2) t 1 1 (x*z) = x+z) :
    sigmaTerm t 1 p1 = -(((t⁻¹ : Kˣ) : K) • (y*(x+z))) := by
  have ho : annihilate (n := 2) t 1 d1 (x*z) = x+z := by
    rw [ann_eq_rows, rows1, annSingleRow, hq]
  simp [sigmaTerm, ho, y]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sigmaTermR (t : Kˣ) (hc : annihilate (n := 2) t 1 dC (x*z) = 1) :
    sigmaTerm t 2 pR = (((t ^ (-2 : Int)) : Kˣ) : K) • H := by
  have hsign : (-1 : Kˣ) ^ (2 : Int) = 1 := by rw [zpow_ofNat]; simp
  simp only [sigmaTerm, diaR, statR, transR, hc, schurR, hsign, Units.val_one, one_mul, mul_one, H]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem sigmaTermC (t : Kˣ) (hq : q (n := 2) t 1 2 (x*z) = 1) :
    sigmaTerm t 2 pC = E := by
  have hr : annihilate (n := 2) t 1 dR (x*z) = 1 := by
    rw [ann_eq_rows, rowsR, annSingleRow, hq]
  simp [sigmaTerm, hr, E, y, H]

-- Appendix A, Theorem 10, operator calculation. Evaluate each partition
-- term in the actual degree-two truncation over the arbitrary ring.
-- The finite ContractionsAndBraidImage proof uses a Laurent-specific
-- operator presentation. Here the generic shift theorem gives the
-- contractions in the reviewed all-size presentation.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem sigma_xz [Nontrivial K] [Algebra Complex K] (t : Kˣ) :
    sigma (n := 2) t 1 (x*z) = x*z - ((t⁻¹ : Kˣ) : K) • (x*y+y*z) +
      (((t ^ (-2 : Int)) : Kˣ) : K) • H + E := by
  obtain ⟨hzero, _, _, _, _⟩ := sourceFockIdentities t Mode.displayed 2 (by decide)
  obtain ⟨q1, q2, qsum⟩ := adjacent_shifts t
  have hc : annihilate (n := 2) t 1 dC (x*z) = 1 := by
    rw [annC _ _ _ (congrFun (hzero 1)), q1, qsum, q2]
    norm_num
  change (∑ m ∈ Finset.range 3, ∑ p : Nat.Partition m, sigmaTerm t m p) = _
  rw [sumFourParts, sigmaTerm0, sigmaTerm1 t q1, sigmaTermR t hc, sigmaTermC t q2]
  rw [sub_eq_add_neg, mul_add, mul_comm y x]
  abel

end Contractions

end FockCounterexample.AllSizeSource.Finite

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators

variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def ex (j : Node 2) (m : PNat) (d : Nat) : Creator 2 →₀ Nat :=
  Finsupp.single (j,m) d

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
noncomputable def cert (t : Kˣ) : P K 2 →ₗ[K] K :=
  ((t : K)^2) • (MvPolynomial.lcoeff K (ex 1 2 1) + MvPolynomial.lcoeff K (ex 1 1 2))
    - (t : K) • MvPolynomial.lcoeff K (ex 0 1 1 + ex 1 1 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem monomial_xz : (x*z : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 2 1 1) 1 := by
  change (MvPolynomial.monomial (ex 0 1 1) (1 : K)) * MvPolynomial.monomial (ex 2 1 1) 1 = _
  rw [MvPolynomial.monomial_mul, one_mul]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem monomial_xy : (x*y : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 1 1 1) 1 := by
  change (MvPolynomial.monomial (ex 0 1 1) (1 : K)) * MvPolynomial.monomial (ex 1 1 1) 1 = _
  rw [MvPolynomial.monomial_mul, one_mul]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem monomial_yz : (y*z : P K 2) = MvPolynomial.monomial (ex 1 1 1 + ex 2 1 1) 1 := by
  change (MvPolynomial.monomial (ex 1 1 1) (1 : K)) * MvPolynomial.monomial (ex 2 1 1) 1 = _
  rw [MvPolynomial.monomial_mul, one_mul]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem monomial_H : (H : P K 2) = MvPolynomial.monomial (ex 1 2 1) 1 := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem monomial_yy : (y^2 : P K 2) = MvPolynomial.monomial (ex 1 1 2) 1 := by
  exact MvPolynomial.X_pow_eq_monomial

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_monomial (t : Kˣ) (d : Creator 2 →₀ Nat) :
    cert t (MvPolynomial.monomial d 1) =
      (t : K)^2 * ((if d = ex 1 2 1 then 1 else 0) + (if d = ex 1 1 2 then 1 else 0)) -
        (t : K) * (if d = ex 0 1 1 + ex 1 1 1 then 1 else 0) := by
  simp [cert, MvPolynomial.coeff_monomial, mul_add]

-- All other creation exponents are zero. A differing coordinate witnesses
-- each required inequality of finitely supported exponents.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_xz_H : ex 0 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0,1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_xz_yy : ex 0 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_xz_xy : ex 0 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_xy_H : ex 0 1 1 + ex 1 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_xy_yy : ex 0 1 1 + ex 1 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_yz_H : ex 1 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_yz_yy : ex 1 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_yz_xy : ex 1 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_H_yy : ex 1 2 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_H_xy : ex 1 2 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_yy_H : ex 1 1 2 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem exp_yy_xy : ex 1 1 2 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_xz (t : Kˣ) : cert t (x*z) = 0 := by
  rw [monomial_xz, cert_monomial]
  simp only [if_neg exp_xz_H, if_neg exp_xz_yy, if_neg exp_xz_xy]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_xy (t : Kˣ) : cert t (x*y) = -(t : K) := by
  rw [monomial_xy, cert_monomial]
  simp only [if_neg exp_xy_H, if_neg exp_xy_yy]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_yz (t : Kˣ) : cert t (y*z) = 0 := by
  rw [monomial_yz, cert_monomial]
  simp only [if_neg exp_yz_H, if_neg exp_yz_yy, if_neg exp_yz_xy]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_H (t : Kˣ) : cert t (H) = (t : K)^2 := by
  rw [monomial_H, cert_monomial]
  simp only [if_neg exp_H_yy, if_neg exp_H_xy]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_yy (t : Kˣ) : cert t (y^2) = (t : K)^2 := by
  rw [monomial_yy, cert_monomial]
  simp only [if_neg exp_yy_H, if_neg exp_yy_xy]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_E (t : Kˣ) : cert t E = 0 := by
  rw [map_sub, cert_yy, cert_H, sub_self]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_vector (t : Kˣ) (mode : Mode) (c : Matching 2) : cert t (vector t mode c) = 0 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  rcases matchingCases c with rfl | rfl
  · rw [vectorA, cert_xz]
  · rw [vectorB]
    simp only [map_add, LinearMap.map_smul, cert_xy, cert_yz, cert_H, cert_E,
      smul_eq_mul, add_zero, mul_zero]
    calc
      -(t : K) + ((t⁻¹ : Kˣ) : K) * (t : K)^2 =
          -(t : K) + ((((t⁻¹ : Kˣ) : K)) * (t : K)) * (t : K) := by rw [pow_two, mul_assoc]
      _ = 0 := by rw [hu, one_mul, neg_add_cancel]

variable [Nontrivial K] [Algebra Complex K]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_sigma (t : Kˣ) : cert t (sigma (n := 2) t 1 (x*z)) = 2 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  have hu2 : (((t ^ (-2 : Int) : Kˣ) : K)) * (t : K)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    norm_num
  rw [sigma_xz]
  simp only [map_add, map_sub, LinearMap.map_smul, cert_xz, cert_xy, cert_yz, cert_H,
    cert_yy, sub_self, smul_eq_mul, add_zero, zero_add, mul_neg, hu, hu2,
    sub_neg_eq_add, one_add_one_eq_two]

-- The coefficient functional vanishes on the entire span. Compatibility
-- applies to the actual iterated-subtype element with underlying polynomial xz.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem uniformRefutation (t A : Kˣ) (mode : Mode) :
    ¬ FullInheritedTLClaim K t A mode := by
  intro hclaim
  obtain ⟨U, _, _, _, compatible⟩ := hclaim 2 (by decide)
  have spanKer : Submodule.span K (Set.range (vector (n := 2) t mode)) ≤ LinearMap.ker (cert t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact cert_vector t mode c
  have hdegree : x*z ∈ F K 2 := by
    have hv := (sourceFockIdentities t mode 2 (by decide)).2.2.2.1 cA
    rwa [vectorA] at hv
  let f : F K 2 := ⟨x*z, hdegree⟩
  have hspan : f ∈ W 2 t mode := by
    change x*z ∈ Submodule.span K (Set.range (vector (n := 2) t mode))
    rw [← vectorA t mode]
    exact Submodule.subset_span ⟨cA, rfl⟩
  let w : W 2 t mode := ⟨f, hspan⟩
  let out : W 2 t mode :=
    (show Module.End K (W 2 t mode) from (A : K) • U 1 + ((A⁻¹ : Kˣ) : K) • LinearMap.id) w
  have eqOut : sigma (n := 2) t 1 (x*z) = (out.val.val : P K 2) := compatible 1 w
  have hout : (out.val.val : P K 2) ∈ Submodule.span K (Set.range (vector (n := 2) t mode)) :=
    out.property
  have hval : cert t (out.val.val : P K 2) = 0 := spanKer hout
  have twoZero : (2 : K) = 0 := (cert_sigma t).symm.trans ((congrArg (cert t) eqOut).trans hval)
  have half : (2 : K) * algebraMap Complex K ((2 : Complex)⁻¹) = 1 := by
    rw [← map_ofNat (algebraMap Complex K), ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  rw [twoZero, zero_mul] at half
  exact zero_ne_one half

end FockCounterexample.AllSizeSource.Finite


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem ngeCompatClaimConnection (K : Type*) [CommRing K] [Nontrivial K]
    [Algebra Complex K] (t A : Kˣ) (mode : OMA.S_arxiv_2302_09354.Mode) :
    OMA.S_arxiv_2302_09354.FullInheritedTLClaim K t A mode =
      FockCounterexample.AllSizeSource.FullInheritedTLClaim K t A mode := by
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem ngeClosedDisproof : ¬ OMA.S_arxiv_2302_09354.NgeOriginalConjecture := by
  rintro ⟨A, hA⟩
  rw [ngeCompatClaimConnection] at hA
  exact FockCounterexample.AllSizeSource.Finite.uniformRefutation
    OMA.S_arxiv_2302_09354.formalT A OMA.S_arxiv_2302_09354.displayedMode hA

-- This reads only the upstream statement type, never its placeholder proof value.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09354.main) := by
  exact ngeClosedDisproof
