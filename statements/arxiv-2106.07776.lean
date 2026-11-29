import Mathlib

/-!
Author: Ian Xiao (Alphabeta-Math).
Codex was used for ideation and Lean formalization. The companion proof uses
machinery developed by the author in Bimodule String Diagrams and the
Generalized Mackey Decomposition:
https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean
The author takes full responsibility for correctness.
-/

/-! Independent Mathlib-only model for the complex one-step question in
Im–Oguz, arXiv:2106.07776v2, §4.3, p.17. The actual generated subalgebra is
used; the printed spanning and tensor-product assertions are not assumed.
The arbitrary-commutative-ring kernel/regularity theorem is Xiao's extension,
not a statement attributed to Im–Oguz. -/
namespace OMA.S_arxiv_2106_07776

noncomputable section
open scoped BigOperators

abbrev C₂ := Multiplicative (ZMod 2)
abbrev Tower := IteratedWreathProduct C₂
abbrev W (H : Type*) [Group H] := RegularWreathProduct H C₂

/-- Coordinates `(p,q;ε)` with the first branch at the identity of C₂. -/
def coord {H : Type*} [Group H] (p q : H) (ε : ZMod 2) : W H :=
  ⟨fun k => if k = 1 then p else q, Multiplicative.ofAdd ε⟩

def left {H : Type*} [Group H] (h : H) : W H := coord h 1 0
def right {H : Type*} [Group H] (h : H) : W H := coord 1 h 0
def swap {H : Type*} [Group H] : W H := coord 1 1 1

def rightHom {H : Type*} [Group H] : H →* W H where
  toFun := right
  map_one' := by ext q <;> simp [right, coord]
  map_mul' := by
    intro a b
    ext q <;> simp [right, coord, RegularWreathProduct.mul_left]
    split <;> simp_all

def beta {H : Type*} [Group H] :
    MonoidAlgebra ℂ H →ₐ[ℂ] MonoidAlgebra ℂ (W H) :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ rightHom

def z {H : Type*} [Group H] [Fintype H] : MonoidAlgebra ℂ (W H) :=
  ∑ x : H, MonoidAlgebra.single (coord x x⁻¹ 1) 1

def omega {H : Type*} [Group H] [Fintype H] : MonoidAlgebra ℂ H :=
  ∑ u : H, ∑ v : H, MonoidAlgebra.single (v⁻¹ * u⁻¹ * v * u) 1

def D {H : Type*} [Group H] [Fintype H] : Subalgebra ℂ (MonoidAlgebra ℂ (W H)) :=
  Algebra.adjoin ℂ (Set.range (beta (H := H)) ∪ {z (H := H)})

/-- Standard recursive generators: old generators on the left and the new root swap. -/
def generators : (n : ℕ) → Set (Tower n) :=
  Nat.rec ∅ (fun _ old => Set.image left old ∪ {swap})

/-- Distinct first-branch conjugacy orbit, so no stabilizer normalization occurs. -/
def sourceSum {H : Type*} [Group H] [Fintype H] : MonoidAlgebra ℂ (W H) := by
  classical
  exact ∑ g ∈ Finset.univ.image (fun h : H => left h * swap * (left h)⁻¹),
    MonoidAlgebra.single g 1

def sourceD (n : ℕ) [Fintype (Tower n)] :
    Subalgebra ℂ (MonoidAlgebra ℂ (W (Tower n))) :=
  Algebra.adjoin ℂ
    (Set.image (fun h => MonoidAlgebra.single (right h) 1) (generators n) ∪
      {sourceSum (H := Tower n)})

end
end OMA.S_arxiv_2106_07776

namespace OMA.S_arxiv_2106_07776
noncomputable section

/-- The separately handled trivial starting group of the tower. This boundary
is recorded for the construction's completeness, separately from the n≥1 cubic. -/
def Boundary : Prop :=
  let H := Tower 0
  letI : Fintype H := Fintype.ofFinite H
  let B := MonoidAlgebra ℂ (W H)
  let Z : B := z
  let 𝒟 : Subalgebra ℂ B := D
  let I : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X ^ 2 - 1}
  Z ^ 2 = 1 ∧ 𝒟 = ⊤ ∧ Module.finrank ℂ 𝒟 = 2 ∧
  (∃ b : Module.Basis (Fin 2) ℂ 𝒟, (b 0 : B) = 1 ∧ (b 1 : B) = Z) ∧
  ∃ q : (Polynomial ℂ ⧸ I) ≃ₐ[ℂ] 𝒟,
    (q (Ideal.Quotient.mk I Polynomial.X) : B) = Z

end
end OMA.S_arxiv_2106_07776

namespace OMA.S_arxiv_2106_07776
noncomputable section

/-- The complex one-step generator relations and powers, answering the question
in Im–Oguz §4.3, p.17 for the actual generated algebra, for n ≥ 1.
Complex spectral aspects overlap classical wreath-product Jucys–Murphy theory.
The arbitrary-ring extension is not part of this source-scoped statement.
At n = 0 the appropriate relation is quadratic, T²−1, rather than this cubic. -/
theorem main : (∀ n : ℕ, 1 ≤ n →
    let H := Tower n
    letI : Fintype H := Fintype.ofFinite H
    let A := MonoidAlgebra ℂ H
    let B := MonoidAlgebra ℂ (W H)
    let β : A →ₐ[ℂ] B := beta
    let Z : B := z
    let Ω : A := omega
    let 𝒟 : Subalgebra ℂ B := D
    let P := Polynomial A
    let T : P := Polynomial.X
    let C : A →+* P := Polynomial.C
    let f : P := T ^ 3 - C Ω * T
    let I : TwoSidedIdeal P := TwoSidedIdeal.span {f}
    let Q := I.ringCon.Quotient
    let mk : P →+* Q := I.ringCon.mk'
    sourceSum (H := H) = Z ∧ sourceD n = 𝒟 ∧
    Z ∈ Subring.center B ∧ Ω ∈ Subring.center A ∧
    Z ^ 3 = β Ω * Z ∧
    (∀ j : ℕ, Z ^ (2 * j + 1) = (β Ω) ^ j * Z ∧
      Z ^ (2 * j + 2) = (β Ω) ^ j * Z ^ 2) ∧
    Module.finrank ℂ 𝒟 = 3 * Fintype.card H ∧
    ∃ hcomm : ∀ a : A, Commute (β a) Z,
      let E : P →+* B := Polynomial.eval₂RingHom' β.toRingHom Z hcomm
      TwoSidedIdeal.ker E = I ∧
      (∀ q : Q, ∃! abc : A × A × A,
        mk (C abc.1 + T * C abc.2.1 + T ^ 2 * C abc.2.2) = q) ∧
      ∃ e : Q ≃+* 𝒟, ∀ p : P, (e (mk p) : B) = E p) ∧ Boundary := by
  sorry

end
end OMA.S_arxiv_2106_07776
