import OMAStatements.S_arxiv_2403_09103
import Mathlib

/- COMPLETE SOURCE DRAFT. Actual checker-version elaboration remains obligatory. -/

/- Transparent reuse of the exact public permitted data and source quotient. -/
noncomputable abbrev SymmetricInvolutiveFrobeniusData :=
  @OMA.S_arxiv_2403_09103.SymmetricInvolutiveFrobeniusData

noncomputable abbrev AffineFrobeniusBrauerPresentation :=
  @OMA.S_arxiv_2403_09103.AffineFrobeniusBrauerPresentation

/- Actual native proof support: ComplexS3GroupAlgebraData; prepared source SHA256 ae5befe23589285c77701706ae5e29310d49adfd4ec92bd6885520a825cb6068 -/
-- Manuscript §3, equation (5). The Fin 3 indices 0, 1, 2 encode the
-- labels 1, 2, 3. Permutation multiplication composes right to left,
-- so the product of the first two swaps is the stated 3-cycle.
-- The standard basis indexes the group terms. Evaluation of its coefficient
-- function at the group identity gives the trace. The coefficient formula
-- for inversion follows from Finsupp.equivMapDomain_apply, since inversion
-- is its own inverse. The reindexing is complex-linear.
-- The ZMod 2 grading puts the entire algebra in degree zero.
--
-- Literature defect used by the manuscript (Samchuck-Schnarch,
-- arXiv:2403.09103v2, Definition 4.3, p. 20 and Conjecture 4.4, p. 21).
-- The selected plus-eigenbasis element a = (12) - (23) is a commutator.
-- Token-slide cyclicity kills its bubble, giving a zero member of the
-- printed proposed basis. The manuscript uses an admissible undotted
-- bubble. The diagrammatic argument and basis refutation belong to the
-- later endpoints. A corrected cocenter-based basis claim remains open.

set_option maxHeartbeats 2000000 in
noncomputable def ComplexS3GroupAlgebraData : (
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥}
) :=
(let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let t : G := Equiv.swap 0 1
let u : G := Equiv.swap 1 2
let v : G := Equiv.swap 0 2
let h : G := t * u
let basis : Module.Basis G Complex A := MonoidAlgebra.basis G Complex
let a : A := basis t - basis u
let τ : A →ₗ[Complex] Complex :=
  (Finsupp.lapply (R := Complex) (1 : G)).comp
    (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap
let star : A ≃ₗ[Complex] A :=
  MonoidAlgebra.mapDomainLinearEquiv Complex Complex (Equiv.inv G)
let grading : ZMod 2 → Submodule Complex A := fun degree =>
  if degree = 0 then ⊤ else ⊥
⟨(t, u, v, h), basis,
  ⟨a, show a = basis t - basis u from rfl⟩,
  ⟨τ, show ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G) from fun _ => rfl⟩,
  ⟨star, show ∀ (z : A) (g : G),
    MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹ from
      fun z g => Finsupp.equivMapDomain_apply (Equiv.inv G) (MonoidAlgebra.coeff z) g⟩,
  ⟨grading, show grading 0 = ⊤ ∧ grading 1 = ⊥ from by
    constructor
    · exact if_pos rfl
    · exact if_neg (by decide)⟩⟩)

/- Actual native proof support: FiniteGroupAlgebraIdentityTrace; prepared source SHA256 0f29f492b2554d169983d56527ed3a9e76b3769390695bf6316d2326ad009a3b -/
set_option maxHeartbeats 2000000 in
theorem FiniteGroupAlgebraIdentityTrace : (
∀ (k : Type*) (G : Type*) [Field k] [Group G] [Finite G],
  let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
    LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
      (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
  let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
    LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
  Module.Finite k (MonoidAlgebra k G) ∧
    (∀ x y z : MonoidAlgebra k G, pairing (x * y) z = pairing x (y * z)) ∧
    LinearMap.BilinForm.IsSymm pairing ∧
    LinearMap.BilinForm.Nondegenerate pairing
) :=
(by
  intro k G _ _ _ trace pairing
  have pairing_apply (x y : MonoidAlgebra k G) :
      pairing x y = (x * y).coeff (1 : G) := rfl
  -- In Alphabeta Math step 3.1, the finite group basis supplies module finiteness.
  -- The remaining fields establish the three Frobenius form properties.
  refine ⟨Module.Finite.of_basis (MonoidAlgebra.basis G k), ?_, ?_, ?_⟩
  · -- In step 2.1, both pairings read the identity coefficient
    -- of the same triple product. The given form is bilinear by construction.
    intro x y z
    rw [pairing_apply, pairing_apply, mul_assoc]
  · -- For symmetry in step 2.1, expand the basis argument at the identity coefficient.
    -- Index both sums by the support of x and match the inverse-indexed terms.
    refine ⟨fun x y => ?_⟩
    rw [pairing_apply, pairing_apply, MonoidAlgebra.coeff_mul_apply_left,
      MonoidAlgebra.coeff_mul_apply_right]
    simp only [mul_one, one_mul]
    apply congrArg (fun f : G → k → k => x.coeff.sum f)
    funext g a
    exact mul_comm a (y.coeff g⁻¹)
  · -- For step 1.1, testing against each inverse basis vector reads off one
    -- coordinate, implementing the inverse permutation matrix without forming it.
    constructor
    · intro x hx
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      change x.coeff g = 0
      have h := hx (MonoidAlgebra.single g⁻¹ 1)
      rw [pairing_apply] at h
      simpa only [MonoidAlgebra.coeff_mul_single_apply, one_mul, inv_inv, mul_one] using h
    · intro y hy
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      change y.coeff g = 0
      have h := hy (MonoidAlgebra.single g⁻¹ 1)
      rw [pairing_apply] at h
      simpa only [MonoidAlgebra.coeff_single_mul_apply, mul_one, inv_inv, one_mul] using h)

/- Actual native proof support: GroupBasisTraceDuality; prepared source SHA256 20904dbe57df0da746023eb91bf3cb889f47c09d2814bcd04585931120da3ae0 -/
set_option maxHeartbeats 2000000 in
theorem GroupBasisTraceDuality : (
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let basis : Module.Basis G Complex A := ComplexS3GroupAlgebraData.2.1
let trace : LinearMap (RingHom.id Complex) A Complex :=
  ComplexS3GroupAlgebraData.2.2.2.1.1
let pairing : LinearMap.BilinForm Complex A :=
  LinearMap.compr₂ (LinearMap.mul Complex A) trace
(∀ x y z : A, (x * y) * z = x * (y * z)) ∧
  (∀ x : A, 1 * x = x ∧ x * 1 = x) ∧
  Module.finrank Complex A = 6 ∧
  (∀ g k : G, trace (basis g⁻¹ * basis k) = (if g = k then 1 else 0)) ∧
  LinearMap.BilinForm.Nondegenerate pairing ∧
  (∀ (z : A) (g : G), MonoidAlgebra.coeff z g ≠ 0 →
    trace (z * basis g⁻¹) = MonoidAlgebra.coeff z g ∧
    trace (z * basis g⁻¹) ≠ 0)
) :=
(by
  -- Literature scope: Samchuck–Schnarch, arXiv:2403.09103v2,
  -- Definition 4.3 (p. 20) and Conjecture 4.4 (p. 21) admit a zero
  -- proposed basis member. The token label (12) - (23) is a commutator,
  -- and internal closure cyclicity kills its admissible undotted bubble
  -- in the manuscript. The diagrammatic refutation is a later endpoint.
  intro G A basis trace pairing
  have basis_single (g : G) : basis g = MonoidAlgebra.single g 1 :=
    MonoidAlgebra.basis_apply Complex g
  have trace_coeff (z : A) : trace z = MonoidAlgebra.coeff z (1 : G) :=
    ComplexS3GroupAlgebraData.2.2.2.1.2 z
  -- Proposition 3.1, step 1. The group algebra laws are the installed ring laws.
  refine ⟨mul_assoc, fun x => ⟨one_mul x, mul_one x⟩, ?_, ?_, ?_, ?_⟩
  · -- The standard basis has one element for each permutation of three labels.
    rw [Module.finrank_eq_card_basis basis]
    change Fintype.card (Equiv.Perm (Fin 3)) = 6
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  · -- Alphabeta Math step 1.1 with labels g⁻¹ and k. The inverse basis
    -- vector is on the left, as in the manuscript's dual-basis equation.
    intro g k
    rw [trace_coeff, basis_single, basis_single, MonoidAlgebra.single_mul_single,
      one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [inv_mul_eq_one]
  · -- Specialize the checked finite-group pairing theorem. Its trace is
    -- definitionally the concrete trace. The supplier tests inverse basis
    -- coordinates on both sides, implementing the permutation matrix argument.
    exact (FiniteGroupAlgebraIdentityTrace Complex (Equiv.Perm (Fin 3))).2.2.2
  · -- The final sentence of step 1 tests an arbitrary element against the
    -- inverse basis vector on the right and uses the given nonzero coefficient.
    intro z g h
    have hcoeff : trace (z * basis g⁻¹) = MonoidAlgebra.coeff z g := by
      rw [trace_coeff, basis_single, MonoidAlgebra.coeff_mul_single_apply,
        one_mul, inv_inv, mul_one]
    exact ⟨hcoeff, hcoeff.symm ▸ h⟩)

/- Actual native proof support: InversionEigenspaceDescription; prepared source SHA256 42b9a474267cbd1bf38724f9de460a99c30d0ba55b698be02308dc05f3eb6edd -/
-- Ian Xiao, Proposition 3.1, step 3, through the two span equalities.
-- The finite bijection checks the six named permutations by kernel reduction.
-- Basis.sum_repr and Fintype.sum_equiv express the coefficient expansion.
-- The reverse inclusions check the generators directly. The negative
-- coefficient equation is solved by dividing by 2 over Complex.
--
-- Reuse S3Eigenspaces.inversion_eigenspaces from the checked prototype at
-- b79466287cd5dae6cd03293ff11aa8d2b8848d19. Its checked wrapper binds the
-- reviewed endpoint to the accepted data value. Here the support refers to
-- the imported project definition of ComplexS3GroupAlgebraData.
--
-- Samchuck-Schnarch, arXiv:2403.09103v2, Definition 4.3 (p. 20) and
-- Conjecture 4.4 (p. 21): the chosen positive eigenlabel (12) - (23) is a
-- commutator. The manuscript's token-slide identity makes its admissible
-- undotted bubble zero, yielding a zero member of the proposed D(1,1)
-- basis. That refutation belongs to the later diagrammatic endpoints.

/- Support snippet for the native endpoint author. Requires the exact accepted
ComplexS3GroupAlgebraData declaration and the imports listed in S3Eigenspaces.lean.
This is external support only; adoption/review/proof credit belongs to the native
workflow. The source below is extracted verbatim from the compiled helper.
-/
namespace S3Eigenspaces

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000 in
abbrev G := Equiv.Perm (Fin 3)
set_option maxHeartbeats 2000000 in
abbrev A := MonoidAlgebra Complex G
set_option maxHeartbeats 2000000 in
abbrev data := _root_.ComplexS3GroupAlgebraData
set_option maxHeartbeats 2000000 in
abbrev t : G := data.1.1
set_option maxHeartbeats 2000000 in
abbrev u : G := data.1.2.1
set_option maxHeartbeats 2000000 in
abbrev v : G := data.1.2.2.1
set_option maxHeartbeats 2000000 in
abbrev h : G := data.1.2.2.2
set_option maxHeartbeats 2000000 in
abbrev basis : Module.Basis G Complex A := data.2.1
set_option maxHeartbeats 2000000 in
abbrev star : A →ₗ[Complex] A := data.2.2.2.2.1.1.toLinearMap
set_option maxHeartbeats 2000000 in
abbrev coeff (z : A) (g : G) : Complex := MonoidAlgebra.coeff z g

set_option maxHeartbeats 2000000 in
theorem star_coeff (z : A) (g : G) : coeff (star z) g = coeff z g⁻¹ :=
  data.2.2.2.2.1.2 z g

set_option maxHeartbeats 2000000 in
theorem basis_coeff (g k : G) : coeff (basis g) k = if g = k then 1 else 0 := by
  change (Finsupp.single g (1 : Complex)) k = _
  exact Finsupp.single_apply

set_option maxHeartbeats 2000000 in
theorem coefficient_neg (z : A) (g : G) : coeff (-z) g = -coeff z g := rfl

set_option maxHeartbeats 2000000 in
private theorem inv_t : t⁻¹ = t := by decide
set_option maxHeartbeats 2000000 in
private theorem inv_u : u⁻¹ = u := by decide
set_option maxHeartbeats 2000000 in
private theorem inv_v : v⁻¹ = v := by decide

-- English Proposition 3.1 step 3: the only inversion orbit of size two
-- is {h,h^-1}. This finite check is kernel reduction, not native_decide.
set_option maxHeartbeats 2000000 in
def enumerate : Fin 6 → G := ![1, t, u, v, h, h⁻¹]
set_option maxHeartbeats 2000000 in
private theorem enumerate_bijective : Function.Bijective enumerate := by decide
set_option maxHeartbeats 2000000 in
noncomputable def enumerateEquiv : Fin 6 ≃ G := Equiv.ofBijective enumerate enumerate_bijective

-- Compare actual group-algebra coefficients, retaining complex-linearity.
set_option maxHeartbeats 2000000 in
theorem star_basis (g : G) : star (basis g) = basis g⁻¹ := by
  ext k
  change coeff (star (basis g)) k = coeff (basis g⁻¹) k
  calc
    coeff (star (basis g)) k = coeff (basis g) k⁻¹ := star_coeff _ _
    _ = (if g = k⁻¹ then 1 else 0) := basis_coeff _ _
    _ = (if g⁻¹ = k then 1 else 0) := by simp only [inv_eq_iff_eq_inv]
    _ = coeff (basis g⁻¹) k := (basis_coeff _ _).symm

set_option maxHeartbeats 2000000 in
theorem coefficient_expansion (z : A) :
    z = coeff z 1 • basis 1 + coeff z t • basis t + coeff z u • basis u +
      coeff z v • basis v + coeff z h • basis h + coeff z h⁻¹ • basis h⁻¹ := by
  have hb : (∑ g : G, coeff z g • basis g) = z := basis.sum_repr z
  have he : (∑ i : Fin 6, coeff z (enumerate i) • basis (enumerate i)) =
      ∑ g : G, coeff z g • basis g :=
    Fintype.sum_equiv enumerateEquiv _ _ (fun _ => rfl)
  calc
    z = ∑ g : G, coeff z g • basis g := hb.symm
    _ = ∑ i : Fin 6, coeff z (enumerate i) • basis (enumerate i) := he.symm
    _ = _ := by simp [Fin.sum_univ_succ, enumerate, add_assoc]

-- A vector fixed by inversion has equal coefficients on the two-cycle.
set_option maxHeartbeats 2000000 in
theorem fixed_pair {z : A} (hz : star z = z) : coeff z h⁻¹ = coeff z h := by
  simpa only [star_coeff] using congrArg (fun b => coeff b h) hz

-- A negative eigenvector has zero coefficient at every fixed permutation.
set_option maxHeartbeats 2000000 in
theorem neg_fixed_zero {z : A} (hz : star z = -z) {g : G} (hg : g⁻¹ = g) :
    coeff z g = 0 := by
  have hc := congrArg (fun b => coeff b g) hz
  simp only [star_coeff, hg, coefficient_neg] at hc
  linear_combination hc / 2

set_option maxHeartbeats 2000000 in
theorem neg_pair {z : A} (hz : star z = -z) : coeff z h⁻¹ = -coeff z h := by
  simpa only [star_coeff, coefficient_neg] using
    congrArg (fun b => coeff b h) hz

-- These identities are the coordinate reconstruction in the English proof.
set_option maxHeartbeats 2000000 in
theorem fixed_expansion {z : A} (hz : star z = z) :
    z = coeff z 1 • basis 1 + coeff z t • basis t + coeff z u • basis u +
      coeff z v • basis v + coeff z h • (basis h + basis h⁻¹) := by
  have he := coefficient_expansion z
  rw [fixed_pair hz] at he
  simpa only [smul_add, add_assoc] using he

set_option maxHeartbeats 2000000 in
theorem neg_expansion {z : A} (hz : star z = -z) :
    z = coeff z h • (basis h - basis h⁻¹) := by
  have he := coefficient_expansion z
  rw [neg_fixed_zero hz (inv_one : (1 : G)⁻¹ = 1), neg_fixed_zero hz inv_t,
    neg_fixed_zero hz inv_u, neg_fixed_zero hz inv_v, neg_pair hz] at he
  simpa only [zero_smul, zero_add, neg_smul, smul_sub, smul_neg, smul_add, sub_eq_add_neg] using he

set_option maxHeartbeats 2000000 in
theorem inversion_eigenspaces :
    Module.End.eigenspace star (1 : Complex) =
      Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis h⁻¹} ∧
    Module.End.eigenspace star (-1 : Complex) =
      Submodule.span Complex {basis h - basis h⁻¹} := by
  classical
  constructor
  · apply le_antisymm
    · intro z hz
      have hfix : star z = z := by
        simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hz
      rw [fixed_expansion hfix]
      apply add_mem
      · apply add_mem
        · apply add_mem
          · apply add_mem
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply Module.End.mem_eigenspace_iff.mpr
        simp only [one_smul, map_add, star_basis, inv_one, inv_t, inv_u, inv_v,
          inv_inv, add_comm]
  · apply le_antisymm
    · intro z hz
      have hneg : star z = -z := by
        simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp hz
      rw [neg_expansion hneg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst z
      apply Module.End.mem_eigenspace_iff.mpr
      simp only [neg_one_smul, map_sub, star_basis, inv_inv]
      abel

end
end S3Eigenspaces

set_option maxHeartbeats 2000000 in
theorem InversionEigenspaceDescription : (
let data := _root_.ComplexS3GroupAlgebraData
let t := data.1.1
let u := data.1.2.1
let v := data.1.2.2.1
let h := data.1.2.2.2
let basis := data.2.1
let star := LinearEquiv.toLinearMap data.2.2.2.2.1.1
Module.End.eigenspace star (1 : Complex) =
  Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis (h⁻¹)} ∧
Module.End.eigenspace star (-1 : Complex) =
  Submodule.span Complex {basis h - basis (h⁻¹)}
) :=
(by
  exact S3Eigenspaces.inversion_eigenspaces)

/- Actual native proof support: AllAlgebraAndBasisHypotheses; prepared source SHA256 5962a76d8cf3fdd6d36f00698f08578bdfd2443b6af6d93b8c8f2f66e80b2121 -/
namespace S3AlgebraBasis

open scoped BigOperators
open S3Eigenspaces

noncomputable section

set_option maxHeartbeats 2000000 in
private abbrev trace : A →ₗ[Complex] Complex := data.2.2.2.1.1
set_option maxHeartbeats 2000000 in
private abbrev grading : ZMod 2 → Submodule Complex A := data.2.2.2.2.2.1
set_option maxHeartbeats 2000000 in
private abbrev a : A := data.2.2.1.1
set_option maxHeartbeats 2000000 in
private abbrev Eplus := Module.End.eigenspace star (1 : Complex)
set_option maxHeartbeats 2000000 in
private abbrev Eminus := Module.End.eigenspace star (-1 : Complex)

set_option maxHeartbeats 2000000 in
private theorem a_eq : a = basis t - basis u := data.2.2.1.2

set_option maxHeartbeats 2000000 in
private theorem grade_cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

set_option maxHeartbeats 2000000 in
private theorem grading_zero : grading 0 = ⊤ := data.2.2.2.2.2.2.1
set_option maxHeartbeats 2000000 in
private theorem grading_one : grading 1 = ⊥ := data.2.2.2.2.2.2.2

set_option maxHeartbeats 2000000 in
private theorem even_mem (z : A) : z ∈ grading 0 := by
  rw [grading_zero]
  exact Submodule.mem_top

set_option maxHeartbeats 2000000 in
private theorem odd_zero {z : A} (hz : z ∈ grading 1) : z = 0 := by
  rwa [grading_one, Submodule.mem_bot] at hz

set_option maxHeartbeats 2000000 in
private theorem gradedAlgebra : SetLike.GradedMonoid grading where
  one_mem := even_mem 1
  mul_mem {i j b c} hb hc := by
    rcases grade_cases i with rfl | rfl
    · rcases grade_cases j with rfl | rfl
      · rw [zero_add]
        exact even_mem _
      · rw [odd_zero hc, mul_zero]
        exact Submodule.zero_mem _
    · rw [odd_zero hb, zero_mul]
      exact Submodule.zero_mem _

set_option maxHeartbeats 2000000 in
private theorem gradingInternal : DirectSum.IsInternal grading := by
  have covers : (Set.univ : Set (ZMod 2)) = {0, 1} := by
    ext i
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    exact grade_cases i
  apply (DirectSum.isInternal_submodule_iff_isCompl grading (by decide) covers).mpr
  rw [grading_zero, grading_one]
  exact isCompl_top_bot

set_option maxHeartbeats 2000000 in
private theorem basis_mul (g k : G) : basis g * basis k = basis (g * k) := by
  change MonoidAlgebra.single g (1 : Complex) * MonoidAlgebra.single k 1 =
    MonoidAlgebra.single (g * k) 1
  rw [MonoidAlgebra.single_mul_single, one_mul]

-- Proposition 3.1, step 2. Extend the inverse-product rule from pairs of
-- basis vectors by applying basis extensionality in each linear argument.
set_option maxHeartbeats 2000000 in
private theorem star_mul (b c : A) : star (b * c) = star c * star b := by
  let lhs := (LinearMap.mul Complex A).compr₂ star
  let rhs := (LinearMap.mul Complex A).flip.compl₁₂ star star
  have eq_maps : lhs = rhs := by
    apply basis.ext
    intro g
    apply basis.ext
    intro k
    change star (basis g * basis k) = star (basis k) * star (basis g)
    simp only [basis_mul, star_basis, mul_inv_rev]
  exact LinearMap.congr_fun (LinearMap.congr_fun eq_maps b) c

set_option maxHeartbeats 2000000 in
theorem permitted :
    ∃ frobenius : SymmetricInvolutiveFrobeniusData Complex A,
      frobenius.1 = grading ∧ frobenius.2.1 = trace ∧ frobenius.2.2.1 = star := by
  -- Steps 1 and 2 use the registered finite group pairing and the
  -- concrete inverse trace-duality result with the very same trace.
  have finiteTrace := FiniteGroupAlgebraIdentityTrace Complex G
  have nondegenerate :
      LinearMap.Nondegenerate ((LinearMap.mul Complex A).compr₂ trace) :=
    GroupBasisTraceDuality.2.2.2.2.1
  have trace_swap (b c : A) : trace (b * c) = trace (c * b) :=
    finiteTrace.2.2.1.eq b c
  have trace_coeff (z : A) : trace z = coeff z 1 := data.2.2.2.1.2 z
  have star_involutive : Function.Involutive (fun z : A => star z) := by
    intro z
    ext g
    change coeff (star (star z)) g = coeff z g
    rw [star_coeff, star_coeff, inv_inv]
  have star_trace (z : A) : trace (star z) = trace z := by
    simp only [trace_coeff, star_coeff, inv_one]
  refine ⟨⟨grading, trace, ⟨star, two_ne_zero, finiteTrace.1, gradingInternal, gradedAlgebra,
    ?_, nondegenerate, ?_, ?_, star_involutive, ?_, star_trace⟩⟩, rfl, rfl, rfl⟩
  · intro z hz
    rw [odd_zero hz, map_zero]
  · intro i j b c hb hc
    rcases grade_cases i with rfl | rfl <;> rcases grade_cases j with rfl | rfl
    · simpa using trace_swap b c
    · simp [odd_zero hc]
    · simp [odd_zero hb]
    · simp [odd_zero hb]
  · intro i z hz
    rcases grade_cases i with rfl | rfl
    · exact even_mem _
    · rw [odd_zero hz, map_zero]
      exact Submodule.zero_mem _
  · intro i j b c hb hc
    rcases grade_cases i with rfl | rfl <;> rcases grade_cases j with rfl | rfl
    · simpa using star_mul b c
    · simp [odd_zero hc]
    · simp [odd_zero hb]
    · simp [odd_zero hb]

-- The two identities below state that the displayed coordinates are inverse
-- to reconstruction and read the Kronecker delta on each selected label.
set_option maxHeartbeats 2000000 in
private theorem basisOfCoordinates {ι M : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module Complex M] (labels : ι → M)
    (read : M →ₗ[Complex] (ι → Complex))
    (reconstructs : ∀ z, (∑ i, read z i • labels i) = z)
    (delta : ∀ i, read (labels i) = Pi.single i 1) :
    ∃ b : Module.Basis ι Complex M, (b : ι → M) = labels := by
  let reconstruct (c : ι → Complex) : M := ∑ i, c i • labels i
  have left : Function.LeftInverse reconstruct read := reconstructs
  have right : Function.RightInverse reconstruct read := by
    intro c
    ext j
    change read (∑ i, c i • labels i) j = c j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, delta, Pi.single_apply]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro i hij
      rw [if_neg (Ne.symm hij), smul_zero]
  let coordinates := LinearEquiv.ofBijective read ⟨left.injective, right.surjective⟩
  refine ⟨Module.Basis.ofEquivFun coordinates, ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  funext i
  apply coordinates.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (delta i).symm

set_option maxHeartbeats 2000000 in
private def coefficient (g : G) : A →ₗ[Complex] Complex :=
  (Finsupp.lapply (R := Complex) g).comp (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap

set_option maxHeartbeats 2000000 in
private theorem coefficient_apply (g : G) (z : A) : coefficient g z = coeff z g := rfl

set_option maxHeartbeats 2000000 in
private def plusLabels : Fin 5 → A := ![basis 1, basis u, basis v, a, basis h + basis h⁻¹]
set_option maxHeartbeats 2000000 in
private def minusLabels : Fin 1 → A := ![basis h - basis h⁻¹]

set_option maxHeartbeats 2000000 in
private theorem plusLabels_mem (i : Fin 5) : plusLabels i ∈ Eplus := by
  -- Use the already checked span for the unchanged generators. For a,
  -- use the difference of the two generating transpositions.
  have hspan : Eplus =
      Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis h⁻¹} :=
    InversionEigenspaceDescription.1
  have ht : basis t ∈ Eplus := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  have hu : basis u ∈ Eplus := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  rw [hspan]
  fin_cases i
  · exact Submodule.subset_span (by simp [plusLabels])
  · exact Submodule.subset_span (by simp [plusLabels])
  · exact Submodule.subset_span (by simp [plusLabels])
  · rw [← hspan]
    change a ∈ Eplus
    rw [a_eq]
    exact sub_mem ht hu
  · exact Submodule.subset_span (by simp [plusLabels])

set_option maxHeartbeats 2000000 in
private theorem minusLabels_mem (i : Fin 1) : minusLabels i ∈ Eminus := by
  have hspan : Eminus = Submodule.span Complex {basis h - basis h⁻¹} :=
    InversionEigenspaceDescription.2
  rw [hspan]
  fin_cases i
  exact Submodule.subset_span (by simp [minusLabels])

set_option maxHeartbeats 2000000 in
private def plusVectors (i : Fin 5) : Eplus := ⟨plusLabels i, plusLabels_mem i⟩
set_option maxHeartbeats 2000000 in
private def minusVectors (i : Fin 1) : Eminus := ⟨minusLabels i, minusLabels_mem i⟩

set_option maxHeartbeats 2000000 in
private def plusRead : Eplus →ₗ[Complex] (Fin 5 → Complex) :=
  LinearMap.pi fun i =>
    (![coefficient 1, coefficient u + coefficient t, coefficient v, coefficient t,
      coefficient h] i).comp Eplus.subtype

set_option maxHeartbeats 2000000 in
private def minusRead : Eminus →ₗ[Complex] (Fin 1 → Complex) :=
  LinearMap.pi fun _ => (coefficient h).comp Eminus.subtype

set_option maxHeartbeats 2000000 in
private theorem plusRead_apply (z : Eplus) (i : Fin 5) :
    plusRead z i = ![coeff z 1, coeff z u + coeff z t, coeff z v, coeff z t, coeff z h] i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
private theorem minusRead_apply (z : Eminus) (i : Fin 1) : minusRead z i = coeff z h := rfl

set_option maxHeartbeats 2000000 in
private theorem coeff_add (b c : A) (g : G) : coeff (b + c) g = coeff b g + coeff c g :=
  (coefficient g).map_add b c

set_option maxHeartbeats 2000000 in
private theorem coeff_sub (b c : A) (g : G) : coeff (b - c) g = coeff b g - coeff c g :=
  (coefficient g).map_sub b c

set_option maxHeartbeats 2000000 in
private theorem regroup (b₁ bₜ bᵤ bᵥ bₕ : A) (c₁ cₜ cᵤ cᵥ cₕ : Complex) :
    c₁ • b₁ + ((cᵤ + cₜ) • bᵤ + (cᵥ • bᵥ + (cₜ • (bₜ - bᵤ) + cₕ • bₕ))) =
      c₁ • b₁ + cₜ • bₜ + cᵤ • bᵤ + cᵥ • bᵥ + cₕ • bₕ := by
  rw [add_smul, smul_sub]
  abel

set_option maxHeartbeats 2000000 in
private theorem plus_reconstructs (z : Eplus) :
    (∑ i, plusRead z i • plusVectors i) = z := by
  apply Subtype.ext
  have fixed : star (z : A) = (z : A) := by
    simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp z.property
  have expansion := fixed_expansion fixed
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Submodule.coe_add, Submodule.coe_smul, plusRead_apply]
  change coeff z 1 • basis 1 + ((coeff z u + coeff z t) • basis u +
    (coeff z v • basis v + (coeff z t • a + coeff z h • (basis h + basis h⁻¹)))) = ↑z
  -- Coordinates implement the manuscript's t = a + u change of basis.
  rw [a_eq]
  exact (regroup _ _ _ _ _ _ _ _ _ _).trans expansion.symm

set_option maxHeartbeats 2000000 in
private theorem minus_reconstructs (z : Eminus) :
    (∑ i, minusRead z i • minusVectors i) = z := by
  apply Subtype.ext
  have negated : star (z : A) = -(z : A) := by
    simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp z.property
  rw [Fin.sum_univ_one, minusRead_apply, Submodule.coe_smul]
  exact (neg_expansion negated).symm

-- In the checked enumeration the six labels are distinct by injectivity.
-- Thus the finite coordinate matrix reduces to Kronecker deltas on Fin 6.
set_option maxHeartbeats 2000000 in
private theorem enumerated_coeff (i j : Fin 6) :
    coeff (basis (enumerate i)) (enumerate j) = if i = j then 1 else 0 := by
  have label_eq : enumerate i = enumerate j ↔ i = j :=
    enumerateEquiv.injective.eq_iff
  simp only [basis_coeff, label_eq]

set_option maxHeartbeats 2000000 in
private theorem plus_delta (i : Fin 5) : plusRead (plusVectors i) = Pi.single i 1 := by
  funext j
  rw [plusRead_apply, Pi.single_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [plusVectors, plusLabels, a_eq, show h⁻¹ = enumerate 5 from rfl] <;>
    simp +decide [coeff_add, coeff_sub, enumerated_coeff, show (1 : G) = enumerate 0 from rfl,
      show t = enumerate 1 from rfl, show u = enumerate 2 from rfl, show v = enumerate 3 from rfl,
      show h = enumerate 4 from rfl]

set_option maxHeartbeats 2000000 in
private theorem minus_delta (i : Fin 1) : minusRead (minusVectors i) = Pi.single i 1 := by
  funext j
  rw [minusRead_apply, Pi.single_apply]
  fin_cases i
  fin_cases j
  simp only [minusVectors, minusLabels, show h⁻¹ = enumerate 5 from rfl]
  simp +decide [coeff_sub, enumerated_coeff, show h = enumerate 4 from rfl]

set_option maxHeartbeats 2000000 in
theorem eigenbases :
    ∃ (positive : Module.Basis (Fin 5) Complex Eplus)
      (negative : Module.Basis (Fin 1) Complex Eminus),
      Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
      Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
      (∀ i, (positive i : A) ∈ grading 0) ∧
      (∀ i, (negative i : A) ∈ grading 0) := by
  -- Step 3. Construct bases of the full eigenspace subtypes from the two
  -- coordinate inverses, with the selected order for the labels in (6).
  obtain ⟨positive, hpos⟩ := basisOfCoordinates plusVectors plusRead plus_reconstructs plus_delta
  obtain ⟨negative, hneg⟩ := basisOfCoordinates minusVectors minusRead minus_reconstructs minus_delta
  refine ⟨positive, negative, ?_, ?_, fun _ => even_mem _, fun _ => even_mem _⟩
  · change Set.range (fun i => (((positive : Fin 5 → Eplus) i) : A)) = _
    rw [hpos]
    change Set.range plusLabels = _
    simp only [plusLabels, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  · change Set.range (fun i => (((negative : Fin 1 → Eminus) i) : A)) = _
    rw [hneg]
    change Set.range minusLabels = _
    simp only [minusLabels, Matrix.range_cons, Matrix.range_empty, Set.union_empty]

set_option maxHeartbeats 2000000 in
theorem a_nonzero : a ≠ 0 := by
  -- Step 4 checks the t-coordinate, which is 1 because t and u differ.
  have hut : u ≠ t := by decide
  have hat : coeff a t = 1 := by
    rw [a_eq, coeff_sub, basis_coeff, basis_coeff, if_pos rfl, if_neg hut, sub_zero]
  intro ha
  have hz : coeff (0 : A) t = 0 := (coefficient t).map_zero
  rw [ha, hz] at hat
  exact zero_ne_one hat

set_option maxHeartbeats 2000000 in
theorem a_fixed : star a = a := by
  have hit : t⁻¹ = t := by decide
  have hiu : u⁻¹ = u := by decide
  simp only [a_eq, map_sub, star_basis, hit, hiu]

set_option maxHeartbeats 2000000 in
theorem products :
    (basis t * basis h⁻¹) * basis h = basis t ∧
    basis h * (basis t * basis h⁻¹) = basis u := by
  -- Step 5 relabels the two endpoints of the transposition by the cycle.
  have h0 : h 0 = 1 := by decide
  have h1 : h 1 = 2 := by decide
  have conjugates : h * t = u * h := by
    change h * Equiv.swap 0 1 = Equiv.swap 1 2 * h
    rw [Equiv.mul_swap_eq_swap_mul, h0, h1]
  constructor
  · rw [basis_mul, basis_mul, mul_assoc, inv_mul_cancel, mul_one]
  · rw [basis_mul, basis_mul, ← mul_assoc, conjugates, mul_assoc, mul_inv_cancel, mul_one]

end
end S3AlgebraBasis

set_option maxHeartbeats 2000000 in
theorem AllAlgebraAndBasisHypotheses : (
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let data := _root_.ComplexS3GroupAlgebraData
let t : G := data.1.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let basis : Module.Basis G Complex A := data.2.1
let a : A := data.2.2.1.1
let trace : LinearMap (RingHom.id Complex) A Complex := data.2.2.2.1.1
let star : Module.End Complex A := LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : ZMod 2 → Submodule Complex A := data.2.2.2.2.2.1
let x : A := basis t * basis h⁻¹
let y : A := basis h
(∃ frobenius : _root_.SymmetricInvolutiveFrobeniusData Complex A,
  frobenius.1 = grading ∧ frobenius.2.1 = trace ∧ frobenius.2.2.1 = star) ∧
(∃ (positive : Module.Basis (Fin 5) Complex (Module.End.eigenspace star (1 : Complex)))
   (negative : Module.Basis (Fin 1) Complex (Module.End.eigenspace star (-1 : Complex))),
  Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (∀ i, (positive i : A) ∈ grading 0) ∧
  (∀ i, (negative i : A) ∈ grading 0)) ∧
a ≠ 0 ∧ star a = a ∧ x * y = basis t ∧ y * x = basis u ∧ a = x * y - y * x
) :=
(by
  -- Proposition 3.1, steps 1–5. The support packages the installed ring
  -- laws, trace duality and symmetry, coefficientwise linear inversion, and
  -- the explicitly inverted eigenspace coordinates. The finite transposition
  -- and cycle checks reduce in the kernel.
  -- Samchuck-Schnarch, arXiv:2403.09103v2, Definition 4.3 (p. 20) and
  -- Conjecture 4.4 (p. 21) allow an undotted bubble labeled by a. Here a is
  -- verified to be a nonzero positive eigenlabel and a commutator; the
  -- manuscript's internal cyclicity makes its admissible bubble zero.
  intro G A data t u v h basis a trace star grading x y
  have hxy : x * y = basis t := S3AlgebraBasis.products.1
  have hyx : y * x = basis u := S3AlgebraBasis.products.2
  refine ⟨S3AlgebraBasis.permitted, S3AlgebraBasis.eigenbases,
    S3AlgebraBasis.a_nonzero, S3AlgebraBasis.a_fixed, hxy, hyx, ?_⟩
  rw [hxy, hyx]
  exact data.2.2.1.2)

/- Actual native proof support: AffineFrobeniusBrauerPresentation; prepared source SHA256 d0a2b4433d61fea53b8be24420d8c0443482268fe99d9b052b612b29ce4d1095 -/
/-
The manuscript's §1 incorporates arXiv:2403.09103v2, Definitions 3.1 and 3.7.
Its diagram operations are encoded by boundary-checked W-trees. The quotient
uses the intersection of all indexed setoids closed under the constructors
and containing the source equations. Thus even equations used inside other
diagrams hold, and equality is governed by the least such family. The chosen
homogeneous basis and its trace-left-dual give the ordinary and left-leg bent
teleporter expansions of §3.2. The odd projection supplies both homogeneous
parts for imposing superinterchange on all diagrams.

The retained Prerequisite checkpoint gives the same reviewed construction.
The native module uses the registered Frobenius-data declaration instead of
the checkpoint's duplicate declaration. The support below lifts individual
raw rule families using the descent, defining-equation and representative
certificates of the reviewed value. Its symbolic carriers let downstream
proofs keep the large quotient type behind the presentation projection.

The literature defect is arXiv:2403.09103v2, Definition 4.3 (p. 20) and
Conjecture 4.4 (p. 21). Over C[S3], the full positive involution eigenbasis
can include (12) − (23). This commutator has zero internal token closure.
A permitted bubble with that label gives a zero decorated through-string;
see the manuscript's cyclicity lemma and counterexample, and
docs/literature-errors.md for the two-dot case. This presentation retains
the source defining equations and leaves any corrected basis claim open.
-/

namespace AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000 in
/-- The operations used to describe a relation at its indexed boundary. -/
structure DiagramOperations (K A : Type*) (H : Nat × Nat → Type*) where
  identity (n : Nat) : H (n, n)
  cup : H (0, 2)
  cap : H (2, 0)
  cross : H (2, 2)
  dot : H (1, 1)
  token : A → H (1, 1)
  zero (b : Nat × Nat) : H b
  scale {b : Nat × Nat} : K → H b → H b
  add {b : Nat × Nat} : H b → H b → H b
  odd {b : Nat × Nat} : H b → H b
  stack {a b c : Nat} : H (a, b) → H (b, c) → H (a, c)
  tensor {a b c d : Nat} : H (a, b) → H (c, d) → H (a + c, b + d)

variable {K A : Type*} {Raw Hom : Nat × Nat → Type*}
variable {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A Hom}
variable {diagram : ∀ {b}, Raw b → Hom b}
variable {relations : Set (Σ b : Nat × Nat, Raw b × Raw b)}

set_option maxHeartbeats 2000000 in
def shift {H : Nat × Nat → Type*} {a b c d : Nat} (h : a = c) (k : b = d)
    (f : H (a, b)) : H (c, d) :=
  Eq.mp (congrArg (fun n => H (n, d)) h) (Eq.mp (congrArg (fun n => H (a, n)) k) f)

set_option maxHeartbeats 2000000 in
def DiagramOperations.part [One K] [Neg K] {H : Nat × Nat → Type*}
    (op : DiagramOperations K A H) {b : Nat × Nat} (p : Bool) (f : H b) : H b :=
  if p then op.odd f else op.add f (op.scale (-1) (op.odd f))

set_option maxHeartbeats 2000000 in
/-- The certificates used to pass individual raw relation families to Hom. -/
structure RuleProjection (raw : DiagramOperations K A Raw) (hom : DiagramOperations K A Hom)
    (diagram : ∀ {b}, Raw b → Hom b)
    (relations : Set (Σ b : Nat × Nat, Raw b × Raw b)) : Prop where
  surj (b : Nat × Nat) (f : Hom b) : ∃ t : Raw b, diagram t = f
  valid (b : Nat × Nat) (f g : Raw b) : ⟨b, f, g⟩ ∈ relations → diagram f = diagram g
  map_identity (n : Nat) : diagram (raw.identity n) = hom.identity n
  map_cup : diagram raw.cup = hom.cup
  map_cap : diagram raw.cap = hom.cap
  map_cross : diagram raw.cross = hom.cross
  map_dot : diagram raw.dot = hom.dot
  map_token (a : A) : diagram (raw.token a) = hom.token a
  map_zero (b : Nat × Nat) : diagram (raw.zero b) = hom.zero b
  map_scale {b : Nat × Nat} (k : K) (f : Raw b) :
    diagram (raw.scale k f) = hom.scale k (diagram f)
  map_add {b : Nat × Nat} (f g : Raw b) :
    diagram (raw.add f g) = hom.add (diagram f) (diagram g)
  map_odd {b : Nat × Nat} (f : Raw b) : diagram (raw.odd f) = hom.odd (diagram f)
  map_stack {a b c : Nat} (f : Raw (a, b)) (g : Raw (b, c)) :
    diagram (raw.stack f g) = hom.stack (diagram f) (diagram g)
  map_tensor {a b c d : Nat} (f : Raw (a, b)) (g : Raw (c, d)) :
    diagram (raw.tensor f g) = hom.tensor (diagram f) (diagram g)

namespace RuleProjection

variable (P : RuleProjection raw hom diagram relations)

set_option maxHeartbeats 2000000 in
theorem map_shift {a b c d : Nat} (h : a = c) (k : b = d) (f : Raw (a, b)) :
    diagram (shift h k f) = shift h k (diagram f) := by
  cases h
  cases k
  rfl

set_option maxHeartbeats 2000000 in
include P in
theorem map_part [One K] [Neg K] {b : Nat × Nat} (p : Bool) (f : Raw b) :
    diagram (raw.part p f) = hom.part p (diagram f) := by
  cases p <;> simp [DiagramOperations.part, P.map_odd, P.map_add, P.map_scale]

set_option maxHeartbeats 2000000 in
include P in
theorem map_sum {b : Nat × Nat} (xs : List (Raw b)) :
    diagram (xs.foldr raw.add (raw.zero b)) =
      (xs.map (fun f => diagram f)).foldr hom.add (hom.zero b) := by
  induction xs with
  | nil => exact P.map_zero b
  | cons f xs ih => simp only [List.foldr_cons, List.map_cons, P.map_add, ih]

set_option maxHeartbeats 2000000 in
/-- The relation inventory uses a list of families. A fixed index and an
explicit argument give a raw equation without searching the full list. -/
theorem mem_rule {B Arg : Type*} {T : B → Type*}
    (rules : List (Set (Σ b : B, T b × T b)))
    (i : Nat) (hi : i < rules.length) (family : Arg → (Σ b : B, T b × T b))
    (atIndex : rules[i] = Set.range family) (arg : Arg) :
    family arg ∈ {e | ∃ s ∈ rules, e ∈ s} :=
  by
    refine ⟨rules[i], List.getElem_mem hi, ?_⟩
    rw [atIndex]
    exact ⟨arg, rfl⟩

end RuleProjection

set_option maxHeartbeats 2000000 in
/-- Additive structure with the presented zero and addition, using scalar
multiplication by `-1` for negation. The laws are the corresponding quotient
relations at one boundary. -/
abbrev DiagramOperations.addCommGroup [One K] [Neg K] (b : Nat × Nat)
    (op : DiagramOperations K A Hom)
    (assoc : ∀ x y z : Hom b, op.add (op.add x y) z = op.add x (op.add y z))
    (comm : ∀ x y : Hom b, op.add x y = op.add y x)
    (rightZero : ∀ x : Hom b, op.add x (op.zero b) = x)
    (rightNeg : ∀ x : Hom b, op.add x (op.scale (-1) x) = op.zero b) :
    AddCommGroup (Hom b) := by
  letI : Zero (Hom b) := ⟨op.zero b⟩
  letI : Add (Hom b) := ⟨op.add⟩
  letI : Neg (Hom b) := ⟨op.scale (-1)⟩
  exact { AddGroup.ofRightAxioms assoc rightZero rightNeg with add_comm := comm }

set_option maxHeartbeats 2000000 in
/-- The scalar action of the module is the presented scalar operation. -/
abbrev DiagramOperations.module [Field K] (b : Nat × Nat)
    (op : DiagramOperations K A Hom)
    (assoc : ∀ x y z : Hom b, op.add (op.add x y) z = op.add x (op.add y z))
    (comm : ∀ x y : Hom b, op.add x y = op.add y x)
    (rightZero : ∀ x : Hom b, op.add x (op.zero b) = x)
    (rightNeg : ∀ x : Hom b, op.add x (op.scale (-1) x) = op.zero b)
    (scaleAdd : ∀ k (x y : Hom b), op.scale k (op.add x y) = op.add (op.scale k x) (op.scale k y))
    (addScale : ∀ k l (x : Hom b), op.scale (k + l) x = op.add (op.scale k x) (op.scale l x))
    (mulScale : ∀ k l (x : Hom b), op.scale (k * l) x = op.scale k (op.scale l x))
    (oneScale : ∀ x : Hom b, op.scale 1 x = x) :
    letI := op.addCommGroup b assoc comm rightZero rightNeg
    Module K (Hom b) := by
  letI := op.addCommGroup b assoc comm rightZero rightNeg
  letI : SMul K (Hom b) := ⟨op.scale⟩
  exact Module.ofMinimalAxioms scaleAdd addScale mulScale oneScale

set_option maxHeartbeats 2000000 in
def DiagramOperations.ordinaryTeleporter {H : Nat × Nat → Type*} {ι : Type*}
    (op : DiagramOperations K A H) (basis dual : ι → A) (indices : List ι) : H (2, 2) :=
  (indices.map fun i => op.tensor (op.token (basis i)) (op.token (dual i))).foldr
    op.add (op.zero (2, 2))

set_option maxHeartbeats 2000000 in
def DiagramOperations.bentTeleporter {H : Nat × Nat → Type*} {ι : Type*}
    (op : DiagramOperations K A H) (basis dual : ι → A) (indices : List ι)
    (star : A → A) : H (2, 2) :=
  (indices.map fun i =>
    op.stack (op.stack (op.tensor (op.token (dual i)) (op.identity 1)) op.cap)
      (op.stack op.cup (op.tensor (op.token (star (basis i))) (op.identity 1)))).foldr
    op.add (op.zero (2, 2))

namespace RuleProjection

variable (P : RuleProjection raw hom diagram relations)
set_option maxHeartbeats 2000000 in
include P


set_option maxHeartbeats 2000000 in
theorem add_assoc (b : Nat × Nat)
    (member : ∀ (f g h : Raw b),
      ⟨_, (raw.add (raw.add f g) h),
      (raw.add f (raw.add g h))⟩ ∈ relations) (f g h : Hom b) :
    (hom.add (hom.add f g) h) =
      (hom.add f (hom.add g h)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨h, rfl⟩ := P.surj _ h
  simpa only [P.map_add] using P.valid _ _ _ (member f g h)

set_option maxHeartbeats 2000000 in
theorem add_comm (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.add f g),
      (raw.add g f)⟩ ∈ relations) (f g : Hom b) :
    (hom.add f g) =
      (hom.add g f) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_add] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem add_zero (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.add f (raw.zero b)),
      f⟩ ∈ relations) (f : Hom b) :
    (hom.add f (hom.zero b)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_add, P.map_zero] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem add_neg [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.add f (raw.scale (-1) f)),
      (raw.zero b)⟩ ∈ relations) (f : Hom b) :
    (hom.add f (hom.scale (-1) f)) =
      (hom.zero b) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_add, P.map_scale, P.map_zero] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem one_scale [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale 1 f),
      f⟩ ∈ relations) (f : Hom b) :
    (hom.scale 1 f) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem zero_scale [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale 0 f),
      (raw.zero b)⟩ ∈ relations) (f : Hom b) :
    (hom.scale 0 f) =
      (hom.zero b) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale, P.map_zero] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem scale_zero (k : K) (b : Nat × Nat)
    (member : ⟨b, (raw.scale k (raw.zero b)),
      (raw.zero b)⟩ ∈ relations) :
    (hom.scale k (hom.zero b)) =
      (hom.zero b) := by
  simpa only [P.map_scale, P.map_zero] using P.valid b _ _ member

set_option maxHeartbeats 2000000 in
theorem mul_scale [Field K] (k l : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale (k * l) f),
      (raw.scale k (raw.scale l f))⟩ ∈ relations) (f : Hom b) :
    (hom.scale (k * l) f) =
      (hom.scale k (hom.scale l f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem add_scale [Field K] (k l : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale (k + l) f),
      (raw.add (raw.scale k f) (raw.scale l f))⟩ ∈ relations) (f : Hom b) :
    (hom.scale (k + l) f) =
      (hom.add (hom.scale k f) (hom.scale l f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale, P.map_add] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem scale_add (k : K) (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.scale k (raw.add f g)),
      (raw.add (raw.scale k f) (raw.scale k g))⟩ ∈ relations) (f g : Hom b) :
    (hom.scale k (hom.add f g)) =
      (hom.add (hom.scale k f) (hom.scale k g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_scale, P.map_add] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_zero (b : Nat × Nat)
    (member : ⟨_, (raw.odd (raw.zero b)),
      (raw.zero b)⟩ ∈ relations) :
    (hom.odd (hom.zero b)) =
      (hom.zero b) := by
  simpa only [P.map_odd, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_add (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.odd (raw.add f g)),
      (raw.add (raw.odd f) (raw.odd g))⟩ ∈ relations) (f g : Hom b) :
    (hom.odd (hom.add f g)) =
      (hom.add (hom.odd f) (hom.odd g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_add] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_scale (k : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.odd (raw.scale k f)),
      (raw.scale k (raw.odd f))⟩ ∈ relations) (f : Hom b) :
    (hom.odd (hom.scale k f)) =
      (hom.scale k (hom.odd f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_odd, P.map_scale] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem odd_odd (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.odd (raw.odd f)),
      (raw.odd f)⟩ ∈ relations) (f : Hom b) :
    (hom.odd (hom.odd f)) =
      (hom.odd f) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_odd] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem identity_stack (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.stack (raw.identity a) f),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack (hom.identity a) f) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_identity] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem stack_identity (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.stack f (raw.identity b)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack f (hom.identity b)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_identity] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem stack_assoc (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)) (h : Raw (c, d)),
      ⟨_, (raw.stack (raw.stack f g) h),
      (raw.stack f (raw.stack g h))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) (h : Hom (c, d)) :
    (hom.stack (hom.stack f g) h) =
      (hom.stack f (hom.stack g h)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨h, rfl⟩ := P.surj _ h
  simpa only [P.map_stack] using P.valid _ _ _ (member f g h)

set_option maxHeartbeats 2000000 in
theorem tensor_identity_identity (a b : Nat)
    (member : ⟨_, (raw.tensor (raw.identity a) (raw.identity b)),
      (raw.identity (a + b))⟩ ∈ relations) :
    (hom.tensor (hom.identity a) (hom.identity b)) =
      (hom.identity (a + b)) := by
  simpa only [P.map_tensor, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem identity_tensor (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (shift (Nat.zero_add a) (Nat.zero_add b) (hom.tensor (hom.identity 0) f)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_identity, map_shift] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem tensor_identity (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.tensor f (raw.identity 0)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.tensor f (hom.identity 0)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_identity] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem tensor_assoc (a b c d e f : Nat)
    (member : ∀ (x : Raw (a, b)) (y : Raw (c, d)) (z : Raw (e, f)),
      ⟨_, (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (raw.tensor (raw.tensor x y) z)),
      (raw.tensor x (raw.tensor y z))⟩ ∈ relations) (x : Hom (a, b)) (y : Hom (c, d)) (z : Hom (e, f)) :
    (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (hom.tensor (hom.tensor x y) z)) =
      (hom.tensor x (hom.tensor y z)) := by
  obtain ⟨x, rfl⟩ := P.surj _ x
  obtain ⟨y, rfl⟩ := P.surj _ y
  obtain ⟨z, rfl⟩ := P.surj _ z
  simpa only [P.map_tensor, map_shift] using P.valid _ _ _ (member x y z)

set_option maxHeartbeats 2000000 in
theorem zero_stack (a b c : Nat)
    (member : ∀ (g : Raw (b, c)),
      ⟨(a, c), (raw.stack (raw.zero (a, b)) g),
      (raw.zero (a, c))⟩ ∈ relations) (g : Hom (b, c)) :
    (hom.stack (hom.zero (a, b)) g) =
      (hom.zero (a, c)) := by
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_zero] using P.valid (a, c) _ _ (member g)

set_option maxHeartbeats 2000000 in
theorem stack_zero (a b c : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨(a, c), (raw.stack f (raw.zero (b, c))),
      (raw.zero (a, c))⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack f (hom.zero (b, c))) =
      (hom.zero (a, c)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_zero] using P.valid (a, c) _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem add_stack (a b c : Nat)
    (member : ∀ (f f' : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack (raw.add f f') g),
      (raw.add (raw.stack f g) (raw.stack f' g))⟩ ∈ relations) (f f' : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack (hom.add f f') g) =
      (hom.add (hom.stack f g) (hom.stack f' g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨f', rfl⟩ := P.surj _ f'
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_add] using P.valid _ _ _ (member f f' g)

set_option maxHeartbeats 2000000 in
theorem stack_add (a b c : Nat)
    (member : ∀ (f : Raw (a, b)) (g g' : Raw (b, c)),
      ⟨_, (raw.stack f (raw.add g g')),
      (raw.add (raw.stack f g) (raw.stack f g'))⟩ ∈ relations) (f : Hom (a, b)) (g g' : Hom (b, c)) :
    (hom.stack f (hom.add g g')) =
      (hom.add (hom.stack f g) (hom.stack f g')) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨g', rfl⟩ := P.surj _ g'
  simpa only [P.map_stack, P.map_add] using P.valid _ _ _ (member f g g')

set_option maxHeartbeats 2000000 in
theorem scale_stack (a b c : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack (raw.scale k f) g),
      (raw.scale k (raw.stack f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack (hom.scale k f) g) =
      (hom.scale k (hom.stack f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem stack_scale (a b c : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack f (raw.scale k g)),
      (raw.scale k (raw.stack f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack f (hom.scale k g)) =
      (hom.scale k (hom.stack f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_stack_parts [Field K] (a b c : Nat) (p q : Bool)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.odd (raw.stack (raw.part p f) (raw.part q g))),
      (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.odd (hom.stack (hom.part p f) (hom.part q g))) =
      (if Bool.xor p q then (hom.stack (hom.part p f) (hom.part q g)) else (hom.zero (a, c))) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_stack, P.map_part, P.map_zero, apply_ite] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem zero_tensor (a b c d : Nat)
    (member : ∀ (g : Raw (c, d)),
      ⟨(a + c, b + d), (raw.tensor (raw.zero (a, b)) g),
      (raw.zero (a + c, b + d))⟩ ∈ relations) (g : Hom (c, d)) :
    (hom.tensor (hom.zero (a, b)) g) =
      (hom.zero (a + c, b + d)) := by
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_zero] using P.valid (a + c, b + d) _ _ (member g)

set_option maxHeartbeats 2000000 in
theorem tensor_zero (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨(a + c, b + d), (raw.tensor f (raw.zero (c, d))),
      (raw.zero (a + c, b + d))⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.tensor f (hom.zero (c, d))) =
      (hom.zero (a + c, b + d)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_zero] using P.valid (a + c, b + d) _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem add_tensor (a b c d : Nat)
    (member : ∀ (f f' : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor (raw.add f f') g),
      (raw.add (raw.tensor f g) (raw.tensor f' g))⟩ ∈ relations) (f f' : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor (hom.add f f') g) =
      (hom.add (hom.tensor f g) (hom.tensor f' g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨f', rfl⟩ := P.surj _ f'
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_add] using P.valid _ _ _ (member f f' g)

set_option maxHeartbeats 2000000 in
theorem tensor_add (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)) (g g' : Raw (c, d)),
      ⟨_, (raw.tensor f (raw.add g g')),
      (raw.add (raw.tensor f g) (raw.tensor f g'))⟩ ∈ relations) (f : Hom (a, b)) (g g' : Hom (c, d)) :
    (hom.tensor f (hom.add g g')) =
      (hom.add (hom.tensor f g) (hom.tensor f g')) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨g', rfl⟩ := P.surj _ g'
  simpa only [P.map_tensor, P.map_add] using P.valid _ _ _ (member f g g')

set_option maxHeartbeats 2000000 in
theorem scale_tensor (a b c d : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor (raw.scale k f) g),
      (raw.scale k (raw.tensor f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor (hom.scale k f) g) =
      (hom.scale k (hom.tensor f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem tensor_scale (a b c d : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor f (raw.scale k g)),
      (raw.scale k (raw.tensor f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor f (hom.scale k g)) =
      (hom.scale k (hom.tensor f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_tensor_parts [Field K] (a b c d : Nat) (p q : Bool)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.odd (raw.tensor (raw.part p f) (raw.part q g))),
      (if Bool.xor p q then (raw.tensor (raw.part p f) (raw.part q g)) else (raw.zero (a + c, b + d)))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.odd (hom.tensor (hom.part p f) (hom.part q g))) =
      (if Bool.xor p q then (hom.tensor (hom.part p f) (hom.part q g)) else (hom.zero (a + c, b + d))) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_tensor, P.map_part, P.map_zero, apply_ite] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_identity (n : Nat)
    (member : ⟨_, (raw.odd (raw.identity n)),
      (raw.zero (n, n))⟩ ∈ relations) :
    (hom.odd (hom.identity n)) =
      (hom.zero (n, n)) := by
  simpa only [P.map_odd, P.map_identity, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem superinterchange [Field K] (a b c d e f : Nat) (p q r s : Bool)
    (member : ∀ (x : Raw (a, b)) (y : Raw (b, c)) (z : Raw (d, e)) (w : Raw (e, f)),
      ⟨_, (raw.stack
        (raw.tensor (raw.part p x) (raw.part r z))
        (raw.tensor (raw.part q y) (raw.part s w))),
      (raw.scale (if p && s then -1 else 1)
        (raw.tensor (raw.stack (raw.part p x) (raw.part q y)) (raw.stack (raw.part r z) (raw.part s w))))⟩ ∈ relations) (x : Hom (a, b)) (y : Hom (b, c)) (z : Hom (d, e)) (w : Hom (e, f)) :
    (hom.stack
        (hom.tensor (hom.part p x) (hom.part r z))
        (hom.tensor (hom.part q y) (hom.part s w))) =
      (hom.scale (if p && s then -1 else 1)
        (hom.tensor (hom.stack (hom.part p x) (hom.part q y)) (hom.stack (hom.part r z) (hom.part s w)))) := by
  obtain ⟨x, rfl⟩ := P.surj _ x
  obtain ⟨y, rfl⟩ := P.surj _ y
  obtain ⟨z, rfl⟩ := P.surj _ z
  obtain ⟨w, rfl⟩ := P.surj _ w
  simpa only [P.map_stack, P.map_tensor, P.map_part, P.map_scale] using P.valid _ _ _ (member x y z w)

set_option maxHeartbeats 2000000 in
theorem odd_cup
    (member : ⟨_, (raw.odd (raw.cup)),
      (raw.zero (0, 2))⟩ ∈ relations) :
    (hom.odd (hom.cup)) =
      (hom.zero (0, 2)) := by
  simpa only [P.map_odd, P.map_cup, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_cap
    (member : ⟨_, (raw.odd (raw.cap)),
      (raw.zero (2, 0))⟩ ∈ relations) :
    (hom.odd (hom.cap)) =
      (hom.zero (2, 0)) := by
  simpa only [P.map_odd, P.map_cap, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_cross
    (member : ⟨_, (raw.odd (raw.cross)),
      (raw.zero (2, 2))⟩ ∈ relations) :
    (hom.odd (hom.cross)) =
      (hom.zero (2, 2)) := by
  simpa only [P.map_odd, P.map_cross, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_dot
    (member : ⟨_, (raw.odd (raw.dot)),
      (raw.zero (1, 1))⟩ ∈ relations) :
    (hom.odd (hom.dot)) =
      (hom.zero (1, 1)) := by
  simpa only [P.map_odd, P.map_dot, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_token (p : ZMod 2) (a : A)
    (member : ⟨_, (raw.odd (raw.token a)),
      (if p = 1 then (raw.token a) else (raw.zero (1, 1)))⟩ ∈ relations) :
    (hom.odd (hom.token a)) =
      (if p = 1 then (hom.token a) else (hom.zero (1, 1))) := by
  simpa only [P.map_odd, P.map_token, P.map_zero, apply_ite] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem cross_involutive
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 2) (raw.cross) (raw.cross)),
      (raw.identity 2)⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 2) (hom.cross) (hom.cross)) =
      (hom.identity 2) := by
  simpa only [P.map_stack, P.map_cross, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem cross_braid
    (member : ⟨_, (raw.stack (a := 3) (b := 3) (c := 3) (raw.stack (a := 3) (b := 3) (c := 3)
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross)))
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1))),
      (raw.stack (a := 3) (b := 3) (c := 3) (raw.stack (a := 3) (b := 3) (c := 3)
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross))
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1)))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross)))⟩ ∈ relations) :
    (hom.stack (a := 3) (b := 3) (c := 3) (hom.stack (a := 3) (b := 3) (c := 3)
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross)))
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1))) =
      (hom.stack (a := 3) (b := 3) (c := 3) (hom.stack (a := 3) (b := 3) (c := 3)
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross))
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1)))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_cross, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem snake_left
    (member : ⟨_, (raw.stack (a := 1) (b := 3) (c := 1)
        (raw.tensor (a := 0) (b := 2) (c := 1) (d := 1) (raw.cup) (raw.identity 1))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 0) (raw.identity 1) (raw.cap))),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 3) (c := 1)
        (hom.tensor (a := 0) (b := 2) (c := 1) (d := 1) (hom.cup) (hom.identity 1))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 0) (hom.identity 1) (hom.cap))) =
      (hom.identity 1) := by
  simpa only [P.map_stack, P.map_tensor, P.map_cup, P.map_identity, P.map_cap] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem snake_right
    (member : ⟨_, (raw.stack (a := 1) (b := 3) (c := 1)
        (raw.tensor (a := 1) (b := 1) (c := 0) (d := 2) (raw.identity 1) (raw.cup))
        (raw.tensor (a := 2) (b := 0) (c := 1) (d := 1) (raw.cap) (raw.identity 1))),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 3) (c := 1)
        (hom.tensor (a := 1) (b := 1) (c := 0) (d := 2) (hom.identity 1) (hom.cup))
        (hom.tensor (a := 2) (b := 0) (c := 1) (d := 1) (hom.cap) (hom.identity 1))) =
      (hom.identity 1) := by
  simpa only [P.map_stack, P.map_tensor, P.map_identity, P.map_cup, P.map_cap] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem cross_cap
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 0) (raw.cross) (raw.cap)),
      (raw.cap)⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 0) (hom.cross) (hom.cap)) =
      (hom.cap) := by
  simpa only [P.map_stack, P.map_cross, P.map_cap] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem cross_cap_slide
    (member : ⟨_, (raw.stack (a := 3) (b := 3) (c := 1)
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 0) (raw.identity 1) (raw.cap))),
      (raw.stack (a := 3) (b := 3) (c := 1)
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross))
        (raw.tensor (a := 2) (b := 0) (c := 1) (d := 1) (raw.cap) (raw.identity 1)))⟩ ∈ relations) :
    (hom.stack (a := 3) (b := 3) (c := 1)
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 0) (hom.identity 1) (hom.cap))) =
      (hom.stack (a := 3) (b := 3) (c := 1)
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross))
        (hom.tensor (a := 2) (b := 0) (c := 1) (d := 1) (hom.cap) (hom.identity 1))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_cross, P.map_identity, P.map_cap] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_one [Ring A]
    (member : ⟨_, (raw.token 1),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.token 1) =
      (hom.identity 1) := by
  simpa only [P.map_token, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_linear [Field K] [Ring A] [Algebra K A] (k l : K) (a b : A)
    (member : ⟨_, (raw.token (k • a + l • b)),
      (raw.add (raw.scale k (raw.token a)) (raw.scale l (raw.token b)))⟩ ∈ relations) :
    (hom.token (k • a + l • b)) =
      (hom.add (hom.scale k (hom.token a)) (hom.scale l (hom.token b))) := by
  simpa only [P.map_token, P.map_add, P.map_scale] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_mul [Ring A] (a b : A)
    (member : ⟨_, (raw.stack (a := 1) (b := 1) (c := 1) (raw.token b) (raw.token a)),
      (raw.token (a * b))⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 1) (c := 1) (hom.token b) (hom.token a)) =
      (hom.token (a * b)) := by
  simpa only [P.map_stack, P.map_token] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_cross (a : A)
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 2)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.token a) (raw.identity 1)) (raw.cross)),
      (raw.stack (a := 2) (b := 2) (c := 2) (raw.cross)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.token a)))⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 2)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.token a) (hom.identity 1)) (hom.cross)) =
      (hom.stack (a := 2) (b := 2) (c := 2) (hom.cross)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.token a))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_token, P.map_identity, P.map_cross] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_cap (star : A → A) (a : A)
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 0)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.token a) (raw.identity 1)) (raw.cap)),
      (raw.stack (a := 2) (b := 2) (c := 0)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.token (star a))) (raw.cap))⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 0)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.token a) (hom.identity 1)) (hom.cap)) =
      (hom.stack (a := 2) (b := 2) (c := 0)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.token (star a))) (hom.cap)) := by
  simpa only [P.map_stack, P.map_tensor, P.map_token, P.map_identity, P.map_cap] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem dot_cross [Field K] {ι : Type*} (basis dual : ι → A) (indices : List ι) (star : A → A)
    (member : ⟨_, (raw.add (raw.stack (raw.cross) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.dot) (raw.identity 1)))
        (raw.scale (-1) (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.dot)) (raw.cross)))),
      (raw.add (raw.ordinaryTeleporter basis dual indices) (raw.scale (-1) (raw.bentTeleporter basis dual indices star)))⟩ ∈ relations) :
    (hom.add (hom.stack (hom.cross) (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.dot) (hom.identity 1)))
        (hom.scale (-1) (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.dot)) (hom.cross)))) =
      (hom.add (hom.ordinaryTeleporter basis dual indices) (hom.scale (-1) (hom.bentTeleporter basis dual indices star))) := by
  simpa only [P.map_add, P.map_stack, P.map_cross, P.map_tensor, P.map_dot, P.map_identity, P.map_scale, DiagramOperations.ordinaryTeleporter, DiagramOperations.bentTeleporter, P.map_sum, List.map_map, Function.comp_def, P.map_token, P.map_cap, P.map_cup] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem dot_cap [Field K]
    (member : ⟨_, (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.dot) (raw.identity 1)) (raw.cap)),
      (raw.scale (-1) (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.dot)) (raw.cap)))⟩ ∈ relations) :
    (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.dot) (hom.identity 1)) (hom.cap)) =
      (hom.scale (-1) (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.dot)) (hom.cap))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_dot, P.map_identity, P.map_cap, P.map_scale] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem dot_token (a : A)
    (member : ⟨_, (raw.stack (a := 1) (b := 1) (c := 1) (raw.dot) (raw.token a)),
      (raw.stack (a := 1) (b := 1) (c := 1) (raw.token a) (raw.dot))⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 1) (c := 1) (hom.dot) (hom.token a)) =
      (hom.stack (a := 1) (b := 1) (c := 1) (hom.token a) (hom.dot)) := by
  simpa only [P.map_stack, P.map_dot, P.map_token] using P.valid _ _ _ member

end RuleProjection

end AffineFrobeniusBrauerPresentation


/- Actual native proof support: RightTokenClosure; prepared source SHA256 bd6f927a2c1b9b2b5302fa9ecae70149a73cb8c3d1fbcdedfe08ccc6297b088f -/
/-
Alphabeta Math, A zero bubble in the affine Frobenius–Brauer basis conjecture,
p. 2, §2, equation (4), defines the actual right-token closure. The dot count
starts at zero with one identity and adds a dot above the token at each successor.
Relations (3.1), (3.2) and (3.12) of arXiv:2403.09103v2 supply the two
snakes, the token algebra and cap slide, and dot–token commutation. Pure evenness
removes the sign in the presentation's superinterchange.

For the cup slide in Lemma 3.2, (3.4), the coordinator's checked prototype is
BrauerPrototype.cup_slide_of_cap_slide in PresentedCore.lean, lines 255–270,
Apache-2.0, revision b79466287cd5dae6cd03293ff11aa8d2b8848d19.
https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/b79466287cd5dae6cd03293ff11aa8d2b8848d19/docs/research/prototypes/PresentedCore.lean#L255-L270
Its categorical mate equivalence uses a self exact pairing. The reviewed
presentation supplies operations and relation certificates, so the proof
below expands the bends as composites using those two snakes. Applying the
cap equation to the involuted label supplies the reversed mate premise by
involutivity. The three bend identities are proved on symbolic diagrams
before the registered quotient is substituted.

The confirmed source defect is in the basis claim of arXiv:2403.09103v2,
Conjecture 4.4, p. 21, with the set of Definition 4.3, p. 20. In the permitted
C[S3] example, (12) − (23) is a commutator and labels an admissible bubble
that vanishes by internal cyclicity. The augmented through-strand then gives
a zero member of the proposed basis. Equation (4) retains the actual closure
operation used in that later counterexample.
-/

namespace RightTokenClosure
open AffineFrobeniusBrauerPresentation

section
variable {K A : Type*} {H : Nat × Nat → Type*}
variable (op : DiagramOperations K A H)





set_option maxHeartbeats 2000000 in
private def Even {b : Nat × Nat} (f : H b) : Prop :=
  op.odd f = op.zero b

set_option maxHeartbeats 2000000 in
private structure EvenDiagramLaws : Prop where
  identity_stack {a b : Nat} (f : H (a, b)) : (op.stack (op.identity a) f) = f
  stack_identity {a b : Nat} (f : H (a, b)) : (op.stack f (op.identity b)) = f
  stack_assoc {a b c d : Nat} (f : H (a, b)) (g : H (b, c)) (h : H (c, d)) :
    (op.stack (op.stack f g) h) = (op.stack f (op.stack g h))
  tensor_identity_identity (a b : Nat) : (without_expected_type (op.tensor (op.identity a) (op.identity b))) = (op.identity) (a + b)
  identity_tensor {a b : Nat} (f : H (a, b)) :
    shift (Nat.zero_add a) (Nat.zero_add b) ((without_expected_type (op.tensor (op.identity 0) f))) = f
  tensor_identity {a b : Nat} (f : H (a, b)) : (without_expected_type (op.tensor f (op.identity 0))) = f
  tensor_assoc {a b c d e f : Nat} (x : H (a, b)) (y : H (c, d)) (z : H (e, f)) :
    shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) ((without_expected_type (op.tensor (without_expected_type (op.tensor x y)) z))) =
      (without_expected_type (op.tensor x (without_expected_type (op.tensor y z))))
  snake_left : (op.stack (without_expected_type (op.tensor op.cup (op.identity 1))) (without_expected_type (op.tensor (op.identity 1) op.cap))) = (op.identity) 1
  snake_right : (op.stack (without_expected_type (op.tensor (op.identity 1) op.cup)) (without_expected_type (op.tensor op.cap (op.identity 1)))) = (op.identity) 1
  even_identity (n : Nat) : Even op ((op.identity) n)
  even_cup : Even op op.cup
  even_cap : Even op op.cap
  even_stack {a b c : Nat} {x : H (a, b)} {y : H (b, c)} :
    Even op x → Even op y → Even op ((op.stack x y))
  even_tensor {a b c d : Nat} {x : H (a, b)} {y : H (c, d)} :
    Even op x → Even op y → Even op ((without_expected_type (op.tensor x y)))
  interchange (a b c d e f : Nat) (x : H (a, b)) (y : H (b, c))
      (u : H (d, e)) (v : H (e, f)) :
    Even op x → Even op y → Even op u → Even op v →
    (op.stack (without_expected_type (op.tensor x u)) (without_expected_type (op.tensor y v))) = (without_expected_type (op.tensor (op.stack x y) (op.stack u v)))

variable (L : EvenDiagramLaws op)

set_option maxHeartbeats 2000000 in
private def bend (f : H (0, 2)) : H (1, 1) :=
  (op.stack (without_expected_type (op.tensor f (op.identity 1))) (without_expected_type (op.tensor (op.identity 1) op.cap)))

set_option maxHeartbeats 2000000 in
private def unbend (t : H (1, 1)) : H (0, 2) :=
  (op.stack op.cup (without_expected_type (op.tensor t (op.identity 1))))

set_option maxHeartbeats 2000000 in
include L in
private theorem unbend_bend (f : H (0, 2)) (hf : Even op f) :
    unbend op (bend op f) = f := by
  have i := L.even_identity
  have c := L.even_cup
  have e := L.even_cap
  have outer := L.interchange 1 3 1 1 1 1
    ((without_expected_type (op.tensor f (op.identity 1)))) ((without_expected_type (op.tensor (op.identity 1) op.cap))) ((op.identity) 1) ((op.identity) 1)
    (L.even_tensor hf (i 1)) (L.even_tensor (i 1) e) (i 1) (i 1)
  rw [L.stack_identity] at outer
  have left := L.interchange 0 0 2 0 2 2 ((op.identity) 0) f op.cup ((op.identity) 2) (i 0) hf c (i 2)
  have unit : (without_expected_type (op.tensor (op.identity 0) op.cup)) = op.cup := L.identity_tensor op.cup
  rw [unit, L.identity_stack, L.stack_identity] at left
  have right := L.interchange 0 2 2 0 0 2 f ((op.identity) 2) ((op.identity) 0) op.cup hf (i 2) (i 0) c
  rw [L.tensor_identity, L.stack_identity, L.identity_stack] at right
  have assoc₁ : (without_expected_type (op.tensor (without_expected_type (op.tensor f (op.identity 1))) (op.identity 1))) = (without_expected_type (op.tensor f (without_expected_type (op.tensor (op.identity 1) (op.identity 1))))) :=
    L.tensor_assoc f ((op.identity) 1) ((op.identity) 1)
  have assoc₂ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) op.cap)) (op.identity 1))) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor op.cap (op.identity 1))))) :=
    L.tensor_assoc ((op.identity) 1) op.cap ((op.identity) 1)
  have assoc₃ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) (op.identity 1))) op.cup)) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor (op.identity 1) op.cup)))) :=
    L.tensor_assoc ((op.identity) 1) ((op.identity) 1) op.cup
  rw [L.tensor_identity_identity] at assoc₃
  have inner := L.interchange 1 1 1 1 3 1 ((op.identity) 1) ((op.identity) 1) ((without_expected_type (op.tensor (op.identity 1) op.cup))) ((without_expected_type (op.tensor op.cap (op.identity 1))))
    (i 1) (i 1) (L.even_tensor (i 1) c) (L.even_tensor e (i 1))
  rw [L.stack_identity, L.snake_right, L.tensor_identity_identity] at inner
  unfold unbend bend
  rw [← outer, assoc₁, L.tensor_identity_identity, assoc₂, ← L.stack_assoc,
    left, ← right, assoc₃, L.stack_assoc, inner, L.stack_identity]

set_option maxHeartbeats 2000000 in
include L in
private theorem bend_after_cup (s : H (2, 2)) (hs : Even op s) :
    bend op ((op.stack op.cup s)) = (op.stack (without_expected_type (op.tensor op.cup (op.identity 1))) (op.stack (without_expected_type (op.tensor s (op.identity 1))) (without_expected_type (op.tensor (op.identity 1) op.cap)))) := by
  have h := L.interchange 0 2 2 1 1 1 op.cup s ((op.identity) 1) ((op.identity) 1)
    L.even_cup hs (L.even_identity 1) (L.even_identity 1)
  rw [L.stack_identity] at h
  unfold bend
  rw [← h, L.stack_assoc]

set_option maxHeartbeats 2000000 in
include L in
private theorem bend_unbend (t : H (1, 1)) (ht : Even op t) :
    bend op (unbend op t) = t := by
  have i := L.even_identity
  have e := L.even_cap
  have assoc : (without_expected_type (op.tensor (without_expected_type (op.tensor t (op.identity 1))) (op.identity 1))) = (without_expected_type (op.tensor t (without_expected_type (op.tensor (op.identity 1) (op.identity 1))))) :=
    L.tensor_assoc t ((op.identity) 1) ((op.identity) 1)
  have first := L.interchange 1 1 1 2 2 0 t ((op.identity) 1) ((op.identity) 2) op.cap ht (i 1) (i 2) e
  rw [L.stack_identity, L.identity_stack] at first
  have second := L.interchange 1 1 1 2 0 0 ((op.identity) 1) t op.cap ((op.identity) 0) (i 1) ht e (i 0)
  rw [L.identity_stack, L.stack_identity, L.tensor_identity] at second
  unfold unbend
  rw [bend_after_cup op L _ (L.even_tensor ht (i 1)), assoc, L.tensor_identity_identity,
    first, ← second, ← L.stack_assoc, L.snake_left, L.identity_stack]

set_option maxHeartbeats 2000000 in
include L in
private theorem bend_right_token (t s : H (1, 1)) (ht : Even op t) (hs : Even op s)
    (hcap : (op.stack (without_expected_type (op.tensor s (op.identity 1))) op.cap) = (op.stack (without_expected_type (op.tensor (op.identity 1) t)) op.cap)) :
    bend op ((op.stack op.cup (without_expected_type (op.tensor (op.identity 1) s)))) = t := by
  have i := L.even_identity
  have c := L.even_cup
  have e := L.even_cap
  have assoc₁ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) s)) (op.identity 1))) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor s (op.identity 1))))) :=
    L.tensor_assoc ((op.identity) 1) s ((op.identity) 1)
  have assoc₂ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) (op.identity 1))) t)) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor (op.identity 1) t)))) :=
    L.tensor_assoc ((op.identity) 1) ((op.identity) 1) t
  have first := L.interchange 1 1 1 2 2 0 ((op.identity) 1) ((op.identity) 1) ((without_expected_type (op.tensor s (op.identity 1)))) op.cap
    (i 1) (i 1) (L.even_tensor hs (i 1)) e
  rw [L.stack_identity, hcap] at first
  have second := L.interchange 1 1 1 2 2 0 ((op.identity) 1) ((op.identity) 1) ((without_expected_type (op.tensor (op.identity 1) t))) op.cap
    (i 1) (i 1) (L.even_tensor (i 1) ht) e
  rw [L.stack_identity] at second
  have third := L.interchange 0 2 2 1 1 1 op.cup ((op.identity) 2) ((op.identity) 1) t c (i 2) (i 1) ht
  rw [L.stack_identity, L.identity_stack] at third
  have fourth := L.interchange 0 0 2 1 1 1 ((op.identity) 0) op.cup t ((op.identity) 1) (i 0) c ht (i 1)
  have unit : (without_expected_type (op.tensor (op.identity 0) t)) = t := L.identity_tensor t
  rw [unit, L.identity_stack, L.stack_identity] at fourth
  rw [bend_after_cup op L _ (L.even_tensor (i 1) hs), assoc₁, first, ← second,
    ← assoc₂, L.tensor_identity_identity, ← L.stack_assoc, third, ← fourth,
    L.stack_assoc, L.snake_left, L.stack_identity]

set_option maxHeartbeats 2000000 in
include L in
/-- The checked prototype uses a right mate equivalence. Here its two inverse
bends are written with the reviewed presentation's chronological operations
and only even instances of the source superinterchange relation. -/
private theorem cup_slide (t s : H (1, 1)) (ht : Even op t) (hs : Even op s)
    (hcap : (op.stack (without_expected_type (op.tensor s (op.identity 1))) op.cap) = (op.stack (without_expected_type (op.tensor (op.identity 1) t)) op.cap)) :
    (op.stack op.cup (without_expected_type (op.tensor t (op.identity 1)))) = (op.stack op.cup (without_expected_type (op.tensor (op.identity 1) s))) := by
  have h : bend op (unbend op t) = bend op ((op.stack op.cup (without_expected_type (op.tensor (op.identity 1) s)))) :=
    (bend_unbend op L t ht).trans (bend_right_token op L t s ht hs hcap).symm
  have left : Even op (unbend op t) :=
    L.even_stack L.even_cup (L.even_tensor ht (L.even_identity 1))
  have right := L.even_stack L.even_cup (L.even_tensor (L.even_identity 1) hs)
  have eq := congrArg (unbend op) h
  rw [unbend_bend op L _ left, unbend_bend op L _ right] at eq
  exact eq

end

set_option maxHeartbeats 2000000 in
private theorem member_of_rule {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} :=
  ⟨Set.range family, List.mem_of_getElem? h, ⟨arg, rfl⟩⟩

set_option maxHeartbeats 2000000 in
private theorem even_component (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (h : F.1 1 = ⊥) :
    F.1 0 = ⊤ := by
  obtain ⟨_, _, internal, _, _, _, _, _, _, _, _⟩ := F.2.2.2
  apply top_unique
  rw [← internal.submodule_iSup_eq_top]
  apply iSup_le
  intro p
  have val := ZMod.val_lt p
  have eq : p.val = 0 ∨ p.val = 1 := by omega
  rcases eq with hp | hp
  · have hp' : p = 0 := by
      rw [← ZMod.natCast_zmod_val p, hp, Nat.cast_zero]
    rw [hp']
  · have hp' : p = 1 := by
      rw [← ZMod.natCast_zmod_val p, hp, Nat.cast_one]
    rw [hp', h]
    exact bot_le

set_option maxHeartbeats 2000000 in
private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

set_option maxHeartbeats 2000000 in
private structure SourceFamilies {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {Raw : (Nat × Nat) → Type*} (grading : ZMod 2 → Submodule K A) (star : A → A)
    (raw : DiagramOperations K A Raw) (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) :
    Prop where
  ruleAddZero : rules[2]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨b, f⟩ => equation (raw.add f (raw.zero b))
          f))
  ruleOneScale : rules[4]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨_b, f⟩ => equation (raw.scale 1 f)
          f))
  ruleScaleZero : rules[6]? = some (Set.range (fun (args : K × (Σ b : (Nat × Nat), Raw b)) =>
      match args with
      | ⟨k, ⟨b, _f⟩⟩ => equation (raw.scale k (raw.zero b))
          (raw.zero b)))
  ruleIdentityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, _b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
          f))
  ruleStackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
          f))
  ruleStackAssoc : rules[16]? = some (Set.range (fun (args : Σ a b c d : Nat, Raw (a, b) × Raw (b, c) × Raw (c, d)) =>
      match args with
      | ⟨_a, _b, _c, _d, f, g, h⟩ => equation (raw.stack (raw.stack f g) h)
          (raw.stack f (raw.stack g h))))
  ruleTensorIdentityIdentity : rules[17]? = some (Set.range (fun (args : Nat × Nat) =>
      match args with
      | ⟨a, b⟩ => equation (raw.tensor (raw.identity a) (raw.identity b))
          (raw.identity (a + b))))
  ruleIdentityTensor : rules[18]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, b⟩, f⟩ => equation (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f))
          f))
  ruleTensorIdentity : rules[19]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, _b⟩, f⟩ => equation (raw.tensor f (raw.identity 0))
          f))
  ruleTensorAssoc : rules[20]? = some (Set.range (fun (args : Σ a b c d e f : Nat, Raw (a, b) × Raw (c, d) × Raw (e, f)) =>
      match args with
      | ⟨a, b, c, d, e, f, x, y, z⟩ => equation (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (raw.tensor (raw.tensor x y) z))
          (raw.tensor x (raw.tensor y z))))
  ruleOddStackParts : rules[27]? = some (Set.range (fun (args : Σ a b c : Nat, Bool × Bool × Raw (a, b) × Raw (b, c)) =>
      match args with
      | ⟨a, _b, c, p, q, f, g⟩ => equation (raw.odd (raw.stack (raw.part p f) (raw.part q g)))
          (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))))
  ruleOddTensorParts : rules[34]? = some (Set.range (fun (args : Σ a b c d : Nat, Bool × Bool × Raw (a, b) × Raw (c, d)) =>
      match args with
      | ⟨a, b, c, d, p, q, f, g⟩ => equation (raw.odd (raw.tensor (raw.part p f) (raw.part q g)))
          (if Bool.xor p q then (raw.tensor (raw.part p f) (raw.part q g)) else (raw.zero (a + c, b + d)))))
  ruleOddIdentity : rules[35]? = some (Set.range (fun (args : Nat) =>
      match args with
      | n => equation (raw.odd (raw.identity n))
          (raw.zero (n, n))))
  ruleSuperinterchange : rules[36]? = some (Set.range (fun (args : Σ a b c d e f : Nat, Bool × Bool × Bool × Bool × Raw (a, b) × Raw (b, c) × Raw (d, e) × Raw (e, f)) =>
      match args with
      | ⟨_a, _b, _c, _d, _e, _f, p, q, r, s, x, y, z, w⟩ => equation (raw.stack (raw.tensor (raw.part p x) (raw.part r z)) (raw.tensor (raw.part q y) (raw.part s w)))
          (raw.scale (if p && s then -1 else 1) (raw.tensor (raw.stack (raw.part p x) (raw.part q y)) (raw.stack (raw.part r z) (raw.part s w))))))
  ruleOddCup : rules[37]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.odd (raw.cup))
          (raw.zero (0, 2))))
  ruleOddCap : rules[38]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.odd (raw.cap))
          (raw.zero (2, 0))))
  ruleOddDot : rules[40]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.odd (raw.dot))
          (raw.zero (1, 1))))
  ruleOddToken : rules[41]? = some (Set.range (fun (args : Σ p : ZMod 2, ↥(grading p)) =>
      match args with
      | ⟨p, a⟩ => equation (raw.odd (raw.token a.1))
          (if p = 1 then (raw.token a.1) else (raw.zero (1, 1)))))
  ruleSnakeLeft : rules[44]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.stack (a := 1) (b := 3) (c := 1) (raw.tensor (a := 0) (b := 2) (c := 1) (d := 1) (raw.cup) (raw.identity 1)) (raw.tensor (a := 1) (b := 1) (c := 2) (d := 0) (raw.identity 1) (raw.cap)))
          (raw.identity 1)))
  ruleSnakeRight : rules[45]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.stack (a := 1) (b := 3) (c := 1) (raw.tensor (a := 1) (b := 1) (c := 0) (d := 2) (raw.identity 1) (raw.cup)) (raw.tensor (a := 2) (b := 0) (c := 1) (d := 1) (raw.cap) (raw.identity 1)))
          (raw.identity 1)))
  ruleTokenOne : rules[48]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.token 1)
          (raw.identity 1)))
  ruleTokenLinear : rules[49]? = some (Set.range (fun (args : K × K × A × A) =>
      match args with
      | ⟨k, l, a, b⟩ => equation (raw.token (k • a + l • b))
          (raw.add (raw.scale k (raw.token a)) (raw.scale l (raw.token b)))))
  ruleTokenMul : rules[50]? = some (Set.range (fun (args : A × A) =>
      match args with
      | ⟨a, b⟩ => equation (raw.stack (a := 1) (b := 1) (c := 1) (raw.token b) (raw.token a))
          (raw.token (a * b))))
  ruleTokenCap : rules[52]? = some (Set.range (fun (args : A) =>
      match args with
      | a => equation (raw.stack (a := 2) (b := 2) (c := 0) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.token a) (raw.identity 1)) (raw.cap))
          (raw.stack (a := 2) (b := 2) (c := 0) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.token (star a))) (raw.cap))))
  ruleDotToken : rules[55]? = some (Set.range (fun (args : A) =>
      match args with
      | a => equation (raw.stack (a := 1) (b := 1) (c := 1) (raw.dot) (raw.token a))
          (raw.stack (a := 1) (b := 1) (c := 1) (raw.token a) (raw.dot))))

set_option maxHeartbeats 2000000 in
private def ClosureRelations {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {Hom : (Nat × Nat) → Type*} (star : A → A) (hom : DiagramOperations K A Hom) : Prop :=
  let dotPower (n : Nat) : Hom (1, 1) :=
    Nat.rec (hom.identity 1) (fun _ previous => hom.stack previous hom.dot) n
  let diagramClosure (n : Nat) (a : A) : Hom (0, 0) :=
    hom.stack (hom.stack hom.cup (hom.tensor (hom.identity 1) (hom.stack (hom.token a) (dotPower n)))) hom.cap
  (∀ (k l : K) (a b : A), hom.token (k • a + l • b) = hom.add (hom.scale k (hom.token a)) (hom.scale l (hom.token b))) ∧
  hom.token 1 = hom.identity 1 ∧
  (∀ a b : A, hom.stack (hom.token b) (hom.token a) = hom.token (a * b)) ∧
  (∀ a : A, hom.stack (hom.tensor (hom.token a) (hom.identity 1)) hom.cap =
    hom.stack (hom.tensor (hom.identity 1) (hom.token (star a))) hom.cap) ∧
  (∀ a : A, hom.stack hom.cup (hom.tensor (hom.token a) (hom.identity 1)) =
    hom.stack hom.cup (hom.tensor (hom.identity 1) (hom.token (star a)))) ∧
  (∀ a : A, hom.stack (hom.token a) hom.dot = hom.stack hom.dot (hom.token a)) ∧
  (∀ n : Nat, hom.odd (hom.identity n) = hom.zero (n, n)) ∧
  hom.odd hom.cup = hom.zero (0, 2) ∧ hom.odd hom.cap = hom.zero (2, 0) ∧ hom.odd hom.dot = hom.zero (1, 1) ∧
  (∀ a : A, hom.odd (hom.token a) = hom.zero (1, 1)) ∧
  (∀ n : Nat, hom.odd (dotPower n) = hom.zero (1, 1)) ∧
  (∀ (n : Nat) (a : A), hom.odd (diagramClosure n a) = hom.zero (0, 0)) ∧
  (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
    (u : Hom (d, e)) (v : Hom (e, f)),
    hom.odd x = hom.zero (a, b) → hom.odd y = hom.zero (b, c) →
    hom.odd u = hom.zero (d, e) → hom.odd v = hom.zero (e, f) →
    hom.stack (hom.tensor x u) (hom.tensor y v) = hom.tensor (hom.stack x y) (hom.stack u v))

set_option maxHeartbeats 2000000 in
private theorem sourceRelations_of_families {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {Raw Hom : (Nat × Nat) → Type*}
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A Hom}
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : SourceFamilies F.1 F.2.2.1 raw rules) :
    ClosureRelations F.2.2.1 hom := by
  let grading := F.1
  let star := F.2.2.1
  unfold ClosureRelations
  intro dotPower diagramClosure
  -- Pure evenness and the grading direct sum put every label in degree zero.
  have evenToken (a : A) : Even hom (hom.token a) := by
    have ha : a ∈ grading 0 := by
      change a ∈ F.1 0
      rw [even_component K A F purelyEven]
      exact Submodule.mem_top
    simpa only [Even, if_neg (show (0 : ZMod 2) ≠ 1 by decide)] using
      P.odd_token 0 a (member_of_rule checks.ruleOddToken ⟨0, ⟨a, ha⟩⟩)
  have evenPart {b : Nat × Nat} {f : Hom b} (hf : Even hom f) : hom.part false f = f := by
    change hom.add f (hom.scale (-1) (hom.odd f)) = f
    have h₀ : hom.scale (-1) (hom.zero b) = hom.zero b :=
      P.scale_zero (-1) b (member_of_rule checks.ruleScaleZero (-1, ⟨b, raw.zero b⟩))
    rw [show hom.odd f = hom.zero b from hf, h₀]
    exact P.add_zero b (fun x => member_of_rule checks.ruleAddZero ⟨b, x⟩) f
  have L : EvenDiagramLaws hom := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b x
      exact P.identity_stack a b (fun f => member_of_rule checks.ruleIdentityStack ⟨(a, b), f⟩) x
    · intro a b x
      exact P.stack_identity a b (fun f => member_of_rule checks.ruleStackIdentity ⟨(a, b), f⟩) x
    · intro a b c d x y z
      exact P.stack_assoc a b c d
        (fun f g h => member_of_rule checks.ruleStackAssoc ⟨a, b, c, d, f, g, h⟩) x y z
    · intro a b
      exact P.tensor_identity_identity a b (member_of_rule checks.ruleTensorIdentityIdentity (a, b))
    · intro a b x
      exact P.identity_tensor a b (fun f => member_of_rule checks.ruleIdentityTensor ⟨(a, b), f⟩) x
    · intro a b x
      exact P.tensor_identity a b (fun f => member_of_rule checks.ruleTensorIdentity ⟨(a, b), f⟩) x
    · intro a b c d e f x y z
      exact P.tensor_assoc a b c d e f
        (fun u v w => member_of_rule checks.ruleTensorAssoc ⟨a, b, c, d, e, f, u, v, w⟩) x y z
    · exact P.snake_left (member_of_rule checks.ruleSnakeLeft ())
    · exact P.snake_right (member_of_rule checks.ruleSnakeRight ())
    · intro n
      exact P.odd_identity n (member_of_rule checks.ruleOddIdentity n)
    · exact P.odd_cup (member_of_rule checks.ruleOddCup ())
    · exact P.odd_cap (member_of_rule checks.ruleOddCap ())
    · intro a b c x y hx hy
      have h := P.odd_stack_parts a b c false false
        (fun f g => member_of_rule checks.ruleOddStackParts ⟨a, b, c, false, false, f, g⟩) x y
      rw [evenPart hx, evenPart hy] at h
      exact h
    · intro a b c d x y hx hy
      have h := P.odd_tensor_parts a b c d false false
        (fun f g => member_of_rule checks.ruleOddTensorParts ⟨a, b, c, d, false, false, f, g⟩) x y
      rw [evenPart hx, evenPart hy] at h
      exact h
    · intro a b c d e f x y u v hx hy hu hv
      have h := P.superinterchange a b c d e f false false false false
        (fun x y u v => member_of_rule checks.ruleSuperinterchange
          ⟨a, b, c, d, e, f, false, false, false, false, x, y, u, v⟩) x y u v
      rw [evenPart hx, evenPart hy, evenPart hu, evenPart hv] at h
      exact h.trans (P.one_scale (a + d, c + f)
        (fun t => member_of_rule checks.ruleOneScale ⟨(a + d, c + f), t⟩) _)
  have capSlide (a : A) :
      hom.stack (hom.tensor (hom.token a) (hom.identity 1)) hom.cap =
      hom.stack (hom.tensor (hom.identity 1) (hom.token (star a))) hom.cap :=
    P.token_cap star a (member_of_rule checks.ruleTokenCap a)
  have cupSlide (a : A) :
      hom.stack hom.cup (hom.tensor (hom.token a) (hom.identity 1)) =
      hom.stack hom.cup (hom.tensor (hom.identity 1) (hom.token (star a))) := by
    obtain ⟨_, _, _, _, _, _, _, _, involutive, _, _⟩ := F.2.2.2
    have h := capSlide (star a)
    have hstar : star (star a) = a := involutive a
    rw [hstar] at h
    exact cup_slide hom L (hom.token a) (hom.token (star a)) (evenToken a) (evenToken (star a)) h
  have evenDot : Even hom hom.dot := P.odd_dot (member_of_rule checks.ruleOddDot ())
  have evenPower (n : Nat) : Even hom (dotPower n) := by
    induction n with
    | zero => exact L.even_identity 1
    | succ n ih => exact L.even_stack ih evenDot
  have evenClosure (n : Nat) (a : A) : Even hom (diagramClosure n a) :=
    L.even_stack (L.even_stack L.even_cup
      (L.even_tensor (L.even_identity 1) (L.even_stack (evenToken a) (evenPower n))))
      L.even_cap
  exact ⟨fun k l a b => P.token_linear k l a b (member_of_rule checks.ruleTokenLinear (k, l, a, b)),
    P.token_one (member_of_rule checks.ruleTokenOne ()),
    fun a b => P.token_mul a b (member_of_rule checks.ruleTokenMul (a, b)),
    capSlide, cupSlide, fun a => (P.dot_token a (member_of_rule checks.ruleDotToken a)).symm,
    L.even_identity, L.even_cup, L.even_cap, evenDot, evenToken, evenPower, evenClosure,
    L.interchange⟩


set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
/-- Connect the registered quotient descent, relation validity and
surjectivity certificates to the operations of §2, equation (4).
The indexed families are checked in the presentation at the call site. -/
private theorem sourceRelations_from_certificates :
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (_purelyEven : F.1 1 = ⊥),
  let grading := F.1
  let star := F.2.2.1
  let Boundary := Nat × Nat
  let GeneratingArrow := Nat ⊕ Fin 4 ⊕ A
  let LinearOperation := Boundary ⊕ (Boundary × K) ⊕ Boundary ⊕ Boundary
  let GluingOperation := (Nat × Nat × Nat) ⊕ (Boundary × Boundary)
  let Operation := GeneratingArrow ⊕ LinearOperation ⊕ GluingOperation
  let shape : Operation → Boundary × List Boundary := fun
    | .inl (.inl n) => ((n, n), [])
    | .inl (.inr (.inl i)) =>
      (if i = 0 then (0, 2) else if i = 1 then (2, 0) else if i = 2 then (2, 2) else (1, 1), [])
    | .inl (.inr (.inr _)) => ((1, 1), [])
    | .inr (.inl (.inl b)) => (b, [])
    | .inr (.inl (.inr (.inl (b, _)))) => (b, [b])
    | .inr (.inl (.inr (.inr (.inl b)))) => (b, [b, b])
    | .inr (.inl (.inr (.inr (.inr b)))) => (b, [b])
    | .inr (.inr (.inl (a, b, c))) => ((a, c), [(a, b), (b, c)])
    | .inr (.inr (.inr ((a, b), (c, d)))) => ((a + c, b + d), [(a, b), (c, d)])
  let Inputs (o : Operation) := Fin (List.length (shape o).2)
  let SortOf (o : Operation) (i : Inputs o) : Boundary := List.get (shape o).2 i
  let Tree := WType Inputs
  let inspect : Tree → Boundary × Prop := WType.elim (Boundary × Prop)
    (fun node => ((shape node.1).1, ∀ i, (node.2 i).1 = SortOf node.1 i ∧ (node.2 i).2))
  let Raw (b : Boundary) := {t : Tree // (inspect t).1 = b ∧ (inspect t).2}
  let make : ∀ o : Operation, (∀ i : Inputs o, Raw (SortOf o i)) → Raw (shape o).1 :=
    fun o xs => ⟨WType.mk o (fun i => (xs i).1), ⟨rfl, fun i => (xs i).2⟩⟩
  let Operations (H : Boundary → Type _) :=
    ∀ o : Operation, (∀ i : Inputs o, H (SortOf o i)) → H (shape o).1
  let identity {H : Boundary → Type _} (op : Operations H) (n : Nat) : H (n, n) :=
    op (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup {H : Boundary → Type _} (op : Operations H) : H (0, 2) :=
    op (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap {H : Boundary → Type _} (op : Operations H) : H (2, 0) :=
    op (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    op (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot {H : Boundary → Type _} (op : Operations H) : H (1, 1) :=
    op (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token {H : Boundary → Type _} (op : Operations H) (a : A) : H (1, 1) :=
    op (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let zero {H : Boundary → Type _} (op : Operations H) (b : Boundary) : H b :=
    op (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let scale {H : Boundary → Type _} (op : Operations H) {b : Boundary} (k : K) (f : H b) : H b :=
    op (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let add {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f g : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inl b))))) (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let odd {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {H : Boundary → Type _} (op : Operations H) {a b c : Nat}
      (lower : H (a, b)) (upper : H (b, c)) : H (a, c) :=
    op (.inr (.inr (.inl (a, b, c)))) (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {H : Boundary → Type _} (op : Operations H) {a b c d : Nat}
      (left : H (a, b)) (right : H (c, d)) : H (a + c, b + d) :=
    op (.inr (.inr (.inr ((a, b), (c, d))))) (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let raw : DiagramOperations K A Raw :=
    { identity := @identity Raw make
      cup := @cup Raw make
      cap := @cap Raw make
      cross := @cross Raw make
      dot := @dot Raw make
      token := @token Raw make
      zero := @zero Raw make
      scale := @scale Raw make
      add := @add Raw make
      odd := @odd Raw make
      stack := @stack Raw make
      tensor := @tensor Raw make }
  let Equation (H : Boundary → Type _) := Σ b : Boundary, H b × H b
  ∀ {Hom : Boundary → Type _} (op : Operations Hom)
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Equation Raw))},
    (∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
      op o (fun i => diagram (x i)) = diagram (make o x)) →
    (∀ e ∈ {e | ∃ family ∈ rules, e ∈ family}, diagram e.2.1 = diagram e.2.2) →
    (∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f) →
    SourceFamilies grading star raw rules →
  let hom : DiagramOperations K A Hom :=
    { identity := @identity Hom op
      cup := @cup Hom op
      cap := @cap Hom op
      cross := @cross Hom op
      dot := @dot Hom op
      token := @token Hom op
      zero := @zero Hom op
      scale := @scale Hom op
      add := @add Hom op
      odd := @odd Hom op
      stack := @stack Hom op
      tensor := @tensor Hom op }
  ClosureRelations star hom := by
  intro K A _ _ _ F purelyEven grading star
  intro Boundary GeneratingArrow LinearOperation GluingOperation Operation shape Inputs SortOf
  intro Tree inspect Raw make Operations identity cup cap cross dot token zero scale add odd
  intro stack tensor raw Equation Hom op diagram rules descent valid surj
  intro checks hom
  have P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family} := by
    refine ⟨surj, fun b f g h => valid ⟨b, f, g⟩ h, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine (descent (.inl (.inl n)) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inl n))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 0))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 0)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 1))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 1)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 2))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 2)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 3))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 3)))) (funext (fun i => Fin.elim0 i))
    · intro a
      refine (descent (.inl (.inr (.inr a))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inr a)))) (funext (fun i => Fin.elim0 i))
    · intro b
      refine (descent (.inr (.inl (.inl b))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inr (.inl (.inl b)))) (funext (fun i => Fin.elim0 i))
    · intro b k f
      let code : Operation := .inr (.inl (.inr (.inl (b, k))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro b f g
      let code : Operation := .inr (.inl (.inr (.inr (.inl b))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro b f
      let code : Operation := .inr (.inl (.inr (.inr (.inr b))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro a b c f g
      let code : Operation := .inr (.inr (.inl (a, b, c)))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro a b c d f g
      let code : Operation := .inr (.inr (.inr ((a, b), (c, d))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact sourceRelations_of_families F purelyEven P checks

end RightTokenClosure

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
/-- The exact missing obligation in the reviewed right-token closure.
Equation (4) stacks its right-leg token below the dot power. The token
and cap equations come from (3.2), dot commutation from (3.12), and the
cup equation (Lemma 3.2, (3.4)) follows by bending with the two (3.1) snakes. -/
theorem RightTokenClosure_sourceRelations :
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (_purelyEven : F.1 1 = ⊥),
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zero b)
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let add {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scale {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let dotPower (n : Nat) : Hom (1, 1) :=
    Nat.rec (identity 1) (fun _ previous => stack previous dot) n
  let diagramClosure (n : Nat) (a : A) : Hom (0, 0) :=
    stack (stack cup (tensor (identity 1) (stack (token a) (dotPower n)))) cap
  (∀ (k l : K) (a b : A), token (k • a + l • b) = add (scale k (token a)) (scale l (token b))) ∧
  token 1 = identity 1 ∧
  (∀ a b : A, stack (token b) (token a) = token (a * b)) ∧
  (∀ a : A, stack (tensor (token a) (identity 1)) cap =
    stack (tensor (identity 1) (token (F.2.2.1 a))) cap) ∧
  (∀ a : A, stack cup (tensor (token a) (identity 1)) =
    stack cup (tensor (identity 1) (token (F.2.2.1 a)))) ∧
  (∀ a : A, stack (token a) dot = stack dot (token a)) ∧
  (∀ n : Nat, odd (identity n) = zero (n, n)) ∧
  odd cup = zero (0, 2) ∧ odd cap = zero (2, 0) ∧ odd dot = zero (1, 1) ∧
  (∀ a : A, odd (token a) = zero (1, 1)) ∧
  (∀ n : Nat, odd (dotPower n) = zero (1, 1)) ∧
  (∀ (n : Nat) (a : A), odd (diagramClosure n a) = zero (0, 0)) ∧
  (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
    (u : Hom (d, e)) (v : Hom (e, f)),
    odd x = zero (a, b) → odd y = zero (b, c) →
    odd u = zero (d, e) → odd v = zero (e, f) →
    stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) := by
  intro K A _ _ _ F purelyEven presentation apply zero Hom identity cup cap dot token
  intro add scale odd stack tensor dotPower diagramClosure
  exact RightTokenClosure.sourceRelations_from_certificates K A F purelyEven
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
noncomputable def RightTokenClosure : (
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (_purelyEven : F.1 1 = ⊥),
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zero b)
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let add {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scale {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let dotPower (n : Nat) : Hom (1, 1) :=
    Nat.rec (identity 1) (fun _ previous => stack previous dot) n
  let diagramClosure (n : Nat) (a : A) : Hom (0, 0) :=
    stack (stack cup (tensor (identity 1) (stack (token a) (dotPower n)))) cap
  { closure : Nat → A → Hom (0, 0) //
    (∀ (n : Nat) (a : A), closure n a = diagramClosure n a) ∧
      (∀ (k l : K) (a b : A), token (k • a + l • b) = add (scale k (token a)) (scale l (token b))) ∧
      token 1 = identity 1 ∧
      (∀ a b : A, stack (token b) (token a) = token (a * b)) ∧
      (∀ a : A, stack (tensor (token a) (identity 1)) cap =
        stack (tensor (identity 1) (token (F.2.2.1 a))) cap) ∧
      (∀ a : A, stack cup (tensor (token a) (identity 1)) =
        stack cup (tensor (identity 1) (token (F.2.2.1 a)))) ∧
      (∀ a : A, stack (token a) dot = stack dot (token a)) ∧
      (∀ n : Nat, odd (identity n) = zero (n, n)) ∧
      odd cup = zero (0, 2) ∧ odd cap = zero (2, 0) ∧ odd dot = zero (1, 1) ∧
      (∀ a : A, odd (token a) = zero (1, 1)) ∧
      (∀ n : Nat, odd (dotPower n) = zero (1, 1)) ∧
      (∀ (n : Nat) (a : A), odd (closure n a) = zero (0, 0)) ∧
      (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
        (u : Hom (d, e)) (v : Hom (e, f)),
        odd x = zero (a, b) → odd y = zero (b, c) →
        odd u = zero (d, e) → odd v = zero (e, f) →
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) }
) :=
(fun K A _ _ _ F purelyEven => by
  intro presentation apply zero Hom identity cup cap dot token add scale odd stack tensor dotPower diagramClosure
  refine ⟨diagramClosure, fun _ _ => rfl, ?_⟩
  exact (show
      (∀ (k l : K) (a b : A), token (k • a + l • b) = add (scale k (token a)) (scale l (token b))) ∧
      token 1 = identity 1 ∧
      (∀ a b : A, stack (token b) (token a) = token (a * b)) ∧
      (∀ a : A, stack (tensor (token a) (identity 1)) cap =
        stack (tensor (identity 1) (token (F.2.2.1 a))) cap) ∧
      (∀ a : A, stack cup (tensor (token a) (identity 1)) =
        stack cup (tensor (identity 1) (token (F.2.2.1 a)))) ∧
      (∀ a : A, stack (token a) dot = stack dot (token a)) ∧
      (∀ n : Nat, odd (identity n) = zero (n, n)) ∧
      odd cup = zero (0, 2) ∧ odd cap = zero (2, 0) ∧ odd dot = zero (1, 1) ∧
      (∀ a : A, odd (token a) = zero (1, 1)) ∧
      (∀ n : Nat, odd (dotPower n) = zero (1, 1)) ∧
      (∀ (n : Nat) (a : A), odd (diagramClosure n a) = zero (0, 0)) ∧
      (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
        (u : Hom (d, e)) (v : Hom (e, f)),
        odd x = zero (a, b) → odd y = zero (b, c) →
        odd u = zero (d, e) → odd v = zero (e, f) →
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) from
    _root_.RightTokenClosure_sourceRelations K A F purelyEven))

/- Actual native proof support: CyclicTokenClosure; prepared source SHA256 9b9ead6df66c4d5396f1102b2a2ba2604cac811302edf28b02f7e5044543cbee -/
namespace CyclicTokenClosure

/-
Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture,
p. 2, Lemma 2.1, numbered proof steps 1–4. The registered RightTokenClosure
supplies the exact right-leg closure, source equations and even interchange.
The presentation's descent and equation certificates supply the remaining laws.

The cap–exchange–cup argument adapts CategoryTheory.RawMonoidal.bubble_cyclic
in the audited PresentedCore.lean at b79466287cd5dae6cd03293ff11aa8d2b8848d19.
It is checked here on the full presentation's operations, with the bend
equations and all evenness hypotheses explicit. The prototype's left-leg
closure and its separate linearized quotient are specific to that prototype.
The kernel argument uses Mathlib's Submodule.span_le on the actual unit Hom.

Literature defect addressed downstream: Samchuck-Schnarch, arXiv:2403.09103v2,
Definition 4.3 (p. 20) and Conjecture 4.4 (p. 21), propose a universal basis
containing the admissible decorated diagrams. With the manuscript's full
C[S3] eigenspace bases, the permitted label (12) − (23) is a commutator.
The vanishing below applies to its undotted closure and to the two-dot
version in docs/literature-errors.md. The resulting decorated (1,1) zero
member refutes the printed conjecture. Lemma 2.1 retains its original scope.
-/

open AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000 in
private structure DiagramLaws {K A : Type*} [Field K]
    {H : (Nat × Nat) → Type*} (op : DiagramOperations K A H) : Prop where
  identity_stack {a b : Nat} (x : H (a, b)) : op.stack (op.identity a) x = x
  stack_identity {a b : Nat} (x : H (a, b)) : op.stack x (op.identity b) = x
  stack_assoc {a b c d : Nat} (x : H (a, b)) (y : H (b, c)) (z : H (c, d)) :
    op.stack (op.stack x y) z = op.stack x (op.stack y z)
  add_stack {a b c : Nat} (x y : H (a, b)) (z : H (b, c)) :
    op.stack (op.add x y) z = op.add (op.stack x z) (op.stack y z)
  stack_add {a b c : Nat} (x : H (a, b)) (y z : H (b, c)) :
    op.stack x (op.add y z) = op.add (op.stack x y) (op.stack x z)
  scale_stack {a b c : Nat} (k : K) (x : H (a, b)) (y : H (b, c)) :
    op.stack (op.scale k x) y = op.scale k (op.stack x y)
  stack_scale {a b c : Nat} (k : K) (x : H (a, b)) (y : H (b, c)) :
    op.stack x (op.scale k y) = op.scale k (op.stack x y)
  tensor_add (x : H (1, 1)) (y z : H (1, 1)) :
    op.tensor x (op.add y z) = op.add (op.tensor x y) (op.tensor x z)
  tensor_scale (k : K) (x y : H (1, 1)) :
    op.tensor x (op.scale k y) = op.scale k (op.tensor x y)
  even_stack (x y : H (1, 1)) :
    op.odd x = op.zero (1, 1) → op.odd y = op.zero (1, 1) →
    op.odd (op.stack x y) = op.zero (1, 1)
  add_assoc (x y z : H (0, 0)) : op.add (op.add x y) z = op.add x (op.add y z)
  add_comm (x y : H (0, 0)) : op.add x y = op.add y x
  add_zero (x : H (0, 0)) : op.add x (op.zero (0, 0)) = x
  add_neg (x : H (0, 0)) : op.add x (op.scale (-1) x) = op.zero (0, 0)
  scale_add (k : K) (x y : H (0, 0)) :
    op.scale k (op.add x y) = op.add (op.scale k x) (op.scale k y)
  add_scale (k l : K) (x : H (0, 0)) :
    op.scale (k + l) x = op.add (op.scale k x) (op.scale l x)
  mul_scale (k l : K) (x : H (0, 0)) : op.scale (k * l) x = op.scale k (op.scale l x)
  one_scale (x : H (0, 0)) : op.scale 1 x = x

set_option maxHeartbeats 2000000 in
private abbrev dotPower {K A : Type*} {H : (Nat × Nat) → Type*}
    (op : DiagramOperations K A H) (n : Nat) : H (1, 1) :=
  Nat.rec (op.identity 1) (fun _ previous => op.stack previous op.dot) n

set_option maxHeartbeats 2000000 in
private theorem rotate_token {K A : Type*} [Field K] {H : (Nat × Nat) → Type*}
    (op : DiagramOperations K A H) (laws : DiagramLaws op)
    (p t tStar : H (1, 1))
    (evenId : op.odd (op.identity 1) = op.zero (1, 1))
    (evenP : op.odd p = op.zero (1, 1))
    (evenT : op.odd t = op.zero (1, 1))
    (evenTStar : op.odd tStar = op.zero (1, 1))
    (interchange : ∀ (x y u v : H (1, 1)),
      op.odd x = op.zero (1, 1) → op.odd y = op.zero (1, 1) →
      op.odd u = op.zero (1, 1) → op.odd v = op.zero (1, 1) →
      op.stack (op.tensor x u) (op.tensor y v) = op.tensor (op.stack x y) (op.stack u v))
    (capSlide : op.stack (op.tensor (op.identity 1) t) op.cap =
      op.stack (op.tensor tStar (op.identity 1)) op.cap)
    (cupSlide : op.stack op.cup (op.tensor tStar (op.identity 1)) =
      op.stack op.cup (op.tensor (op.identity 1) t)) :
    op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack p t))) op.cap =
    op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack t p))) op.cap := by
  let i := op.identity 1
  let right (x : H (1, 1)) : H (2, 2) := op.tensor i x
  let left (x : H (1, 1)) : H (2, 2) := op.tensor x i
  have idLeft (x : H (1, 1)) : op.stack i x = x := laws.identity_stack x
  have idRight (x : H (1, 1)) : op.stack x i = x := laws.stack_identity x
  have rightStack (x y : H (1, 1)) (hx : op.odd x = op.zero (1, 1))
      (hy : op.odd y = op.zero (1, 1)) :
      op.stack (right x) (right y) = right (op.stack x y) := by
    simpa only [right, idLeft] using interchange i i x y evenId evenId hx hy
  have exchange : op.stack (right p) (left tStar) = op.stack (left tStar) (right p) := by
    calc
      _ = op.tensor tStar p := by
        simpa only [left, right, idLeft, idRight] using
          interchange i tStar p i evenId evenTStar evenP evenId
      _ = _ := by
        symm
        simpa only [left, right, idLeft, idRight] using
          interchange tStar i i p evenTStar evenId evenId evenP
  change op.stack (op.stack op.cup (right (op.stack p t))) op.cap =
    op.stack (op.stack op.cup (right (op.stack t p))) op.cap
  -- Manuscript §2, step 3. The cap, exchange, and cup calculation is in
  -- the source quotient. The affine dots stay in the symbolic right-leg arrow p.
  rw [← rightStack p t evenP evenT, ← rightStack t p evenT evenP]
  calc
    _ = op.stack (op.stack op.cup (right p)) (op.stack (right t) op.cap) := by
      simp only [laws.stack_assoc]
    _ = op.stack (op.stack op.cup (right p)) (op.stack (left tStar) op.cap) := by
      rw [show op.stack (right t) op.cap = op.stack (left tStar) op.cap from capSlide]
    _ = op.stack (op.stack op.cup (op.stack (left tStar) (right p))) op.cap := by
      rw [← laws.stack_assoc, laws.stack_assoc op.cup (right p) (left tStar), exchange]
    _ = op.stack (op.stack (op.stack op.cup (left tStar)) (right p)) op.cap := by
      rw [laws.stack_assoc op.cup (left tStar) (right p)]
    _ = _ := by
      rw [show op.stack op.cup (left tStar) = op.stack op.cup (right t) from cupSlide,
        laws.stack_assoc op.cup (right t) (right p)]

set_option maxHeartbeats 2000000 in
private theorem of_relations {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {H : (Nat × Nat) → Type*} (op : DiagramOperations K A H) (laws : DiagramLaws op)
    (star : A → A) (starStar : Function.Involutive star) (β : Nat → A → H (0, 0))
    (formula : ∀ n a, β n a =
      op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack (op.token a) (dotPower op n)))) op.cap)
    (linearToken : ∀ (k l : K) (a b : A),
      op.token (k • a + l • b) = op.add (op.scale k (op.token a)) (op.scale l (op.token b)))
    (mulToken : ∀ a b, op.stack (op.token b) (op.token a) = op.token (a * b))
    (capSlide : ∀ a, op.stack (op.tensor (op.token a) (op.identity 1)) op.cap =
      op.stack (op.tensor (op.identity 1) (op.token (star a))) op.cap)
    (cupSlide : ∀ a, op.stack op.cup (op.tensor (op.token a) (op.identity 1)) =
      op.stack op.cup (op.tensor (op.identity 1) (op.token (star a))))
    (commuteDot : ∀ a, op.stack (op.token a) op.dot = op.stack op.dot (op.token a))
    (evenId : op.odd (op.identity 1) = op.zero (1, 1))
    (evenToken : ∀ a, op.odd (op.token a) = op.zero (1, 1))
    (evenPower : ∀ n, op.odd (dotPower op n) = op.zero (1, 1))
    (interchange : ∀ (x y u v : H (1, 1)),
      op.odd x = op.zero (1, 1) → op.odd y = op.zero (1, 1) →
      op.odd u = op.zero (1, 1) → op.odd v = op.zero (1, 1) →
      op.stack (op.tensor x u) (op.tensor y v) = op.tensor (op.stack x y) (op.stack u v)) :
    ∀ n : Nat,
      (∀ (k l : K) (a b : A), β n (k • a + l • b) = op.add (op.scale k (β n a)) (op.scale l (β n b))) ∧
      (∀ a b : A, β n (a * b) = β n (b * a)) ∧
      (∀ c : A, c ∈ Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a} → β n c = op.zero (0, 0)) := by
  -- Manuscript §2, step 1. Linearity in the token uses exactly four
  -- bilinear operations. The dot-power calculation is independent of that.
  have commutePower (a : A) (n : Nat) :
      op.stack (op.token a) (dotPower op n) = op.stack (dotPower op n) (op.token a) := by
    induction n with
    | zero => rw [show dotPower op 0 = op.identity 1 from rfl, laws.stack_identity, laws.identity_stack]
    | succ n ih =>
      change op.stack (op.token a) (op.stack (dotPower op n) op.dot) =
        op.stack (op.stack (dotPower op n) op.dot) (op.token a)
      rw [← laws.stack_assoc, ih, laws.stack_assoc, commuteDot, ← laws.stack_assoc]
  intro n
  have linear (k l : K) (a b : A) :
      β n (k • a + l • b) = op.add (op.scale k (β n a)) (op.scale l (β n b)) := by
    simp only [formula, linearToken, laws.add_stack, laws.stack_add, laws.tensor_add,
      laws.scale_stack, laws.stack_scale, laws.tensor_scale]
  -- Manuscript §2, step 2. Apply each bend to the starred label and
  -- use the involutivity in the supplied Frobenius data.
  have capRight (a : A) : op.stack (op.tensor (op.identity 1) (op.token a)) op.cap =
      op.stack (op.tensor (op.token (star a)) (op.identity 1)) op.cap := by
    simpa only [starStar a] using (capSlide (star a)).symm
  have cupRight (a : A) : op.stack op.cup (op.tensor (op.token (star a)) (op.identity 1)) =
      op.stack op.cup (op.tensor (op.identity 1) (op.token a)) := by
    simpa only [starStar a] using cupSlide (star a)
  have cyclic (a b : A) : β n (a * b) = β n (b * a) := by
    rw [formula, formula, ← mulToken a b, ← mulToken b a,
      laws.stack_assoc (op.token b) (op.token a), commutePower a n,
      ← laws.stack_assoc (op.token b) (dotPower op n),
      laws.stack_assoc (op.token a) (op.token b)]
    exact rotate_token op laws (op.stack (op.token b) (dotPower op n))
      (op.token a) (op.token (star a)) evenId (laws.even_stack _ _ (evenToken b) (evenPower n))
      (evenToken a) (evenToken (star a)) interchange (capRight a) (cupRight a)
  refine ⟨linear, cyclic, ?_⟩
  -- Manuscript §2, step 4. The presented zero, addition, and scale
  -- are definitionally the operations of this local module on Hom(0,0).
  letI : AddCommGroup (H (0, 0)) :=
    op.addCommGroup (0, 0) laws.add_assoc laws.add_comm laws.add_zero laws.add_neg
  letI : Module K (H (0, 0)) :=
    op.module (0, 0) laws.add_assoc laws.add_comm laws.add_zero laws.add_neg
      laws.scale_add laws.add_scale laws.mul_scale laws.one_scale
  have linear' (k l : K) (a b : A) :
      β n (k • a + l • b) = k • β n a + l • β n b := linear k l a b
  let βLinear : A →ₗ[K] H (0, 0) :=
    { toFun := β n
      map_add' := fun a b => by simpa only [one_smul] using linear' 1 1 a b
      map_smul' := fun k a => by
        simpa only [smul_zero, add_zero, zero_smul, RingHom.id_apply] using linear' k 0 a 0 }
  have spanInKernel : Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a} ≤ βLinear.ker :=
    Submodule.span_le.mpr (fun _ ⟨a, b, h⟩ => by
      rw [h]
      change a * b - b * a ∈ βLinear.ker
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.map_sub]
      exact sub_eq_zero.mpr (cyclic a b))
  exact fun _ hc => LinearMap.mem_ker.mp (spanInKernel hc)

end CyclicTokenClosure

namespace CyclicTokenClosure

open AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000 in
private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

set_option maxHeartbeats 2000000 in
private theorem member_of_rule {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} :=
  ⟨Set.range family, List.mem_of_getElem? h, ⟨arg, rfl⟩⟩

-- The numbered families here are the existing vector space, strict category,
-- bilinearity and grading equations of AffineFrobeniusBrauerPresentation.
set_option maxHeartbeats 2000000 in
private structure RuleFamilies {K A : Type*} [Field K]
    {Raw : (Nat × Nat) → Type*} (raw : DiagramOperations K A Raw)
    (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) : Prop where
  addAssoc : rules[0]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b × Raw b × Raw b) =>
        match args with
        | ⟨b, f, g, h⟩ => equation (raw.add (raw.add f g) h)
            (raw.add f (raw.add g h))))
  addComm : rules[1]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b × Raw b) =>
        match args with
        | ⟨b, f, g⟩ => equation (raw.add f g)
            (raw.add g f)))
  addZero : rules[2]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨b, f⟩ => equation (raw.add f (raw.zero b))
            f))
  addNeg : rules[3]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨b, f⟩ => equation (raw.add f (raw.scale (-1) f))
            (raw.zero b)))
  oneScale : rules[4]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨b, f⟩ => equation (raw.scale 1 f)
            f))
  scaleZero : rules[6]? = some (Set.range (fun (args : K × (Σ b : (Nat × Nat), Raw b)) =>
        match args with
        | ⟨k, ⟨b, f⟩⟩ => equation (raw.scale k (raw.zero b))
            (raw.zero b)))
  mulScale : rules[7]? = some (Set.range (fun (args : K × K × (Σ b : (Nat × Nat), Raw b)) =>
        match args with
        | ⟨k, l, ⟨b, f⟩⟩ => equation (raw.scale (k * l) f)
            (raw.scale k (raw.scale l f))))
  addScale : rules[8]? = some (Set.range (fun (args : K × K × (Σ b : (Nat × Nat), Raw b)) =>
        match args with
        | ⟨k, l, ⟨b, f⟩⟩ => equation (raw.scale (k + l) f)
            (raw.add (raw.scale k f) (raw.scale l f))))
  scaleAdd : rules[9]? = some (Set.range (fun (args : K × (Σ b : (Nat × Nat), Raw b × Raw b)) =>
        match args with
        | ⟨k, ⟨b, f, g⟩⟩ => equation (raw.scale k (raw.add f g))
            (raw.add (raw.scale k f) (raw.scale k g))))
  identityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
            f))
  stackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
            f))
  stackAssoc : rules[16]? = some (Set.range (fun (args : Σ a b c d : Nat, Raw (a, b) × Raw (b, c) × Raw (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, g, h⟩ => equation (raw.stack (raw.stack f g) h)
            (raw.stack f (raw.stack g h))))
  addStack : rules[23]? = some (Set.range (fun (args : Σ a b c : Nat, Raw (a, b) × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, f, f', g⟩ => equation (raw.stack (raw.add f f') g)
            (raw.add (raw.stack f g) (raw.stack f' g))))
  stackAdd : rules[24]? = some (Set.range (fun (args : Σ a b c : Nat, Raw (a, b) × Raw (b, c) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, f, g, g'⟩ => equation (raw.stack f (raw.add g g'))
            (raw.add (raw.stack f g) (raw.stack f g'))))
  scaleStack : rules[25]? = some (Set.range (fun (args : Σ a b c : Nat, K × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, k, f, g⟩ => equation (raw.stack (raw.scale k f) g)
            (raw.scale k (raw.stack f g))))
  stackScale : rules[26]? = some (Set.range (fun (args : Σ a b c : Nat, K × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, k, f, g⟩ => equation (raw.stack f (raw.scale k g))
            (raw.scale k (raw.stack f g))))
  oddStackParts : rules[27]? = some (Set.range (fun (args : Σ a b c : Nat, Bool × Bool × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, p, q, f, g⟩ => equation (raw.odd (raw.stack (raw.part p f) (raw.part q g)))
            (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))))
  tensorAdd : rules[31]? = some (Set.range (fun (args : Σ a b c d : Nat, Raw (a, b) × Raw (c, d) × Raw (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, g, g'⟩ => equation (raw.tensor f (raw.add g g'))
            (raw.add (raw.tensor f g) (raw.tensor f g'))))
  tensorScale : rules[33]? = some (Set.range (fun (args : Σ a b c d : Nat, K × Raw (a, b) × Raw (c, d)) =>
        match args with
        | ⟨a, b, c, d, k, f, g⟩ => equation (raw.tensor f (raw.scale k g))
            (raw.scale k (raw.tensor f g))))

set_option maxHeartbeats 2000000 in
private theorem laws_of_families {K A : Type*} [Field K] {Raw H : (Nat × Nat) → Type*}
    {raw : DiagramOperations K A Raw} {op : DiagramOperations K A H}
    {diagram : ∀ {b}, Raw b → H b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw op diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : RuleFamilies raw rules) : DiagramLaws op := by
  refine
    { identity_stack := ?_
      stack_identity := ?_
      stack_assoc := ?_
      add_stack := ?_
      stack_add := ?_
      scale_stack := ?_
      stack_scale := ?_
      tensor_add := ?_
      tensor_scale := ?_
      even_stack := ?_
      add_assoc := ?_
      add_comm := ?_
      add_zero := ?_
      add_neg := ?_
      scale_add := ?_
      add_scale := ?_
      mul_scale := ?_
      one_scale := ?_ }
  · intro a b x
    exact P.identity_stack a b (fun f => member_of_rule checks.identityStack ⟨(a, b), f⟩) x
  · intro a b x
    exact P.stack_identity a b (fun f => member_of_rule checks.stackIdentity ⟨(a, b), f⟩) x
  · intro a b c d x y z
    exact P.stack_assoc a b c d
      (fun f g h => member_of_rule checks.stackAssoc ⟨a, b, c, d, f, g, h⟩) x y z
  · intro a b c x y z
    exact P.add_stack a b c (fun f g h => member_of_rule checks.addStack ⟨a, b, c, f, g, h⟩) x y z
  · intro a b c x y z
    exact P.stack_add a b c (fun f g h => member_of_rule checks.stackAdd ⟨a, b, c, f, g, h⟩) x y z
  · intro a b c k x y
    exact P.scale_stack a b c k (fun f g => member_of_rule checks.scaleStack ⟨a, b, c, k, f, g⟩) x y
  · intro a b c k x y
    exact P.stack_scale a b c k (fun f g => member_of_rule checks.stackScale ⟨a, b, c, k, f, g⟩) x y
  · intro x y z
    exact P.tensor_add 1 1 1 1
      (fun f g h => member_of_rule checks.tensorAdd ⟨1, 1, 1, 1, f, g, h⟩) x y z
  · intro k x y
    exact P.tensor_scale 1 1 1 1 k
      (fun f g => member_of_rule checks.tensorScale ⟨1, 1, 1, 1, k, f, g⟩) x y
  · intro x y hx hy
    have evenPart (f : H (1, 1)) (hf : op.odd f = op.zero (1, 1)) : op.part false f = f := by
      change op.add f (op.scale (-1) (op.odd f)) = f
      have scaleZero := P.scale_zero (-1) (1, 1)
        (member_of_rule checks.scaleZero (-1, ⟨(1, 1), raw.zero (1, 1)⟩))
      rw [hf, scaleZero]
      exact P.add_zero (1, 1) (fun g => member_of_rule checks.addZero ⟨(1, 1), g⟩) f
    have h := P.odd_stack_parts 1 1 1 false false
      (fun f g => member_of_rule checks.oddStackParts ⟨1, 1, 1, false, false, f, g⟩) x y
    rw [evenPart x hx, evenPart y hy] at h
    exact h
  · exact P.add_assoc (0, 0) (fun f g h => member_of_rule checks.addAssoc ⟨(0, 0), f, g, h⟩)
  · exact P.add_comm (0, 0) (fun f g => member_of_rule checks.addComm ⟨(0, 0), f, g⟩)
  · exact P.add_zero (0, 0) (fun f => member_of_rule checks.addZero ⟨(0, 0), f⟩)
  · exact P.add_neg (0, 0) (fun f => member_of_rule checks.addNeg ⟨(0, 0), f⟩)
  · intro k
    exact P.scale_add k (0, 0) (fun f g => member_of_rule checks.scaleAdd (k, ⟨(0, 0), f, g⟩))
  · intro k l
    exact P.add_scale k l (0, 0) (fun f => member_of_rule checks.addScale (k, l, ⟨(0, 0), f⟩))
  · intro k l
    exact P.mul_scale k l (0, 0) (fun f => member_of_rule checks.mulScale (k, l, ⟨(0, 0), f⟩))
  · exact P.one_scale (0, 0) (fun f => member_of_rule checks.oneScale ⟨(0, 0), f⟩)

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
-- Use the same singleton constructors and descent, validity, and
-- representative certificates as RightTokenClosure. For this lemma
-- the additional families are the vector space and bilinearity laws.
private theorem laws_from_certificates :
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A],
  let Boundary := Nat × Nat
  let GeneratingArrow := Nat ⊕ Fin 4 ⊕ A
  let LinearOperation := Boundary ⊕ (Boundary × K) ⊕ Boundary ⊕ Boundary
  let GluingOperation := (Nat × Nat × Nat) ⊕ (Boundary × Boundary)
  let Operation := GeneratingArrow ⊕ LinearOperation ⊕ GluingOperation
  let shape : Operation → Boundary × List Boundary := fun
    | .inl (.inl n) => ((n, n), [])
    | .inl (.inr (.inl i)) =>
      (if i = 0 then (0, 2) else if i = 1 then (2, 0) else if i = 2 then (2, 2) else (1, 1), [])
    | .inl (.inr (.inr _)) => ((1, 1), [])
    | .inr (.inl (.inl b)) => (b, [])
    | .inr (.inl (.inr (.inl (b, _)))) => (b, [b])
    | .inr (.inl (.inr (.inr (.inl b)))) => (b, [b, b])
    | .inr (.inl (.inr (.inr (.inr b)))) => (b, [b])
    | .inr (.inr (.inl (a, b, c))) => ((a, c), [(a, b), (b, c)])
    | .inr (.inr (.inr ((a, b), (c, d)))) => ((a + c, b + d), [(a, b), (c, d)])
  let Inputs (o : Operation) := Fin (List.length (shape o).2)
  let SortOf (o : Operation) (i : Inputs o) : Boundary := List.get (shape o).2 i
  let Tree := WType Inputs
  let inspect : Tree → Boundary × Prop := WType.elim (Boundary × Prop)
    (fun node => ((shape node.1).1, ∀ i, (node.2 i).1 = SortOf node.1 i ∧ (node.2 i).2))
  let Raw (b : Boundary) := {t : Tree // (inspect t).1 = b ∧ (inspect t).2}
  let make : ∀ o : Operation, (∀ i : Inputs o, Raw (SortOf o i)) → Raw (shape o).1 :=
    fun o xs => ⟨WType.mk o (fun i => (xs i).1), ⟨rfl, fun i => (xs i).2⟩⟩
  let Operations (H : Boundary → Type _) :=
    ∀ o : Operation, (∀ i : Inputs o, H (SortOf o i)) → H (shape o).1
  let identity {H : Boundary → Type _} (op : Operations H) (n : Nat) : H (n, n) :=
    op (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup {H : Boundary → Type _} (op : Operations H) : H (0, 2) :=
    op (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap {H : Boundary → Type _} (op : Operations H) : H (2, 0) :=
    op (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    op (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot {H : Boundary → Type _} (op : Operations H) : H (1, 1) :=
    op (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token {H : Boundary → Type _} (op : Operations H) (a : A) : H (1, 1) :=
    op (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let zero {H : Boundary → Type _} (op : Operations H) (b : Boundary) : H b :=
    op (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let scale {H : Boundary → Type _} (op : Operations H) {b : Boundary} (k : K) (f : H b) : H b :=
    op (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let add {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f g : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inl b))))) (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let odd {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {H : Boundary → Type _} (op : Operations H) {a b c : Nat}
      (lower : H (a, b)) (upper : H (b, c)) : H (a, c) :=
    op (.inr (.inr (.inl (a, b, c)))) (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {H : Boundary → Type _} (op : Operations H) {a b c d : Nat}
      (left : H (a, b)) (right : H (c, d)) : H (a + c, b + d) :=
    op (.inr (.inr (.inr ((a, b), (c, d))))) (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let raw : DiagramOperations K A Raw :=
    { identity := @identity Raw make
      cup := @cup Raw make
      cap := @cap Raw make
      cross := @cross Raw make
      dot := @dot Raw make
      token := @token Raw make
      zero := @zero Raw make
      scale := @scale Raw make
      add := @add Raw make
      odd := @odd Raw make
      stack := @stack Raw make
      tensor := @tensor Raw make }
  let Equation (H : Boundary → Type _) := Σ b : Boundary, H b × H b
  ∀ {Hom : Boundary → Type _} (op : Operations Hom)
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Equation Raw))},
    (∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
      op o (fun i => diagram (x i)) = diagram (make o x)) →
    (∀ e ∈ {e | ∃ family ∈ rules, e ∈ family}, diagram e.2.1 = diagram e.2.2) →
    (∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f) →
    RuleFamilies raw rules →
  let hom : DiagramOperations K A Hom :=
    { identity := @identity Hom op
      cup := @cup Hom op
      cap := @cap Hom op
      cross := @cross Hom op
      dot := @dot Hom op
      token := @token Hom op
      zero := @zero Hom op
      scale := @scale Hom op
      add := @add Hom op
      odd := @odd Hom op
      stack := @stack Hom op
      tensor := @tensor Hom op }
  DiagramLaws hom := by
  intro K A _ _ _
  intro Boundary GeneratingArrow LinearOperation GluingOperation Operation shape Inputs SortOf
  intro Tree inspect Raw make Operations identity cup cap cross dot token zero scale add odd
  intro stack tensor raw Equation Hom op diagram rules descent valid surj
  intro checks hom
  have P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family} := by
    refine ⟨surj, fun b f g h => valid ⟨b, f, g⟩ h, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine (descent (.inl (.inl n)) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inl n))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 0))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 0)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 1))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 1)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 2))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 2)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 3))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 3)))) (funext (fun i => Fin.elim0 i))
    · intro a
      refine (descent (.inl (.inr (.inr a))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inr a)))) (funext (fun i => Fin.elim0 i))
    · intro b
      refine (descent (.inr (.inl (.inl b))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inr (.inl (.inl b)))) (funext (fun i => Fin.elim0 i))
    · intro b k f
      let code : Operation := .inr (.inl (.inr (.inl (b, k))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro b f g
      let code : Operation := .inr (.inl (.inr (.inr (.inl b))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro b f
      let code : Operation := .inr (.inl (.inr (.inr (.inr b))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro a b c f g
      let code : Operation := .inr (.inr (.inl (a, b, c)))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro a b c d f g
      let code : Operation := .inr (.inr (.inr ((a, b), (c, d))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact laws_of_families P checks

end CyclicTokenClosure

namespace CyclicTokenClosure

open AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000 in
private noncomputable def nativeOperations (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
    let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
    let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
    DiagramOperations K A Hom := by
  intro apply zeroAt Hom
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross : Hom (2, 2) :=
    apply (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let addAt {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scaleAt {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  exact
    { identity := identity
      cup := cup
      cap := cap
      cross := cross
      dot := dot
      token := token
      zero := zeroAt
      scale := @scaleAt
      add := @addAt
      odd := @odd
      stack := @stack
      tensor := @tensor }


set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
private theorem nativeLaws (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    DiagramLaws (nativeOperations K A F) := by
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
  exact laws_from_certificates K A
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩

end CyclicTokenClosure

set_option maxHeartbeats 2000000 in
theorem CyclicTokenClosure : (
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (purelyEven : F.1 1 = ⊥),
  let β := (_root_.RightTokenClosure K A F purelyEven).1
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
  let EndUnit := type_of% zero
  let add (f g : EndUnit) : EndUnit :=
    apply (.inr (.inl (.inr (.inr (.inl (0, 0))))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scale (k : K) (f : EndUnit) : EndUnit :=
    apply (.inr (.inl (.inr (.inl ((0, 0), k)))))
      (Fin.cases f (fun j => Fin.elim0 j))
  let commutators := Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a}
  ∀ n : Nat,
    (∀ (k l : K) (a b : A), β n (k • a + l • b) = add (scale k (β n a)) (scale l (β n b))) ∧
    (∀ a b : A, β n (a * b) = β n (b * a)) ∧
    (∀ c : A, c ∈ commutators → β n c = zero)
) :=
(by
  intro K A _ _ _ F purelyEven β apply zero EndUnit add scale commutators
  let op := CyclicTokenClosure.nativeOperations K A F
  have laws : CyclicTokenClosure.DiagramLaws op := CyclicTokenClosure.nativeLaws K A F
  have relations := (_root_.RightTokenClosure K A F purelyEven).2
  have starStar : Function.Involutive (fun a : A => F.2.2.1 a) :=
    F.2.2.2.2.2.2.2.2.2.2.2.1
  exact CyclicTokenClosure.of_relations op laws (fun a => F.2.2.1 a) starStar β
    relations.1 relations.2.1 relations.2.2.2.1 relations.2.2.2.2.1
    relations.2.2.2.2.2.1 relations.2.2.2.2.2.2.1 (relations.2.2.2.2.2.2.2.1 1)
    relations.2.2.2.2.2.2.2.2.2.2.2.1 relations.2.2.2.2.2.2.2.2.2.2.2.2.1
    (relations.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 1 1 1 1 1))

/- Actual native proof support: DecoratedBrauerMatchingSet; prepared source SHA256 f11c2593b8bddfe1b9fdb9988c419359898222eba6db8f9af86c8f9309baf02b -/
/-
Samchuck-Schnarch, arXiv:2403.09103v2, pp. 19–21 and Definition 4.3,
and Xiao, §1, first fix the complete family of undecorated representatives.
The value carries that family through unchanged. Each word is drawn in the
indexed quotient of AffineFrobeniusBrauerPresentation. A certified horizontal
cut places a nonempty bubble row between each cup-cap pair in either vertical
order. With one kind of bend absent the pairwise condition is vacuous, and
an empty chain needs no height constraint. Multiset.toList fixes an order for
each bubble multiset while retaining its labels and multiplicities, as the
source permits. The resulting set is the renderer's range. Its membership
certificates use the rendered diagrams themselves as witnesses.

The defect concerns the basis claim in the same source, Conjecture 4.4,
p. 21. In the purely even complex S3 group algebra, the allowed positive
eigenlabel (12) − (23) is a commutator. Token linearity, multiplication,
and the cup and cap slides yield cyclic closure. With dot-token commutation
they also yield cyclic two-dot closure. The two-dot placement documented in
docs/literature-errors.md is therefore an admissible zero member. The
manuscript uses an undotted witness. This definition implements the source
admissibility conventions and leaves the basis assertion to the later endpoint.
-/

set_option maxHeartbeats 2000000 in
noncomputable def DecoratedBrauerMatchingSet : (
∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p)
    (r s : _root_.Nat),
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
  let InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let Fits (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List Bubble) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble,
      {cut : Cut m rep // Fits m rep cut bubbles}
  let atCut (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
      (cut : Cut m rep) (fits : Fits m rep cut bubbles) : Decorations m rep :=
    ⟨marks, bubbles, cut, fits⟩
  let withoutBubbles (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) : Decorations m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : _root_.Nat × _root_.Nat) := typeOf (P.1 (.inr (.inl (.inl b))) (fun i => _root_.Fin.elim0 i))
  let identity (n : _root_.Nat) : Hom (n, n) := P.1 (.inl (.inl n)) (fun i => _root_.Fin.elim0 i)
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) (fun i => _root_.Fin.elim0 i)
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) (fun i => _root_.Fin.elim0 i)
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) (fun i => _root_.Fin.elim0 i)
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) (fun i => _root_.Fin.elim0 i)
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) (fun i => _root_.Fin.elim0 i)
  let stack {a b c : _root_.Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : _root_.Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)
  let evaluate (representative : ∀ m : Matching, Representative m) :
      Diagram representative → Hom (r, s) :=
    renderIn (H := Hom) identity cup cap cross dot token (@stack) (@tensor) representative
  -- The source fixes one normal word for every matching.
  ∀ givenRepresentative : (∀ m : Matching, Representative m),
  Σ representative : (∀ m : Matching, Representative m),
    Σ render : Diagram representative → Hom (r, s),
      {D : _root_.Set (Hom (r, s)) //
        (∀ d : Diagram representative, render d = evaluate representative d) ∧
        (∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
          (cut : Cut m (representative m)) (fits : Fits m (representative m) cut bubbles),
          render ⟨m, atCut m (representative m) marks bubbles cut fits⟩ ∈ D) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark),
          render ⟨m, withoutBubbles m (representative m) marks⟩ ∈ D) ∧
        representative = givenRepresentative}
) :=
(fun K A _ _ _ F JPlus JMinus => by
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro P typeOf Hom identity cup cap cross dot token stack tensor evaluate
  intro representative
  let render := evaluate representative
  let D := _root_.Set.range render
  exact ⟨representative, render, D, ⟨
    (show ∀ d : Diagram representative, render d = evaluate representative d
      from fun _ => rfl),
    (show ∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f
      from fun _ => _root_.Iff.rfl),
    (show ∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
        (cut : Cut m (representative m)) (fits : Fits m (representative m) cut bubbles),
        render ⟨m, atCut m (representative m) marks bubbles cut fits⟩ ∈ D
      from fun m marks bubbles cut fits =>
        ⟨⟨m, atCut m (representative m) marks bubbles cut fits⟩, rfl⟩),
    (show ∀ (m : Matching) (marks : StringOf m → Mark),
        render ⟨m, withoutBubbles m (representative m) marks⟩ ∈ D
      from fun m marks => ⟨⟨m, withoutBubbles m (representative m) marks⟩, rfl⟩),
    (show representative = representative from rfl)⟩⟩)

/- Actual native proof support: DecoratedThroughStringWithZeroBubble; prepared source SHA256 15c66030ed9dac27dafb6fa74e12b29f698cf250f443d4b1d1804eac5a54de8d -/
namespace ThroughStringWitness

-- Checked evaluator from GenericRendererOnly.lean at revision
-- ff8d2a8894fd84dfb20c5e7eb387901a3252042f (Apache-2.0).
-- Its symbolic Hom keeps the presented operations abstract during list
-- recursion. In the empty upper word, identity_transport identifies the
-- identity after the boundary-length cast. The singleton multiset retains
-- its unique bubble even with the source renderer's chosen order.
set_option maxHeartbeats 2000000 in
private theorem genericSourceThroughRenderer :
∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p),
  let r : _root_.Nat := 1
  let s : _root_.Nat := 1
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
  let InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let Fits (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List Bubble) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble,
      {cut : Cut m rep // Fits m rep cut bubbles}
  let atCut (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
      (cut : Cut m rep) (fits : Fits m rep cut bubbles) : Decorations m rep :=
    ⟨marks, bubbles, cut, fits⟩
  let withoutBubbles (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) : Decorations m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  ∀ (representative : ∀ m : Matching, Representative m) (m : Matching)
    (partnerBottom : m.1 0 = 1) (partnerTop : m.1 1 = 0)
    (emptyWord : (representative m).1 = [])
    (bottomEq : bottom m = [0]) (topEq : top m = [0])
    (iOne iA : JPlus) (evenZero : Even (0 : Nat)),
  let marks : StringOf m → Mark := fun _ => (.inl iOne, 0)
  let bubble : Bubble := ⟨(.inl iA, 0), evenZero⟩
  let cut : Cut m (representative m) :=
    ⟨[0], ([], []), emptyWord, bottomEq, topEq.symm⟩
  let fits : Fits m (representative m) cut [bubble] :=
    fun _ _ member => (List.not_mem_nil member).elim
  let d : Diagram representative := ⟨m, marks, [bubble], cut, fits⟩
  ∀ (H : Nat × Nat → Type*)
    (identity : ∀ n : Nat, H (n,n)) (cup : H (0,2)) (cap : H (2,0))
    (cross : H (2,2)) (dot : H (1,1)) (token : A → H (1,1))
    (stack : ∀ {a b c : Nat}, H (a,b) → H (b,c) → H (a,c))
    (tensor : ∀ {a b c d : Nat}, H (a,b) → H (c,d) → H (a+c,b+d)),
  let mark := stack (token (BPlus iOne : A)) (identity 1)
  let closure : H (0,0) :=
    stack (stack cup (tensor (identity 1)
      (stack (token (BPlus iA : A)) (identity 1)))) cap
  renderIn identity cup cap cross dot token (@stack) (@tensor) representative d =
    stack (stack (stack (stack (tensor (identity 0) mark) (identity 1))
      (tensor (identity 1) (tensor closure (identity 0)))) (identity 1))
      (tensor (identity 0) (identity 1))
 := by
  intro K A instField instRing instAlg F JPlus JMinus
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro representative m partnerBottom partnerTop emptyWord bottomEq topEq iOne iA evenZero
  intro marks bubble cut fits d H identity cup cap cross dot token stack tensor mark closure
  have identity_transport (n : Nat) (hn : n = 1)
      (h : H (n,n) = H (1,1)) : cast h (identity n) = identity 1 := by
    subst n
    rfl
  have topLength : (top m).length = 1 := congrArg List.length topEq
  have topIdentity (h : H ((top m).length, (top m).length) = H (1,1)) :
      cast h (identity (top m).length) = identity 1 :=
    identity_transport _ topLength h
  simp [renderIn, d, cut, marks, bubble, mark, closure, r, s, bottom, top,
    component, labelValue, partnerBottom, partnerTop, Multiset.coe_singleton,
    Multiset.toList_singleton, topIdentity]

set_option maxHeartbeats 2000000 in
abbrev Endpoint := Fin 2
set_option maxHeartbeats 2000000 in
abbrev Matching := {p : Equiv.Perm Endpoint // Function.Involutive p ∧ ∀ i, p i ≠ i}

set_option maxHeartbeats 2000000 in
private theorem partner_bottom (m : Matching) : m.1 0 = 1 :=
  Fin.eq_one_of_ne_zero (m.1 0) (m.2.2 0)

set_option maxHeartbeats 2000000 in
private theorem partner_top (m : Matching) : m.1 1 = 0 :=
  (congrArg m.1 (partner_bottom m).symm).trans (m.2.1 0)

set_option maxHeartbeats 2000000 in
private theorem through_match_involutive : Function.Involutive (Equiv.swap (0 : Endpoint) 1) := by
  intro i
  exact congrArg (fun p : Equiv.Perm Endpoint => p i) (Equiv.swap_swap 0 1)

set_option maxHeartbeats 2000000 in
abbrev throughMatching : Matching :=
  ⟨Equiv.swap 0 1, through_match_involutive, by
    apply (Fin.forall_fin_two (p := fun i : Fin 2 => Equiv.swap 0 1 i ≠ i)).mpr
    constructor
    · rw [Equiv.swap_apply_left]; decide
    · rw [Equiv.swap_apply_right]; decide⟩
set_option maxHeartbeats 2000000 in
abbrev StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
set_option maxHeartbeats 2000000 in
abbrev component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
set_option maxHeartbeats 2000000 in
abbrev bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange 1).map (fun i => (component m (_root_.Fin.castAdd 1 i)).1)
set_option maxHeartbeats 2000000 in
abbrev top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange 1).map (fun i => (component m (_root_.Fin.natAdd 1 i)).1)

-- A certified (1,1) representative necessarily draws the manuscript's
-- vertical strand. The two boundary lists name the same component.
set_option maxHeartbeats 2000000 in
private theorem bottom_eq (m : Matching) : bottom m = [0] := by
  change [min 0 (m.1 0)] = [0]
  rw [partner_bottom]
  rfl

set_option maxHeartbeats 2000000 in
private theorem top_eq (m : Matching) : top m = [0] := by
  change [min 1 (m.1 1)] = [0]
  rw [partner_top]
  rfl

set_option maxHeartbeats 2000000 in
def representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I

set_option maxHeartbeats 2000000 in
/-- Supply the complete family of vertical representatives to the native D constructor. -/
def completeThroughStringFamily
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    representativeFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1) := by
  unfold representativeFamilyType
  intro m
  refine ⟨[], (bottom_eq m).trans (top_eq m).symm, ?_⟩
  refine ⟨?_, fun _ => Nat.zero_le 1, fun _ _ => Nat.zero_le 1⟩
  intro tile ht
  exact (List.not_mem_nil ht).elim

set_option maxHeartbeats 2000000 in
private theorem native_word_empty
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ (rep : representativeFamilyType constructD) (m : Matching), (rep m).1 = [] := by
  intro constructD rep m
  have wf := (rep m).2
  generalize (rep m).1 = word at wf ⊢
  cases word with
  | nil => rfl
  | cons tile rest =>
    exfalso
    have width := congrArg List.length wf.1.1
    have allowed := wf.2.1 tile List.mem_cons_self
    rcases tile with ⟨left, right, move⟩
    rcases move with ⟨a, b⟩ | (a | a)
    · change 1 = ((left ++ [a,b]) ++ right).length at width
      simp only [List.length_append, List.length_cons, List.length_nil] at width
      omega
    · change 1 = ((left ++ [a,a]) ++ right).length at width
      simp only [List.length_append, List.length_cons, List.length_nil] at width
      omega
    · change a < m.1 a ∧ 1 ≤ a.val ∧ 1 ≤ (m.1 a).val at allowed
      have ha : a.val < (m.1 a).val := allowed.1
      have hb := (m.1 a).isLt
      omega

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000 in
private structure VerticalLaws {K A : Type} {H : Nat × Nat → Type}
    (op : DiagramOperations K A H) : Prop where
  unit_stack (f : H (0, 0)) : op.stack (op.identity 0) f = f
  stack_identity (f : H (1, 1)) : op.stack f (op.identity 1) = f
  identity_tensor (f : H (1, 1)) : op.tensor (a := 0) (b := 0) (op.identity 0) f = f
  tensor_unit (f : H (0, 0)) : op.tensor (c := 0) (d := 0) f (op.identity 0) = f
  tensor_identity (f : H (1, 1)) : op.tensor (c := 0) (d := 0) f (op.identity 0) = f
  tensor_zero (f : H (1, 1)) : op.tensor (c := 0) (d := 0) f (op.zero (0, 0)) = op.zero (1, 1)

set_option maxHeartbeats 2000000 in
private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

set_option maxHeartbeats 2000000 in
private theorem memberAt {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} := by
  obtain ⟨hi, hIndex⟩ := List.getElem?_eq_some_iff.mp h
  exact RuleProjection.mem_rule rules i hi family hIndex arg

-- Only the four unit laws and right tensor-zero are needed for steps 2–3.
set_option maxHeartbeats 2000000 in
private structure VerticalFamilies {K A : Type} {Raw : Nat × Nat → Type}
    (raw : DiagramOperations K A Raw)
    (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) : Prop where
  ruleIdentityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, _b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
          f))
  ruleStackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
          f))
  ruleIdentityTensor : rules[18]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, b⟩, f⟩ => equation (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f))
          f))
  ruleTensorIdentity : rules[19]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, _b⟩, f⟩ => equation (raw.tensor f (raw.identity 0))
          f))
  ruleTensorZero : rules[29]? = some (Set.range
    (fun (args : Σ a b c d : Nat, Raw (a, b)) =>
      match args with
      | ⟨a, b, c, d, f⟩ => equation (raw.tensor f (raw.zero (c, d)))
          (raw.zero (a + c, b + d))))

set_option maxHeartbeats 2000000 in
private theorem verticalLaws_of_families {K A : Type} {Raw H : Nat × Nat → Type}
    {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A H}
    {diagram : ∀ {b}, Raw b → H b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : VerticalFamilies raw rules) : VerticalLaws hom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.identity_stack 0 0 (fun f => memberAt checks.ruleIdentityStack ⟨(0, 0), f⟩)
  · exact P.stack_identity 1 1 (fun f => memberAt checks.ruleStackIdentity ⟨(1, 1), f⟩)
  · intro f
    exact P.identity_tensor 1 1 (fun g => memberAt checks.ruleIdentityTensor ⟨(1, 1), g⟩) f
  · exact P.tensor_identity 0 0 (fun f => memberAt checks.ruleTensorIdentity ⟨(0, 0), f⟩)
  · exact P.tensor_identity 1 1 (fun f => memberAt checks.ruleTensorIdentity ⟨(1, 1), f⟩)
  · exact P.tensor_zero 1 1 0 0 (fun f => memberAt checks.ruleTensorZero ⟨1, 1, 0, 0, f⟩)

set_option maxHeartbeats 2000000 in
private theorem verticalLaws_from_certificates :
∀ (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A],
  let Boundary := Nat × Nat
  let GeneratingArrow := Nat ⊕ Fin 4 ⊕ A
  let LinearOperation := Boundary ⊕ (Boundary × K) ⊕ Boundary ⊕ Boundary
  let GluingOperation := (Nat × Nat × Nat) ⊕ (Boundary × Boundary)
  let Operation := GeneratingArrow ⊕ LinearOperation ⊕ GluingOperation
  let shape : Operation → Boundary × List Boundary := fun
    | .inl (.inl n) => ((n, n), [])
    | .inl (.inr (.inl i)) =>
      (if i = 0 then (0, 2) else if i = 1 then (2, 0) else if i = 2 then (2, 2) else (1, 1), [])
    | .inl (.inr (.inr _)) => ((1, 1), [])
    | .inr (.inl (.inl b)) => (b, [])
    | .inr (.inl (.inr (.inl (b, _)))) => (b, [b])
    | .inr (.inl (.inr (.inr (.inl b)))) => (b, [b, b])
    | .inr (.inl (.inr (.inr (.inr b)))) => (b, [b])
    | .inr (.inr (.inl (a, b, c))) => ((a, c), [(a, b), (b, c)])
    | .inr (.inr (.inr ((a, b), (c, d)))) => ((a + c, b + d), [(a, b), (c, d)])
  let Inputs (o : Operation) := Fin (List.length (shape o).2)
  let SortOf (o : Operation) (i : Inputs o) : Boundary := List.get (shape o).2 i
  let Tree := WType Inputs
  let inspect : Tree → Boundary × Prop := WType.elim (Boundary × Prop)
    (fun node => ((shape node.1).1, ∀ i, (node.2 i).1 = SortOf node.1 i ∧ (node.2 i).2))
  let Raw (b : Boundary) := {t : Tree // (inspect t).1 = b ∧ (inspect t).2}
  let make : ∀ o : Operation, (∀ i : Inputs o, Raw (SortOf o i)) → Raw (shape o).1 :=
    fun o xs => ⟨WType.mk o (fun i => (xs i).1), ⟨rfl, fun i => (xs i).2⟩⟩
  let Operations (H : Boundary → Type _) :=
    ∀ o : Operation, (∀ i : Inputs o, H (SortOf o i)) → H (shape o).1
  let identity {H : Boundary → Type _} (op : Operations H) (n : Nat) : H (n, n) :=
    op (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup {H : Boundary → Type _} (op : Operations H) : H (0, 2) :=
    op (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap {H : Boundary → Type _} (op : Operations H) : H (2, 0) :=
    op (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    op (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot {H : Boundary → Type _} (op : Operations H) : H (1, 1) :=
    op (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token {H : Boundary → Type _} (op : Operations H) (a : A) : H (1, 1) :=
    op (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let zero {H : Boundary → Type _} (op : Operations H) (b : Boundary) : H b :=
    op (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let scale {H : Boundary → Type _} (op : Operations H) {b : Boundary} (k : K) (f : H b) : H b :=
    op (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let add {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f g : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inl b))))) (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let odd {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {H : Boundary → Type _} (op : Operations H) {a b c : Nat}
      (lower : H (a, b)) (upper : H (b, c)) : H (a, c) :=
    op (.inr (.inr (.inl (a, b, c)))) (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {H : Boundary → Type _} (op : Operations H) {a b c d : Nat}
      (left : H (a, b)) (right : H (c, d)) : H (a + c, b + d) :=
    op (.inr (.inr (.inr ((a, b), (c, d))))) (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let raw : DiagramOperations K A Raw :=
    { identity := @identity Raw make
      cup := @cup Raw make
      cap := @cap Raw make
      cross := @cross Raw make
      dot := @dot Raw make
      token := @token Raw make
      zero := @zero Raw make
      scale := @scale Raw make
      add := @add Raw make
      odd := @odd Raw make
      stack := @stack Raw make
      tensor := @tensor Raw make }
  let Equation (H : Boundary → Type _) := Σ b : Boundary, H b × H b
  ∀ {Hom : Boundary → Type _} (op : Operations Hom)
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Equation Raw))},
    (∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
      op o (fun i => diagram (x i)) = diagram (make o x)) →
    (∀ e ∈ {e | ∃ family ∈ rules, e ∈ family}, diagram e.2.1 = diagram e.2.2) →
    (∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f) →
    VerticalFamilies raw rules →
  let hom : DiagramOperations K A Hom :=
    { identity := @identity Hom op
      cup := @cup Hom op
      cap := @cap Hom op
      cross := @cross Hom op
      dot := @dot Hom op
      token := @token Hom op
      zero := @zero Hom op
      scale := @scale Hom op
      add := @add Hom op
      odd := @odd Hom op
      stack := @stack Hom op
      tensor := @tensor Hom op }
  VerticalLaws hom := by
  intro K A _ _ _
  intro Boundary GeneratingArrow LinearOperation GluingOperation Operation shape Inputs SortOf
  intro Tree inspect Raw make Operations identity cup cap cross dot token zero scale add odd
  intro stack tensor raw Equation Hom op diagram rules descent valid surj
  intro checks hom
  have P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family} := by
    refine ⟨surj, fun b f g h => valid ⟨b, f, g⟩ h, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine (descent (.inl (.inl n)) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inl n))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 0))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 0)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 1))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 1)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 2))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 2)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 3))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 3)))) (funext (fun i => Fin.elim0 i))
    · intro a
      refine (descent (.inl (.inr (.inr a))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inr a)))) (funext (fun i => Fin.elim0 i))
    · intro b
      refine (descent (.inr (.inl (.inl b))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inr (.inl (.inl b)))) (funext (fun i => Fin.elim0 i))
    · intro b k f
      let code : Operation := .inr (.inl (.inr (.inl (b, k))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro b f g
      let code : Operation := .inr (.inl (.inr (.inr (.inl b))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro b f
      let code : Operation := .inr (.inl (.inr (.inr (.inr b))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro a b c f g
      let code : Operation := .inr (.inr (.inl (a, b, c)))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro a b c d f g
      let code : Operation := .inr (.inr (.inr ((a, b), (c, d))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact verticalLaws_of_families P checks
set_option maxHeartbeats 2000000 in
private noncomputable def verticalOperations (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
    let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
    let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
    DiagramOperations K A Hom := by
  intro apply zeroAt Hom
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross : Hom (2, 2) :=
    apply (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let addAt {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scaleAt {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  exact
    { identity := identity
      cup := cup
      cap := cap
      cross := cross
      dot := dot
      token := token
      zero := zeroAt
      scale := @scaleAt
      add := @addAt
      odd := @odd
      stack := @stack
      tensor := @tensor }


set_option maxHeartbeats 4000000 in
private theorem verticalLaws (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    VerticalLaws (verticalOperations K A F) := by
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
  -- Specialize the checked RuleProjection lemmas to the native descent,
  -- defining-relations and raw-representative certificates.
  exact verticalLaws_from_certificates K A
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl⟩

end ThroughStringWitness

namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000 in
private theorem reduce_vertical_composite {K A : Type} {H : Nat × Nat → Type}
    (op : DiagramOperations K A H) (laws : VerticalLaws op)
    (label : A) (bubble : H (0, 0))
    (interchange :
      op.stack (a := 1) (b := 1) (c := 1)
        (op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.token label) (op.identity 0))
        (op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.identity 1) bubble) =
      op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
        (op.stack (op.token label) (op.identity 1))
        (op.stack (op.identity 0) bubble)) :
    let I := op.identity
    let S := op.stack (a := 1) (b := 1) (c := 1)
    let T := op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
    let L := op.tensor (a := 0) (b := 0) (c := 1) (d := 1)
    let U := op.tensor (a := 0) (b := 0) (c := 0) (d := 0)
    S (S (S (S (L (I 0) (S (op.token label) (I 1))) (I 1))
      (T (I 1) (U bubble (I 0)))) (I 1)) (L (I 0) (I 1)) =
      T (op.token label) bubble := by
  dsimp only
  rw [laws.identity_tensor (op.stack (op.token label) (op.identity 1)),
    laws.identity_tensor (op.identity 1), laws.stack_identity, laws.stack_identity,
    laws.stack_identity, laws.tensor_unit, laws.stack_identity]
  rw [laws.tensor_identity, laws.stack_identity, laws.unit_stack] at interchange
  exact interchange

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

-- Use the presentation and rendering certificates through their types.

set_option maxHeartbeats 2000000 in
/-- Render the actual singleton cut and use it as the witness in D's certified range.
The generic calculation uses the returned representative, the empty word and
singleton boundary lists, both partner equations, the positive labels and Even 0,
and all eight operations on the native quotient. -/
private theorem nativeThroughMember :
∀ (K : Type) (A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (purelyEven : F.1 1 = ⊥) (JPlus JMinus : Type),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p),
  let r : _root_.Nat := 1
  let s : _root_.Nat := 1
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
  let InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let Fits (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List Bubble) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble,
      {cut : Cut m rep // Fits m rep cut bubbles}
  let atCut (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
      (cut : Cut m rep) (fits : Fits m rep cut bubbles) : Decorations m rep :=
    ⟨marks, bubbles, cut, fits⟩
  let withoutBubbles (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) : Decorations m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : _root_.Nat × _root_.Nat) := typeOf (P.1 (.inr (.inl (.inl b))) (fun i => _root_.Fin.elim0 i))
  let identity (n : _root_.Nat) : Hom (n, n) := P.1 (.inl (.inl n)) (fun i => _root_.Fin.elim0 i)
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) (fun i => _root_.Fin.elim0 i)
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) (fun i => _root_.Fin.elim0 i)
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) (fun i => _root_.Fin.elim0 i)
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) (fun i => _root_.Fin.elim0 i)
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) (fun i => _root_.Fin.elim0 i)
  let stack {a b c : _root_.Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : _root_.Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)
  let evaluate (representative : ∀ m : Matching, Representative m) :
      Diagram representative → Hom (r, s) :=
    renderIn (H := Hom) identity cup cap cross dot token (@stack) (@tensor) representative
  let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
    BPlus BMinus plusHomogeneous minusHomogeneous 1 1
  ∀ givenRepresentative : (∀ m : Matching, Representative m),
  let result := constructD givenRepresentative
  let representative := result.1
  ∀ (m : Matching)
    (partnerBottom : m.1 0 = 1) (partnerTop : m.1 1 = 0)
    (emptyWord : (representative m).1 = [])
    (bottomEq : bottom m = [0]) (topEq : top m = [0])
    (a : A) (iOne iA : JPlus) (evenZero : Even (0 : Nat))
    (oneLabel : (BPlus iOne : A) = 1) (bubbleLabel : (BPlus iA : A) = a),
  let marks : StringOf m → Mark := fun _ => (.inl iOne, 0)
  let bubble : Bubble := ⟨(.inl iA, 0), evenZero⟩
  let cut : Cut m (representative m) :=
    ⟨[0], ([], []), emptyWord, bottomEq, topEq.symm⟩
  let fits : Fits m (representative m) cut [bubble] :=
    fun _ _ member => (List.not_mem_nil member).elim
  let d : Diagram representative := ⟨m, marks, [bubble], cut, fits⟩
  let mark := stack (token (BPlus iOne : A)) (identity 1)
  let closure : Hom (0,0) :=
    stack (stack cup (tensor (identity 1)
      (stack (token (BPlus iA : A)) (identity 1)))) cap
  let flat : Hom (1, 1) :=
    stack (stack (stack (stack (tensor (identity 0) mark) (identity 1))
      (tensor (identity 1) (tensor closure (identity 0)))) (identity 1))
      (tensor (identity 0) (identity 1))
  let R := _root_.RightTokenClosure K A F purelyEven
  let f : Hom (1, 1) := (@tensor 1 1 0 0) (token 1) (R.1 0 a)
  f ∈ result.2.2.1
 := by
  intro K A instField instRing instAlg F purelyEven JPlus JMinus
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro P typeOf Hom identity cup cap cross dot token stack tensor evaluate
  intro constructD givenRepresentative result representative
  intro m partnerBottom partnerTop emptyWord bottomEq topEq a iOne iA evenZero oneLabel bubbleLabel
  intro marks bubble cut fits d mark closure flat R f
  clear_value R
  let cert := result.2.2.2
  have nativeEq := cert.1 d
  have calculation := genericSourceThroughRenderer K A F JPlus JMinus
    BPlus BMinus plusHomogeneous minusHomogeneous representative m
    partnerBottom partnerTop emptyWord bottomEq topEq iOne iA evenZero
    Hom identity cup cap cross dot token (@stack) (@tensor)
  -- Use the exact same certified cut for the evaluation and membership.
  have flattened : result.2.1 d = flat := by
    exact (without_expected_type (Eq.trans nativeEq calculation))
  let op : DiagramOperations K A Hom := verticalOperations K A F
  let I := identity
  let S := @stack 1 1 1
  let T := @tensor 1 1 0 0
  let L := @tensor 0 0 1 1
  let U := @tensor 0 0 0 0
  let closureDrawing (label : A) : Hom (0, 0) :=
    stack (stack cup (@tensor 1 1 1 1 (I 1) (S (token label) (I 1)))) cap
  -- The literal drawing is the right-leg closure of the same presented
  -- category. Relabel its zero-dot token by the positive-basis equality.
  have nativeClosure := R.2.1 0 a
  have relabeledClosure := congrArg closureDrawing bubbleLabel
  have reverseClosure := Eq.symm nativeClosure
  have rightClosure : closure = R.1 0 a := by
    exact (without_expected_type (Eq.trans relabeledClosure reverseClosure))
  have relations := R.2
  have evenIdentity := relations.2.2.2.2.2.2.2.1
  have evenToken := relations.2.2.2.2.2.2.2.2.2.2.2.1
  have evenBubble := relations.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have exchange := relations.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 1 1 0 0 0
  -- Even superinterchange turns the horizontal cut into juxtaposition.
  have disjoint := exchange (token (BPlus iOne : A)) (I 1) (I 0) (R.1 0 a)
    (evenToken _) (evenIdentity 1) (evenIdentity 0) (evenBubble 0 a)
  let placeBubble (c : Hom (0, 0)) : Hom (1, 1) :=
    S (S (S (S (L (I 0) mark) (I 1))
      (T (I 1) (U c (I 0)))) (I 1)) (L (I 0) (I 1))
  have drawn := congrArg placeBubble rightClosure
  let openLabel : A := BPlus iOne
  let bubbleValue : Hom (0, 0) := R.1 0 a
  have unitLaws := verticalLaws K A F
  have reduced : placeBubble bubbleValue = T (token openLabel) bubbleValue := by
    exact (without_expected_type (@reduce_vertical_composite K A Hom op unitLaws openLabel bubbleValue disjoint))
  have unitLabel := congrArg (fun z => T (token z) (R.1 0 a)) oneLabel
  have renderEq : flat = f := by
    exact (without_expected_type (Eq.trans drawn (Eq.trans reduced unitLabel)))
  -- D's range certificate expresses the Definition 4.3 membership directly.
  -- The witness is the same atCut decoration. This avoids transporting the
  -- separate atCut membership proof through a deeply nested dependent term.
  have image := (cert.2.1 f).mpr
  exact image ⟨d, flattened.trans renderEq⟩

set_option maxHeartbeats 2000000 in
theorem decorated_vertical
    (K A : Type) [instField : Field K] [instRing : Ring A] [instAlg : Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p)
    (a : A) (iOne iA : JPlus) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
    let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
    let apply := presentation.1
    let Hom : Nat × Nat → Type := fun boundary =>
      type_of% (apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j))
    let R := _root_.RightTokenClosure K A F purelyEven
    let b : Hom (0, 0) := R.1 0 a
    let tokenOne : Hom (1, 1) := apply (.inl (.inr (.inr 1))) (fun j => Fin.elim0 j)
    let tensorOnUnit (left : Hom (1, 1)) (right : Hom (0, 0)) : Hom (1, 1) :=
      apply (.inr (.inr (.inr ((1, 1), (0, 0)))))
        (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
    let f := tensorOnUnit tokenOne b
    let isMember (H : Type) (D : Set H) (z : H) : Prop := z ∈ D
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ givenRepresentative : representativeFamilyType constructD,
      let D := constructD givenRepresentative
      isMember (Hom (1, 1)) D.2.2.1 f := by
  intro presentation apply Hom R b tokenOne tensorOnUnit f isMember constructD givenRepresentative D
  let m := throughMatching
  have emptyWord := native_word_empty K A F JPlus JMinus positive negative hPlus hMinus D.1 m
  have partnerBottom := partner_bottom m
  have partnerTop := partner_top m
  have bottomEq := bottom_eq m
  have topEq := top_eq m
  -- The native helper has the same D constructor and the same tensor value.
  -- Pass the certified geometry before reducing either presentation.
  exact (without_expected_type (@nativeThroughMember K A instField instRing instAlg F purelyEven JPlus JMinus positive negative hPlus hMinus givenRepresentative m partnerBottom partnerTop emptyWord bottomEq topEq a iOne iA evenZero oneLabel bubbleLabel))
set_option maxHeartbeats 2000000 in
theorem evaluate_vertical
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (a : A) :
    let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
    let apply := presentation.1
    let zero (boundary : Nat × Nat) := apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j)
    let Hom : Nat × Nat → Type := fun boundary => type_of% (zero boundary)
    let R := _root_.RightTokenClosure K A F purelyEven
    let b : Hom (0, 0) := R.1 0 a
    let tokenOne : Hom (1, 1) := apply (.inl (.inr (.inr 1))) (fun j => Fin.elim0 j)
    let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => Fin.elim0 j)
    let tensorOnUnit (left : Hom (1, 1)) (right : Hom (0, 0)) : Hom (1, 1) :=
      apply (.inr (.inr (.inr ((1, 1), (0, 0)))))
        (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
    b = zero (0, 0) →
      tensorOnUnit tokenOne b = tensorOnUnit identity b ∧
      tensorOnUnit tokenOne b = zero (1, 1) := by
  intro presentation apply zero Hom R b tokenOne identity tensorOnUnit vanishes
  -- Step 3. The unit-token and tensor-zero equations apply in the same
  -- indexed presentation as the decorated diagram and the bubble.
  have oneToken : tokenOne = identity := R.2.2.2.1
  have tensorZero : tensorOnUnit identity (zero (0, 0)) = zero (1, 1) :=
    (verticalLaws K A F).tensor_zero identity
  exact ⟨congrArg (fun t => tensorOnUnit t b) oneToken,
    (congrArg₂ tensorOnUnit oneToken vanishes).trans tensorZero⟩

end ThroughStringWitness

namespace ThroughStringWitness

-- Assemble the vertical singleton decoration and both evaluation equations
-- with the field, algebra and presentation still symbolic. This keeps the
-- indexed Hom and decorated set from expanding at the concrete C[S3].
set_option maxHeartbeats 2000000 in
private theorem assemble_witness
    (K A : Type) [instField : Field K] [instRing : Ring A] [instAlg : Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
  let allEven (z : A) : z ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule K A => z ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let constructD := _root_.DecoratedBrauerMatchingSet K A F (_root_.Fin 5) (_root_.Fin 1)
    positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (boundary : _root_.Nat × _root_.Nat) :=
    apply (.inr (.inl (.inl boundary))) (fun j => _root_.Fin.elim0 j)
  let Hom : _root_.Nat × _root_.Nat → Type _ := fun boundary => type_of% (zero boundary)
  let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
  let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => _root_.Fin.elim0 j)
  let tensor {r s t u : _root_.Nat} (left : Hom (r, s)) (right : Hom (t, u)) : Hom (r + t, s + u) :=
    apply (.inr (.inr (.inr ((r, s), (t, u)))))
      (_root_.Fin.cases left (_root_.Fin.cases right (fun j => _root_.Fin.elim0 j)))
  let token (label : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr label))) (fun j => _root_.Fin.elim0 j)
  let result (H : Type) (admissible : _root_.Set H) (f bare zero : H) : Prop :=
    f ∈ admissible ∧ f = bare ∧ f = zero
  let tensorOnUnit := @tensor 1 1 0 0
  b = zero (0, 0) →
  (_root_.Exists fun iOne : _root_.Fin 5 => (positive iOne : A) = 1) ∧
  (_root_.Exists fun iA : _root_.Fin 5 => (positive iA : A) = a) ∧
  ∀ givenRepresentative : representativeFamilyType constructD,
    let D := constructD givenRepresentative
    result (Hom (1, 1)) D.2.2.1 (tensorOnUnit (token 1) b)
      (tensorOnUnit identity b) (zero (1, 1)) := by
  intro allEven constructD presentation apply zero Hom b identity tensor token result tensorOnUnit vanishes
  refine ⟨⟨iOne, oneLabel⟩, ⟨iA, bubbleLabel⟩, ?_⟩
  intro givenRepresentative D
  refine ⟨?_, ?_⟩
  · -- Step 2. The exact D range witness is valid for the supplied family.
    let JPlus := Fin 5
    let JMinus := Fin 1
    have hPlus (i : JPlus) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
      ⟨0, allEven (positive i : A)⟩
    have hMinus (i : JMinus) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
      ⟨0, allEven (negative i : A)⟩
    exact (without_expected_type (@decorated_vertical K A instField instRing instAlg F purelyEven JPlus JMinus positive negative hPlus hMinus a iOne iA oneLabel bubbleLabel evenZero givenRepresentative))
  · -- Step 3. Use the unit-token and tensor-zero equations in the same Hom.
    exact (without_expected_type (@evaluate_vertical K A instField instRing instAlg F purelyEven a vanishes))
end ThroughStringWitness

set_option maxHeartbeats 2000000 in
theorem DecoratedThroughStringWithZeroBubble : (
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let witnessStatement (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : _root_.Module.Basis (_root_.Fin 5) K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) : Prop :=
  let allEven (z : A) : z ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule K A => z ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let constructD := _root_.DecoratedBrauerMatchingSet K A F (_root_.Fin 5) (_root_.Fin 1)
    positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (boundary : _root_.Nat × _root_.Nat) :=
    apply (.inr (.inl (.inl boundary))) (fun j => _root_.Fin.elim0 j)
  let Hom : _root_.Nat × _root_.Nat → Type _ := fun boundary => type_of% (zero boundary)
  let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
  let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => _root_.Fin.elim0 j)
  let tensor {r s t u : _root_.Nat} (left : Hom (r, s)) (right : Hom (t, u)) : Hom (r + t, s + u) :=
    apply (.inr (.inr (.inr ((r, s), (t, u)))))
      (_root_.Fin.cases left (_root_.Fin.cases right (fun j => _root_.Fin.elim0 j)))
  let token (label : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr label))) (fun j => _root_.Fin.elim0 j)
  let result (H : Type) (admissible : _root_.Set H) (f bare zero : H) : Prop :=
    f ∈ admissible ∧ f = bare ∧ f = zero
  let tensorOnUnit := @tensor 1 1 0 0
  (_root_.Exists fun iOne : _root_.Fin 5 => (positive iOne : A) = 1) ∧
  (_root_.Exists fun iA : _root_.Fin 5 => (positive iA : A) = a) ∧
  ∀ givenRepresentative : representativeFamilyType constructD,
    let D := constructD givenRepresentative
    result (Hom (1, 1)) D.2.2.1 (tensorOnUnit (token 1) b)
      (tensorOnUnit identity b) (zero (1, 1))
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex :=
  data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
∀ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
  (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
  (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (1 : _root_.Complex)))
  (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (-1 : _root_.Complex))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} →
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} →
  let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let purelyEven : F.1 1 = ⊥ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (1 : _root_.ZMod 2)) data.2.2.2.2.2.2.2
  witnessStatement _root_.Complex A F degreeZero purelyEven positive negative a
) :=
(by
  -- Xiao, Theorem 4.1, steps 2–3. In Definition 4.3 of Samchuck–Schnarch,
  -- arXiv:2403.09103v2, pp. 20–21, the positive label a = (12) − (23)
  -- gives an admissible bubble with zero dots. Step 1 proves its vanishing
  -- by commutator cyclicity in the presented category. The resulting
  -- zero member of the proposed set is the defect in Conjecture 4.4, p. 21.
  -- Assemble the conclusions at the shared local predicate before
  -- specializing to C[S3]. At (1,1), the matching must be the vertical
  -- strand, and the representative certificate forces an empty word.
  -- The empty-word cut supports the bottom token and the single right
  -- bubble. This justifies the manuscript's choice for every given family.
  intro representativeFamilyType witnessStatement
  have witnessFactory :
      ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
        (F : _root_.SymmetricInvolutiveFrobeniusData K A)
        (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
        (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
        (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
        (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)),
        a ∈ Submodule.span K {c : A | ∃ x y : A, c = x * y - y * x} →
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero inSpan
    -- Use the same registered span-vanishing clause as
    -- AdmissibleUndottedBubbleVanishes, with the presentation still symbolic.
    have vanishes := (_root_.CyclicTokenClosure K A F purelyEven 0).2.2 a inSpan
    exact (without_expected_type
      (@ThroughStringWitness.assemble_witness K A instField instRing instAlg F
        degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero vanishes))
  intro G A data basis u v h a trace star grading
    F hF positive negative positiveRange negativeRange degreeZero purelyEven
  have oneInRange : (1 : A) ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    have basisOne : basis 1 = (1 : A) := rfl
    rw [← basisOne]
    exact Set.mem_insert _ _
  have aInRange : a ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    exact Set.mem_insert_of_mem (basis 1) (Set.mem_insert_of_mem (basis u)
      (Set.mem_insert_of_mem (basis v) (Set.mem_insert a {basis h + basis h⁻¹})))
  -- Name the two witnesses without eliminating the existentials into
  -- the large concrete goal. This preserves the local predicate application.
  let iOne := Classical.choose oneInRange
  have oneLabel := Classical.choose_spec oneInRange
  let iA := Classical.choose aInRange
  have bubbleLabel := Classical.choose_spec aInRange
  -- Proposition 3.1, equation (7), gives these concrete commutator factors.
  -- Pass their span membership to the factory. This keeps the conversion
  -- of the closure-zero equality symbolic in the same presentation.
  let x : A := basis data.1.1 * basis h⁻¹
  let y : A := basis h
  have commutator : a = x * y - y * x :=
    _root_.AllAlgebraAndBasisHypotheses.2.2.2.2.2.2
  have inSpan : a ∈ Submodule.span Complex {c : A | ∃ x y : A, c = x * y - y * x} :=
    Submodule.subset_span (show a ∈ {c : A | ∃ x y : A, c = x * y - y * x}
      from ⟨x, y, commutator⟩)
  have evenZero : Even (0 : Nat) := ⟨0, rfl⟩
  -- Apply the factory with the exact class arguments carried by F.
  -- The supplied basis vectors still determine the decorations in D.
  exact (without_expected_type (@witnessFactory _root_.Complex A _ _ _ F degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero inSpan)))

/- Actual native proof support: RefutationOfThePrintedUniversalConjecture; prepared source SHA256 8e5210c55277aa13fc947553ba0d06aca3ee8d55c27515e7509885edb9807f5a -/
-- Reused from ZeroInDecoratedSet.lean at ff8d2a8894fd84dfb20c5e7eb387901a3252042f (Apache-2.0).
set_option maxHeartbeats 2000000 in
/-- The reviewed independence and basis predicates agree with the presented zero.
A member equal to that zero therefore rules out both predicates. -/
private theorem zeroInDecoratedSet :
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
let hasLinearStructure (K : Type) [_root_.Field K] (H : LinearOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module
let independent (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)
let isBasis (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)
∀ (K : Type) [Field K] (H : LinearOperations K) (D : Set H.1),
  H.2.1 ∈ D → ¬ independent K H D ∧ ¬ isBasis K H D
 := by
  intro LinearOperations hasLinearStructure independent isBasis K field H D zeroMember
  have excludesZero (additive : AddCommMonoid H.1) (module : @Module K H.1 _ additive)
      (zeroAgreement : letI := additive; (0 : H.1) = H.2.1)
      (indep : letI := additive; letI := module; LinearIndepOn K (id : H.1 → H.1) D) :
      False := by
    letI := additive
    letI := module
    have member : (0 : H.1) ∈ D := by
      rw [zeroAgreement]
      exact zeroMember
    exact indep.ne_zero member rfl
  constructor
  · rintro ⟨additive, module, ⟨zeroAgreement, _⟩, _, indep⟩
    exact excludesZero additive module zeroAgreement indep
  · rintro ⟨additive, module, ⟨zeroAgreement, _⟩, _, indep, _⟩
    exact excludesZero additive module zeroAgreement indep


-- Name the let-bound predicates of the reviewed endpoint so the witness
-- and the contradiction are checked separately in smaller contexts.
set_option maxHeartbeats 2000000 in
private abbrev refutationFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I

set_option maxHeartbeats 2000000 in
private abbrev RefutationOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)

set_option maxHeartbeats 2000000 in
private noncomputable def refutationHomOperations (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : _root_.Nat × _root_.Nat) :
    RefutationOperations K :=
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => _root_.Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (_root_.Fin.cases x (_root_.Fin.cases y (fun j => _root_.Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (_root_.Fin.cases x (fun j => _root_.Fin.elim0 j))
  ⟨H, zero, add, scale⟩

set_option maxHeartbeats 2000000 in
private noncomputable def refutationHasLinearStructure (K : Type) [_root_.Field K] (H : RefutationOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module

set_option maxHeartbeats 2000000 in
private noncomputable def refutationIndependent (K : Type) [_root_.Field K] (H : RefutationOperations K) (D : _root_.Set H.1) : Prop :=
  refutationHasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)

set_option maxHeartbeats 2000000 in
private noncomputable def refutationIsBasis (K : Type) [_root_.Field K] (H : RefutationOperations K) (D : _root_.Set H.1) : Prop :=
  refutationHasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)

set_option maxHeartbeats 2000000 in
private abbrev refutationFamily (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : Nat) : Type :=
  refutationFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
    positive negative plusHomogeneous minusHomogeneous r s)

set_option maxHeartbeats 2000000 in
private noncomputable def refutationDecoratedSet (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : Nat) :
    refutationFamily K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s →
      Set (refutationHomOperations K A F (r, s)).1 :=
  fun givenRepresentative =>
    (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
      plusHomogeneous minusHomogeneous r s givenRepresentative).2.2.1

set_option maxHeartbeats 2000000 in
private noncomputable def refutationBasisForAll : Prop :=
  ∀ (K A : Type 0) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type 0)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat),
    ∀ givenRepresentative : refutationFamilyType
      (refutationDecoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s),
    refutationIsBasis K (refutationHomOperations K A F (r, s))
      (refutationDecoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s
        givenRepresentative)

set_option maxHeartbeats 2000000 in
private abbrev refutationSetProp {M : Type} (D : Set M) (f : M) : Prop :=
  f ∈ D

set_option maxHeartbeats 2000000 in
private def refutationConcrete : Prop :=
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex := data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
(∃ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
    (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
    (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 (-1))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let allEven (x : A) : x ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule _root_.Complex A => x ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let H := refutationHomOperations _root_.Complex A F (1, 1)
  let choicesD := refutationDecoratedSet _root_.Complex A F (_root_.Fin 5) (_root_.Fin 1) positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  ∃ givenRepresentative : refutationFamilyType choicesD,
    let D := choicesD givenRepresentative
    refutationSetProp D H.2.1 ∧ ¬ refutationIndependent _root_.Complex H D ∧ ¬ refutationIsBasis _root_.Complex H D))

set_option maxHeartbeats 2000000 in
private theorem refutationConcreteProof : refutationConcrete := by
  delta refutationConcrete
  intro G A data basis u v h a trace star grading
  have permitted := _root_.AllAlgebraAndBasisHypotheses.1
  let F := Classical.choose permitted
  have hF := Classical.choose_spec permitted
  have bases := _root_.AllAlgebraAndBasisHypotheses.2.1
  let originalPositive := Classical.choose bases
  have negativeAndRanges := Classical.choose_spec bases
  let originalNegative := Classical.choose negativeAndRanges
  have ranges := Classical.choose_spec negativeAndRanges
  have originalPositiveRange := ranges.1
  have originalNegativeRange := ranges.2.1
  -- Name the existential witnesses directly. Eliminating the existentials
  -- into the full dependent target repeatedly elaborates the presentation.
  -- Proposition 3.1 supplies the two full bases under the concrete star.
  -- Transport them to F's eigenspaces using the equality of the star maps.
  have plusEq : Module.End.eigenspace star 1 = Module.End.eigenspace F.2.2.1 1 :=
    congrArg (fun t : Module.End Complex A => Module.End.eigenspace t 1) hF.2.2.symm
  have minusEq : Module.End.eigenspace star (-1) = Module.End.eigenspace F.2.2.1 (-1) :=
    congrArg (fun t : Module.End Complex A => Module.End.eigenspace t (-1)) hF.2.2.symm
  let positive := originalPositive.map (LinearEquiv.ofEq _ _ plusEq)
  let negative := originalNegative.map (LinearEquiv.ofEq _ _ minusEq)
  have positiveValues (i : Fin 5) : (positive i : A) = (originalPositive i : A) := by
    exact (LinearEquiv.coe_ofEq_apply plusEq (originalPositive i))
  have negativeValues (i : Fin 1) : (negative i : A) = (originalNegative i : A) := by
    exact (LinearEquiv.coe_ofEq_apply minusEq (originalNegative i))
  have positiveRange : Set.range (fun i => (positive i : A)) =
      {basis 1, basis u, basis v, a, basis h + basis h⁻¹} :=
    (congrArg Set.range (funext positiveValues)).trans originalPositiveRange
  have negativeRange : Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} :=
    (congrArg Set.range (funext negativeValues)).trans originalNegativeRange
  have degreeZero : F.1 0 = ⊤ :=
    (congrFun hF.1 (0 : ZMod 2)).trans data.2.2.2.2.2.2.1
  have allEven (x : A) : x ∈ F.1 0 :=
    Eq.mpr (congrArg (fun S : Submodule Complex A => x ∈ S) degreeZero) Submodule.mem_top
  have hPlus (i : Fin 5) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
    ⟨0, allEven (positive i : A)⟩
  have hMinus (i : Fin 1) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
    ⟨0, allEven (negative i : A)⟩
  let choicesD := refutationDecoratedSet Complex A F (Fin 5) (Fin 1) positive negative hPlus hMinus 1 1
  let givenRepresentative : refutationFamilyType choicesD :=
    ThroughStringWitness.completeThroughStringFamily Complex A F (Fin 5) (Fin 1)
      positive negative hPlus hMinus
  -- Theorem 4.1, steps 1–3. The registered through-string theorem
  -- (source SHA-256 79b700d31bae104f8a40e43c89084bbd7ef9e5c9ef1da43b1abed997251cc805)
  -- supplies both membership and internal vanishing for the family.
  -- Definition 4.3 of arXiv:2403.09103v2, pp. 20–21, permits the
  -- undotted bubble labeled by the positive eigenvector a. Its zero
  -- value defeats the basis assertion in Conjecture 4.4, p. 21.
  -- The empty word represents the unique through-string at (1,1).
  have through := _root_.DecoratedThroughStringWithZeroBubble
    F hF positive negative positiveRange negativeRange
  have rendered := through.2.2 givenRepresentative
  -- Transport membership with a symbolic carrier and set, so the motive
  -- is elaborated without opening the presentation or its renderer.
  have zeroMemberOfWitness {M : Type} {S : Set M} {f bare z : M}
      (witness : f ∈ S ∧ f = bare ∧ f = z) : z ∈ S :=
    witness.2.2 ▸ witness.1
  have nativeZeroMember := without_expected_type zeroMemberOfWitness rendered
  refine ⟨F, hF, positive, negative, positiveRange, negativeRange, ?_⟩
  intro H' choicesD'
  refine ⟨givenRepresentative, ?_⟩
  intro D'
  -- Use the exact Hom operations and set let-bound by the witness clause.
  -- The zero-membership helper is the same Set membership predicate.
  -- Supply the exact target to the proof term to avoid elaborator reduction
  -- of the concrete quotient. The kernel checks definitional equality.
  have exactZero : @refutationSetProp H'.1 D' H'.2.1 := by
    exact (without_expected_type (nativeZeroMember))
  -- Step 4 uses LinearIndepOn.ne_zero for the singleton coefficient obstruction.
  have exactFailures := zeroInDecoratedSet Complex H' D' exactZero
  exact (without_expected_type And.intro exactZero exactFailures)

set_option maxHeartbeats 2000000 in
private theorem refutationDisproof : ¬ refutationBasisForAll := by
  intro universal
  obtain ⟨F, hF, positive, negative, _, _, givenRepresentative, _, _, notBasis⟩ :=
    refutationConcreteProof
  let G := Equiv.Perm (Fin 3)
  let A := MonoidAlgebra Complex G
  let data := ComplexS3GroupAlgebraData
  have degreeZero : F.1 0 = ⊤ :=
    (congrFun hF.1 (0 : ZMod 2)).trans data.2.2.2.2.2.2.1
  have allEven (x : A) : x ∈ F.1 0 :=
    Eq.mpr (congrArg (fun S : Submodule Complex A => x ∈ S) degreeZero) Submodule.mem_top
  have hPlus (i : Fin 5) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
    ⟨0, allEven (positive i : A)⟩
  have hMinus (i : Fin 1) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
    ⟨0, allEven (negative i : A)⟩
  -- Instantiate every argument of the universal claim with the same data.
  have fromUniversal := universal Complex A F (Fin 5) (Fin 1)
    positive negative hPlus hMinus 1 1 givenRepresentative
  exact notBasis fromUniversal

set_option maxHeartbeats 2000000 in
theorem RefutationOfThePrintedUniversalConjecture : (
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
let homOperations (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : _root_.Nat × _root_.Nat) :
    LinearOperations K :=
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => _root_.Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (_root_.Fin.cases x (_root_.Fin.cases y (fun j => _root_.Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (_root_.Fin.cases x (fun j => _root_.Fin.elim0 j))
  ⟨H, zero, add, scale⟩
let hasLinearStructure (K : Type) [_root_.Field K] (H : LinearOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module
let independent (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)
let isBasis (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)
let decoratedSet (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat) :=
  let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
    plusHomogeneous minusHomogeneous r s
  fun (givenRepresentative : representativeFamilyType constructD) =>
    (constructD givenRepresentative).2.2.1
let smallUniverseInstance : Prop :=
  ∀ (K A : Type 0) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type 0)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat),
    ∀ givenRepresentative : representativeFamilyType
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s),
    isBasis K (homOperations K A F (r, s))
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s
        givenRepresentative)
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex := data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
(∃ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
    (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
    (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 (-1))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let allEven (x : A) : x ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule _root_.Complex A => x ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let H := homOperations _root_.Complex A F (1, 1)
  let choicesD := decoratedSet _root_.Complex A F (_root_.Fin 5) (_root_.Fin 1) positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  ∃ givenRepresentative : representativeFamilyType choicesD,
    let D := choicesD givenRepresentative
    H.2.1 ∈ D ∧ ¬ independent _root_.Complex H D ∧ ¬ isBasis _root_.Complex H D)) ∧
¬ smallUniverseInstance
) :=
(by
  -- Hand the conjunction of the two checked lemmas to the kernel with
  -- the reviewed target, avoiding normalization of either presentation.
  exact (without_expected_type (@And.intro refutationConcrete (¬ refutationBasisForAll) refutationConcreteProof refutationDisproof)))

/- SOURCE FRAGMENT ONLY; not a standalone module or checked disproof.
Append to the full canonical source closure, whose only imports are Mathlib and
OMAStatements.S_arxiv_2403_09103. No support or final proof is invented here. -/

set_option maxHeartbeats 6000000 in
noncomputable def NativeConjecture44 : Prop :=
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
let homOperations (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : _root_.Nat × _root_.Nat) :
    LinearOperations K :=
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => _root_.Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (_root_.Fin.cases x (_root_.Fin.cases y (fun j => _root_.Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (_root_.Fin.cases x (fun j => _root_.Fin.elim0 j))
  ⟨H, zero, add, scale⟩
let hasLinearStructure (K : Type) [_root_.Field K] (H : LinearOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module
let independent (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)
let isBasis (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)
let decoratedSet (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat) :=
  let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
    plusHomogeneous minusHomogeneous r s
  fun (givenRepresentative : representativeFamilyType constructD) =>
    (constructD givenRepresentative).2.2.1
let smallUniverseInstance : Prop :=
  ∀ (K A : Type 0) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type 0)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat),
    ∀ givenRepresentative : representativeFamilyType
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s),
    isBasis K (homOperations K A F (r, s))
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s
        givenRepresentative)
smallUniverseInstance

theorem nativeConjecture44_eq_public :
    NativeConjecture44 = OMA.S_arxiv_2403_09103.Conjecture44.{0,0,0,0} := by
  rfl


/- Append only after the actual credited refutation source and complete support.
The imported main occurs only under type_of%; its proof is never used. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_09103.main) :=
  fun universal =>
    (show ¬ NativeConjecture44 from
      _root_.RefutationOfThePrintedUniversalConjecture.2)
      (Eq.mpr nativeConjecture44_eq_public universal)
