import OMAStatements.S_arxiv_2106_07776
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.LinearAlgebra.Dimension.Free

/-! Full mixed-Hom export from exact attributed sources.
The candidate statement model is imported first; all remaining imports are Mathlib.
Source snapshots are retained in the source-attribution comments.
This exact local candidate statement/proof pair has a checked solution wrapper.
Upstream human review and statement merge remain separate; no registration or submission acceptance is claimed. -/

/- SOURCE MackeyDiagrams.Embedding; origin=owner; SHA256 aa3743ef693b2ba53a39bf55f97adcb03f9fc8330dce5203bab49b1f4a4566d5
   Exact original source: /home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean/MackeyDiagrams/Embedding.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/-!
# Conjugation-labelled strands

Fix an ambient group. Strand labels are stored as homomorphisms together with
existence of a conjugating representative. Dots retain their group elements.
-/

namespace MackeyDiagrams

variable {U : Type*} [Group U]

set_option maxHeartbeats 2000000 in
structure ConjEmbedding (H G : Subgroup U) where
  toHom : H →* G
  hasRepresentative : ∃ a : U, ∀ h : H, (toHom h : U) = a * (h : U) * a⁻¹

namespace ConjEmbedding

variable {H G K : Subgroup U}

set_option maxHeartbeats 2000000 in
theorem ext {a b : ConjEmbedding H G} (h : a.toHom = b.toHom) : a = b := by
  cases a
  cases b
  cases h
  rfl

set_option maxHeartbeats 2000000 in
def ofConjugator (a : U) (ha : ∀ h : H, a * (h : U) * a⁻¹ ∈ G) :
    ConjEmbedding H G where
  toHom :=
    { toFun := fun h => ⟨a * (h : U) * a⁻¹, ha h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := by
        intro h k
        apply Subtype.ext
        change a * ((h : U) * (k : U)) * a⁻¹ =
          (a * (h : U) * a⁻¹) * (a * (k : U) * a⁻¹)
        group }
  hasRepresentative := ⟨a, fun _ => rfl⟩

set_option maxHeartbeats 2000000 in
@[simp] theorem ofConjugator_apply (a : U) (ha : ∀ h : H, a * (h : U) * a⁻¹ ∈ G)
    (h : H) : ((ofConjugator a ha).toHom h : U) = a * (h : U) * a⁻¹ := rfl

/- Two conjugators label the same strand exactly when their left cosets agree. -/
set_option maxHeartbeats 2000000 in
theorem ofConjugator_eq_iff (a b : U)
    (ha : ∀ h : H, a * (h : U) * a⁻¹ ∈ G)
    (hb : ∀ h : H, b * (h : U) * b⁻¹ ∈ G) :
    ofConjugator a ha = ofConjugator b hb ↔
      a⁻¹ * b ∈ Subgroup.centralizer (H : Set U) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro heq h hh
    have hconj : a * h * a⁻¹ = b * h * b⁻¹ :=
      congrArg (fun e : ConjEmbedding H G => (e.toHom ⟨h, hh⟩ : U)) heq
    calc
      h * (a⁻¹ * b) = a⁻¹ * (a * h * a⁻¹) * b := by group
      _ = a⁻¹ * (b * h * b⁻¹) * b := by rw [hconj]
      _ = (a⁻¹ * b) * h := by group
  · intro hcomm
    apply ext
    apply MonoidHom.ext
    intro h
    apply Subtype.ext
    change a * (h : U) * a⁻¹ = b * (h : U) * b⁻¹
    calc
      a * (h : U) * a⁻¹ = a * ((h : U) * (a⁻¹ * b)) * b⁻¹ := by group
      _ = a * ((a⁻¹ * b) * (h : U)) * b⁻¹ := by rw [hcomm _ h.property]
      _ = b * (h : U) * b⁻¹ := by group

set_option maxHeartbeats 2000000 in
def id (H : Subgroup U) : ConjEmbedding H H where
  toHom := MonoidHom.id H
  hasRepresentative := ⟨1, fun _ => by simp⟩

set_option maxHeartbeats 2000000 in
def comp (b : ConjEmbedding G K) (a : ConjEmbedding H G) : ConjEmbedding H K where
  toHom := b.toHom.comp a.toHom
  hasRepresentative := by
    obtain ⟨x, hx⟩ := a.hasRepresentative
    obtain ⟨y, hy⟩ := b.hasRepresentative
    refine ⟨y * x, fun h => ?_⟩
    change (b.toHom (a.toHom h) : U) = _
    rw [hy, hx]
    group

set_option maxHeartbeats 2000000 in
@[simp] theorem comp_apply (b : ConjEmbedding G K) (a : ConjEmbedding H G) (h : H) :
    (b.comp a).toHom h = b.toHom (a.toHom h) := rfl

set_option maxHeartbeats 2000000 in
theorem injective (a : ConjEmbedding H G) : Function.Injective a.toHom := by
  obtain ⟨x, hx⟩ := a.hasRepresentative
  intro h k heq
  apply Subtype.ext
  have hconj : x * (h : U) * x⁻¹ = x * (k : U) * x⁻¹ := by
    rw [← hx h, ← hx k, heq]
  calc
    (h : U) = x⁻¹ * (x * (h : U) * x⁻¹) * x := by group
    _ = x⁻¹ * (x * (k : U) * x⁻¹) * x := by rw [hconj]
    _ = (k : U) := by group

end ConjEmbedding

end MackeyDiagrams



end

/- SOURCE MackeyDiagrams.Biset; origin=owner; SHA256 0e1469df7139a937f649a741281d0891588ec589df0b46bd122cb390b5f6b252
   Exact original source: /home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean/MackeyDiagrams/Biset.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/-!
# Biset bases of strings and horizontal words

The action of (k,h) represents x ↦ k • x • h⁻¹. Composing bases
balances the opposite actions of the common group by a quotient.
-/

namespace MackeyDiagrams

universe u


namespace Biset

variable {K H J : Type u} [Group K] [Group H] [Group J]

set_option maxHeartbeats 2000000 in
abbrev regular (H : Type u) [Group H] : Biset H H where
  carrier := H
  act := fun (g, h) x => g * x * h⁻¹
  one_act := by simp
  mul_act := fun (g, h) (g', h') x => by
    change (g * g') * x * (h * h')⁻¹ = g * (g' * x * h'⁻¹) * h⁻¹
    simp [mul_assoc]

variable {U : Type u} [Group U] {A B : Subgroup U}

set_option maxHeartbeats 2000000 in
abbrev induction (a : ConjEmbedding A B) : Biset B A where
  carrier := B
  act := fun (g, h) x => g * x * (a.toHom h)⁻¹
  one_act := by simp
  mul_act := fun (g, h) (g', h') x => by
    change (g * g') * x * (a.toHom (h * h'))⁻¹ = g * (g' * x * (a.toHom h')⁻¹) * (a.toHom h)⁻¹
    simp [mul_assoc]

set_option maxHeartbeats 2000000 in
abbrev restriction (a : ConjEmbedding A B) : Biset A B where
  carrier := B
  act := fun (h, g) x => a.toHom h * x * g⁻¹
  one_act := by simp
  mul_act := fun (h, g) (h', g') x => by
    change a.toHom (h * h') * x * (g * g')⁻¹ = a.toHom h * (a.toHom h' * x * g'⁻¹) * g⁻¹
    simp [mul_assoc]


private def actPair (X : Biset K H) (Y : Biset H J) (g : K × J)
    (x : X.carrier × Y.carrier) : X.carrier × Y.carrier :=
  (X.act (g.1, 1) x.1, Y.act (1, g.2) x.2)

private theorem actPair_balance (X : Biset K H) (Y : Biset H J) (g : K × J)
    {x y : X.carrier × Y.carrier} (hxy : (balance X Y).r x y) :
    (balance X Y).r (actPair X Y g x) (actPair X Y g y) := by
  obtain ⟨h, hx, hy⟩ := hxy
  refine ⟨h, ?_, ?_⟩
  · change X.act (1, h) (X.act (g.1, 1) x.1) = X.act (g.1, 1) y.1
    rw [← hx, ← X.mul_act, ← X.mul_act]
    simp
  · change Y.act (h, 1) (Y.act (1, g.2) x.2) = Y.act (1, g.2) y.2
    rw [← hy, ← Y.mul_act, ← Y.mul_act]
    simp



set_option maxHeartbeats 2000000 in
theorem pair_balance (X : Biset K H) (Y : Biset H J)
    (h : H) (x : X.carrier) (y : Y.carrier) :
    pair X Y (X.act (1,h⁻¹) x) y = pair X Y x (Y.act (h,1) y) := by
  change Quotient.mk (balance X Y) _ = Quotient.mk (balance X Y) _
  apply Quotient.sound
  refine ⟨h, ?_, rfl⟩
  rw [← X.mul_act]
  rw [Prod.mk_mul_mk, one_mul, mul_inv_cancel]
  exact X.one_act x

end Biset

end MackeyDiagrams



end

/- SOURCE MackeyDiagrams.Linear; origin=owner; SHA256 9f22b655ebe182c336bd978ab77b26f639f504dfbd0fb2cce8f9b52f5f11413b
   Exact original source: /home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean/MackeyDiagrams/Linear.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/-!
# Linearization

A morphism is an equivariant linear map on the free modules of the two bases.
Equivariance uses the combined left action and inverse right action.
-/

namespace MackeyDiagrams

universe u v

noncomputable section

variable (R : Type v) [CommSemiring R]

set_option maxHeartbeats 2000000 in
noncomputable def freeLift {X : Type u} {M : Type*} [AddCommMonoid M] [Module R M]
    (f : X → M) : (X →₀ R) →ₗ[R] M :=
  Finsupp.lsum R (fun x => LinearMap.toSpanSingleton R M (f x))

set_option maxHeartbeats 2000000 in
@[simp] theorem freeLift_single {X : Type u} {M : Type*} [AddCommMonoid M] [Module R M]
    (f : X → M) (x : X) (r : R) :
    freeLift R f (Finsupp.single x r) = r • f x := by
  simp [freeLift, LinearMap.toSpanSingleton_apply]

namespace Biset

variable {K H J : Type u} [Group K] [Group H] [Group J]


set_option maxHeartbeats 2000000 in
@[simp] theorem actLinear_single (X : Biset K H) (g : K × H) (x : X.carrier) (r : R) :
    X.actLinear R g (Finsupp.single x r) = Finsupp.single (X.act g x) r := by
  simp [actLinear]

set_option maxHeartbeats 2000000 in
@[simp] theorem actLinear_one (X : Biset K H) :
    X.actLinear R 1 = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x r
  simp [X.one_act]

set_option maxHeartbeats 2000000 in
structure Hom (X Y : Biset K H) where
  toLinearMap : (X.carrier →₀ R) →ₗ[R] Y.carrier →₀ R
  commutes : ∀ g x, toLinearMap (X.actLinear R g x) = Y.actLinear R g (toLinearMap x)

namespace Hom

variable {R} {W X Y Z : Biset K H}

set_option maxHeartbeats 2000000 in
theorem ext {f g : Hom R X Y} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  cases h
  rfl

set_option maxHeartbeats 2000000 in
noncomputable def ofBasis (f : X.carrier → Y.carrier →₀ R)
    (hf : ∀ g x, f (X.act g x) = Y.actLinear R g (f x)) : Hom R X Y where
  toLinearMap := freeLift R f
  commutes := by
    intro g
    have h :
        (freeLift R f).comp (X.actLinear R g) =
          (Y.actLinear R g).comp (freeLift R f) := by
      apply Finsupp.lhom_ext
      intro x r
      simp [hf]
    exact LinearMap.congr_fun h

set_option maxHeartbeats 2000000 in
@[simp] theorem ofBasis_single (f : X.carrier → Y.carrier →₀ R)
    (hf : ∀ g x, f (X.act g x) = Y.actLinear R g (f x)) (x : X.carrier) (r : R) :
    (ofBasis f hf).toLinearMap (Finsupp.single x r) = r • f x :=
  freeLift_single R f x r

set_option maxHeartbeats 2000000 in
noncomputable def ofFunction (f : X.carrier → Y.carrier)
    (hf : ∀ g x, f (X.act g x) = Y.act g (f x)) : Hom R X Y :=
  ofBasis (fun x => Finsupp.single (f x) 1) (by intro g x; simp [hf])

set_option maxHeartbeats 2000000 in
@[simp] theorem ofFunction_single (f : X.carrier → Y.carrier)
    (hf : ∀ g x, f (X.act g x) = Y.act g (f x)) (x : X.carrier) (r : R) :
    (ofFunction f hf : Hom R X Y).toLinearMap (Finsupp.single x r) = Finsupp.single (f x) r := by
  simp [ofFunction, Finsupp.smul_single]

set_option maxHeartbeats 2000000 in
def id (X : Biset K H) : Hom R X X where
  toLinearMap := LinearMap.id
  commutes := by simp

set_option maxHeartbeats 2000000 in
def vertical (f : Hom R X Y) (g : Hom R Y Z) : Hom R X Z where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  commutes := by intro k x; simp only [LinearMap.comp_apply, f.commutes, g.commutes]

set_option maxHeartbeats 2000000 in
def zero : Hom R X Y where
  toLinearMap := 0
  commutes := by simp

set_option maxHeartbeats 2000000 in
def add (f g : Hom R X Y) : Hom R X Y where
  toLinearMap := f.toLinearMap + g.toLinearMap
  commutes := by intro k x; simp only [LinearMap.add_apply, f.commutes, g.commutes, map_add]

set_option maxHeartbeats 2000000 in
def scale (r : R) (f : Hom R X Y) : Hom R X Y where
  toLinearMap := r • f.toLinearMap
  commutes := by intro k x; simp only [LinearMap.smul_apply, f.commutes, map_smul]

set_option maxHeartbeats 2000000 in
@[simp] theorem vertical_id (f : Hom R X Y) : f.vertical (id Y) = f := rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem id_vertical (f : Hom R X Y) : (id X).vertical f = f := rfl

set_option maxHeartbeats 2000000 in
theorem vertical_assoc (f : Hom R W X) (g : Hom R X Y) (h : Hom R Y Z) :
    (f.vertical g).vertical h = f.vertical (g.vertical h) := rfl

end Hom

set_option maxHeartbeats 2000000 in
noncomputable def pairLinear (X : Biset K H) (Y : Biset H J) :
    (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] (X.tensor Y).carrier →₀ R :=
  freeLift R (fun x => Finsupp.lmapDomain R R (X.pair Y x))

set_option maxHeartbeats 2000000 in
@[simp] theorem pairLinear_single (X : Biset K H) (Y : Biset H J)
    (x : X.carrier) (y : Y.carrier) (a b : R) :
    pairLinear R X Y (Finsupp.single x a) (Finsupp.single y b) =
      Finsupp.single (X.pair Y x y) (a * b) := by
  simp [pairLinear, Finsupp.smul_single, smul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem pairLinear_action (X : Biset K H) (Y : Biset H J)
    (gx : K × H) (gy : H × J) (gz : K × J)
    (h : ∀ x y, X.pair Y (X.act gx x) (Y.act gy y) = (X.tensor Y).act gz (X.pair Y x y))
    (x : X.carrier →₀ R) (y : Y.carrier →₀ R) :
    pairLinear R X Y (X.actLinear R gx x) (Y.actLinear R gy y) =
      (X.tensor Y).actLinear R gz (pairLinear R X Y x y) := by
  have outer :
      ((pairLinear R X Y).flip (Y.actLinear R gy y)).comp (X.actLinear R gx) =
      ((X.tensor Y).actLinear R gz).comp ((pairLinear R X Y).flip y) := by
    apply Finsupp.lhom_ext
    intro x a
    have inner :
        (pairLinear R X Y (Finsupp.single (X.act gx x) a)).comp (Y.actLinear R gy) =
        ((X.tensor Y).actLinear R gz).comp (pairLinear R X Y (Finsupp.single x a)) := by
      apply Finsupp.lhom_ext
      intro y b
      simp [h]
    simpa using LinearMap.congr_fun inner y
  exact LinearMap.congr_fun outer x

set_option maxHeartbeats 2000000 in
theorem pairLinear_balance (X : Biset K H) (Y : Biset H J) (h : H)
    (x : X.carrier →₀ R) (y : Y.carrier →₀ R) :
    pairLinear R X Y (X.actLinear R (1, h) x) (Y.actLinear R (h, 1) y) =
      pairLinear R X Y x y := by
  have heq (s : X.carrier) (t : Y.carrier) :
      X.pair Y (X.act (1, h) s) (Y.act (h, 1) t) = (X.tensor Y).act 1 (X.pair Y s t) := by
    rw [Biset.one_act]
    exact (Quotient.sound (s := X.balance Y) (a := (s,t))
      (b := (X.act (1, h) s, Y.act (h, 1) t)) ⟨h, rfl, rfl⟩).symm
  simpa using pairLinear_action R X Y (1,h) (h,1) 1 heq x y

namespace Hom

variable {R} {X X' : Biset K H} {Y Y' : Biset H J}

private noncomputable def horizontalBasis (f : Hom R X X') (g : Hom R Y Y') :
    (X.tensor Y).carrier → (X'.tensor Y').carrier →₀ R :=
  Quotient.lift (fun z : X.carrier × Y.carrier =>
    pairLinear R X' Y' (f.toLinearMap (Finsupp.single z.1 1))
      (g.toLinearMap (Finsupp.single z.2 1))) (by
    intro x y hxy
    obtain ⟨h, hx, hy⟩ := hxy
    rw [← hx, ← hy, ← X.actLinear_single R (1,h), ← Y.actLinear_single R (h,1)]
    rw [f.commutes, g.commutes, pairLinear_balance])

/- Tensor two equivariant linear maps over the middle group, on balanced bases. -/
set_option maxHeartbeats 2000000 in
noncomputable def horizontal (f : Hom R X X') (g : Hom R Y Y') :
    Hom R (X.tensor Y) (X'.tensor Y') :=
  ofBasis (horizontalBasis f g) (by
    intro h z
    refine Quotient.inductionOn z (fun x => ?_)
    change pairLinear R X' Y'
      (f.toLinearMap (Finsupp.single (X.act (h.1,1) x.1) 1))
      (g.toLinearMap (Finsupp.single (Y.act (1,h.2) x.2) 1)) = _
    rw [← X.actLinear_single R (h.1,1), ← Y.actLinear_single R (1,h.2)]
    rw [f.commutes, g.commutes]
    exact pairLinear_action R X' Y' (h.1,1) (1,h.2) h (fun _ _ => rfl) _ _)

set_option maxHeartbeats 2000000 in
@[simp] theorem horizontal_single (f : Hom R X X') (g : Hom R Y Y')
    (x : X.carrier) (y : Y.carrier) (r : R) :
    (f.horizontal g).toLinearMap (Finsupp.single (X.pair Y x y) r) =
      r • pairLinear R X' Y' (f.toLinearMap (Finsupp.single x 1))
        (g.toLinearMap (Finsupp.single y 1)) := by
  exact ofBasis_single _ _ _ _

end Hom


end Biset

end

end MackeyDiagrams



end

/- SOURCE MackeyDiagrams.Balanced; origin=owner; SHA256 c9bc152a75161903bbd1e32f5145c4c58d11398ae806b1ac426fe30dd228beb3
   Exact original source: /home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean/MackeyDiagrams/Balanced.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/-!
# Universal property of horizontal composition

Balancing for the group elements is enough for the group algebra because
its elements are finite linear combinations of those group elements.
-/

namespace MackeyDiagrams.Biset

universe u v
noncomputable section

variable {K H J : Type u} [Group K] [Group H] [Group J]
variable {R : Type v} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
variable {X : Biset K H} {Y : Biset H J}

set_option maxHeartbeats 2000000 in
def IsBalanced (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M) : Prop :=
  ∀ (h : H) (x : X.carrier →₀ R) (y : Y.carrier →₀ R),
    f (X.actLinear R (1,h) x) (Y.actLinear R (h,1) y) = f x y

private def liftBalancedBasis (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M)
    (hf : IsBalanced f) : (X.tensor Y).carrier → M :=
  Quotient.lift (fun (z : X.carrier × Y.carrier) =>
    f (Finsupp.single z.1 1) (Finsupp.single z.2 1)) (by
    intro x y hxy
    obtain ⟨h, hx, hy⟩ := hxy
    rw [← hx, ← hy, ← X.actLinear_single R (1,h), ← Y.actLinear_single R (h,1)]
    exact (hf h _ _).symm)

set_option maxHeartbeats 2000000 in
def liftBalanced (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M)
    (hf : IsBalanced f) : ((X.tensor Y).carrier →₀ R) →ₗ[R] M :=
  freeLift R (liftBalancedBasis f hf)

set_option maxHeartbeats 2000000 in
@[simp] theorem liftBalanced_single (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M)
    (hf : IsBalanced f) (x : X.carrier) (y : Y.carrier) (r : R) :
    liftBalanced f hf (Finsupp.single (X.pair Y x y) r) =
      r • f (Finsupp.single x 1) (Finsupp.single y 1) := by
  exact freeLift_single R (liftBalancedBasis f hf) (X.pair Y x y) r

set_option maxHeartbeats 2000000 in
theorem liftBalanced_pairLinear (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M)
    (hf : IsBalanced f) (x : X.carrier →₀ R) (y : Y.carrier →₀ R) :
    liftBalanced f hf (pairLinear R X Y x y) = f x y := by
  have outer :
      (liftBalanced f hf).comp ((pairLinear R X Y).flip y) = f.flip y := by
    apply Finsupp.lhom_ext
    intro a r
    have inner :
        (liftBalanced f hf).comp (pairLinear R X Y (Finsupp.single a r)) =
          f (Finsupp.single a r) := by
      apply Finsupp.lhom_ext
      intro b s
      rw [LinearMap.comp_apply, pairLinear_single, liftBalanced_single]
      have hr : Finsupp.single a r = r • Finsupp.single a (1 : R) := by
        simp [Finsupp.smul_single, smul_eq_mul]
      have hs : Finsupp.single b s = s • Finsupp.single b (1 : R) := by
        simp [Finsupp.smul_single, smul_eq_mul]
      conv_rhs => rw [hr, hs]
      simp only [map_smul, LinearMap.smul_apply, ← mul_smul]
      rw [mul_comm]
    exact LinearMap.congr_fun inner y
  exact LinearMap.congr_fun outer x

set_option maxHeartbeats 2000000 in
theorem liftBalanced_unique (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M)
    (hf : IsBalanced f) (g : ((X.tensor Y).carrier →₀ R) →ₗ[R] M)
    (hg : ∀ x y, g (pairLinear R X Y x y) = f x y) : g = liftBalanced f hf := by
  apply Finsupp.lhom_ext
  intro z r
  refine Quotient.inductionOn z (fun p => ?_)
  rcases p with ⟨x,y⟩
  change g (Finsupp.single (X.pair Y x y) r) =
    liftBalanced f hf (Finsupp.single (X.pair Y x y) r)
  have heq := hg (Finsupp.single x 1) (Finsupp.single y 1)
  rw [pairLinear_single, mul_one] at heq
  rw [liftBalanced_single, ← heq, ← g.map_smul]
  simp [Finsupp.smul_single, smul_eq_mul]

end
end MackeyDiagrams.Biset



end

/- SOURCE TreeMixedLabels; origin=connections; SHA256 d9ed4e9241507f410033ffe580197ec99fdf72c3c7746bd176006da2607a83d5
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/TreeMixedLabels.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/- These are explicit recursive finite tree labels, not quotient/orbit enumeration.
They are proposed indices for the mixed-Hom basis described in mixed-hom-theorem.json.
The basis theorem itself is not yet formalized here. -/
namespace WreathTreeMixed

/- English: left cosets of A_p in A_(p+d) have recursively the labels
C(p,0)=one point, C(p,d+1)=C(p,d) × A_(p+d) × C2.
A label selects a representative by the root wreath coordinates. Right coset
representatives are inverses of representatives with the same labels. -/

/- English: conjugacy labels for A_n are recursively an unordered pair of
conjugacy labels from A_(n−1), for even root parity, or one such label for odd parity. -/

/- English: A_s-conjugation orbits in A_(s+d) have these recursive labels.
For a higher even root, record the lower orbit and the untouched right branch.
For a higher odd root, record the left A_s coset of the first coordinate and
the invariant product second*first. -/

/- English: overlap double cosets have no odd root above the larger subgroup;
record the unused right branch at each level. -/

/- English: disjoint double cosets either extend a lower disjoint label by an
even root and arbitrary right branch, or have an odd root with independent
left A_q and right A_p coset labels. -/

/- English: proposed complete mixed Hom basis labels for p,q≤min(m,n).
An overlap double coset contributes a partial conjugation orbit in A_m;
a disjoint double coset contributes an arbitrary element of A_m. -/

set_option maxHeartbeats 2000000 in
instance cosetLabels_finite (p d : Nat) : Finite (CosetLabels p d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ d ih =>
    change Finite (CosetLabels p d × A (p+d) × C2)
    exact inferInstance

set_option maxHeartbeats 2000000 in
instance conjLabels_finite (n : Nat) : Finite (ConjLabels n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ n ih =>
    change Finite (Sym2 (ConjLabels n) ⊕ ConjLabels n)
    exact inferInstance

set_option maxHeartbeats 2000000 in
instance partialConjLabels_finite (s d : Nat) : Finite (PartialConjLabels s d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite (ConjLabels s))
  | succ d ih =>
    change Finite ((PartialConjLabels s d × A (s+d)) ⊕ (CosetLabels s d × A (s+d)))
    exact inferInstance

set_option maxHeartbeats 2000000 in
instance overlapLabels_finite (t d : Nat) : Finite (OverlapLabels t d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ d ih =>
    change Finite (OverlapLabels t d × A (t+d))
    exact inferInstance

set_option maxHeartbeats 2000000 in
instance disjointLabels_finite (p q d : Nat) : Finite (DisjointLabels p q d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ d ih =>
    change Finite ((DisjointLabels p q d × A (max p q+d)) ⊕
      (CosetLabels q (max p q+d-q) × CosetLabels p (max p q+d-p)))
    exact inferInstance

set_option maxHeartbeats 2000000 in
instance mixedLabels_finite (m n p q : Nat) : Finite (MixedLabels m n p q) := by
  unfold MixedLabels
  exact inferInstance

end WreathTreeMixed


end

/- SOURCE TreeMixedStatements; origin=connections; SHA256 6fbf5ef05123cfd95e137de04ca732331d08b8a5364bc86e026bdb7e6cc94dbf
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/TreeMixedStatements.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathTreeMixed
open MackeyDiagrams
universe u v
noncomputable section
open scoped Classical

/- Exact tower inclusion: put the old group in the first root branch. -/





/- The balanced permutation basis of k[A_m] tensor_{k[A_p]} k[A_n]. -/

set_option maxHeartbeats 2000000 in
def EquivariantMaps (k : Type v) [CommRing k] {G H : Type u} [Group G] [Group H]
    (X Y : Biset G H) : Submodule k ((X.carrier →₀ k) →ₗ[k] Y.carrier →₀ k) where
  carrier := {f | ∀ g x, f (X.actLinear k g x) = Y.actLinear k g (f x)}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh g x
    change (f+h) (X.actLinear k g x) = Y.actLinear k g ((f+h) x)
    simp only [LinearMap.add_apply, map_add, hf g x, hh g x]
  smul_mem' := by
    intro c f hf g x
    change (c • f) (X.actLinear k g x) = Y.actLinear k g ((c • f) x)
    simp only [LinearMap.smul_apply, map_smul, hf g x]

/- English theorem prototype (not proved here): for every commutative ring k
and valid tower levels, the recursively specified MixedLabels index a basis
of all bimodule maps between the two induction-restriction span modules.
The stronger intended theorem also specifies each basis vector by the explicit
orbit sum in mixed-hom-theorem.json; that vector construction remains to encode. -/
set_option maxHeartbeats 2000000 in
def TreeMixedBasisStatement (k : Type*) [CommRing k] : Prop :=
  ∀ (m n p q : Nat) (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n),
    Nonempty (Module.Basis (MixedLabels m n p q) k
      (EquivariantMaps k (spanBiset m n p hpm hpn) (spanBiset m n q hqm hqn)))

/- Prescribed-basis version: once the explicit orbit-sum family v is encoded,
this proposition asserts exactly those vectors, not merely a dimension equality. -/
set_option maxHeartbeats 2000000 in
def PrescribedMixedBasisStatement (k : Type*) [CommRing k]
    (m n p q : Nat) (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n)
    (v : MixedLabels m n p q →
      EquivariantMaps k (spanBiset m n p hpm hpn) (spanBiset m n q hqm hqn)) : Prop :=
  ∃ b : Module.Basis (MixedLabels m n p q) k
      (EquivariantMaps k (spanBiset m n p hpm hpn) (spanBiset m n q hqm hqn)),
    ∀ i, b i = v i

end
end WreathTreeMixed


end

/- SOURCE GenericOrbitalBasis; origin=connections; SHA256 dfebc7e392d9b9c7cb7d49031946895864645f3bc0dbcd993eb15fe3466690c8
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/GenericOrbitalBasis.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/- Exact generic coordinate proof adapted from owner verified
Proofs/ParabolicRightDiagramSpanOverCommutativeRings.lean:339–443.
The copied segment has no parabolic hypotheses. Source receipt was reused;
this isolated wrapper exposes its generic finite-biset content publicly. -/
namespace WreathHomBridge
open MackeyDiagrams
open scoped BigOperators Classical
noncomputable section
universe u
variable {K H : Type u} [Group K] [Group H]
variable {X Y : Biset K H}

set_option maxHeartbeats 2000000 in
abbrev pairAction (X Y : Biset K H) : MulAction (K × H) (X.carrier × Y.carrier) where
  smul g z := (X.act g z.1, Y.act g z.2)
  one_smul z := Prod.ext (X.one_act z.1) (Y.one_act z.2)
  mul_smul g k z := Prod.ext (X.mul_act g k z.1) (Y.mul_act g k z.2)

local instance : MulAction (K × H) (X.carrier × Y.carrier) := pairAction X Y

set_option maxHeartbeats 2000000 in
abbrev OrbitIndex (X Y : Biset K H) :=
  ↥(Set.range (MulAction.orbit (K × H) : X.carrier × Y.carrier → _))

set_option maxHeartbeats 2000000 in
def orbitOf (z : X.carrier × Y.carrier) : OrbitIndex X Y :=
  ⟨MulAction.orbit (K × H) z, ⟨z, rfl⟩⟩

set_option maxHeartbeats 2000000 in
def orbitRep (O : OrbitIndex X Y) : X.carrier × Y.carrier :=
  Classical.choose O.property

set_option maxHeartbeats 2000000 in
theorem orbitOf_rep (O : OrbitIndex X Y) : orbitOf (orbitRep O) = O :=
  Subtype.ext (Classical.choose_spec O.property)

set_option maxHeartbeats 2000000 in
theorem orbitOf_eq (O : OrbitIndex X Y) (z : X.carrier × Y.carrier) :
    orbitOf z = O ↔ z ∈ O.val := by
  rw [← orbitOf_rep O]
  exact ⟨fun h => MulAction.orbit_eq_iff.mp (congrArg Subtype.val h),
    fun h => Subtype.ext (MulAction.orbit_eq_iff.mpr h)⟩

set_option maxHeartbeats 2000000 in
abbrev matrixEntry {R : Type*} [CommRing R]
    (M : (X.carrier →₀ R) →ₗ[R] Y.carrier →₀ R) (z : X.carrier × Y.carrier) : R :=
  M (Finsupp.single z.1 1) z.2


set_option maxHeartbeats 2000000 in
theorem actLinear_apply_act {R : Type*} [CommRing R] (g : K × H)
    (w : Y.carrier →₀ R) (y : Y.carrier) :
    Y.actLinear R g w (Y.act g y) = w y := by
  apply Finsupp.mapDomain_apply
  intro a b h
  simpa only [← Y.mul_act, inv_mul_cancel, Y.one_act] using congrArg (Y.act g⁻¹) h

set_option maxHeartbeats 2000000 in
theorem matrix_invariant {R : Type*} [CommRing R] (M : equivariant R X Y)
    (z : X.carrier × Y.carrier) (g : K × H) :
    matrixEntry M.val (g • z) = matrixEntry M.val z := by
  change M.val (Finsupp.single (X.act g z.1) 1) (Y.act g z.2) = _
  rw [← Biset.actLinear_single, M.property g, actLinear_apply_act]

set_option maxHeartbeats 2000000 in
def coordinates (R : Type*) [CommRing R] [Finite Y.carrier] :
    equivariant R X Y ≃ₗ[R] OrbitIndex X Y → R := by
  let coord : equivariant R X Y →ₗ[R] OrbitIndex X Y → R :=
    { toFun := fun M O => matrixEntry M.val (orbitRep O)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective coord
  have hM (M : equivariant R X Y) (z : X.carrier × Y.carrier) :
      matrixEntry M.val z = coord M (orbitOf z) := by
    have h := (orbitOf_eq (orbitOf z) z).mp rfl
    rw [← orbitOf_rep (orbitOf z)] at h
    obtain ⟨g, hg⟩ := h
    exact (congrArg (matrixEntry M.val) hg).symm.trans (matrix_invariant M _ g)
  constructor
  · intro M N h
    apply Subtype.ext
    apply Finsupp.lhom_ext
    intro x r
    rw [← Finsupp.smul_single_one x r, map_smul, map_smul]
    congr 1
    ext y
    exact (hM M (x,y)).trans ((congrFun h (orbitOf (x,y))).trans (hM N (x,y)).symm)
  · intro v
    let col (x : X.carrier) : Y.carrier →₀ R :=
      Finsupp.equivFunOnFinite.symm (fun y => v (orbitOf (x,y)))
    have hcol (x : X.carrier) (y : Y.carrier) : col x y = v (orbitOf (x,y)) :=
      Finsupp.equivFunOnFinite_symm_apply_apply _ _
    let M := Biset.Hom.ofBasis col (by
      intro g x
      ext y
      have sur : Function.Surjective (Y.act g) :=
        fun z => ⟨Y.act g⁻¹ z, by rw [← Y.mul_act, mul_inv_cancel, Y.one_act]⟩
      obtain ⟨w, rfl⟩ := sur y
      rw [actLinear_apply_act, hcol, hcol]
      apply congrArg v
      exact Subtype.ext (MulAction.orbit_eq_iff.mpr ⟨g,rfl⟩))
    refine ⟨⟨M.toLinearMap,M.commutes⟩, ?_⟩
    funext O
    change M.toLinearMap (Finsupp.single (orbitRep O).1 1) (orbitRep O).2 = v O
    rw [Biset.Hom.ofBasis_single, one_smul, hcol, orbitOf_rep]

set_option maxHeartbeats 2000000 in
theorem coordinates_entry {R : Type*} [CommRing R] [Finite Y.carrier]
    (M : equivariant R X Y) (z : X.carrier × Y.carrier) :
    matrixEntry M.val z = coordinates R M (orbitOf z) := by
  have h := (orbitOf_eq (orbitOf z) z).mp rfl
  rw [← orbitOf_rep (orbitOf z)] at h
  obtain ⟨g, hg⟩ := h
  exact (congrArg (matrixEntry M.val) hg).symm.trans (matrix_invariant M _ g)


set_option maxHeartbeats 2000000 in
instance orbitIndex_finite [Finite X.carrier] [Finite Y.carrier] : Finite (OrbitIndex X Y) :=
  Finite.of_surjective (orbitOf (X := X) (Y := Y))
    (fun O => ⟨orbitRep O, orbitOf_rep O⟩)

/- English: all equivariant maps between finite linearized bisets have a
basis indexed by diagonal pair orbits. Its matrix is the indicator of its orbit.
This is a generic bridge only, not the wreath-specific classification. -/
set_option maxHeartbeats 2000000 in
def orbitalBasis (R : Type*) [CommRing R] [Finite X.carrier] [Finite Y.carrier] :
    Module.Basis (OrbitIndex X Y) R (equivariant R X Y) :=
  Module.Basis.ofEquivFun (coordinates R)

set_option maxHeartbeats 2000000 in
theorem orbitalBasis_entry (R : Type*) [CommRing R] [Finite X.carrier] [Finite Y.carrier]
    (O : OrbitIndex X Y) (z : X.carrier × Y.carrier) :
    matrixEntry (orbitalBasis R O).val z = if z ∈ O.val then 1 else 0 := by
  rw [coordinates_entry]
  have hbase : orbitalBasis R O = (coordinates R).symm (Pi.single O 1) :=
    congrFun (Module.Basis.coe_ofEquivFun (coordinates R)) O
  rw [hbase, LinearEquiv.apply_symm_apply, Pi.single_apply]
  by_cases h : orbitOf z = O
  · rw [if_pos h, if_pos ((orbitOf_eq O z).mp h)]
  · rw [if_neg h, if_neg (fun hz => h ((orbitOf_eq O z).mpr hz))]

end
end WreathHomBridge


end

/- SOURCE TransitiveHomInvariants; origin=connections; SHA256 49fe84d01e6aecefc0ae47fef0418ad178f918ab9fc808abd851ba91a7619cb8
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/TransitiveHomInvariants.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams
noncomputable section
universe u v
variable {G H : Type u} [Group G] [Group H]
variable {R : Type v} [CommRing R] {X Y : Biset G H}

set_option maxHeartbeats 2000000 in
lemma actLinear_mul (Y : Biset G H) (g h : G × H) (v : Y.carrier →₀ R) :
    Y.actLinear R (g*h) v = Y.actLinear R g (Y.actLinear R h v) := by
  have he : Y.actLinear R (g*h) = (Y.actLinear R g).comp (Y.actLinear R h) := by
    apply Finsupp.lhom_ext
    intro x r
    simp only [LinearMap.comp_apply, Biset.actLinear_single, Y.mul_act]
  exact LinearMap.congr_fun he v

/- English: fixed vectors under the stabilizer of a selected source point. -/
set_option maxHeartbeats 2000000 in
def StabilizerFixed (R : Type v) [CommRing R] (X Y : Biset G H) (x0 : X.carrier) :
    Submodule R (Y.carrier →₀ R) where
  carrier := {v | ∀ g, X.act g x0 = x0 → Y.actLinear R g v = v}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb g hg; simp [ha g hg, hb g hg]
  smul_mem' := by intro c a ha g hg; simp [ha g hg]

/- English: evaluate an equivariant linear map at the source basis vector x0.
Its value is fixed by the stabilizer of x0. -/
set_option maxHeartbeats 2000000 in
def evaluateAt (x0 : X.carrier) : equivariant R X Y →ₗ[R] StabilizerFixed R X Y x0 where
  toFun f := ⟨f.val (Finsupp.single x0 1), by
    intro g hg
    have he := f.property g (Finsupp.single x0 1)
    rw [Biset.actLinear_single, hg] at he
    exact he.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- English: for a transitive source permutation basis, evaluation at x0 is a
linear equivalence from all equivariant maps to all stabilizer-fixed target
vectors. Proof: a map is determined on the orbit of x0; conversely transport
a fixed vector along any chosen element sending x0 to x. Different choices
differ by a stabilizer element, so the resulting column is well defined. -/
set_option maxHeartbeats 2000000 in
def transitiveHomInvariants (x0 : X.carrier)
    (trans : ∀ x : X.carrier, ∃ g : G × H, X.act g x0 = x) :
    equivariant R X Y ≃ₗ[R] StabilizerFixed R X Y x0 := by
  apply LinearEquiv.ofBijective (evaluateAt x0)
  constructor
  · intro f k hk
    apply Subtype.ext
    apply Finsupp.lhom_ext
    intro x r
    rw [← Finsupp.smul_single_one x r, map_smul, map_smul]
    congr 1
    obtain ⟨g, rfl⟩ := trans x
    rw [← Biset.actLinear_single, f.property g, k.property g]
    exact congrArg (Y.actLinear R g) (congrArg Subtype.val hk)
  · intro v
    let choose (x : X.carrier) : G × H := Classical.choose (trans x)
    have chosen (x : X.carrier) : X.act (choose x) x0 = x := Classical.choose_spec (trans x)
    have transport (x : X.carrier) (g : G × H) (hg : X.act g x0 = x) :
        Y.actLinear R g v.val = Y.actLinear R (choose x) v.val := by
      have hs : X.act ((choose x)⁻¹*g) x0 = x0 := by
        calc
          _ = X.act ((choose x)⁻¹) (X.act g x0) := X.mul_act _ _ _
          _ = X.act ((choose x)⁻¹) x := congrArg (X.act ((choose x)⁻¹)) hg
          _ = X.act ((choose x)⁻¹) (X.act (choose x) x0) :=
            congrArg (X.act ((choose x)⁻¹)) (chosen x).symm
          _ = x0 := by rw [← X.mul_act, inv_mul_cancel, X.one_act]
      have hv := v.property ((choose x)⁻¹*g) hs
      have he := congrArg (Y.actLinear R (choose x)) hv
      rw [← actLinear_mul, mul_inv_cancel_left] at he
      exact he
    let col (x : X.carrier) := Y.actLinear R (choose x) v.val
    have col_equiv (g : G × H) (x : X.carrier) :
        col (X.act g x) = Y.actLinear R g (col x) := by
      have he := transport (X.act g x) (g*choose x) (by rw [X.mul_act, chosen])
      exact he.symm.trans (actLinear_mul Y g (choose x) v.val)
    let f := Biset.Hom.ofBasis col col_equiv
    refine ⟨⟨f.toLinearMap, f.commutes⟩, ?_⟩
    apply Subtype.ext
    change f.toLinearMap (Finsupp.single x0 1) = v.val
    rw [Biset.Hom.ofBasis_single, one_smul]
    exact (transport x0 1 (X.one_act x0)).symm.trans
      (LinearMap.congr_fun (Biset.actLinear_one R Y) v.val)

end
end WreathHomBridge


end

/- SOURCE SpanHomInvariants; origin=connections; SHA256 b8aa6cf612a90989f4f10459d7c0fd09a8e9de3c8ad0b86cb33823b2df592974
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/SpanHomInvariants.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams WreathTreeMixed
noncomputable section
universe u v
variable {P G H : Type u} [Group P] [Group G] [Group H]
variable (a : P →* G) (b : P →* H)

set_option maxHeartbeats 2000000 in
def spanSource : Biset G H := (indBiset a).tensor (resBiset b)
set_option maxHeartbeats 2000000 in
def spanPoint : (spanSource a b).carrier := (indBiset a).pair (resBiset b) (1 : G) (1 : H)

/- English: the balanced span biset is transitive under its exterior groups,
with cyclic generator [1,1]. The pair [g,h] is (g,h⁻¹) acting on that generator. -/
set_option maxHeartbeats 2000000 in
theorem span_transitive (x : (spanSource a b).carrier) :
    ∃ g : G × H, (spanSource a b).act g (spanPoint a b) = x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨g,h⟩
  change G at g
  change H at h
  refine ⟨(g,h⁻¹), ?_⟩
  change Quotient.mk _ (_,_) = Quotient.mk _ (g,h)
  congr 1
  simp [indBiset, resBiset]

/- English: the stabilizer of [1,1] is exactly the graph of the two structure
homomorphisms, with no injectivity assumption needed for this equality. -/
set_option maxHeartbeats 2000000 in
theorem span_stabilizer (g : G × H) :
    (spanSource a b).act g (spanPoint a b) = spanPoint a b ↔
      ∃ p : P, g.1 = a p ∧ g.2 = b p := by
  change Quotient.mk (Biset.balance (indBiset a) (resBiset b))
      ((indBiset a).act (g.1,1) (1 : G), (resBiset b).act (1,g.2) (1 : H)) =
    Quotient.mk (Biset.balance (indBiset a) (resBiset b)) ((1 : G),(1 : H)) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨p,hp,hq⟩
    have hp' : g.1 * (a p)⁻¹ = 1 := by simpa [indBiset] using hp
    have hq' : b p * g.2⁻¹ = 1 := by simpa [resBiset] using hq
    exact ⟨p, (mul_inv_eq_one.mp hp'), (mul_inv_eq_one.mp hq').symm⟩
  · rintro ⟨p,hp,hq⟩
    refine ⟨p, ?_, ?_⟩ <;> simp [indBiset, resBiset, hp, hq]

variable (R : Type v) [CommRing R] (Y : Biset G H)

/- English: target vectors fixed by the source subgroup diagonal action. -/
set_option maxHeartbeats 2000000 in
def GraphFixed : Submodule R (Y.carrier →₀ R) where
  carrier := {v | ∀ p : P, Y.actLinear R (a p,b p) v = v}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy p; simp [hx p,hy p]
  smul_mem' := by intro c x hx p; simp [hx p]

set_option maxHeartbeats 2000000 in
theorem graphFixed_eq_stabilizer :
    GraphFixed a b R Y = StabilizerFixed R (spanSource a b) Y (spanPoint a b) := by
  ext v
  constructor
  · intro hv g hg
    obtain ⟨p,hp,hq⟩ := (span_stabilizer a b g).mp hg
    have he : g = (a p,b p) := Prod.ext hp hq
    rw [he]
    exact hv p
  · intro hv p
    exact hv (a p,b p) ((span_stabilizer a b (a p,b p)).mpr ⟨p,rfl,rfl⟩)

/- English: all actual balanced-span equivariant linear maps are equivalent,
by evaluation at [1,1], to all graph-fixed target vectors. -/
set_option maxHeartbeats 2000000 in
def spanHomInvariants :
    equivariant R (spanSource a b) Y ≃ₗ[R] GraphFixed a b R Y :=
  (transitiveHomInvariants (spanPoint a b) (span_transitive a b)).trans
    (LinearEquiv.ofEq _ _ (graphFixed_eq_stabilizer a b R Y).symm)

end
end WreathHomBridge


end

/- SOURCE WreathProofs.MixedOrbitSlice; origin=root; SHA256 eb580b1e84cb2d68793af8c9c0ea044de490520460b97bdde4e05422f0158e08
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/MixedOrbitSlice.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace MixedOrbitSlice
variable {P Q G H : Type*} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)

/- English: This is the combined outer P action and balancing Q action on
G×H. Its quotient is the flattened mixed orbit space. -/
set_option maxHeartbeats 2000000 in
def relation : Setoid (G × H) where
  r x y := ∃ p : P, ∃ q : Q,
    y.1=pG p*x.1*(qG q)⁻¹ ∧ y.2=qH q*x.2*(pH p)⁻¹
  iseqv := by
    constructor
    · intro x; exact ⟨1,1,by simp,by simp⟩
    · rintro x y ⟨p,q,hg,hh⟩
      refine ⟨p⁻¹,q⁻¹,?_,?_⟩
      · rw [hg]; simp [mul_assoc]
      · rw [hh]; simp [mul_assoc]
    · rintro x y z ⟨p,q,hg,hh⟩ ⟨p',q',hg',hh'⟩
      refine ⟨p'*p,q'*q,?_,?_⟩
      · rw [hg',hg]; simp [mul_assoc]
      · rw [hh',hh]; simp [mul_assoc]

/- English: A mixed orbit has a well-defined double coset of its second
coordinate in qH(Q)\H/pH(P). -/
set_option maxHeartbeats 2000000 in
theorem second_double_coset {x y : G × H}
    (h : (relation pG pH qG qH).r x y) :
    DoubleCoset.mk qH.range pH.range x.2=DoubleCoset.mk qH.range pH.range y.2 := by
  apply (DoubleCoset.eq'' _ _).mpr
  rw [DoubleCoset.rel_iff]
  rcases h with ⟨p,q,hg,hh⟩
  exact ⟨qH q,⟨q,rfl⟩,pH (p⁻¹),⟨p⁻¹,rfl⟩,by simpa using hh⟩

/- English: In the slice with second coordinate d, the only remaining
identifications are precisely the twisted residual subgroup action. -/
set_option maxHeartbeats 2000000 in
theorem slice_iff (d : H) (r r' : G) :
    (relation pG pH qG qH).r (r,d) (r',d) ↔
      ∃ p : P, ∃ q : Q, qH q=d*pH p*d⁻¹ ∧ r'=pG p*r*(qG q)⁻¹ := by
  constructor
  · rintro ⟨p,q,hg,hh⟩
    refine ⟨p,q,?_,hg⟩
    calc
      qH q = (qH q*d*(pH p)⁻¹)*pH p*d⁻¹ := by group
      _ = d*pH p*d⁻¹ := by rw [←hh]
  · rintro ⟨p,q,hh,hg⟩
    refine ⟨p,q,hg,?_⟩
    rw [hh]
    group

/- English: Every point whose second coordinate is in qH(Q)d pH(P)
reaches the slice with second coordinate d. -/
set_option maxHeartbeats 2000000 in
theorem reaches_slice (g : G) (k d : H) (q : Q) (p : P)
    (hk : k=qH q*d*pH p) :
    (relation pG pH qG qH).r (g,k) (pG p*g*qG q,d) := by
  refine ⟨p,q⁻¹,by simp,?_⟩
  rw [hk]
  simp [mul_assoc]

/- English: A trivial residual intersection leaves every G element as a
separate orbit in the slice. -/
set_option maxHeartbeats 2000000 in
theorem trivial_slice_iff (d : H)
    (ht : ∀ p : P, ∀ q : Q, qH q=d*pH p*d⁻¹ → p=1 ∧ q=1) (r r' : G) :
    (relation pG pH qG qH).r (r,d) (r',d) ↔ r=r' := by
  rw [slice_iff]
  constructor
  · rintro ⟨p,q,hh,hg⟩
    obtain ⟨rfl,rfl⟩ := ht p q hh
    simpa using hg.symm
  · rintro rfl
    exact ⟨1,1,by simp,by simp⟩

/- English: If the residual pairs are exactly the two copies of S and their
embeddings in G agree, the slice relation is ordinary S-conjugation in G. -/
set_option maxHeartbeats 2000000 in
theorem conjugation_slice_iff {S : Type*} [Group S] (d : H)
    (sP : S →* P) (sQ : S →* Q) (sG : S →* G)
    (hp : ∀ s, pG (sP s)=sG s) (hq : ∀ s, qG (sQ s)=sG s)
    (hs : ∀ p : P, ∀ q : Q,
      qH q=d*pH p*d⁻¹ ↔ ∃ s : S, p=sP s ∧ q=sQ s) (r r' : G) :
    (relation pG pH qG qH).r (r,d) (r',d) ↔
      ∃ s : S, r'=sG s*r*(sG s)⁻¹ := by
  rw [slice_iff]
  constructor
  · rintro ⟨p,q,hh,hg⟩
    obtain ⟨s,rfl,rfl⟩ := (hs p q).mp hh
    exact ⟨s,by simpa only [hp,hq] using hg⟩
  · rintro ⟨s,h⟩
    exact ⟨sP s,sQ s,(hs _ _).mpr ⟨s,rfl,rfl⟩,by simpa only [hp,hq] using h⟩
end MixedOrbitSlice

/- English: In every mixed orbit, second coordinates have the same double
coset. This is the first part of the complete fibre decomposition. -/
set_option maxHeartbeats 2000000 in
theorem MixedOrbitSlice {P Q G H : Type*} [Group P] [Group Q] [Group G] [Group H]
    (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
    (x y : G × H) (h : (MixedOrbitSlice.relation pG pH qG qH).r x y) :
    DoubleCoset.mk qH.range pH.range x.2=DoubleCoset.mk qH.range pH.range y.2 :=
  MixedOrbitSlice.second_double_coset pG pH qG qH h

end
end

/- SOURCE MixedBalancedQuotient; origin=finite-tests; SHA256 c26b2affa4fa7ab0113046c7dd45de4323bf21e45c91c9ed6b6d4135c7664d2a
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/finite-tests/MixedBalancedQuotient.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace MixedBalancedQuotient
open MackeyDiagrams
open WreathTreeMixed
universe u
variable {P Q G H : Type u} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)

/- English: This is the existing balanced induction/restriction target, with
its original tensor quotient and its original outer biset action. -/
set_option maxHeartbeats 2000000 in
abbrev target : Biset G H := (indBiset qG).tensor (resBiset qH)

set_option maxHeartbeats 2000000 in
def pair (x : G×H) : (target qG qH).carrier :=
  Biset.pair (indBiset qG) (resBiset qH) x.1 x.2

set_option maxHeartbeats 2000000 in
lemma act_pair (p : P) (x : G×H) :
    (target qG qH).act (pG p,pH p) (pair qG qH x)=
      pair qG qH (pG p*x.1,x.2*(pH p)⁻¹) := by
  change Quotient.mk (Biset.balance (indBiset qG) (resBiset qH))
    ((indBiset qG).act (pG p,1) x.1,(resBiset qH).act (1,pH p) x.2)=_
  congr 1
  ext <;> simp [indBiset,resBiset]

/- English: The actual P-orbit relation on the balanced target. -/
set_option maxHeartbeats 2000000 in
def outerOrbit : Setoid (target qG qH).carrier where
  r x y := ∃ p : P, (target qG qH).act (pG p,pH p) x=y
  iseqv := by
    constructor
    · intro x
      refine ⟨1,?_⟩
      simp only [map_one]
      exact (target qG qH).one_act x
    · rintro x y ⟨p,hp⟩
      refine ⟨p⁻¹,?_⟩
      rw [←hp,←(target qG qH).mul_act]
      simp only [Prod.mk_mul_mk,map_inv,inv_mul_cancel]
      exact (target qG qH).one_act x
    · rintro x y z ⟨p,hp⟩ ⟨p',hp'⟩
      refine ⟨p'*p,?_⟩
      simp only [map_mul]
      change (target qG qH).act ((pG p',pH p')*(pG p,pH p)) x=z
      rw [(target qG qH).mul_act,hp,hp']

/- English: Two representatives have P-related balanced tensor classes if
and only if their pairs satisfy the flattened P,Q relation. -/
set_option maxHeartbeats 2000000 in
theorem pair_orbit_iff (x y : G×H) :
    (outerOrbit pG pH qG qH).r (pair qG qH x) (pair qG qH y) ↔
      (MixedOrbitSlice.relation pG pH qG qH).r x y := by
  constructor
  · rintro ⟨p,hp⟩
    rw [act_pair] at hp
    change Quotient.mk (Biset.balance (indBiset qG) (resBiset qH))
      (pG p*x.1,x.2*(pH p)⁻¹)=
        Quotient.mk (Biset.balance (indBiset qG) (resBiset qH)) y at hp
    obtain ⟨q,hg,hh⟩ := Quotient.exact hp
    refine ⟨p,q,?_,?_⟩
    · simpa [indBiset,mul_assoc] using hg.symm
    · simpa [resBiset,mul_assoc] using hh.symm
  · rintro ⟨p,q,hg,hh⟩
    refine ⟨p,?_⟩
    rw [act_pair]
    change Quotient.mk (Biset.balance (indBiset qG) (resBiset qH))
      (pG p*x.1,x.2*(pH p)⁻¹)=
        Quotient.mk (Biset.balance (indBiset qG) (resBiset qH)) y
    apply Quotient.sound
    refine ⟨q,?_,?_⟩
    · simpa [indBiset,mul_assoc] using hg.symm
    · simpa [resBiset,mul_assoc] using hh.symm

set_option maxHeartbeats 2000000 in
def toBalancedOrbit : Quotient (MixedOrbitSlice.relation pG pH qG qH) →
    Quotient (outerOrbit pG pH qG qH) :=
  Quotient.lift (fun x => Quotient.mk _ (pair qG qH x))
    (fun x y h => Quotient.sound ((pair_orbit_iff pG pH qG qH x y).mpr h))

set_option maxHeartbeats 2000000 in
theorem toBalancedOrbit_injective :
    Function.Injective (toBalancedOrbit pG pH qG qH) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  apply Quotient.sound
  exact (pair_orbit_iff pG pH qG qH a b).mp (Quotient.exact h)

set_option maxHeartbeats 2000000 in
theorem toBalancedOrbit_surjective :
    Function.Surjective (toBalancedOrbit pG pH qG qH) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  exact ⟨Quotient.mk _ x,rfl⟩

/- English: The flattened mixed-orbit quotient is equivalent to P-orbits on
the actual balanced tensor target. No new tensor or action is substituted. -/
set_option maxHeartbeats 2000000 in
def quotientEquiv : Quotient (MixedOrbitSlice.relation pG pH qG qH) ≃
    Quotient (outerOrbit pG pH qG qH) :=
  Equiv.ofBijective (toBalancedOrbit pG pH qG qH)
    ⟨toBalancedOrbit_injective pG pH qG qH,toBalancedOrbit_surjective pG pH qG qH⟩

set_option maxHeartbeats 2000000 in
@[simp] theorem quotientEquiv_mk (x : G×H) :
    quotientEquiv pG pH qG qH (Quotient.mk _ x)=
      Quotient.mk _ (pair qG qH x) := rfl

end MixedBalancedQuotient

end
end

/- SOURCE MixedSpanCoordinates; origin=finite-tests; SHA256 c200870d4a406b07a11f4aa1be722e704fee3981f888c58b2ee19cf02b17037b
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/finite-tests/MixedSpanCoordinates.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace MixedSpanCoordinates
open MackeyDiagrams WreathHomBridge MixedBalancedQuotient
open scoped Classical
universe u v
variable {P Q G H : Type u} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
variable (R : Type v) [CommRing R]
variable [Finite (target qG qH).carrier]

/- English: A graph-fixed vector has constant coefficients on the exact
outer P-orbits of the actual balanced target. -/
set_option maxHeartbeats 2000000 in
def graphCoordinate : GraphFixed pG pH R (target qG qH) →ₗ[R]
    Quotient (outerOrbit pG pH qG qH) → R where
  toFun v := Quotient.lift (fun y => v.val y) (by
    rintro x y ⟨p,rfl⟩
    have h := actLinear_apply_act (R:=R) (Y:=target qG qH)
      (pG p,pH p) v.val x
    rw [v.property p] at h
    exact h.symm)
  map_add' v w := by
    funext O
    refine Quotient.inductionOn O ?_
    intro y
    rfl
  map_smul' r v := by
    funext O
    refine Quotient.inductionOn O ?_
    intro y
    rfl

/- English: Finite support is automatic on the finite balanced target;
therefore every orbit coefficient function gives exactly one fixed vector. -/
set_option maxHeartbeats 2000000 in
def graphCoordinates : GraphFixed pG pH R (target qG qH) ≃ₗ[R]
    Quotient (outerOrbit pG pH qG qH) → R := by
  apply LinearEquiv.ofBijective (graphCoordinate pG pH qG qH R)
  constructor
  · intro v w h
    apply Subtype.ext
    ext y
    exact congrFun h (Quotient.mk _ y)
  · intro f
    let v : (target qG qH).carrier →₀ R :=
      Finsupp.equivFunOnFinite.symm (fun y => f (Quotient.mk _ y))
    have hv (y : (target qG qH).carrier) : v y=f (Quotient.mk _ y) :=
      Finsupp.equivFunOnFinite_symm_apply_apply _ _
    have hfix : v∈GraphFixed pG pH R (target qG qH) := by
      intro p
      ext y
      let g : G×H := (pG p,pH p)
      have sur : Function.Surjective ((target qG qH).act g) := by
        intro z
        exact ⟨(target qG qH).act g⁻¹ z,by
          rw [←(target qG qH).mul_act,mul_inv_cancel]
          exact (target qG qH).one_act z⟩
      obtain ⟨x,rfl⟩ := sur y
      rw [actLinear_apply_act,hv,hv]
      apply congrArg f
      exact Quotient.sound ⟨p,rfl⟩
    refine ⟨⟨v,hfix⟩,?_⟩
    funext O
    refine Quotient.inductionOn O ?_
    intro y
    exact hv y

set_option maxHeartbeats 2000000 in
def precomp {α β : Type*} (e : α≃β) : (β→R) ≃ₗ[R] (α→R) where
  toFun f x := f (e x)
  invFun f x := f (e.symm x)
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- English: All actual span-bimodule maps are equivalent to arbitrary
coefficient functions on the root's flattened mixed-orbit quotient. -/
set_option maxHeartbeats 2000000 in
def spanCoordinates : equivariant R (spanSource pG pH) (target qG qH) ≃ₗ[R]
    Quotient (MixedOrbitSlice.relation pG pH qG qH) → R :=
  ((spanHomInvariants pG pH R (target qG qH)).trans
    (graphCoordinates pG pH qG qH R)).trans
      (precomp R (quotientEquiv pG pH qG qH))

set_option maxHeartbeats 2000000 in
instance flatQuotientFinite : Finite (Quotient (MixedOrbitSlice.relation pG pH qG qH)) :=
  Finite.of_equiv (Quotient (outerOrbit pG pH qG qH))
    (quotientEquiv pG pH qG qH).symm

/- English: The orbital coefficient functions give an actual basis of all
actual balanced-span equivariant linear maps, indexed by flattened orbits. -/
set_option maxHeartbeats 2000000 in
def spanBasis : Module.Basis (Quotient (MixedOrbitSlice.relation pG pH qG qH)) R
    (equivariant R (spanSource pG pH) (target qG qH)) :=
  Module.Basis.ofEquivFun (spanCoordinates pG pH qG qH R)

set_option maxHeartbeats 2000000 in
theorem spanCoordinates_entry
    (M : equivariant R (spanSource pG pH) (target qG qH)) (x : G×H) :
    spanCoordinates pG pH qG qH R M (Quotient.mk _ x)=
      M.val (Finsupp.single (spanPoint pG pH) 1) (pair qG qH x) := rfl

set_option maxHeartbeats 2000000 in
theorem spanBasis_entry
    (O : Quotient (MixedOrbitSlice.relation pG pH qG qH)) (x : G×H) :
    (spanBasis pG pH qG qH R O).val
        (Finsupp.single (spanPoint pG pH) 1) (pair qG qH x)=
      if Quotient.mk _ x=O then 1 else 0 := by
  classical
  rw [←spanCoordinates_entry]
  have hb : spanBasis pG pH qG qH R O=
      (spanCoordinates pG pH qG qH R).symm (Pi.single O 1) :=
    congrFun (Module.Basis.coe_ofEquivFun (spanCoordinates pG pH qG qH R)) O
  rw [hb,LinearEquiv.apply_symm_apply,Pi.single_apply]

end MixedSpanCoordinates

end
end

/- SOURCE BalancedTensorBridge; origin=connections; SHA256 7d49f80cd6f3b583bcf27d540243092e3e9a795a14fe19f51f2156b60cade81a
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/BalancedTensorBridge.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams
noncomputable section
universe u v w

/- Generic direct adaptation of verified owner strandBalancedProduct,
Proofs/InductionRestrictionBimoduleStrands.lean:192–251. English: the free
module on the balanced biset has the universal property for k-linear
bilinear maps balanced over the actual group algebra k[H], not just H. -/
set_option maxHeartbeats 2000000 in
theorem algebraBalancedUniversal {K H J : Type u} [Group K] [Group H] [Group J]
    (R : Type v) [CommRing R] (X : Biset K H) (Y : Biset H J) :
    let right := fun (r : MonoidAlgebra R H) (x : X.carrier →₀ R) =>
      freeLift R (fun h : H => X.actLinear R (1, h⁻¹) x) r.coeff
    let left := fun (r : MonoidAlgebra R H) (y : Y.carrier →₀ R) =>
      freeLift R (fun h : H => Y.actLinear R (h, 1) y) r.coeff
    let pair := Biset.pairLinear R X Y
    (∀ r x y, pair (right r x) y = pair x (left r y)) ∧
    (∀ (M : Type w) [AddCommGroup M] [Module R M]
        (f : (X.carrier →₀ R) →ₗ[R] (Y.carrier →₀ R) →ₗ[R] M),
      (∀ r x y, f (right r x) y = f x (left r y)) →
      ∃! lift : ((X.tensor Y).carrier →₀ R) →ₗ[R] M,
        ∀ x y, lift (pair x y) = f x y) := by
  intro right left pair
  have undo (h : H) (x : X.carrier →₀ R) :
      X.actLinear R (1, h⁻¹) (X.actLinear R (1, h) x) = x := by
    have comp_eq :
        (X.actLinear R (1, h⁻¹)).comp (X.actLinear R (1, h)) =
          LinearMap.id := by
      apply Finsupp.lhom_ext
      intro a c
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Biset.actLinear_single, ← X.mul_act,
        Prod.mk_mul_mk, one_mul, inv_mul_cancel, ← Prod.one_eq_mk, X.one_act]
    exact LinearMap.congr_fun comp_eq x
  have right_single (h : H) (x : X.carrier →₀ R) :
      right (MonoidAlgebra.single h 1) x = X.actLinear R (1, h⁻¹) x := by
    simp [right]
  have left_single (h : H) (y : Y.carrier →₀ R) :
      left (MonoidAlgebra.single h 1) y = Y.actLinear R (h, 1) y := by
    simp [left]
  constructor
  · intro r x y
    let l := (pair.flip y).comp
      (freeLift R (fun h : H => X.actLinear R (1, h⁻¹) x))
    let m := (pair x).comp
      (freeLift R (fun h : H => Y.actLinear R (h, 1) y))
    have hlm : l = m := by
      apply Finsupp.lhom_ext
      intro h c
      change pair (freeLift R _ (Finsupp.single h c)) y =
        pair x (freeLift R _ (Finsupp.single h c))
      simp only [freeLift_single, map_smul, LinearMap.smul_apply]
      -- Reindex the inverse in the first slot of diagonal balance.
      have heq := Biset.pairLinear_balance R X Y h
        (X.actLinear R (1, h⁻¹) x) y
      have hinv := undo h⁻¹ x
      simp only [inv_inv] at hinv
      rw [hinv] at heq
      exact congrArg (fun z => c • z) heq.symm
    exact LinearMap.congr_fun hlm r.coeff
  · intro M _ _ f hf
    have diagonal : Biset.IsBalanced f := by
      intro h x y
      have heq := hf (MonoidAlgebra.single h 1) (X.actLinear R (1, h) x) y
      rw [right_single, left_single, undo] at heq
      exact heq.symm
    exact ⟨Biset.liftBalanced f diagonal, Biset.liftBalanced_pairLinear f diagonal,
      fun g hg => Biset.liftBalanced_unique f diagonal g hg⟩


variable {K H J : Type u} [Group K] [Group H] [Group J]
variable (R : Type v) [CommRing R] (X : Biset K H) (Y : Biset H J)

local instance xAdd : AddCommGroup (X.carrier →₀ R) := inferInstance
local instance yAdd : AddCommGroup (Y.carrier →₀ R) := inferInstance
local instance xModule : Module R (X.carrier →₀ R) := inferInstance
local instance yModule : Module R (Y.carrier →₀ R) := inferInstance

set_option maxHeartbeats 2000000 in
abbrev RawTensor := TensorProduct R (X.carrier →₀ R) (Y.carrier →₀ R)

set_option maxHeartbeats 2000000 in
def rightAlgebra (r : MonoidAlgebra R H) (x : X.carrier →₀ R) : X.carrier →₀ R :=
  freeLift R (fun h : H => X.actLinear R (1,h⁻¹) x) r.coeff

set_option maxHeartbeats 2000000 in
def leftAlgebra (r : MonoidAlgebra R H) (y : Y.carrier →₀ R) : Y.carrier →₀ R :=
  freeLift R (fun h : H => Y.actLinear R (h,1) y) r.coeff

/- Actual algebra-balanced tensor: quotient of the ordinary R tensor by
all k[H]-balancing relations, with no group-only relation shortcut. -/
set_option maxHeartbeats 2000000 in
def tensorRelations : Submodule R (RawTensor R X Y) :=
  Submodule.span R {z | ∃ (r : MonoidAlgebra R H) (x : X.carrier →₀ R)
      (y : Y.carrier →₀ R),
    z = TensorProduct.tmul R (rightAlgebra R X r x) y -
      TensorProduct.tmul R x (leftAlgebra R Y r y)}

set_option maxHeartbeats 2000000 in
abbrev AlgebraBalancedTensor := (RawTensor R X Y) ⧸ (tensorRelations R X Y)

set_option maxHeartbeats 2000000 in
def tensorPure (x : X.carrier →₀ R) (y : Y.carrier →₀ R) : AlgebraBalancedTensor R X Y :=
  (tensorRelations R X Y).mkQ (TensorProduct.tmul R x y)

/- English: the actual quotient by every group-algebra balancing relation
is linearly isomorphic to the free module on the balanced biset. The map
sends a pure tensor to the balanced basis pairing. Both inverse laws are
proved from the explicit quotient and the owner balanced universal property. -/
set_option maxHeartbeats 2000000 in
theorem algebraBalancedTensor_equiv :
    ∃ e : AlgebraBalancedTensor R X Y ≃ₗ[R] (X.tensor Y).carrier →₀ R,
      ∀ x y, e (tensorPure R X Y x y) = Biset.pairLinear R X Y x y := by
  let rel := tensorRelations R X Y
  let pair := Biset.pairLinear R X Y
  let forwardRaw := TensorProduct.lift pair
  have hker : rel ≤ forwardRaw.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨r,x,y,rfl⟩
    change forwardRaw (_-_) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact sub_eq_zero.mpr ((algebraBalancedUniversal.{u, v, max u v} R X Y).1 r x y)
  let forward : AlgebraBalancedTensor R X Y →ₗ[R] (X.tensor Y).carrier →₀ R :=
    rel.liftQ forwardRaw hker
  have forward_pure (x y) : forward (tensorPure R X Y x y) = pair x y := by
    change forwardRaw (TensorProduct.tmul R x y) = pair x y
    exact TensorProduct.lift.tmul x y
  let qPair := (TensorProduct.mk R (X.carrier →₀ R) (Y.carrier →₀ R)).compr₂ rel.mkQ
  have q_balance (r : MonoidAlgebra R H) (x : X.carrier →₀ R) (y : Y.carrier →₀ R) :
      qPair (rightAlgebra R X r x) y = qPair x (leftAlgebra R Y r y) := by
    change rel.mkQ _ = rel.mkQ _
    apply (Submodule.Quotient.eq rel).mpr
    exact Submodule.subset_span ⟨r,x,y,rfl⟩
  obtain ⟨back, back_pure, _⟩ :=
    (algebraBalancedUniversal.{u, v, max u v} R X Y).2 (AlgebraBalancedTensor R X Y) qPair q_balance
  have forward_back : forward.comp back = LinearMap.id := by
    obtain ⟨lift, hlift, uniq⟩ := (algebraBalancedUniversal.{u, v, max u v} R X Y).2
      ((X.tensor Y).carrier →₀ R) pair (algebraBalancedUniversal.{u, v, max u v} R X Y).1
    apply (uniq (forward.comp back) ?_).trans (uniq LinearMap.id (by intros; rfl)).symm
    intro x y
    change forward (back (pair x y)) = pair x y
    rw [back_pure]
    exact forward_pure x y
  have back_forward : back.comp forward = LinearMap.id := by
    apply rel.linearMap_qext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change back (forward (tensorPure R X Y x y)) = tensorPure R X Y x y
    rw [forward_pure, back_pure]
    rfl
  refine ⟨LinearEquiv.ofLinearMap forward back forward_back back_forward, forward_pure⟩


/- A named, choice-independent-on-pure-tensors version of the explicit equivalence. -/
set_option maxHeartbeats 2000000 in
def tensorEquiv : AlgebraBalancedTensor R X Y ≃ₗ[R] (X.tensor Y).carrier →₀ R :=
  Classical.choose (algebraBalancedTensor_equiv R X Y)

set_option maxHeartbeats 2000000 in
theorem tensorEquiv_pure (x : X.carrier →₀ R) (y : Y.carrier →₀ R) :
    tensorEquiv R X Y (tensorPure R X Y x y) = Biset.pairLinear R X Y x y :=
  Classical.choose_spec (algebraBalancedTensor_equiv R X Y) x y

/- The canonical exterior action on the quotient tensor, transported along
an equivalence whose formula on every pure tensor has been proved. -/
set_option maxHeartbeats 2000000 in
def tensorAction (g : K × J) : AlgebraBalancedTensor R X Y →ₗ[R] AlgebraBalancedTensor R X Y :=
  (tensorEquiv R X Y).symm.toLinearMap.comp
    (((X.tensor Y).actLinear R g).comp (tensorEquiv R X Y).toLinearMap)

/- English: the transported action is exactly the usual exterior action on
pure tensors: the left external group acts on the first factor, and the
inverse right external group acts on the second factor. -/
set_option maxHeartbeats 2000000 in
theorem tensorAction_pure (g : K × J) (x : X.carrier →₀ R) (y : Y.carrier →₀ R) :
    tensorAction R X Y g (tensorPure R X Y x y) =
      tensorPure R X Y (X.actLinear R (g.1,1) x) (Y.actLinear R (1,g.2) y) := by
  apply (tensorEquiv R X Y).injective
  change tensorEquiv R X Y ((tensorEquiv R X Y).symm
    ((X.tensor Y).actLinear R g (tensorEquiv R X Y (tensorPure R X Y x y)))) = _
  rw [LinearEquiv.apply_symm_apply, tensorEquiv_pure, tensorEquiv_pure]
  exact (Biset.pairLinear_action R X Y (g.1,1) (1,g.2) g (fun _ _ => rfl) x y).symm


end
end WreathHomBridge


end

/- SOURCE TensorHomTransport; origin=connections; SHA256 bcd2b80ab99416370bb29e87e8791633c5eb9bb915bae33e96329a1d6e5cee14
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/TensorHomTransport.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams
noncomputable section
universe u v w z
variable {G H : Type u} [Group G] [Group H]
variable {R : Type v} [CommRing R] {X Y : Biset G H}
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type z} [AddCommGroup N] [Module R N]
variable (eM : M ≃ₗ[R] X.carrier →₀ R) (eN : N ≃ₗ[R] Y.carrier →₀ R)

/- English: canonical action on a module identified with a permutation basis. -/
set_option maxHeartbeats 2000000 in
def conjugatedAction (g : G × H) : M →ₗ[R] M :=
  eM.symm.toLinearMap.comp ((X.actLinear R g).comp eM.toLinearMap)

/- English: actual module maps commuting with both exterior groups, through
these explicit canonical actions. Group-algebra linearity follows by linear
extension of the two group actions; no map is discarded. -/
set_option maxHeartbeats 2000000 in
def tensorHomSpace : Submodule R (M →ₗ[R] N) where
  carrier := {f | ∀ g x, f (conjugatedAction eM g x) = conjugatedAction eN g (f x)}
  zero_mem' := by simp [conjugatedAction]
  add_mem' := by
    intro f k hf hk g x
    change (f+k) (conjugatedAction eM g x) = conjugatedAction eN g ((f+k) x)
    simp only [LinearMap.add_apply, map_add, hf g x, hk g x]
  smul_mem' := by
    intro c f hf g x
    change (c • f) (conjugatedAction eM g x) = conjugatedAction eN g ((c • f) x)
    simp only [LinearMap.smul_apply, map_smul, hf g x]

/- English: conjugating source and target by explicit permutation-basis
isomorphisms induces a linear equivalence on the full bimodule Hom spaces.
For the tensor quotients, use tensorEquiv, whose pure-tensor formula and
usual exterior action were proved in BalancedTensorBridge. -/
set_option maxHeartbeats 2000000 in
def tensorHomTransport : tensorHomSpace eM eN ≃ₗ[R] equivariant R X Y := by
  let E : (M →ₗ[R] N) ≃ₗ[R] ((X.carrier →₀ R) →ₗ[R] Y.carrier →₀ R) :=
    eM.arrowCongr eN
  have heq : tensorHomSpace eM eN = (equivariant R X Y).comap E.toLinearMap := by
    ext f
    constructor
    · intro hf g x
      have hh := congrArg eN (hf g (eM.symm x))
      simpa [E, LinearEquiv.arrowCongr_apply, conjugatedAction] using hh
    · intro hf g x
      apply eN.injective
      have hh := hf g (eM x)
      simpa [E, LinearEquiv.arrowCongr_apply, conjugatedAction] using hh
  exact (LinearEquiv.ofEq _ _ heq).trans (E.ofSubmodule' (equivariant R X Y))

set_option maxHeartbeats 2000000 in
theorem tensorHomTransport_apply (f : tensorHomSpace eM eN) (x : X.carrier →₀ R) :
    (tensorHomTransport eM eN f).val x = eN (f.val (eM.symm x)) := by
  rfl

/- The combined exterior group algebra acts by its finite linear extension.
The inverse in the right coordinate is already built into Biset.act. -/
set_option maxHeartbeats 2000000 in
def exteriorAlgebraAction (r : MonoidAlgebra R (G × H)) (x : M) : M :=
  freeLift R (fun g : G × H => conjugatedAction eM g x) r.coeff

/- English: commuting with the exterior groups is equivalent to commuting
with every element of their group algebra. Thus tensorHomSpace is the full
bimodule Hom condition, not a selected subgroup of its maps. -/
set_option maxHeartbeats 2000000 in
theorem tensorHomSpace_iff_groupAlgebra (f : M →ₗ[R] N) :
    f ∈ tensorHomSpace eM eN ↔
      ∀ (r : MonoidAlgebra R (G × H)) (x : M),
        f (exteriorAlgebraAction eM r x) = exteriorAlgebraAction eN r (f x) := by
  constructor
  · intro hf r x
    have he : f.comp (freeLift R (fun g : G × H => conjugatedAction eM g x)) =
        freeLift R (fun g : G × H => conjugatedAction eN g (f x)) := by
      apply Finsupp.lhom_ext
      intro g c
      simp only [LinearMap.comp_apply, freeLift_single, map_smul, hf g x]
    exact LinearMap.congr_fun he r.coeff
  · intro hf g x
    have he := hf (MonoidAlgebra.single g 1) x
    simpa [exteriorAlgebraAction] using he

end
end WreathHomBridge


end

/- SOURCE TensorSpanCoordinates; origin=connections; SHA256 eab6fbaa570f15f7a6fdbcfead667828a0a505523b52a22897f61d6d96eff61d
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/TensorSpanCoordinates.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams WreathTreeMixed
noncomputable section
open scoped Classical
universe u v
variable {P Q G H : Type u} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
variable (R : Type v) [CommRing R]

/- The concrete k[G] tensor_{k[P]} k[H] source and k[G] tensor_{k[Q]} k[H]
target are the explicit all-group-algebra-relations quotients from the tensor bridge.
Their exterior actions agree with multiplication on every pure tensor. -/
set_option maxHeartbeats 2000000 in
abbrev actualSpanHom := tensorHomSpace
  (tensorEquiv R (indBiset pG) (resBiset pH))
  (tensorEquiv R (indBiset qG) (resBiset qH))

/- English: all maps of the actual balanced tensor bimodules are linearly
isomorphic to arbitrary coefficient functions on the flattened mixed quotient.
This is a concrete tensor statement obtained through proved pure-tensor and
exterior-action identifications, without replacing the tensor module by assertion. -/
set_option maxHeartbeats 2000000 in
def actualSpanCoordinates [Finite (MixedBalancedQuotient.target qG qH).carrier] :
    actualSpanHom pG pH qG qH R ≃ₗ[R]
      Quotient (MixedOrbitSlice.relation pG pH qG qH) → R :=
  (tensorHomTransport
    (tensorEquiv R (indBiset pG) (resBiset pH))
    (tensorEquiv R (indBiset qG) (resBiset qH))).trans
      (MixedSpanCoordinates.spanCoordinates pG pH qG qH R)

set_option maxHeartbeats 2000000 in
instance actualSpanOrbit_finite [Finite (MixedBalancedQuotient.target qG qH).carrier] :
    Finite (Quotient (MixedOrbitSlice.relation pG pH qG qH)) :=
  MixedSpanCoordinates.flatQuotientFinite pG pH qG qH

/- English: an orbital basis of the actual quotient-tensor bimodule Hom. -/
set_option maxHeartbeats 2000000 in
def actualSpanBasis [Finite (MixedBalancedQuotient.target qG qH).carrier] :
    Module.Basis (Quotient (MixedOrbitSlice.relation pG pH qG qH)) R
      (actualSpanHom pG pH qG qH R) :=
  Module.Basis.ofEquivFun (actualSpanCoordinates pG pH qG qH R)

set_option maxHeartbeats 2000000 in
theorem actualSpanCoordinates_entry [Finite (MixedBalancedQuotient.target qG qH).carrier]
    (f : actualSpanHom pG pH qG qH R) (x : G × H) :
    actualSpanCoordinates pG pH qG qH R f (Quotient.mk _ x) =
      tensorEquiv R (indBiset qG) (resBiset qH)
        (f.val (tensorPure R (indBiset pG) (resBiset pH)
          (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1)))
        (MixedBalancedQuotient.pair qG qH x) := by
  change MixedSpanCoordinates.spanCoordinates pG pH qG qH R
    (tensorHomTransport _ _ f) (Quotient.mk _ x) = _
  rw [MixedSpanCoordinates.spanCoordinates_entry]
  change tensorEquiv R (indBiset qG) (resBiset qH)
    (f.val ((tensorEquiv R (indBiset pG) (resBiset pH)).symm
      (Finsupp.single (spanPoint pG pH) 1)))
    (MixedBalancedQuotient.pair qG qH x) = _
  have he : (tensorEquiv R (indBiset pG) (resBiset pH)).symm
      (Finsupp.single (spanPoint pG pH) 1) =
      tensorPure R (indBiset pG) (resBiset pH)
        (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1) := by
    apply (tensorEquiv R (indBiset pG) (resBiset pH)).injective
    rw [LinearEquiv.apply_symm_apply, tensorEquiv_pure]
    change Finsupp.single ((indBiset pG).pair (resBiset pH) (1 : G) (1 : H)) (1 : R) =
      Biset.pairLinear R (indBiset pG) (resBiset pH)
        (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1)
    simpa only [one_mul] using
      (Biset.pairLinear_single R (indBiset pG) (resBiset pH)
        (1 : G) (1 : H) (1 : R) (1 : R)).symm
  rw [he]

set_option maxHeartbeats 2000000 in
theorem tensorEquiv_symm_spanPoint :
    (tensorEquiv R (indBiset pG) (resBiset pH)).symm
      (Finsupp.single (spanPoint pG pH) 1) =
      tensorPure R (indBiset pG) (resBiset pH)
        (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1) := by
  apply (tensorEquiv R (indBiset pG) (resBiset pH)).injective
  rw [LinearEquiv.apply_symm_apply, tensorEquiv_pure]
  change Finsupp.single ((indBiset pG).pair (resBiset pH) (1 : G) (1 : H)) (1 : R) =
    Biset.pairLinear R (indBiset pG) (resBiset pH)
      (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1)
  simpa only [one_mul] using
    (Biset.pairLinear_single R (indBiset pG) (resBiset pH)
      (1 : G) (1 : H) (1 : R) (1 : R)).symm

/- English: the prescribed generator image of each basis map has exactly
coefficient1 on its flattened orbit and0 outside it. -/
set_option maxHeartbeats 2000000 in
theorem actualSpanBasis_entry [Finite (MixedBalancedQuotient.target qG qH).carrier]
    (O : Quotient (MixedOrbitSlice.relation pG pH qG qH)) (x : G × H) :
    tensorEquiv R (indBiset qG) (resBiset qH)
      ((actualSpanBasis pG pH qG qH R O).val
        (tensorPure R (indBiset pG) (resBiset pH)
          (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1)))
      (MixedBalancedQuotient.pair qG qH x) =
      if Quotient.mk _ x = O then 1 else 0 := by
  classical
  rw [← actualSpanCoordinates_entry]
  have hb : actualSpanBasis pG pH qG qH R O =
      (actualSpanCoordinates pG pH qG qH R).symm (Pi.single O 1) :=
    congrFun (Module.Basis.coe_ofEquivFun (actualSpanCoordinates pG pH qG qH R)) O
  rw [hb,LinearEquiv.apply_symm_apply,Pi.single_apply]

end
end WreathHomBridge


end

/- SOURCE MixedAverageBasis; origin=finite-tests; SHA256 aca37f860e9adf261632b2ecd1bc6ed37a0cb0d266f3064edda955393d556696
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/finite-tests/MixedAverageBasis.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
open scoped Classical Pointwise
open QuotientGroup

namespace FiniteActionAverage
variable {P X R : Type*} [Group P] [MulAction P X] [Fintype P] [CommRing R]

/- English: An orbit-map fibre is a coset of the point stabilizer. This proof
specializes Mathlib orbit/stabilizer equivalence; it adapts the same exact
argument in owner InductionBimoduleOrbitSumBasis.lean:210--234 to any action. -/
set_option maxHeartbeats 2000000 in
theorem fiber_card (y z : X) (hz : ∃ p : P,p • y=z) :
    (Finset.univ.filter (fun p : P => p • y=z)).card=
      Nat.card (MulAction.stabilizer P y) := by
  classical
  obtain ⟨k,rfl⟩ := hz
  let S:=MulAction.stabilizer P y
  let e:=MulAction.orbitEquivQuotientStabilizer P y
  let T:=Finset.univ.filter (fun p : P => p • y=k • y)
  have heq (p : P) : p∈T ↔ p∈k • (S : Set P) := by
    rw [mem_leftCoset_iff]
    change p∈T ↔ k⁻¹*p∈S
    rw [←QuotientGroup.eq (s:=S)]
    rw [←e.symm.injective.eq_iff,Subtype.ext_iff]
    change p∈T ↔ k • y=p • y
    simp [T,eq_comm]
  change T.card=Nat.card S
  rw [←Fintype.card_coe T,←Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.subtypeEquivRight heq).trans (S.leftCosetEquivSubgroup k))

set_option maxHeartbeats 2000000 in
theorem sum_single_coeff (y z : X) :
    (∑ p : P,Finsupp.single (p • y) (1:R)) z=
      if ∃ p : P,p • y=z then (Nat.card (MulAction.stabilizer P y):R) else 0 := by
  classical
  have hc : (∑ p : P,Finsupp.single (p • y) (1:R)) z=
      ((Finset.univ.filter (fun p : P=>p • y=z)).card:R) := by
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.card_filter,
      Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [hc]
  by_cases hz : ∃ p : P,p • y=z
  · rw [if_pos hz,fiber_card y z hz]
  · have he : (Finset.univ.filter (fun p : P=>p • y=z))=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ hp
      exact hz ⟨p,hp⟩
    rw [he,Finset.card_empty,Nat.cast_zero,if_neg hz]
end FiniteActionAverage

namespace MixedAverageBasis
open MackeyDiagrams WreathHomBridge MixedBalancedQuotient MixedSpanCoordinates
universe u v
variable {P Q G H : Type u} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
variable (R : Type v) [CommRing R]

set_option maxHeartbeats 2000000 in
def graphAction : MulAction P (target qG qH).carrier where
  smul p y := (target qG qH).act (pG p,pH p) y
  one_smul y := by
    change (target qG qH).act (pG 1,pH 1) y=y
    simp only [map_one]
    exact (target qG qH).one_act y
  mul_smul p q y := by
    change (target qG qH).act (pG (p*q),pH (p*q)) y=
      (target qG qH).act (pG p,pH p) ((target qG qH).act (pG q,pH q) y)
    simp only [map_mul]
    exact (target qG qH).mul_act (pG p,pH p) (pG q,pH q) y

set_option maxHeartbeats 2000000 in
def graphStabilizer (y : (target qG qH).carrier) : Subgroup P :=
  letI := graphAction pG pH qG qH
  MulAction.stabilizer P y

variable [Fintype P] [Finite (target qG qH).carrier]

set_option maxHeartbeats 2000000 in
def fullAverage (x : G×H) : (target qG qH).carrier →₀ R :=
  ∑ p : P,Finsupp.single ((target qG qH).act (pG p,pH p) (pair qG qH x)) 1

/- English: The full subgroup average repeats each distinct orbit element
exactly the stabilizer cardinality many times. The distinct orbit vector is
the generator image of the actual span basis constructed previously. -/
set_option maxHeartbeats 2000000 in
theorem fullAverage_eq_stabilizer_smul (x : G×H) :
    fullAverage pG pH qG qH R x=
      (Nat.card (graphStabilizer pG pH qG qH (pair qG qH x)):R) •
        ((spanBasis pG pH qG qH R (Quotient.mk _ x)).val
          (Finsupp.single (spanPoint pG pH) 1)) := by
  letI := graphAction pG pH qG qH
  apply Finsupp.ext
  intro y
  refine Quotient.inductionOn y ?_
  intro z
  change G×H at z
  change (∑ p : P,Finsupp.single (p • pair qG qH x) (1:R)) (pair qG qH z)=
    (Nat.card (MulAction.stabilizer P (pair qG qH x)):R)*
      ((spanBasis pG pH qG qH R (Quotient.mk _ x)).val
        (Finsupp.single (spanPoint pG pH) 1) (pair qG qH z))
  rw [FiniteActionAverage.sum_single_coeff,spanBasis_entry]
  have he : (∃ p : P,p • pair qG qH x=pair qG qH z) ↔
      (Quotient.mk (MixedOrbitSlice.relation pG pH qG qH) z=Quotient.mk _ x) := by
    change (outerOrbit pG pH qG qH).r (pair qG qH x) (pair qG qH z) ↔ _
    rw [pair_orbit_iff]
    exact ⟨fun h=>(Quotient.sound h).symm,fun h=>Quotient.exact h.symm⟩
  by_cases h : Quotient.mk (MixedOrbitSlice.relation pG pH qG qH) z=Quotient.mk _ x <;>
    simp [he,h]

set_option maxHeartbeats 2000000 in
def averageMap (x : G×H) : equivariant R (spanSource pG pH) (target qG qH) :=
  (Nat.card (graphStabilizer pG pH qG qH (pair qG qH x)):R) •
    spanBasis pG pH qG qH R (Quotient.mk _ x)

set_option maxHeartbeats 2000000 in
theorem averageMap_generator (x : G×H) :
    (averageMap pG pH qG qH R x).val (Finsupp.single (spanPoint pG pH) 1)=
      fullAverage pG pH qG qH R x := by
  simpa [averageMap] using (fullAverage_eq_stabilizer_smul pG pH qG qH R x).symm

section Field
variable {k : Type v} [Field k] [CharZero k]

set_option maxHeartbeats 2000000 in
theorem stabilizer_cast_ne_zero (y : (target qG qH).carrier) :
    (Nat.card (graphStabilizer pG pH qG qH y):k)≠0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

set_option maxHeartbeats 2000000 in
theorem normalized_fullAverage (x : G×H) :
    (Nat.card (graphStabilizer pG pH qG qH (pair qG qH x)):k)⁻¹ •
        fullAverage pG pH qG qH k x=
      (spanBasis pG pH qG qH k (Quotient.mk _ x)).val
        (Finsupp.single (spanPoint pG pH) 1) := by
  rw [fullAverage_eq_stabilizer_smul,smul_smul,
    inv_mul_cancel₀ (stabilizer_cast_ne_zero pG pH qG qH (k:=k) _),one_smul]

/- English: Given any explicit label equivalence to the flattened quotient,
and one chosen pair per label, rescaling the distinct-orbit basis by its
nonzero stabilizer cardinal gives the full-average basis. -/
set_option maxHeartbeats 2000000 in
def fullAverageBasis {L : Type*}
    (e : L≃Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L→G×H) :
    Module.Basis L k (equivariant k (spanSource pG pH) (target qG qH)) :=
  ((spanBasis pG pH qG qH k).reindex e.symm).unitsSMul
    (fun l => Units.mk0 (Nat.card (graphStabilizer pG pH qG qH (pair qG qH (rep l))):k)
      (stabilizer_cast_ne_zero pG pH qG qH (k:=k) _))

set_option maxHeartbeats 2000000 in
theorem fullAverageBasis_apply {L : Type*}
    (e : L≃Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L→G×H)
    (hrep : ∀ l,Quotient.mk (MixedOrbitSlice.relation pG pH qG qH) (rep l)=e l) (l : L) :
    fullAverageBasis pG pH qG qH (k:=k) e rep l=
      averageMap pG pH qG qH k (rep l) := by
  simp only [fullAverageBasis,Module.Basis.unitsSMul_apply,Module.Basis.reindex_apply,
    Equiv.symm_symm,Units.smul_def,Units.val_mk0]
  rw [←hrep l]
  rfl

set_option maxHeartbeats 2000000 in
theorem fullAverageBasis_generator {L : Type*}
    (e : L≃Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L→G×H)
    (hrep : ∀ l,Quotient.mk (MixedOrbitSlice.relation pG pH qG qH) (rep l)=e l) (l : L) :
    (fullAverageBasis pG pH qG qH (k:=k) e rep l).val
        (Finsupp.single (spanPoint pG pH) 1)=
      fullAverage pG pH qG qH k (rep l) := by
  rw [fullAverageBasis_apply pG pH qG qH e rep hrep l]
  exact averageMap_generator pG pH qG qH k (rep l)
end Field

end MixedAverageBasis

end
end

/- SOURCE GroupAlgebraTensorCoordinates; origin=connections; SHA256 3ac203845a2f2a39c8cbc439888b6d2c07f27ec54cbcfc115e8bd2da40cc92c4
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/GroupAlgebraTensorCoordinates.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams WreathTreeMixed
noncomputable section
open scoped Classical
universe u v
variable {P G H : Type u} [Group P] [Group G] [Group H]
variable (R : Type v) [CommRing R] (a : P →* G) (b : P →* H)

/- English: in group-algebra coordinates, the first free factor's right
k[P] action is exactly multiplication through the structure homomorphism. -/
set_option maxHeartbeats 2000000 in
theorem ind_rightAlgebra (r : MonoidAlgebra R P) (x : MonoidAlgebra R G) :
    rightAlgebra R (indBiset a) r x.coeff =
      (x * MonoidAlgebra.mapDomainAlgHom R R a r).coeff := by
  unfold indBiset
  let φ := MonoidAlgebra.mapDomainAlgHom R R a
  change rightAlgebra R (indBiset a) r x.coeff = (x * φ r).coeff
  have hmap (p : P) (c : R) : φ (MonoidAlgebra.single p c) = MonoidAlgebra.single (a p) c := by
    simp [φ, MonoidAlgebra.mapDomainAlgHom]
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, mul_zero, MonoidAlgebra.coeff_zero]
    change (freeLift R _) 0 = 0
    exact map_zero _
  | add r s hr hs =>
    rw [map_add, mul_add, MonoidAlgebra.coeff_add]
    change (freeLift R _) (r.coeff+s.coeff) = _
    rw [map_add]
    exact congrArg₂ (fun x y => x+y) hr hs
  | single p c =>
    rw [hmap]
    simp only [rightAlgebra, MonoidAlgebra.coeff_single, freeLift_single]
    unfold indBiset at *
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [MonoidAlgebra.coeff_zero, map_zero, smul_zero, zero_mul, MonoidAlgebra.coeff_zero]
    | add x y hx hy =>
      rw [MonoidAlgebra.coeff_add, map_add, smul_add, add_mul, MonoidAlgebra.coeff_add, hx, hy]
    | single g d =>
      rw [MonoidAlgebra.coeff_single, Biset.actLinear_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
      change c • Finsupp.single (1*g*(a p⁻¹)⁻¹) d = Finsupp.single (g*a p) (d*c)
      simp [map_inv, mul_comm]

/- English: the second free factor's left k[P] action is exactly left
multiplication through the second structure homomorphism. -/
set_option maxHeartbeats 2000000 in
theorem res_leftAlgebra (r : MonoidAlgebra R P) (y : MonoidAlgebra R H) :
    leftAlgebra R (resBiset b) r y.coeff =
      (MonoidAlgebra.mapDomainAlgHom R R b r * y).coeff := by
  unfold resBiset
  let φ := MonoidAlgebra.mapDomainAlgHom R R b
  change leftAlgebra R (resBiset b) r y.coeff = (φ r * y).coeff
  have hmap (p : P) (c : R) : φ (MonoidAlgebra.single p c) = MonoidAlgebra.single (b p) c := by
    simp [φ, MonoidAlgebra.mapDomainAlgHom]
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, zero_mul, MonoidAlgebra.coeff_zero]
    change (freeLift R _) 0 = 0
    exact map_zero _
  | add r s hr hs =>
    rw [map_add, add_mul, MonoidAlgebra.coeff_add]
    change (freeLift R _) (r.coeff+s.coeff) = _
    rw [map_add]
    exact congrArg₂ (fun x y => x+y) hr hs
  | single p c =>
    rw [hmap]
    simp only [leftAlgebra, MonoidAlgebra.coeff_single, freeLift_single]
    unfold resBiset at *
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      rw [MonoidAlgebra.coeff_zero, map_zero, smul_zero, mul_zero, MonoidAlgebra.coeff_zero]
    | add x y hx hy =>
      rw [MonoidAlgebra.coeff_add, map_add, smul_add, mul_add, MonoidAlgebra.coeff_add, hx, hy]
    | single g d =>
      rw [MonoidAlgebra.coeff_single, Biset.actLinear_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single]
      change c • Finsupp.single (b p*g*1⁻¹) d = Finsupp.single (b p*g) (c*d)
      simp


end
end WreathHomBridge


end

/- SOURCE TensorFullAverageBasis; origin=connections; SHA256 d64834d5e2fc6427aea99875955ed6d14d65308c8dc6c6561885b42ee7b76908
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/connections/TensorFullAverageBasis.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

namespace WreathHomBridge
open MackeyDiagrams WreathTreeMixed MixedBalancedQuotient
noncomputable section
open scoped Classical
universe u v
variable {P Q G H : Type u} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
variable {k : Type v} [Field k] [CharZero k]
variable [Fintype P] [Finite (target qG qH).carrier]

/- English: transfer the exact full subgroup-average basis to the concrete
all-group-algebra-relations tensor quotient Hom through the proved tensor
basis and exterior-action equivalences. This retains all maps. -/
set_option maxHeartbeats 2000000 in
def actualFullAverageBasis {L : Type*}
    (e : L ≃ Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L → G × H) :
    Module.Basis L k (actualSpanHom pG pH qG qH k) :=
  (MixedAverageBasis.fullAverageBasis pG pH qG qH (k := k) e rep).map
    (tensorHomTransport
      (tensorEquiv k (indBiset pG) (resBiset pH))
      (tensorEquiv k (indBiset qG) (resBiset qH))).symm

set_option maxHeartbeats 2000000 in
theorem actualFullAverageBasis_transport {L : Type*}
    (e : L ≃ Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L → G × H) (l : L) :
    tensorHomTransport
      (tensorEquiv k (indBiset pG) (resBiset pH))
      (tensorEquiv k (indBiset qG) (resBiset qH))
      (actualFullAverageBasis pG pH qG qH (k := k) e rep l) =
      MixedAverageBasis.fullAverageBasis pG pH qG qH (k := k) e rep l := by
  change (tensorHomTransport
    (tensorEquiv k (indBiset pG) (resBiset pH))
    (tensorEquiv k (indBiset qG) (resBiset qH)))
    ((tensorHomTransport
      (tensorEquiv k (indBiset pG) (resBiset pH))
      (tensorEquiv k (indBiset qG) (resBiset qH))).symm
        (MixedAverageBasis.fullAverageBasis pG pH qG qH (k := k) e rep l)) = _
  exact LinearEquiv.apply_symm_apply _ _

/- English: if rep l represents the explicit quotient label e l, then the
basis map applied to the source pure generator δ1 tensor δ1 is exactly
Σ_{p∈P} δ_[pG(p)g, h*pH(p)⁻¹], where (g,h)=rep l. The output is read through
the proved target tensor-basis equivalence. No unspecified scalar is omitted. -/
set_option maxHeartbeats 2000000 in
theorem actualFullAverageBasis_generator {L : Type*}
    (e : L ≃ Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L → G × H)
    (hrep : ∀ l, Quotient.mk (MixedOrbitSlice.relation pG pH qG qH) (rep l) = e l) (l : L) :
    tensorEquiv k (indBiset qG) (resBiset qH)
      ((actualFullAverageBasis pG pH qG qH (k := k) e rep l).val
        (tensorPure k (indBiset pG) (resBiset pH)
          (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1))) =
      MixedAverageBasis.fullAverage pG pH qG qH k (rep l) := by
  have ht := actualFullAverageBasis_transport pG pH qG qH (k := k) e rep l
  have hv := congrArg (fun f : equivariant k (spanSource pG pH) (target qG qH) =>
    f.val (Finsupp.single (spanPoint pG pH) 1)) ht
  change tensorEquiv k (indBiset qG) (resBiset qH)
    ((actualFullAverageBasis pG pH qG qH (k := k) e rep l).val
      ((tensorEquiv k (indBiset pG) (resBiset pH)).symm
        (Finsupp.single (spanPoint pG pH) 1))) = _ at hv
  rw [tensorEquiv_symm_spanPoint] at hv
  exact hv.trans (MixedAverageBasis.fullAverageBasis_generator pG pH qG qH e rep hrep l)

/- English: the same basis map on every pure tensor δg tensor δh has the
exact translated full subgroup average, not only the cyclic generator image.
If rep l=(r,d), its value is Σ_p δ_[g*pG(p)*r, d*pH(p)⁻¹*h]. -/
set_option maxHeartbeats 2000000 in
theorem actualFullAverageBasis_pure {L : Type*}
    (e : L ≃ Quotient (MixedOrbitSlice.relation pG pH qG qH)) (rep : L → G × H)
    (hrep : ∀ l, Quotient.mk (MixedOrbitSlice.relation pG pH qG qH) (rep l) = e l)
    (l : L) (g : G) (h : H) :
    tensorEquiv k (indBiset qG) (resBiset qH)
      ((actualFullAverageBasis pG pH qG qH (k := k) e rep l).val
        (tensorPure k (indBiset pG) (resBiset pH)
          (Finsupp.single g 1) (Finsupp.single h 1))) =
      ∑ p : P, Finsupp.single
        (pair qG qH (g * pG p * (rep l).1, (rep l).2 * (pH p)⁻¹ * h)) 1 := by
  let f := actualFullAverageBasis pG pH qG qH (k := k) e rep l
  let sourceGen := tensorPure k (indBiset pG) (resBiset pH)
    (Finsupp.single (1 : G) 1) (Finsupp.single (1 : H) 1)
  have hsource : tensorAction k (indBiset pG) (resBiset pH) (g,h⁻¹) sourceGen =
      tensorPure k (indBiset pG) (resBiset pH) (Finsupp.single g 1) (Finsupp.single h 1) := by
    have hx : (indBiset pG).actLinear k (g,1) (Finsupp.single (1 : G) 1) = Finsupp.single g 1 := by
      simpa [indBiset] using
        (Biset.actLinear_single k (indBiset pG) (g,1) (1 : G) (1 : k))
    have hy : (resBiset pH).actLinear k (1,h⁻¹) (Finsupp.single (1 : H) 1) = Finsupp.single h 1 := by
      simpa [resBiset] using
        (Biset.actLinear_single k (resBiset pH) (1,h⁻¹) (1 : H) (1 : k))
    rw [tensorAction_pure]
    exact congrArg₂ (tensorPure k (indBiset pG) (resBiset pH)) hx hy
  have hf := f.property (g,h⁻¹) sourceGen
  change f.val (tensorAction k (indBiset pG) (resBiset pH) (g,h⁻¹) sourceGen) =
    tensorAction k (indBiset qG) (resBiset qH) (g,h⁻¹) (f.val sourceGen) at hf
  rw [hsource] at hf
  change tensorEquiv k (indBiset qG) (resBiset qH)
    (f.val (tensorPure k (indBiset pG) (resBiset pH)
      (Finsupp.single g 1) (Finsupp.single h 1))) = _
  rw [hf]
  change tensorEquiv k (indBiset qG) (resBiset qH)
    ((tensorEquiv k (indBiset qG) (resBiset qH)).symm
      ((target qG qH).actLinear k (g,h⁻¹)
        (tensorEquiv k (indBiset qG) (resBiset qH) (f.val sourceGen)))) = _
  rw [LinearEquiv.apply_symm_apply]
  have hgen := actualFullAverageBasis_generator pG pH qG qH (k := k) e rep hrep l
  change tensorEquiv k (indBiset qG) (resBiset qH) (f.val sourceGen) = _ at hgen
  rw [hgen]
  simp only [MixedAverageBasis.fullAverage, map_sum, Biset.actLinear_single]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  rw [← (target qG qH).mul_act]
  change Quotient.mk (Biset.balance (indBiset qG) (resBiset qH))
    (g * pG p * (rep l).1 * (qG 1)⁻¹,
      qH 1 * (rep l).2 * (h⁻¹ * pH p)⁻¹) =
    Quotient.mk (Biset.balance (indBiset qG) (resBiset qH))
      (g * pG p * (rep l).1, (rep l).2 * (pH p)⁻¹ * h)
  congr 1
  simp [mul_assoc]

end
end WreathHomBridge


end

/- SOURCE WreathProofs.WreathCubicRelation; origin=root; SHA256 b26c99340a1b1c8d6183c5b82446ac0c3e66b408d2586f810431bba1ba390d52
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathCubicRelation.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

/- English: For every finite group H, over any commutative semiring k in k[H wreath C2], let
 t = sum_h (h,h^-1;swap), and let kappa be the sum over ordered pairs
 (u,v) of (1,u*v*u^-1*v^-1;identity). Then t^3 = kappa*t.
 The proof reindexes the triple expansion by the explicit group-word bijection
 (a,b,c) -> (h=a*b^-1*c,u=a^-1*b,v=h^-1*a).
-/
noncomputable section
namespace WreathCubic
set_option maxHeartbeats 2000000 in
lemma zz : z*z=1 := by decide
set_option maxHeartbeats 2000000 in
lemma zi : z⁻¹=z := by decide
set_option maxHeartbeats 2000000 in
lemma zn : z≠1 := by decide
set_option maxHeartbeats 2000000 in
lemma c2_cases (q : C2) : q=1 ∨ q=z := by
  have hv : (Multiplicative.toAdd q).val < 2 := (Multiplicative.toAdd q).val_lt
  have h : (Multiplicative.toAdd q).val=0 ∨ (Multiplicative.toAdd q).val=1 := by omega
  rcases h with h | h
  · left
    change Multiplicative.toAdd q = 0
    apply ZMod.val_injective 2
    simpa using h
  · right
    change Multiplicative.toAdd q = 1
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

variable {H : Type*} [Group H]
variable {k : Type*} [CommSemiring k]
set_option maxHeartbeats 2000000 in
def term (h : H) : W H := ⟨fun q => if q=1 then h else h⁻¹,z⟩
set_option maxHeartbeats 2000000 in
def right (h : H) : W H := ⟨fun q => if q=1 then 1 else h,1⟩
set_option maxHeartbeats 2000000 in
def comm (u v : H) : H := u*v*u⁻¹*v⁻¹

set_option maxHeartbeats 2000000 in
def rightHom : H →* W H where
  toFun := right
  map_one' := by ext q <;> simp [right]
  map_mul' a b := by
    ext q <;> simp [right,RegularWreathProduct.mul_left]
    split <;> simp_all

set_option maxHeartbeats 2000000 in
def rightAlg : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k (W H) :=
  MonoidAlgebra.mapDomainAlgHom k k rightHom

set_option maxHeartbeats 2000000 in
@[simp] lemma rightAlg_single (h : H) (r : k) :
    rightAlg (MonoidAlgebra.single h r) = MonoidAlgebra.single (right h) r := by
  simp [rightAlg,MonoidAlgebra.mapDomainAlgHom,rightHom]

set_option maxHeartbeats 2000000 in
lemma triple_word (h u v : H) :
    term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹) =
      right (comm u v) * term h := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [term,right,comm,RegularWreathProduct.mul_left,zz,zi,zn] <;> group
  · simp [term,right,RegularWreathProduct.mul_right,zz]

set_option maxHeartbeats 2000000 in
def indexEquiv : (H × H × H) ≃ (H × H × H) where
  toFun x := (x.1*x.2.2,x.1*x.2.2*x.2.1,x.1*x.2.2*x.2.1*x.2.2⁻¹)
  invFun x :=
    let h := x.1*x.2.1⁻¹*x.2.2
    (h,x.1⁻¹*x.2.1,h⁻¹*x.1)
  left_inv x := by rcases x with ⟨h,u,v⟩; dsimp; ext <;> group
  right_inv x := by rcases x with ⟨a,b,c⟩; dsimp; ext <;> group

variable [Fintype H]
set_option maxHeartbeats 2000000 in
abbrev R := MonoidAlgebra k (W H)
set_option maxHeartbeats 2000000 in
def T : R (k:=k) (H:=H) := ∑ h : H, MonoidAlgebra.single (term h) 1
set_option maxHeartbeats 2000000 in
def K : R (k:=k) (H:=H) := ∑ u : H, ∑ v : H, MonoidAlgebra.single (right (comm u v)) 1
set_option maxHeartbeats 2000000 in
def kappa : MonoidAlgebra k H := ∑ u : H, ∑ v : H, MonoidAlgebra.single (comm u v) 1

set_option maxHeartbeats 2000000 in
lemma K_eq_rightAlg : K (k:=k) (H:=H) = rightAlg (kappa (k:=k) (H:=H)) := by
  simp [K,kappa,map_sum]

set_option maxHeartbeats 2000000 in
theorem cubic : T (k:=k) (H:=H)^3 = K (k:=k) (H:=H) * T (k:=k) (H:=H) := by
  classical
  have reindex :
      (∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H))) =
      (∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H))) := by
    have h := Equiv.sum_comp (indexEquiv (H:=H))
      (fun x : H × H × H => (MonoidAlgebra.single (term x.1 * term x.2.1 * term x.2.2) 1 : R (k:=k) (H:=H)))
    simpa [Fintype.sum_prod_type,indexEquiv] using h.symm
  calc
    T^3 = ∑ a : H, ∑ b : H, ∑ c : H,
        (MonoidAlgebra.single (term a * term b * term c) 1 : R (k:=k) (H:=H)) := by
      simp [T,pow_succ,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (term (h*v) * term (h*v*u) * term (h*v*u*v⁻¹)) 1 : R (k:=k) (H:=H)) := reindex
    _ = ∑ h : H, ∑ u : H, ∑ v : H,
        (MonoidAlgebra.single (right (comm u v) * term h) 1 : R (k:=k) (H:=H)) := by
      simp only [triple_word]
    _ = K*T := by
      simp only [K,T,Finset.sum_mul,Finset.mul_sum,MonoidAlgebra.single_mul_single,one_mul]

end WreathCubic

set_option maxHeartbeats 2000000 in
theorem WreathCubicRelation {k H : Type*} [CommSemiring k] [Group H] [Fintype H] :
    (WreathCubic.T (k:=k) (H:=H)) ^ 3 =
      WreathCubic.rightAlg (WreathCubic.kappa (k:=k) (H:=H)) * WreathCubic.T := by
  rw [← WreathCubic.K_eq_rightAlg]
  exact WreathCubic.cubic

end
end

/- SOURCE WreathProofs.WreathDoubleCosetRecursion; origin=root; SHA256 14aaf362fb99e1ca99393b0f7c888c98a3df8ee07313d64217ca04a6cf3d56c6
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathDoubleCosetRecursion.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathDoubleCoset
open WreathCubic
variable {H : Type*} [Group H]

/- English: The tower embeds H as the first root branch. -/
set_option maxHeartbeats 2000000 in
def first : H →* W H where
  toFun h := ⟨fun q => if q=1 then h else 1,1⟩
  map_one' := by ext q <;> simp
  map_mul' a b := by
    ext q <;> simp [RegularWreathProduct.mul_left]
    split <;> simp_all

/- English: Root coordinates (a,b;epsilon) of H wreath C2. -/

set_option maxHeartbeats 2000000 in
@[simp] theorem coords_first (a b : H) (e : C2) : (coords a b e).left 1 = a := by
  simp [coords]
set_option maxHeartbeats 2000000 in
@[simp] theorem coords_second (a b : H) (e : C2) : (coords a b e).left z = b := by
  simp [coords,zn]
set_option maxHeartbeats 2000000 in
@[simp] theorem coords_right (a b : H) (e : C2) : (coords a b e).right = e := rfl

set_option maxHeartbeats 2000000 in
theorem coords_eta (w : W H) : coords (w.left 1) (w.left z) w.right = w := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp
  · rfl

set_option maxHeartbeats 2000000 in
theorem coords_injective {a b c d : H} {e f : C2} :
    coords a b e = coords c d f ↔ a=c ∧ b=d ∧ e=f := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun w : W H => w.left 1) h,
      by simpa using congrArg (fun w : W H => w.left z) h,
      congrArg RegularWreathProduct.right h⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

/- English: Left and right embedded multiplication acts only on the first
coordinate at an even root. -/
set_option maxHeartbeats 2000000 in
theorem even_action (u v a b : H) :
    first u * coords a b 1 * first v = coords (u*a*v) b 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [first,coords,RegularWreathProduct.mul_left,zn,mul_assoc]
  · simp [first,coords]

/- English: At an odd root, the two subgroup actions act on separate coordinates. -/
set_option maxHeartbeats 2000000 in
theorem odd_action (u v a b : H) :
    first u * coords a b z * first v = coords (u*a) (b*v) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [first,coords,RegularWreathProduct.mul_left,zn,zi,zz,mul_assoc]
  · simp [first,coords]

variable (P Q : Subgroup H)

/- English: Even-root double cosets are a lower double coset and an unchanged
second coordinate. -/
set_option maxHeartbeats 2000000 in
theorem even_rel_iff (a b c d : H) :
    DoubleCoset.setoid (P.map first : Set (W H)) (Q.map first : Set (W H))
      (coords a b 1) (coords c d 1) ↔
    DoubleCoset.setoid (P : Set H) (Q : Set H) a c ∧ b=d := by
  rw [DoubleCoset.rel_iff,DoubleCoset.rel_iff]
  constructor
  · rintro ⟨u,⟨u,hu,rfl⟩,v,⟨v,hv,rfl⟩,h⟩
    rw [even_action,coords_injective] at h
    exact ⟨⟨u,hu,v,hv,h.1⟩,h.2.1.symm⟩
  · rintro ⟨⟨u,hu,v,hv,h⟩,rfl⟩
    refine ⟨first u,⟨u,hu,rfl⟩,first v,⟨v,hv,rfl⟩,?_⟩
    rw [even_action,h]

/- English: Odd-root double cosets are an independent left P coset and right
Q coset. -/
set_option maxHeartbeats 2000000 in
theorem odd_rel_iff (a b c d : H) :
    DoubleCoset.setoid (P.map first : Set (W H)) (Q.map first : Set (W H))
      (coords a b z) (coords c d z) ↔
    DoubleCoset.setoid (P : Set H) (⊥ : Subgroup H) a c ∧
    DoubleCoset.setoid (⊥ : Subgroup H) (Q : Set H) b d := by
  rw [DoubleCoset.rel_iff,DoubleCoset.rel_iff,DoubleCoset.rel_iff]
  constructor
  · rintro ⟨u,⟨u,hu,rfl⟩,v,⟨v,hv,rfl⟩,h⟩
    rw [odd_action,coords_injective] at h
    exact ⟨⟨u,hu,1,by simp,by simpa using h.1⟩,
      ⟨1,by simp,v,hv,by simpa using h.2.1⟩⟩
  · rintro ⟨⟨u,hu,v,hv,h⟩,⟨x,hx,y,hy,j⟩⟩
    have hv' : v=1 := hv
    have hx' : x=1 := hx
    subst v; subst x
    simp only [mul_one,one_mul] at h j
    refine ⟨first u,⟨u,hu,rfl⟩,first y,⟨y,hy,rfl⟩,?_⟩
    rw [odd_action,h,j]

/- English: A double coset preserves root parity. -/
set_option maxHeartbeats 2000000 in
theorem parity_eq_of_rel {x y : W H}
    (h : DoubleCoset.setoid (P.map first : Set (W H)) (Q.map first : Set (W H)) x y) :
    x.right=y.right := by
  rw [DoubleCoset.rel_iff] at h
  rcases h with ⟨u,⟨u,hu,rfl⟩,v,⟨v,hv,rfl⟩,rfl⟩
  simp [first]

/- English: The recursive double-coset labels at a single root are lower
 double cosets with a spectator coordinate, or independent left and right cosets. -/
set_option maxHeartbeats 2000000 in
abbrev RootLabels :=
  (DoubleCoset.Quotient (P : Set H) (Q : Set H) × H) ⊕
  (DoubleCoset.Quotient (P : Set H) (⊥ : Subgroup H) ×
    DoubleCoset.Quotient (⊥ : Subgroup H) (Q : Set H))

set_option maxHeartbeats 2000000 in
def code (w : W H) : RootLabels P Q :=
  if w.right=1 then Sum.inl (DoubleCoset.mk P Q (w.left 1),w.left z)
  else Sum.inr (DoubleCoset.mk P ⊥ (w.left 1),DoubleCoset.mk ⊥ Q (w.left z))

set_option maxHeartbeats 2000000 in
@[simp] theorem code_even (a b : H) :
    code P Q (coords a b 1) = Sum.inl (DoubleCoset.mk P Q a,b) := by
  simp [code]

set_option maxHeartbeats 2000000 in
@[simp] theorem code_odd (a b : H) :
    code P Q (coords a b z) = Sum.inr (DoubleCoset.mk P ⊥ a,DoubleCoset.mk ⊥ Q b) := by
  simp [code,zn]

/- English: The root label is a complete double-coset invariant. -/
set_option maxHeartbeats 2000000 in
theorem code_eq_iff (x y : W H) : code P Q x = code P Q y ↔
    DoubleCoset.setoid (P.map first : Set (W H)) (Q.map first : Set (W H)) x y := by
  rw [← coords_eta x,← coords_eta y]
  rcases c2_cases x.right with hx | hx <;> rcases c2_cases y.right with hy | hy
  · simp only [hx,hy,code_even,Sum.inl.injEq,Prod.mk.injEq,DoubleCoset.eq'',even_rel_iff]
  · simp only [hx,hy,code_even,code_odd,Sum.inl_ne_inr,false_iff]
    intro h
    have hj := parity_eq_of_rel P Q h
    exact zn (by simpa [coords] using hj.symm)
  · simp only [hx,hy,code_odd,code_even,Sum.inr_ne_inl,false_iff]
    intro h
    have hj := parity_eq_of_rel P Q h
    exact zn (by simpa [coords] using hj)
  · simp only [hx,hy,code_odd,Sum.inr.injEq,Prod.mk.injEq,DoubleCoset.eq'',odd_rel_iff]

set_option maxHeartbeats 2000000 in
def quotientCode : DoubleCoset.Quotient (P.map first : Set (W H))
    (Q.map first : Set (W H)) → RootLabels P Q :=
  Quotient.lift (code P Q) (fun x y h => (code_eq_iff P Q x y).2 h)

/- English: The even/odd recursion is an equivalence of actual double-coset
quotients, not just a count or a list of candidates. -/
set_option maxHeartbeats 2000000 in
def quotientEquiv : DoubleCoset.Quotient (P.map first : Set (W H))
    (Q.map first : Set (W H)) ≃ RootLabels P Q :=
  Equiv.ofBijective (quotientCode P Q) ⟨by
    intro x y h
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact Quotient.sound ((code_eq_iff P Q x y).1 h),by
    intro y
    rcases y with ⟨a,b⟩ | ⟨a,b⟩
    · refine ⟨DoubleCoset.mk (P.map first) (Q.map first) (coords a.out b 1),?_⟩
      change code P Q (coords a.out b 1) = _
      rw [code_even,DoubleCoset.out_eq']
    · refine ⟨DoubleCoset.mk (P.map first) (Q.map first) (coords a.out b.out z),?_⟩
      change code P Q (coords a.out b.out z) = _
      rw [code_odd,DoubleCoset.out_eq',DoubleCoset.out_eq']⟩

end WreathDoubleCoset

/- English: The even and odd coordinate classifications are valid for every
pair of subgroups of any group, without finiteness assumptions. -/
set_option maxHeartbeats 2000000 in
theorem WreathDoubleCosetRecursion {H : Type*} [Group H] (P Q : Subgroup H) :
    (∀ a b c d, DoubleCoset.setoid (P.map WreathDoubleCoset.first : Set (WreathCubic.W H))
      (Q.map WreathDoubleCoset.first : Set (WreathCubic.W H))
      (WreathDoubleCoset.coords a b 1) (WreathDoubleCoset.coords c d 1) ↔
      DoubleCoset.setoid (P : Set H) (Q : Set H) a c ∧ b=d) ∧
    (∀ a b c d, DoubleCoset.setoid (P.map WreathDoubleCoset.first : Set (WreathCubic.W H))
      (Q.map WreathDoubleCoset.first : Set (WreathCubic.W H))
      (WreathDoubleCoset.coords a b WreathCubic.z) (WreathDoubleCoset.coords c d WreathCubic.z) ↔
      DoubleCoset.setoid (P : Set H) (⊥ : Subgroup H) a c ∧
      DoubleCoset.setoid (⊥ : Subgroup H) (Q : Set H) b d) :=
  ⟨WreathDoubleCoset.even_rel_iff P Q,WreathDoubleCoset.odd_rel_iff P Q⟩


end
end

/- SOURCE ResidualIntersection; origin=finite-tests; SHA256 421d0730575e42b93024768cd13d9aa5a3d36a9b0d5552cbb28d758ac5a80048
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/finite-tests/ResidualIntersection.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathResidualIntersection
open WreathCubic WreathDoubleCoset
variable {H : Type*} [Group H]

/- English: The first branch embedding is injective. -/
set_option maxHeartbeats 2000000 in
lemma first_injective : Function.Injective (first (H:=H)) := by
  intro a b h
  have h' := congrArg (fun w : W H => w.left 1) h
  simpa [first] using h'

/- English: At an odd root, conjugating a first-branch subgroup element moves
it into the second branch. Its second coordinate is b*h*b^-1. -/
set_option maxHeartbeats 2000000 in
lemma odd_conjugate (a b h : H) :
    coords a b z*first h*(coords a b z)⁻¹=coords 1 (b*h*b⁻¹) 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [coords,first,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zz,zi,zn]
  · simp [coords,first,RegularWreathProduct.mul_right,RegularWreathProduct.inv_right]

/- English: At an even root, the residual first-branch intersection is the
ordinary lower conjugated intersection; the second coordinate does not enter. -/
set_option maxHeartbeats 2000000 in
lemma even_conjugate (a b h : H) :
    coords a b 1*first h*(coords a b 1)⁻¹=first (a*h*a⁻¹) := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [coords,first,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn]
  · simp [coords,first,RegularWreathProduct.mul_right,RegularWreathProduct.inv_right]

set_option maxHeartbeats 2000000 in
lemma first_mem_map (Q : Subgroup H) (h : H) :
    first h∈Q.map first ↔ h∈Q := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact first_injective h ▸ hx
  · intro h
    exact ⟨_,h,rfl⟩

set_option maxHeartbeats 2000000 in
lemma odd_residual_member (P Q : Subgroup H) (a b h : H) :
    h∈P ∧ coords a b z*first h*(coords a b z)⁻¹∈Q.map first ↔ h=1 := by
  rw [odd_conjugate]
  constructor
  · rintro ⟨_,x,hx,heq⟩
    have hs:=congrArg (fun w : W H=>w.left z) heq
    have hs' : 1=b*h*b⁻¹ := by simpa [first,zn] using hs
    have : b*h*b⁻¹=1 := hs'.symm
    simpa [mul_assoc] using (congrArg (fun y:H=>b⁻¹*y*b) this)
  · rintro rfl
    simp only [mul_one,mul_inv_cancel]
    exact ⟨P.one_mem,⟨1,Q.one_mem,by ext q <;> simp [first,coords]⟩⟩

set_option maxHeartbeats 2000000 in
lemma even_residual_member (P Q : Subgroup H) (a b h : H) :
    h∈P ∧ coords a b 1*first h*(coords a b 1)⁻¹∈Q.map first ↔
      h∈P ∧ a*h*a⁻¹∈Q := by
  rw [even_conjugate,first_mem_map]

/- English: The residual subgroup is first(P) intersect d^-1 first(Q)d,
expressed by pullback along the actual inner automorphism x -> d*x*d^-1. -/
set_option maxHeartbeats 2000000 in
def residual (P Q : Subgroup H) (d : W H) : Subgroup (W H) :=
  P.map first ⊓ (Q.map first).comap (MulAut.conj d).toMonoidHom

set_option maxHeartbeats 2000000 in
lemma first_mem_residual (P Q : Subgroup H) (d : W H) (h : H) :
    first h∈residual P Q d ↔ h∈P ∧ d*first h*d⁻¹∈Q.map first := by
  change (first h∈P.map first ∧ d*first h*d⁻¹∈Q.map first) ↔ _
  rw [first_mem_map]

/- English: Every odd-root residual intersection is trivial. -/
set_option maxHeartbeats 2000000 in
theorem odd_residual (P Q : Subgroup H) (a b : H) :
    residual P Q (coords a b z)=⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  have hwP : w∈P.map first := hw.1
  rcases hwP with ⟨h,hp,rfl⟩
  have hm := (first_mem_residual P Q (coords a b z) h).mp hw
  have hh : h=1 := (odd_residual_member P Q a b h).mp hm
  simp [hh]

/- English: Every even-root residual intersection is the first embedding of
the corresponding lower residual subgroup. -/
set_option maxHeartbeats 2000000 in
theorem even_residual (P Q : Subgroup H) (a b : H) :
    residual P Q (coords a b 1)=
      (P ⊓ Q.comap (MulAut.conj a).toMonoidHom).map first := by
  ext w
  constructor
  · intro hw
    have hwP : w∈P.map first := hw.1
    rcases hwP with ⟨h,hp,rfl⟩
    have hm := (first_mem_residual P Q (coords a b 1) h).mp hw
    have hm' := (even_residual_member P Q a b h).mp hm
    exact ⟨h,⟨hm'.1,hm'.2⟩,rfl⟩
  · rintro ⟨h,⟨hp,hq⟩,rfl⟩
    apply (first_mem_residual P Q (coords a b 1) h).mpr
    apply (even_residual_member P Q a b h).mpr
    exact ⟨hp,hq⟩

/- English: If the first coordinate centralizes a subgroup R containing P,
the even residual is simply first(P intersect Q). In nested tower subgroups
this is the first embedding of the smaller subgroup. -/
set_option maxHeartbeats 2000000 in
theorem even_residual_of_centralizes (P Q R : Subgroup H) (a b : H)
    (hP : P≤R) (ha : ∀ h∈R,Commute a h) :
    residual P Q (coords a b 1)=(P ⊓ Q).map first := by
  rw [even_residual]
  congr 1
  ext h
  change (h∈P ∧ a*h*a⁻¹∈Q) ↔ h∈P ∧ h∈Q
  have hc (hp : h∈P) : a*h*a⁻¹=h := by
    rw [(ha h (hP hp)).eq]
    group
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨hp,by simpa only [hc hp] using hq⟩
  · rintro ⟨hp,hq⟩
    exact ⟨hp,by simpa only [hc hp] using hq⟩

set_option maxHeartbeats 2000000 in
theorem even_residual_of_le (P Q : Subgroup H) (a b : H)
    (hPQ : P≤Q) (ha : ∀ h∈Q,Commute a h) :
    residual P Q (coords a b 1)=P.map first := by
  simpa only [inf_eq_left.mpr hPQ] using
    even_residual_of_centralizes P Q Q a b hPQ ha

set_option maxHeartbeats 2000000 in
theorem even_residual_of_ge (P Q : Subgroup H) (a b : H)
    (hQP : Q≤P) (ha : ∀ h∈P,Commute a h) :
    residual P Q (coords a b 1)=Q.map first := by
  simpa only [inf_eq_right.mpr hQP] using
    even_residual_of_centralizes P Q P a b le_rfl ha
end WreathResidualIntersection

end
end

/- SOURCE TowerDoubleCosets; origin=source; SHA256 04a0291f708d400a5012f414d5f25000e7eb09189e63ea6b0b39eb9726d82604
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/source/TowerDoubleCosets.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
open scoped Classical
namespace WreathTowerDoubleCosets
open WreathTreeMixed WreathDoubleCoset

/- English: The coordinate-first homomorphism is exactly the declared tower step. -/
set_option maxHeartbeats 2000000 in
theorem leftHom_eq_first (n : Nat) : leftHom n = (first : A n →* A (n+1)) := rfl

/- English: Inserting into the first branch is injective, by its first coordinate. -/
set_option maxHeartbeats 2000000 in
theorem first_injective {H : Type*} [Group H] : Function.Injective (first : H →* WreathCubic.W H) := by
  intro a b h
  have hh := congrArg (fun w : WreathCubic.W H => w.left 1) h
  simpa [first] using hh

/- English: Every iterated first-branch tower inclusion is injective. -/
set_option maxHeartbeats 2000000 in
theorem includeByGap_injective (p d : Nat) : Function.Injective (includeByGap p d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih => exact first_injective.comp ih

/- English: The actual embedded level-p subgroup at gap d. -/
set_option maxHeartbeats 2000000 in
def gapRange (p d : Nat) : Subgroup (A (p+d)) := (includeByGap p d).range

set_option maxHeartbeats 2000000 in
@[simp] theorem gapRange_zero (p : Nat) : gapRange p 0 = ⊤ := by
  ext x
  constructor
  · intro _; trivial
  · intro _; exact ⟨x,rfl⟩

/- English: Increasing the gap maps the old subgroup into the first branch. -/
set_option maxHeartbeats 2000000 in
theorem gapRange_succ (p d : Nat) :
    gapRange p (d+1) = (gapRange p d).map first := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨includeByGap p d a,⟨a,rfl⟩,rfl⟩
  · rintro ⟨b,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩

set_option maxHeartbeats 2000000 in
abbrev DC {H : Type*} [Group H] (P Q : Subgroup H) :=
  DoubleCoset.Quotient (P : Set H) (Q : Set H)

/- English: A double quotient by two trivial subgroups is the original group. -/
set_option maxHeartbeats 2000000 in
def botBotEquiv (H : Type*) [Group H] : DC (⊥ : Subgroup H) ⊥ ≃ H where
  toFun := Quotient.lift id (by
    intro x y h
    rcases DoubleCoset.rel_iff.mp h with ⟨a,ha,b,hb,h⟩
    have ha' : a=1 := ha
    have hb' : b=1 := hb
    simpa [ha',hb'] using h.symm)
  invFun := DoubleCoset.mk ⊥ ⊥
  left_inv := by intro x; induction x using Quotient.inductionOn with | _ x => rfl
  right_inv := by intro x; rfl

/- English: Left double quotient by the whole group has one element. -/
set_option maxHeartbeats 2000000 in
def topLeftEquiv {H : Type*} [Group H] (Q : Subgroup H) : DC ⊤ Q ≃ PUnit :=
  Equiv.ofBijective (fun _ => PUnit.unit) ⟨by
    intro a b _
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        apply Quotient.sound
        apply DoubleCoset.rel_iff.mpr
        exact ⟨b*a⁻¹,by trivial,1,Q.one_mem,by group⟩,by
    intro x
    exact ⟨DoubleCoset.mk ⊤ Q 1,Subsingleton.elim _ _⟩⟩

/- English: Inversion exchanges left and right subgroups of a double quotient. -/
set_option maxHeartbeats 2000000 in
def inverseEquiv {H : Type*} [Group H] (P Q : Subgroup H) : DC P Q ≃ DC Q P where
  toFun := Quotient.lift (fun a => DoubleCoset.mk Q P a⁻¹) (by
    intro x y h
    apply Quotient.sound
    rcases DoubleCoset.rel_iff.mp h with ⟨a,ha,b,hb,rfl⟩
    apply DoubleCoset.rel_iff.mpr
    exact ⟨b⁻¹,Q.inv_mem hb,a⁻¹,P.inv_mem ha,by group⟩)
  invFun := Quotient.lift (fun a => DoubleCoset.mk P Q a⁻¹) (by
    intro x y h
    apply Quotient.sound
    rcases DoubleCoset.rel_iff.mp h with ⟨a,ha,b,hb,rfl⟩
    apply DoubleCoset.rel_iff.mpr
    exact ⟨b⁻¹,P.inv_mem hb,a⁻¹,Q.inv_mem ha,by group⟩)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
      change DoubleCoset.mk P Q (x⁻¹)⁻¹ = DoubleCoset.mk P Q x
      rw [inv_inv]
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
      change DoubleCoset.mk Q P (x⁻¹)⁻¹ = DoubleCoset.mk Q P x
      rw [inv_inv]

/- English: Two parity copies of a pair are a pair with an explicit C2 tag. -/
set_option maxHeartbeats 2000000 in
def parityPairEquiv (X H : Type*) : ((X × H) ⊕ (X × H)) ≃ X × H × WreathCubic.C2 where
  toFun := fun x => match x with
    | Sum.inl (a,b) => (a,b,1)
    | Sum.inr (a,b) => (a,b,WreathCubic.z)
  invFun := fun (a,b,e) => if e=1 then Sum.inl (a,b) else Sum.inr (a,b)
  left_inv := by intro x; rcases x with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [WreathCubic.zn]
  right_inv := by
    rintro ⟨a,b,e⟩
    rcases WreathCubic.c2_cases e with rfl | rfl <;> simp [WreathCubic.zn]

/- English: Equal subgroup data gives a representative-preserving quotient equivalence. -/
set_option maxHeartbeats 2000000 in
def dcCongr {H : Type*} [Group H] (P Q P' Q' : Subgroup H)
    (hp : P=P') (hq : Q=Q') : DC P Q ≃ DC P' Q' where
  toFun := Quotient.map id (by intro a b h; subst P'; subst Q'; exact h)
  invFun := Quotient.map id (by intro a b h; subst P'; subst Q'; exact h)
  left_inv x := by induction x using Quotient.inductionOn with | _ x => rfl
  right_inv x := by induction x using Quotient.inductionOn with | _ x => rfl

set_option maxHeartbeats 2000000 in
@[simp] theorem dcCongr_mk {H : Type*} [Group H] (P Q P' Q' : Subgroup H)
    (hp : P=P') (hq : Q=Q') (x : H) :
    dcCongr P Q P' Q' hp hq (DoubleCoset.mk P Q x) = DoubleCoset.mk P' Q' x := rfl

/- English: Left cosets at a root recurse as lower left coset, spectator and parity. -/
set_option maxHeartbeats 2000000 in
def leftRootEquiv {H : Type*} [Group H] (P : Subgroup H) :
    DC (P.map first) (⊥ : Subgroup (WreathCubic.W H)) ≃
      DC P ⊥ × H × WreathCubic.C2 :=
  (dcCongr _ _ _ _ rfl (Subgroup.map_bot first).symm).trans
    ((quotientEquiv P (⊥ : Subgroup H)).trans
      ((Equiv.sumCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl _) (botBotEquiv H))).trans (parityPairEquiv _ _)))

/- English: The recursive coset labels classify actual left cosets of the tower inclusion. -/
set_option maxHeartbeats 2000000 in
def leftCosetEquiv (p : Nat) : (d : Nat) → DC (gapRange p d) ⊥ ≃ CosetLabels p d
  | 0 => by simpa only [gapRange_zero,CosetLabels] using (topLeftEquiv (⊥ : Subgroup (A p)))
  | d+1 =>
    (dcCongr _ _ _ _ (gapRange_succ p d) rfl).trans
      ((leftRootEquiv (gapRange p d)).trans
        (Equiv.prodCongr (leftCosetEquiv p d) (Equiv.refl _)))

/- English: Inverse representatives give the same explicit labels for right cosets. -/
set_option maxHeartbeats 2000000 in
def rightCosetEquiv (p d : Nat) : DC (⊥ : Subgroup (A (p+d))) (gapRange p d) ≃ CosetLabels p d :=
  (inverseEquiv ⊥ (gapRange p d)).trans (leftCosetEquiv p d)

/- English: The left-coset equivalence evaluates directly on root coordinates. -/
set_option maxHeartbeats 2000000 in
theorem leftCosetEquiv_coords (p d : Nat) (a b : A (p+d)) (e : WreathCubic.C2) :
    leftCosetEquiv p (d+1) (DoubleCoset.mk _ _ (coords a b e)) =
      (leftCosetEquiv p d (DoubleCoset.mk _ _ a),b,e) := by
  rcases WreathCubic.c2_cases e with rfl | rfl <;> rfl

/- English: Actual coordinate-recursive left-coset representatives, without quotient.out. -/

/- English: Every recursive coset representative has its prescribed actual quotient label. -/
set_option maxHeartbeats 2000000 in
theorem recursiveCosetRep_spec (p : Nat) : ∀ (d : Nat) (x : CosetLabels p d),
    leftCosetEquiv p d (DoubleCoset.mk _ _ (recursiveCosetRep p d x)) = x := by
  intro d
  induction d with
  | zero =>
    intro x
    change (_ : PUnit) = _
    exact Subsingleton.elim _ _
  | succ d ih =>
    rintro ⟨x,b,e⟩
    rw [recursiveCosetRep,leftCosetEquiv_coords,ih]

/- English: The inequality-indexed tower inclusion agrees with the gap recursion. -/
set_option maxHeartbeats 2000000 in
theorem towerInclusion_eq_gap (p d : Nat) :
    towerInclusion (Nat.le_add_right p d) = includeByGap p d := by
  apply eq_of_heq
  unfold towerInclusion
  apply (cast_heq _ _).trans
  have h : p+d-p=d := by omega
  have hh : ∀ {i j : Nat}, i=j → HEq (includeByGap p i) (includeByGap p j) := by
    intro i j hij
    cases hij
    rfl
  exact hh h

/- English: Inclusion at a successor level is the first-branch map after lower inclusion. -/
set_option maxHeartbeats 2000000 in
theorem towerInclusion_succ {p n : Nat} (h : p ≤ n) :
    towerInclusion (Nat.le.step h) = (first : A n →* A (n+1)).comp (towerInclusion h) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  change towerInclusion (Nat.le_add_right p (d+1)) = _
  rw [towerInclusion_eq_gap, towerInclusion_eq_gap]
  rfl

/- English: The inequality-indexed embedded subgroup is the range of the actual inclusion. -/
set_option maxHeartbeats 2000000 in
def levelSub (p n : Nat) (h : p ≤ n) : Subgroup (A n) := (towerInclusion h).range

set_option maxHeartbeats 2000000 in
@[simp] theorem levelSub_self (p : Nat) : levelSub p p (by omega) = ⊤ := by
  change (towerInclusion (Nat.le_add_right p 0)).range = ⊤
  rw [towerInclusion_eq_gap]
  exact gapRange_zero p

/- English: Embedded subgroups at consecutive levels have exact first-branch coherence. -/
set_option maxHeartbeats 2000000 in
theorem levelSub_succ {p n : Nat} (h : p ≤ n) :
    levelSub p (n+1) (by omega) = (levelSub p n h).map first := by
  unfold levelSub
  rw [towerInclusion_succ h]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨towerInclusion h a,⟨a,rfl⟩,rfl⟩
  · rintro ⟨b,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩

/- English: Equality of ambient indices transports a coordinate-recursive representative. -/

/- English: The actual embedded subgroup agrees with its gap-indexed range. -/
set_option maxHeartbeats 2000000 in
theorem levelSub_at_gap (p d : Nat) :
    levelSub p (p+d) (by omega) = gapRange p d := by
  unfold levelSub gapRange
  rw [towerInclusion_eq_gap]

/- English: The coset quotient equivalence transported to an equal ambient level. -/
set_option maxHeartbeats 2000000 in
def cosetEquivAtGap (p d n : Nat) (hn : p+d=n) :
    DC (levelSub p n (by omega)) ⊥ ≃ CosetLabels p d := by
  subst n
  exact (dcCongr _ _ _ _ (levelSub_at_gap p d) rfl).trans (leftCosetEquiv p d)

/- English: The transported recursive representative still has its exact prescribed label. -/
set_option maxHeartbeats 2000000 in
theorem cosetEquivAtGap_rep (p d n : Nat) (hn : p+d=n) (x : CosetLabels p d) :
    cosetEquivAtGap p d n hn (DoubleCoset.mk _ _ (cosetRepAtGap p d n hn x)) = x := by
  subst n
  change leftCosetEquiv p d (DoubleCoset.mk _ _ (recursiveCosetRep p d x)) = x
  exact recursiveCosetRep_spec p d x

/- English: Gap-indexed labels classify actual embedded left cosets at any valid level. -/
set_option maxHeartbeats 2000000 in
def towerLeftCosetEquiv (p n : Nat) (h : p ≤ n) :
    DC (levelSub p n h) ⊥ ≃ CosetLabels p (n-p) :=
  cosetEquivAtGap p (n-p) n (Nat.add_sub_of_le h)

/- English: The corresponding actual right cosets have inverse labels. -/
set_option maxHeartbeats 2000000 in
def towerRightCosetEquiv (p n : Nat) (h : p ≤ n) :
    DC (⊥ : Subgroup (A n)) (levelSub p n h) ≃ CosetLabels p (n-p) :=
  (inverseEquiv ⊥ (levelSub p n h)).trans (towerLeftCosetEquiv p n h)

/- English: An embedded level equal to its ambient level is the full subgroup. -/
set_option maxHeartbeats 2000000 in
theorem levelSub_eq_top_of_eq {p n : Nat} (h : p ≤ n) (hn : n=p) :
    levelSub p n h = ⊤ := by
  subst n
  exact levelSub_self p

/- English: At the larger subgroup level one side is the entire ambient group. -/
set_option maxHeartbeats 2000000 in
def baseDoubleCosetEquiv (p q : Nat) :
    DC (levelSub q (max p q) (Nat.le_max_right _ _))
      (levelSub p (max p q) (Nat.le_max_left _ _)) ≃ PUnit := by
  by_cases h : q ≤ p
  · rw [levelSub_eq_top_of_eq (Nat.le_max_left p q) (Nat.max_eq_left h)]
    exact (inverseEquiv _ ⊤).trans (topLeftEquiv _)
  · have h' : p ≤ q := by omega
    rw [levelSub_eq_top_of_eq (Nat.le_max_right p q) (Nat.max_eq_right h')]
    exact topLeftEquiv _

/- English: The base double-coset label is one overlap label and no disjoint label. -/
set_option maxHeartbeats 2000000 in
def baseLabelEquiv : PUnit ≃ PUnit ⊕ Empty where
  toFun := Sum.inl
  invFun := fun x => match x with | Sum.inl a => a | Sum.inr e => nomatch e
  left_inv _ := rfl
  right_inv x := by
    rcases x with a | e
    · rfl
    · exact isEmptyElim e

/- English: Reassociate the even lower label into overlap/disjoint branches. -/
set_option maxHeartbeats 2000000 in
def branchShuffle (X Y H Z : Type*) :
    (((X ⊕ Y) × H) ⊕ Z) ≃ ((X × H) ⊕ ((Y × H) ⊕ Z)) where
  toFun := fun x => match x with
    | Sum.inl (Sum.inl a,b) => Sum.inl (a,b)
    | Sum.inl (Sum.inr a,b) => Sum.inr (Sum.inl (a,b))
    | Sum.inr c => Sum.inr (Sum.inr c)
  invFun := fun x => match x with
    | Sum.inl (a,b) => Sum.inl (Sum.inl a,b)
    | Sum.inr (Sum.inl (a,b)) => Sum.inl (Sum.inr a,b)
    | Sum.inr (Sum.inr c) => Sum.inr c
  left_inv x := by
    rcases x with ⟨a,b⟩ | c
    · cases a <;> rfl
    · rfl
  right_inv x := by
    rcases x with ⟨a,b⟩ | c
    · rfl
    · rcases c with ⟨a,b⟩ | c <;> rfl

/- English: All actual tower double cosets have exactly the recursively specified
 overlap or disjoint labels. This is a quotient equivalence, not only a count. -/
set_option maxHeartbeats 2000000 in
def towerDoubleCosetEquiv (p q : Nat) : (d : Nat) →
    DC (levelSub q (max p q+d) (by omega))
      (levelSub p (max p q+d) (by omega)) ≃
        OverlapLabels (max p q) d ⊕ DisjointLabels p q d
  | 0 => by
    exact (baseDoubleCosetEquiv p q).trans baseLabelEquiv
  | d+1 => by
    change DC (levelSub q (max p q+d+1) (by omega))
      (levelSub p (max p q+d+1) (by omega)) ≃ _
    refine (dcCongr _ _ _ _
      (levelSub_succ (show q ≤ max p q+d by omega))
      (levelSub_succ (show p ≤ max p q+d by omega))).trans ?_
    refine (quotientEquiv (levelSub q (max p q+d) (by omega))
      (levelSub p (max p q+d) (by omega))).trans ?_
    exact (Equiv.sumCongr
      (Equiv.prodCongr (towerDoubleCosetEquiv p q d) (Equiv.refl _))
      (Equiv.prodCongr (towerLeftCosetEquiv q (max p q+d) (by omega))
        (towerRightCosetEquiv p (max p q+d) (by omega)))).trans
          (branchShuffle _ _ _ _)

/- English: The explicit quotient equivalence records an even root by extending
 the lower overlap/disjoint label and keeping the second coordinate. -/
set_option maxHeartbeats 2000000 in
theorem towerDoubleCosetEquiv_even (p q d : Nat) (a b : A (max p q+d)) :
    towerDoubleCosetEquiv p q (d+1)
      (DoubleCoset.mk _ _ (coords a b 1)) =
    match towerDoubleCosetEquiv p q d (DoubleCoset.mk _ _ a) with
    | Sum.inl x => Sum.inl (x,b)
    | Sum.inr x => Sum.inr (Sum.inl (x,b)) := by
  simp only [towerDoubleCosetEquiv, id_eq]
  change branchShuffle _ _ _ _
    (Sum.inl (towerDoubleCosetEquiv p q d (DoubleCoset.mk _ _ a),b)) = _
  cases towerDoubleCosetEquiv p q d (DoubleCoset.mk _ _ a) <;> rfl

/- English: At an odd root the two recursively encoded cosets are independent. -/
set_option maxHeartbeats 2000000 in
theorem towerDoubleCosetEquiv_odd (p q d : Nat) (a b : A (max p q+d)) :
    towerDoubleCosetEquiv p q (d+1)
      (DoubleCoset.mk _ _ (coords a b WreathCubic.z)) =
    Sum.inr (Sum.inr
      (towerLeftCosetEquiv q (max p q+d) (by omega) (DoubleCoset.mk _ _ a),
       towerRightCosetEquiv p (max p q+d) (by omega) (DoubleCoset.mk _ _ b))) := by
  simp only [towerDoubleCosetEquiv, id_eq]
  change branchShuffle _ _ _ _ (Sum.inr
    (towerLeftCosetEquiv q (max p q+d) (by omega)
      (DoubleCoset.mk _ _ a),towerRightCosetEquiv p (max p q+d) (by omega)
      (DoubleCoset.mk _ _ b))) = _
  rfl

/- English: Actual recursive left-coset representatives at an inequality-indexed level. -/

/- English: Right-coset representatives are inverses of the same recursive left reps. -/

/- English: The recursive left representative evaluates to its precise actual coset label. -/
set_option maxHeartbeats 2000000 in
theorem leftRep_spec (p n : Nat) (h : p ≤ n) (x : CosetLabels p (n-p)) :
    towerLeftCosetEquiv p n h (DoubleCoset.mk _ _ (leftRep p n h x)) = x :=
  cosetEquivAtGap_rep p (n-p) n (Nat.add_sub_of_le h) x

/- English: Inversion gives the matching precise right-coset label. -/
set_option maxHeartbeats 2000000 in
theorem rightRep_spec (p n : Nat) (h : p ≤ n) (x : CosetLabels p (n-p)) :
    towerRightCosetEquiv p n h (DoubleCoset.mk _ _ (rightRep p n h x)) = x := by
  change towerLeftCosetEquiv p n h (DoubleCoset.mk _ _ ((leftRep p n h x)⁻¹)⁻¹) = x
  rw [inv_inv]
  exact leftRep_spec p n h x

/- English: Double-coset representatives are recursive: overlap and old-disjoint
 labels extend evenly; new disjoint labels have an odd root. -/

/- English: Every recursive representative has exactly its prescribed actual
 double-coset label. This binds labels to the concrete group elements. -/
set_option maxHeartbeats 2000000 in
theorem doubleRep_spec (p q : Nat) : ∀ (d : Nat)
    (x : OverlapLabels (max p q) d ⊕ DisjointLabels p q d),
    towerDoubleCosetEquiv p q d (DoubleCoset.mk _ _ (doubleRep p q d x)) = x := by
  intro d
  induction d with
  | zero =>
    intro x
    rcases x with x | e
    · change Sum.inl ((baseDoubleCosetEquiv p q) (DoubleCoset.mk _ _ 1)) = Sum.inl x
      congr 1
    · change Empty at e
      exact isEmptyElim e
  | succ d ih =>
    intro x
    rcases x with ⟨x,b⟩ | x
    · rw [doubleRep,towerDoubleCosetEquiv_even,ih]
    · rcases x with ⟨x,b⟩ | ⟨x,y⟩
      · rw [doubleRep,towerDoubleCosetEquiv_even,ih]
      · rw [doubleRep,towerDoubleCosetEquiv_odd]
        rw [leftRep_spec,rightRep_spec]
        rfl

/- English: Recursive representatives exhaust all actual double cosets. -/
set_option maxHeartbeats 2000000 in
theorem doubleRep_cover (p q d : Nat) (g : A (max p q+d)) :
    ∃ x : OverlapLabels (max p q) d ⊕ DisjointLabels p q d,
      ∃ a ∈ levelSub q (max p q+d) (by omega),
      ∃ b ∈ levelSub p (max p q+d) (by omega), g=a*doubleRep p q d x*b := by
  let x := towerDoubleCosetEquiv p q d (DoubleCoset.mk _ _ g)
  have he : DoubleCoset.mk (levelSub q (max p q+d) (by omega))
      (levelSub p (max p q+d) (by omega)) (doubleRep p q d x) =
      DoubleCoset.mk (levelSub q (max p q+d) (by omega))
        (levelSub p (max p q+d) (by omega)) g := by
    apply (towerDoubleCosetEquiv p q d).injective
    exact doubleRep_spec p q d x
  exact ⟨x,DoubleCoset.rel_iff.mp ((DoubleCoset.eq'' _ _).mp he)⟩

/- English: Different recursive labels represent different actual double cosets. -/
set_option maxHeartbeats 2000000 in
theorem doubleRep_distinct (p q d : Nat)
    (x y : OverlapLabels (max p q) d ⊕ DisjointLabels p q d)
    (h : DoubleCoset.mk (levelSub q (max p q+d) (by omega))
      (levelSub p (max p q+d) (by omega)) (doubleRep p q d x) =
      DoubleCoset.mk (levelSub q (max p q+d) (by omega))
        (levelSub p (max p q+d) (by omega)) (doubleRep p q d y)) : x=y := by
  have hh := congrArg (towerDoubleCosetEquiv p q d) h
  simpa only [doubleRep_spec] using hh

/- English: Commutation in the first coordinate lifts across an even root. -/
set_option maxHeartbeats 2000000 in
theorem first_commute_even {H : Type*} [Group H] (u a b : H) (h : Commute u a) :
    Commute (first u) (coords a b 1) := by
  change first u * coords a b 1 = coords a b 1 * first u
  ext q
  · rcases WreathCubic.c2_cases q with rfl | rfl <;>
      simp [first,coords,RegularWreathProduct.mul_left,WreathCubic.zn,h.eq]
  · simp [first,coords]

/- English: Every overlap representative commutes elementwise with the embedded
 larger base subgroup. Its restriction to that first subtree is the identity. -/
set_option maxHeartbeats 2000000 in
theorem doubleRep_plus_commutes (p q : Nat) : ∀ (d : Nat)
    (x : OverlapLabels (max p q) d) (h : A (max p q)),
    Commute (includeByGap (max p q) d h) (doubleRep p q d (Sum.inl x)) := by
  intro d
  induction d with
  | zero =>
    intro x h
    change Commute h 1
    exact Commute.one_right h
  | succ d ih =>
    rintro ⟨x,b⟩ h
    change Commute (first (includeByGap (max p q) d h))
      (coords (doubleRep p q d (Sum.inl x)) b 1)
    exact first_commute_even _ _ _ (ih x h)

/- English: The same centralization statement formulated on the actual subgroup range. -/
set_option maxHeartbeats 2000000 in
theorem doubleRep_plus_centralizes (p q d : Nat) (x : OverlapLabels (max p q) d) :
    ∀ h ∈ gapRange (max p q) d, Commute (doubleRep p q d (Sum.inl x)) h := by
  rintro h ⟨a,rfl⟩
  exact (doubleRep_plus_commutes p q d x a).symm

/- English: Every recursively disjoint representative has trivial actual residual
 intersection, proved by the independently compiled odd/even residual formulas. -/
set_option maxHeartbeats 2000000 in
theorem doubleRep_minus_residual (p q : Nat) : ∀ (d : Nat)
    (x : DisjointLabels p q d),
    levelSub p (max p q+d) (by omega) ⊓
      (levelSub q (max p q+d) (by omega)).comap
        (MulAut.conj (doubleRep p q d (Sum.inr x))).toMonoidHom = ⊥ := by
  intro d
  induction d with
  | zero => intro x; change Empty at x; exact isEmptyElim x
  | succ d ih =>
    intro x
    change levelSub p (max p q+d+1) (by omega) ⊓
      (levelSub q (max p q+d+1) (by omega)).comap
        (MulAut.conj (doubleRep p q (d+1) (Sum.inr x))).toMonoidHom = ⊥
    rw [levelSub_succ (show p ≤ max p q+d by omega),
      levelSub_succ (show q ≤ max p q+d by omega)]
    rcases x with ⟨x,b⟩ | ⟨x,y⟩
    · change WreathResidualIntersection.residual _ _
        (coords (doubleRep p q d (Sum.inr x)) b 1) = ⊥
      rw [WreathResidualIntersection.even_residual,ih x,Subgroup.map_bot]
    · change WreathResidualIntersection.residual _ _
        (coords (leftRep q (max p q+d) (by omega) x)
          (rightRep p (max p q+d) (by omega) y) WreathCubic.z) = ⊥
      exact WreathResidualIntersection.odd_residual _ _ _ _

end WreathTowerDoubleCosets

end
end

/- SOURCE WreathProofs.WreathTowerNested; origin=root; SHA256 9d74a117ece2c212f4235ba513b44baf67ba3dfb3ee7bbefd2c4113b1b90c7f2
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathTowerNested.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathTowerNested
open WreathTreeMixed WreathTowerDoubleCosets

/- English: Inclusion of a tower level into itself is the identity. -/
set_option maxHeartbeats 2000000 in
@[simp] theorem inclusion_self (p : ℕ) : towerInclusion (show p≤p from le_refl p) = MonoidHom.id (A p) := by
  simpa [includeByGap] using towerInclusion_eq_gap p 0

/- English: The first-branch embeddings compose exactly across three levels. -/
set_option maxHeartbeats 2000000 in
theorem inclusion_trans {p q n : ℕ} (hpq : p≤q) (hqn : q≤n) :
    towerInclusion (le_trans hpq hqn) = (towerInclusion hqn).comp (towerInclusion hpq) := by
  induction n generalizing p q with
  | zero =>
    have hq : q=0 := by omega
    have hp : p=0 := by omega
    subst q; subst p
    simp only [inclusion_self]
    rfl
  | succ n ih =>
    by_cases hq : q=n+1
    · subst q
      simp only [inclusion_self]
      rfl
    · have hqn' : q≤n := by omega
      have hpn' : p≤n := le_trans hpq hqn'
      rw [towerInclusion_succ hpn',towerInclusion_succ hqn']
      apply MonoidHom.ext
      intro a
      change WreathDoubleCoset.first (towerInclusion hpn' a) =
        WreathDoubleCoset.first (towerInclusion hqn' (towerInclusion hpq a))
      exact congrArg WreathDoubleCoset.first
        (congrArg (fun f : A p →* A n => f a) (ih hpq hqn'))

/- English: Every valid interlevel tower inclusion is injective. -/
set_option maxHeartbeats 2000000 in
theorem inclusion_injective {p n : ℕ} (h : p≤n) : Function.Injective (towerInclusion h) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [towerInclusion_eq_gap]
  exact includeByGap_injective p d

/- English: Smaller tower levels are literally nested subgroups in every
common larger level. -/
set_option maxHeartbeats 2000000 in
theorem levelSub_mono {p q n : ℕ} (hpq : p≤q) (hqn : q≤n) :
    levelSub p n (le_trans hpq hqn) ≤ levelSub q n hqn := by
  rintro x ⟨a,rfl⟩
  refine ⟨towerInclusion hpq a,?_⟩
  exact (congrArg (fun f : A p →* A n => f a) (inclusion_trans hpq hqn)).symm

/- English: The intersection of two embedded tower levels is exactly the
embedded smaller level. -/
set_option maxHeartbeats 2000000 in
theorem levelSub_inf {p q n : ℕ} (hpn : p≤n) (hqn : q≤n) :
    levelSub p n hpn ⊓ levelSub q n hqn = levelSub (min p q) n (by omega) := by
  rcases le_total p q with hpq | hqp
  · simpa only [min_eq_left hpq] using inf_eq_left.mpr (levelSub_mono hpq hqn)
  · simpa only [min_eq_right hqp] using inf_eq_right.mpr (levelSub_mono hqp hpn)

/- English: Equality of two embedded elements from nested levels is exactly
the natural inclusion relation already inside the larger of those levels. -/
set_option maxHeartbeats 2000000 in
theorem inclusion_eq_iff {p q n : ℕ} (hpq : p≤q) (hqn : q≤n) (a : A p) (b : A q) :
    towerInclusion (le_trans hpq hqn) a=towerInclusion hqn b ↔ towerInclusion hpq a=b := by
  rw [inclusion_trans]
  exact (inclusion_injective hqn).eq_iff
/- English: Two embedded tower elements agree precisely when they come from
one common element of the smaller level, with the same canonical embeddings. -/
set_option maxHeartbeats 2000000 in
theorem common_element_iff {p q n : ℕ} (hpn : p≤n) (hqn : q≤n) (a : A p) (b : A q) :
    towerInclusion hpn a=towerInclusion hqn b ↔
      ∃ c : A (min p q),
        a=towerInclusion (min_le_left p q) c ∧ b=towerInclusion (min_le_right p q) c := by
  constructor
  · intro h
    have hk : towerInclusion hpn a ∈ levelSub p n hpn ⊓ levelSub q n hqn :=
      ⟨⟨a,rfl⟩,⟨b,h.symm⟩⟩
    rw [levelSub_inf hpn hqn] at hk
    rcases hk with ⟨c,hc⟩
    refine ⟨c,?_,?_⟩
    · apply inclusion_injective hpn
      have hcomp := congrArg (fun f : A (min p q) →* A n => f c)
        (inclusion_trans (min_le_left p q) hpn)
      exact hc.symm.trans hcomp
    · apply inclusion_injective hqn
      have hcomp := congrArg (fun f : A (min p q) →* A n => f c)
        (inclusion_trans (min_le_right p q) hqn)
      exact (h.symm.trans hc.symm).trans hcomp
  · rintro ⟨c,rfl,rfl⟩
    exact (congrArg (fun f : A (min p q) →* A n => f c)
      (inclusion_trans (min_le_left p q) hpn)).symm.trans
      (congrArg (fun f : A (min p q) →* A n => f c)
        (inclusion_trans (min_le_right p q) hqn))

end WreathTowerNested

/- English: All embedded tower intersections equal the embedded minimum. -/
set_option maxHeartbeats 2000000 in
theorem WreathTowerNested {p q n : ℕ} (hpn : p≤n) (hqn : q≤n) :
    WreathTowerDoubleCosets.levelSub p n hpn ⊓ WreathTowerDoubleCosets.levelSub q n hqn =
      WreathTowerDoubleCosets.levelSub (min p q) n (by omega) :=
  WreathTowerNested.levelSub_inf hpn hqn

end
end

/- SOURCE WreathProofs.MixedOrbitRepresentatives; origin=root; SHA256 6cf7383510c87fa3c7a5eea8e50fbeca591949052bdb6a3e2cc5f46a9abc21cc
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/MixedOrbitRepresentatives.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace MixedOrbitSlice
variable {P Q G H : Type*} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
variable {I : Type*} (d : I → H) (L : I → Type*) (r : (i : I) → L i → G)

/- English: Once double-coset representatives and complete unique residual
slice representatives are supplied, their pairs index the actual mixed orbit
quotient. This lemma assembles the group-theoretic classifications. -/
set_option maxHeartbeats 2000000 in
def representativesEquiv
    (cover : ∀ k : H, ∃ i : I, ∃ q : Q, ∃ p : P, k=qH q*d i*pH p)
    (distinct : ∀ i j : I,
      DoubleCoset.mk qH.range pH.range (d i)=DoubleCoset.mk qH.range pH.range (d j) → i=j)
    (sliceCover : ∀ i : I, ∀ g : G, ∃ l : L i,
      (relation pG pH qG qH).r (g,d i) (r i l,d i))
    (sliceUnique : ∀ i : I, ∀ l l' : L i,
      (relation pG pH qG qH).r (r i l,d i) (r i l',d i) → l=l') :
    (Σ i : I, L i) ≃ Quotient (relation pG pH qG qH) := by
  let f : (Σ i : I, L i) → Quotient (relation pG pH qG qH) :=
    fun x => Quotient.mk _ (r x.1 x.2,d x.1)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,l⟩ ⟨j,l'⟩ h
    have hr := Quotient.exact h
    have hij := distinct i j (second_double_coset pG pH qG qH hr)
    subst j
    have hl := sliceUnique i l l' hr
    subst l'
    rfl
  · intro x
    induction x using Quotient.inductionOn with | _ x =>
      obtain ⟨i,q,p,hk⟩ := cover x.2
      obtain ⟨l,hl⟩ := sliceCover i (pG p*x.1*qG q)
      refine ⟨⟨i,l⟩,?_⟩
      apply Quotient.sound
      exact (relation pG pH qG qH).symm
        ((relation pG pH qG qH).trans (reaches_slice pG pH qG qH x.1 x.2 (d i) q p hk) hl)
end MixedOrbitSlice

/- English: The representative construction has a bijective inverse for the
actual quotient; no finiteness or coefficient-field assumptions are needed. -/
set_option maxHeartbeats 2000000 in
theorem MixedOrbitRepresentatives {P Q G H I : Type*}
    [Group P] [Group Q] [Group G] [Group H]
    (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
    (d : I → H) (L : I → Type*) (r : (i : I) → L i → G)
    (cover : ∀ k : H, ∃ i : I, ∃ q : Q, ∃ p : P, k=qH q*d i*pH p)
    (distinct : ∀ i j : I,
      DoubleCoset.mk qH.range pH.range (d i)=DoubleCoset.mk qH.range pH.range (d j) → i=j)
    (sliceCover : ∀ i : I, ∀ g : G, ∃ l : L i,
      (MixedOrbitSlice.relation pG pH qG qH).r (g,d i) (r i l,d i))
    (sliceUnique : ∀ i : I, ∀ l l' : L i,
      (MixedOrbitSlice.relation pG pH qG qH).r (r i l,d i) (r i l',d i) → l=l') :
    Nonempty ((Σ i : I, L i) ≃ Quotient (MixedOrbitSlice.relation pG pH qG qH)) :=
  ⟨MixedOrbitSlice.representativesEquiv pG pH qG qH d L r cover distinct sliceCover sliceUnique⟩

end
end

/- SOURCE WreathProofs.WreathMixedSlices; origin=root; SHA256 d270f2fe8f247dff99e041c5d3cc06996193dfac3b26f2c40ab311f282cabba8
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathMixedSlices.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathMixedSlices
open WreathTreeMixed WreathTowerDoubleCosets WreathTowerNested

set_option maxHeartbeats 2000000 in
lemma levelSub_gap (t d : ℕ) : levelSub t (t+d) (by omega)=gapRange t d := by
  unfold levelSub gapRange
  rw [towerInclusion_eq_gap]

/- English: Over an overlap representative, a residual pair is exactly one
common element from the smaller tower level. -/
set_option maxHeartbeats 2000000 in
theorem overlap_pairs (p q d : ℕ) (x : OverlapLabels (max p q) d) (a : A p) (b : A q) :
    towerInclusion (show q≤max p q+d by omega) b =
      doubleRep p q d (Sum.inl x) * towerInclusion (show p≤max p q+d by omega) a *
        (doubleRep p q d (Sum.inl x))⁻¹ ↔
    ∃ c : A (min p q), a=towerInclusion (min_le_left p q) c ∧
      b=towerInclusion (min_le_right p q) c := by
  have hm : towerInclusion (show p≤max p q+d by omega) a ∈ gapRange (max p q) d := by
    rw [←levelSub_gap]
    exact levelSub_mono (le_max_left p q) (show max p q≤max p q+d by omega) ⟨a,rfl⟩
  have hc := doubleRep_plus_centralizes p q d x _ hm
  have hj : doubleRep p q d (Sum.inl x) * towerInclusion (show p≤max p q+d by omega) a *
      (doubleRep p q d (Sum.inl x))⁻¹ = towerInclusion (show p≤max p q+d by omega) a := by
    rw [hc.eq]
    group
  rw [hj]
  exact eq_comm.trans (common_element_iff _ _ a b)

/- English: Over a disjoint representative, the only residual pair is the
identity pair. -/
set_option maxHeartbeats 2000000 in
theorem disjoint_pairs (p q d : ℕ) (x : DisjointLabels p q d) (a : A p) (b : A q)
    (h : towerInclusion (show q≤max p q+d by omega) b =
      doubleRep p q d (Sum.inr x) * towerInclusion (show p≤max p q+d by omega) a *
        (doubleRep p q d (Sum.inr x))⁻¹) : a=1 ∧ b=1 := by
  have hm : towerInclusion (show p≤max p q+d by omega) a ∈
      levelSub p (max p q+d) (by omega) ⊓
        (levelSub q (max p q+d) (by omega)).comap
          (MulAut.conj (doubleRep p q d (Sum.inr x))).toMonoidHom := by
    refine ⟨⟨a,rfl⟩,?_⟩
    change doubleRep p q d (Sum.inr x) * towerInclusion (show p≤max p q+d by omega) a *
      (doubleRep p q d (Sum.inr x))⁻¹ ∈ levelSub q (max p q+d) (by omega)
    rw [←h]
    exact ⟨b,rfl⟩
  rw [doubleRep_minus_residual] at hm
  have ha : a=1 := inclusion_injective (show p≤max p q+d by omega)
    (by simpa only [Subgroup.mem_bot,map_one] using hm)
  subst a
  have hb : b=1 := inclusion_injective (show q≤max p q+d by omega)
    (by simpa using h)
  exact ⟨rfl,hb⟩
end WreathMixedSlices

/- English: The recursive disjoint labels have exactly identity residual pairs. -/
set_option maxHeartbeats 2000000 in
theorem WreathMixedSlices (p q d : ℕ) (x : WreathTreeMixed.DisjointLabels p q d)
    (a : WreathTreeMixed.A p) (b : WreathTreeMixed.A q)
    (h : WreathTreeMixed.towerInclusion (show q≤max p q+d by omega) b =
      WreathTowerDoubleCosets.doubleRep p q d (Sum.inr x) *
        WreathTreeMixed.towerInclusion (show p≤max p q+d by omega) a *
        (WreathTowerDoubleCosets.doubleRep p q d (Sum.inr x))⁻¹) : a=1 ∧ b=1 :=
  WreathMixedSlices.disjoint_pairs p q d x a b h

end
end

/- SOURCE WreathProofs.WreathPartialConjugationOrbits; origin=root; SHA256 2a4a440b6d495beff8747e64b096b65eb202045bc89db903b6f7b6384a49d54a
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathPartialConjugationOrbits.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathPartialOrbits
open WreathCubic
variable {H : Type*} [Group H]

/- English: The previous-level group embeds into the first coordinate of its
regular wreath product with C2. Evaluation at the identity coordinate proves injectivity. -/
set_option maxHeartbeats 2000000 in
def left (h : H) : W H := ⟨fun q => if q=1 then h else 1,1⟩
set_option maxHeartbeats 2000000 in
def leftHom : H →* W H where
  toFun := left
  map_one' := by ext q <;> simp [left]
  map_mul' x y := by
    ext q
    · by_cases hq : q=1 <;> simp [left,RegularWreathProduct.mul_left,hq]
    · simp [left]
set_option maxHeartbeats 2000000 in
lemma leftHom_injective : Function.Injective (leftHom (H:=H)) := by
  intro x y h
  have hh := congrArg (fun w : W H => w.left 1) h
  simpa [leftHom,left] using hh

set_option maxHeartbeats 2000000 in
lemma conj_even (h a b : H) :
    left h * coord a b 1 * (left h)⁻¹ = coord (h*a*h⁻¹) b 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [left,coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn]
  · simp [left,coord]
set_option maxHeartbeats 2000000 in
lemma conj_odd (h a b : H) :
    left h * coord a b z * (left h)⁻¹ = coord (h*a) (b*h⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;>
      simp [left,coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [left,coord]

variable (K : Subgroup H)
/- English: On the odd branch, conjugation by the first copy of K acts as
k•(a,b)=(ka,bk⁻¹). This is the actual coordinate action, by conj_odd. -/
set_option maxHeartbeats 2000000 in
def oddAction : MulAction K (H×H) where
  smul k p := ((k:H)*p.1,p.2*(k:H)⁻¹)
  one_smul p := by
    change ((1:H)*p.1,p.2*(1:H)⁻¹)=p
    simp
  mul_smul k l p := by
    change (((k:H)*(l:H))*p.1,p.2*((k:H)*(l:H))⁻¹)=
      ((k:H)*((l:H)*p.1),(p.2*(l:H)⁻¹)*(k:H)⁻¹)
    ext <;> group
set_option maxHeartbeats 2000000 in
def oddSetoid : Setoid (H×H) := by
  letI := oddAction K
  exact MulAction.orbitRel K (H×H)

/- English: Two odd coordinates are in the same K-conjugation orbit exactly
when their first coordinates have the same left K-coset and ba is equal.
The left-coset quotient K\H is Mathlib's quotient by rightRel K. -/
set_option maxHeartbeats 2000000 in
lemma odd_rel_iff (p q : H×H) : oddSetoid K p q ↔
    QuotientGroup.rightRel K p.1 q.1 ∧ p.2*p.1=q.2*q.1 := by
  change (∃ k : K, ((k:H)*q.1,q.2*(k:H)⁻¹)=p) ↔ _
  constructor
  · rintro ⟨k,hk⟩
    have h1 := congrArg Prod.fst hk
    have h2 := congrArg Prod.snd hk
    constructor
    · rw [QuotientGroup.rightRel_apply,←h1]
      simpa [mul_inv_rev,mul_assoc] using K.inv_mem k.property
    · rw [←h1,←h2]
      group
  · rintro ⟨hcos,hprod⟩
    have hmem : p.1*q.1⁻¹ ∈ K := by
      have hi := K.inv_mem (QuotientGroup.rightRel_apply.mp hcos)
      simpa using hi
    let k : K := ⟨p.1*q.1⁻¹,hmem⟩
    refine ⟨k,Prod.ext ?_ ?_⟩
    · dsimp [k]; group
    · change q.2*(p.1*q.1⁻¹)⁻¹=p.2
      apply (mul_left_injective p.1)
      calc
        q.2*(p.1*q.1⁻¹)⁻¹*p.1 = q.2*q.1 := by group
        _ = p.2*p.1 := hprod.symm

set_option maxHeartbeats 2000000 in
def oddClassMap : Quotient (oddSetoid K) →
    Quotient (QuotientGroup.rightRel K) × H :=
  Quotient.lift (fun p : H×H => (Quotient.mk'' p.1,p.2*p.1)) (by
    intro p q hpq
    obtain ⟨hcos,hprod⟩ := (odd_rel_iff K p q).mp hpq
    exact Prod.ext (Quotient.sound hcos) hprod)

/- English: The odd K-conjugation orbit quotient is canonically equivalent to
(K\H)×H by [(a,b)]↦([a],ba). No choice of coset representatives is required. -/
set_option maxHeartbeats 2000000 in
def oddOrbitEquiv : Quotient (oddSetoid K) ≃
    Quotient (QuotientGroup.rightRel K) × H :=
  Equiv.ofBijective (oddClassMap K) ⟨by
    intro x y h
    induction x using Quotient.inductionOn with | _ p =>
      induction y using Quotient.inductionOn with | _ q =>
        apply Quotient.sound
        apply (odd_rel_iff K p q).mpr
        exact ⟨Quotient.exact (congrArg Prod.fst h),congrArg Prod.snd h⟩,
    by
      rintro ⟨c,y⟩
      refine ⟨Quotient.mk'' (c.out,y*c.out⁻¹),?_⟩
      apply Prod.ext
      · exact Quotient.out_eq' c
      · change y*c.out⁻¹*c.out=y
        group⟩

/- English: On the even branch, first-coordinate conjugation acts by K-conjugation
on a and fixes b. Its orbit quotient is (H/conjugation-by-K)×H. -/
set_option maxHeartbeats 2000000 in
def partialConjAction : MulAction K H where
  smul k a := (k:H)*a*(k:H)⁻¹
  one_smul a := by change (1:H)*a*(1:H)⁻¹=a; simp
  mul_smul k l a := by
    change ((k:H)*(l:H))*a*((k:H)*(l:H))⁻¹ =
      (k:H)*((l:H)*a*(l:H)⁻¹)*(k:H)⁻¹
    group

set_option maxHeartbeats 2000000 in
def partialConjSetoid : Setoid H := by
  letI := partialConjAction K
  exact MulAction.orbitRel K H
set_option maxHeartbeats 2000000 in
def evenAction : MulAction K (H×H) where
  smul k p := ((k:H)*p.1*(k:H)⁻¹,p.2)
  one_smul p := by change ((1:H)*p.1*(1:H)⁻¹,p.2)=p; simp
  mul_smul k l p := by
    change (((k:H)*(l:H))*p.1*((k:H)*(l:H))⁻¹,p.2)=
      ((k:H)*((l:H)*p.1*(l:H)⁻¹)*(k:H)⁻¹,p.2)
    ext <;> group

set_option maxHeartbeats 2000000 in
def evenSetoid : Setoid (H×H) := by
  letI := evenAction K
  exact MulAction.orbitRel K (H×H)
set_option maxHeartbeats 2000000 in
lemma even_rel_iff (p q : H×H) : evenSetoid K p q ↔
    partialConjSetoid K p.1 q.1 ∧ p.2=q.2 := by
  change (∃ k:K,((k:H)*q.1*(k:H)⁻¹,q.2)=p) ↔
    (∃ k:K,(k:H)*q.1*(k:H)⁻¹=p.1) ∧ p.2=q.2
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨⟨k,congrArg Prod.fst hk⟩,(congrArg Prod.snd hk).symm⟩
  · rintro ⟨⟨k,hk⟩,hb⟩
    exact ⟨k,Prod.ext hk hb.symm⟩
set_option maxHeartbeats 2000000 in
def evenClassMap : Quotient (evenSetoid K) → Quotient (partialConjSetoid K) × H :=
  Quotient.lift (fun p : H×H => (Quotient.mk'' p.1,p.2)) (by
    intro p q hpq
    obtain ⟨ha,hb⟩ := (even_rel_iff K p q).mp hpq
    exact Prod.ext (Quotient.sound ha) hb)
set_option maxHeartbeats 2000000 in
def evenOrbitEquiv : Quotient (evenSetoid K) ≃ Quotient (partialConjSetoid K) × H :=
  Equiv.ofBijective (evenClassMap K) ⟨by
    intro x y h
    induction x using Quotient.inductionOn with | _ p =>
      induction y using Quotient.inductionOn with | _ q =>
        apply Quotient.sound
        apply (even_rel_iff K p q).mpr
        change ((Quotient.mk'' p.1 : Quotient (partialConjSetoid K)),p.2) =
          ((Quotient.mk'' q.1 : Quotient (partialConjSetoid K)),q.2) at h
        exact ⟨Quotient.exact (congrArg Prod.fst h),
          congrArg (fun v : Quotient (partialConjSetoid K) × H => v.2) h⟩,
    by
      rintro ⟨c,y⟩
      refine ⟨Quotient.mk'' (c.out,y),?_⟩
      exact Prod.ext (Quotient.out_eq' c) rfl⟩

/- English: The actual action on the full wreath product is conjugation by
the injective first-coordinate homomorphism restricted to K. -/
set_option maxHeartbeats 2000000 in
def wreathAction : MulAction K (W H) where
  smul k w := leftHom (k:H)*w*(leftHom (k:H))⁻¹
  one_smul w := by
    change leftHom (1:H)*w*(leftHom (1:H))⁻¹=w
    simp
  mul_smul k l w := by
    change leftHom ((k:H)*(l:H))*w*(leftHom ((k:H)*(l:H)))⁻¹ =
      leftHom (k:H)*(leftHom (l:H)*w*(leftHom (l:H))⁻¹)*(leftHom (k:H))⁻¹
    simp only [map_mul]
    group
set_option maxHeartbeats 2000000 in
def wreathSetoid : Setoid (W H) := by
  letI := wreathAction K
  exact MulAction.orbitRel K (W H)
set_option maxHeartbeats 2000000 in
lemma coord_eta (w : W H) : coord (w.left 1) (w.left z) w.right=w := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,zn]
  · rfl
set_option maxHeartbeats 2000000 in
lemma coord_eq_iff (a b c d : H) (e f : C2) :
    coord a b e=coord c d f ↔ a=c ∧ b=d ∧ e=f := by
  constructor
  · intro h
    have h1 := congrArg (fun w : W H => w.left 1) h
    have hz := congrArg (fun w : W H => w.left z) h
    have hr := congrArg RegularWreathProduct.right h
    exact ⟨by simpa [coord] using h1,by simpa [coord,zn] using hz,hr⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
set_option maxHeartbeats 2000000 in
lemma wreath_even_rel_iff (a b c d : H) :
    wreathSetoid K (coord a b 1) (coord c d 1) ↔ evenSetoid K (a,b) (c,d) := by
  change (∃ k:K,left (k:H)*coord c d 1*(left (k:H))⁻¹=coord a b 1) ↔
    (∃ k:K,((k:H)*c*(k:H)⁻¹,d)=(a,b))
  simp only [conj_even,coord_eq_iff,Prod.mk.injEq,and_true]
set_option maxHeartbeats 2000000 in
lemma wreath_odd_rel_iff (a b c d : H) :
    wreathSetoid K (coord a b z) (coord c d z) ↔ oddSetoid K (a,b) (c,d) := by
  change (∃ k:K,left (k:H)*coord c d z*(left (k:H))⁻¹=coord a b z) ↔
    (∃ k:K,((k:H)*c,d*(k:H)⁻¹)=(a,b))
  simp only [conj_odd,coord_eq_iff,Prod.mk.injEq,and_true]
set_option maxHeartbeats 2000000 in
lemma wreath_rel_parity {x y : W H} (h : wreathSetoid K x y) : x.right=y.right := by
  change ∃ k:K,left (k:H)*y*(left (k:H))⁻¹=x at h
  obtain ⟨k,hk⟩ := h
  have hh := congrArg RegularWreathProduct.right hk
  simpa [left] using hh.symm

set_option maxHeartbeats 2000000 in
abbrev OrbitRecurrenceTarget := (Quotient (partialConjSetoid K) × H) ⊕
  (Quotient (QuotientGroup.rightRel K) × H)
set_option maxHeartbeats 2000000 in
def wreathClassRaw (w : W H) : OrbitRecurrenceTarget K :=
  if w.right=1 then .inl (Quotient.mk'' (w.left 1),w.left z)
  else .inr (Quotient.mk'' (w.left 1),w.left z*w.left 1)
set_option maxHeartbeats 2000000 in
lemma class_even (a b : H) : wreathClassRaw K (coord a b 1)=
    .inl (Quotient.mk'' a,b) := by simp [wreathClassRaw,coord,zn]
set_option maxHeartbeats 2000000 in
lemma class_odd (a b : H) : wreathClassRaw K (coord a b z)=
    .inr (Quotient.mk'' a,b*a) := by simp [wreathClassRaw,coord,zn]

set_option maxHeartbeats 2000000 in
lemma class_rel_iff (x y : W H) :
    wreathSetoid K x y ↔ wreathClassRaw K x=wreathClassRaw K y := by
  rw [← coord_eta x,← coord_eta y]
  rcases c2_cases x.right with hx | hx <;> rcases c2_cases y.right with hy | hy
  · simp only [hx,hy,class_even,Sum.inl.injEq,Prod.mk.injEq,Quotient.eq]
    exact (wreath_even_rel_iff K _ _ _ _).trans (even_rel_iff K _ _)
  · simp only [hx,hy,class_even,class_odd,Sum.inl_ne_inr,iff_false]
    intro h
    have hh := wreath_rel_parity K h
    exact zn (by simpa [coord] using hh.symm)
  · simp only [hx,hy,class_even,class_odd,Sum.inr_ne_inl,iff_false]
    intro h
    have hh := wreath_rel_parity K h
    exact zn (by simpa [coord] using hh)
  · simp only [hx,hy,class_odd,Sum.inr.injEq,Prod.mk.injEq,Quotient.eq]
    exact (wreath_odd_rel_iff K _ _ _ _).trans (odd_rel_iff K _ _)

set_option maxHeartbeats 2000000 in
def wreathClassMap : Quotient (wreathSetoid K) → OrbitRecurrenceTarget K :=
  Quotient.lift (wreathClassRaw K) (fun x y h => (class_rel_iff K x y).mp h)

/- English main orbit recurrence: for every subgroup K of a group H, the actual
K-conjugation orbits in H wreath C2 split into the even orbits (H/K-conjugation)×H
and odd orbits (K\H)×H. The map sends an even (a,b) to ([a],b), and an odd
(a,b) to ([a],ba). This requires neither finiteness nor chosen transversals. -/
set_option maxHeartbeats 2000000 in
def wreathOrbitRecurrence : Quotient (wreathSetoid K) ≃ OrbitRecurrenceTarget K :=
  Equiv.ofBijective (wreathClassMap K) ⟨by
    intro x y h
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact Quotient.sound ((class_rel_iff K x y).mpr h),
    by
      intro x
      rcases x with ⟨c,b⟩ | ⟨c,y⟩
      · refine ⟨Quotient.mk'' (coord c.out b 1),?_⟩
        change wreathClassRaw K (coord c.out b 1)=_
        rw [class_even,Quotient.out_eq']
      · refine ⟨Quotient.mk'' (coord c.out (y*c.out⁻¹) z),?_⟩
        change wreathClassRaw K (coord c.out (y*c.out⁻¹) z)=_
        rw [class_odd,Quotient.out_eq']
        simp only [inv_mul_cancel_right]⟩

end WreathPartialOrbits

/- English: The actual partial-conjugation orbit quotient has the complete
even/odd decomposition, for every subgroup of every group. -/
set_option maxHeartbeats 2000000 in
theorem WreathPartialConjugationOrbits {H : Type*} [Group H] (K : Subgroup H) :
    Nonempty (Quotient (WreathPartialOrbits.wreathSetoid K) ≃
      WreathPartialOrbits.OrbitRecurrenceTarget K) :=
  ⟨WreathPartialOrbits.wreathOrbitRecurrence K⟩

end
end

/- SOURCE WreathProofs.WreathTowerEmbeddingAPI; origin=root; SHA256 b896f828c21800bd50875ce25e14b93276d27320eb68be9298e5c1ed876d80c2
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathTowerEmbeddingAPI.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section
noncomputable section
namespace WreathTowerEmbeddings
open WreathCubic WreathPartialOrbits
/- English: A0=1 and A(n+1)=A(n) wreath C2; step embeds the previous level in
its first base coordinate, exactly as the paper's left-half inclusion. -/
set_option maxHeartbeats 2000000 in
abbrev A (n : ℕ) := IteratedWreathProduct C2 n
set_option maxHeartbeats 2000000 in
def step (n : ℕ) : A n →* A (n+1) := leftHom
set_option maxHeartbeats 2000000 in
lemma step_injective (n : ℕ) : Function.Injective (step n) := leftHom_injective

/- English: embedAdd p d is the composite of d consecutive first-coordinate
inclusions. Its domain is A p and codomain is A(p+d). -/
set_option maxHeartbeats 2000000 in
def embedAdd (p : ℕ) : (d : ℕ) → (A p →* A (p+d))
  | 0 => MonoidHom.id _
  | d+1 => (step (p+d)).comp (embedAdd p d)
set_option maxHeartbeats 2000000 in
lemma embedAdd_injective (p d : ℕ) : Function.Injective (embedAdd p d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih => exact (step_injective (p+d)).comp ih

/- English: Thus each lower level is canonically isomorphic to its actual
image subgroup in any higher level, without treating an abstract isomorphic group
as an inclusion. This is the subgroup needed by wreathOrbitRecurrence. -/
set_option maxHeartbeats 2000000 in
def imageEquiv (p d : ℕ) : A p ≃* (embedAdd p d).range :=
  MonoidHom.ofInjective (embedAdd_injective p d)

set_option maxHeartbeats 2000000 in
def lowerImage (p d : ℕ) : Subgroup (A (p+d)) := (embedAdd p d).range

set_option maxHeartbeats 2000000 in
def towerOrbitRecurrence (p d : ℕ) :
    Quotient (wreathSetoid (lowerImage p d)) ≃
      (Quotient (partialConjSetoid (lowerImage p d)) × A (p+d)) ⊕
      (Quotient (QuotientGroup.rightRel (lowerImage p d)) × A (p+d)) :=
  wreathOrbitRecurrence _

set_option maxHeartbeats 2000000 in
lemma card_C2 : Nat.card C2=2 := by
  let e : C2 ≃ ZMod 2 := ⟨Multiplicative.toAdd,Multiplicative.ofAdd,fun _=>rfl,fun _=>rfl⟩
  rw [Nat.card_congr e]
  simpa only [Nat.card_eq_fintype_card] using ZMod.card 2

/- English: The tower order recurrence is |A(n+1)|=2|A(n)|². -/
set_option maxHeartbeats 2000000 in
lemma card_step (n : ℕ) : Nat.card (A (n+1))=2*Nat.card (A n)^2 := by
  change Nat.card (RegularWreathProduct (A n) C2)=_
  rw [RegularWreathProduct.card,card_C2]
  omega

/- English: At the base level p=p+0, the image subgroup is the full group,
so the partial-conjugation labels are exactly Mathlib's actual conjugacy classes. -/
set_option maxHeartbeats 2000000 in
lemma lowerImage_zero (p : ℕ) : lowerImage p 0=⊤ := by
  ext x
  simp [lowerImage,embedAdd]
set_option maxHeartbeats 2000000 in
lemma partialTop_rel_iff {H : Type*} [Group H] (a b : H) :
    partialConjSetoid (⊤ : Subgroup H) a b ↔ IsConj a b := by
  change (∃ k:(⊤ : Subgroup H),(k:H)*b*(k:H)⁻¹=a) ↔ IsConj a b
  constructor
  · rintro ⟨k,hk⟩
    exact (isConj_iff.mpr ⟨(k:H),hk⟩).symm
  · intro h
    obtain ⟨k,hk⟩ := isConj_iff.mp h.symm
    exact ⟨⟨k,Subgroup.mem_top k⟩,hk⟩
set_option maxHeartbeats 2000000 in
def partialTopEquivConjClasses {H : Type*} [Group H] : Quotient (partialConjSetoid (⊤ : Subgroup H)) ≃
    ConjClasses H :=
  Quotient.congr (Equiv.refl H) partialTop_rel_iff

set_option maxHeartbeats 2000000 in
def baseConjLabelsEquiv (p : ℕ) :
    Quotient (partialConjSetoid (lowerImage p 0)) ≃ ConjClasses (A p) := by
  rw [lowerImage_zero]
  exact partialTopEquivConjClasses

end WreathTowerEmbeddings

/- English: The tower embeddings are injective, and group orders obey the
binary wreath recurrence. -/
set_option maxHeartbeats 2000000 in
theorem WreathTowerEmbeddingAPI (p d n : ℕ) :
    Function.Injective (WreathTowerEmbeddings.embedAdd p d) ∧
    Nat.card (WreathTowerEmbeddings.A (n+1))=2*Nat.card (WreathTowerEmbeddings.A n)^2 :=
  ⟨WreathTowerEmbeddings.embedAdd_injective p d,WreathTowerEmbeddings.card_step n⟩

end
end

/- SOURCE WreathProofs.WreathConjugacyClasses; origin=root; SHA256 16a9a14311a40d9d73a60c793d512e3896f4a4254f0be3f8235bd96c4946fa7c
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathConjugacyClasses.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section
noncomputable section
namespace WreathConjugacy
open WreathCubic WreathPartialOrbits
variable {H : Type*} [Group H]

/- English: These four identities are the actual wreath conjugation formulas,
for an even/odd conjugator and an even/odd input, respectively. -/
set_option maxHeartbeats 2000000 in
lemma even_even (x y a b : H) :
    coord x y 1*coord a b 1*(coord x y 1)⁻¹=coord (x*a*x⁻¹) (y*b*y⁻¹) 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn]
  · simp [coord]
set_option maxHeartbeats 2000000 in
lemma odd_even (x y a b : H) :
    coord x y z*coord a b 1*(coord x y z)⁻¹=coord (x*b*x⁻¹) (y*a*y⁻¹) 1 := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord,zz,zi]
set_option maxHeartbeats 2000000 in
lemma even_odd (x y a b : H) :
    coord x y 1*coord a b z*(coord x y 1)⁻¹=coord (x*a*y⁻¹) (y*b*x⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord]
set_option maxHeartbeats 2000000 in
lemma odd_odd (x y a b : H) :
    coord x y z*coord a b z*(coord x y z)⁻¹=coord (x*b*y⁻¹) (y*a*x⁻¹) z := by
  ext q
  · rcases c2_cases q with rfl | rfl <;> simp [coord,RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,zn,zi,zz]
  · simp [coord,zz,zi]

/- English: Even elements are conjugate exactly when their two coordinate
conjugacy classes agree as an unordered pair. -/
set_option maxHeartbeats 2000000 in
theorem even_isConj_iff (a b c d : H) : IsConj (coord a b 1) (coord c d 1) ↔
    (IsConj a c ∧ IsConj b d) ∨ (IsConj a d ∧ IsConj b c) := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := isConj_iff.mp h
    rw [←coord_eta w] at hw
    rcases c2_cases w.right with he | ho
    · rw [he,even_even] at hw
      obtain ⟨ha,hb,_⟩ := (coord_eq_iff _ _ _ _ _ _).mp hw
      exact Or.inl ⟨isConj_iff.mpr ⟨w.left 1,ha⟩,isConj_iff.mpr ⟨w.left z,hb⟩⟩
    · rw [ho,odd_even] at hw
      obtain ⟨hb,ha,_⟩ := (coord_eq_iff _ _ _ _ _ _).mp hw
      exact Or.inr ⟨isConj_iff.mpr ⟨w.left z,ha⟩,isConj_iff.mpr ⟨w.left 1,hb⟩⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · obtain ⟨x,hx⟩ := isConj_iff.mp ha
      obtain ⟨y,hy⟩ := isConj_iff.mp hb
      apply isConj_iff.mpr
      exact ⟨coord x y 1,by rw [even_even,hx,hy]⟩
    · obtain ⟨y,hy⟩ := isConj_iff.mp ha
      obtain ⟨x,hx⟩ := isConj_iff.mp hb
      apply isConj_iff.mpr
      exact ⟨coord x y z,by rw [odd_even,hx,hy]⟩

/- English: Odd elements (a,b;swap) and (c,d;swap) are conjugate exactly
when ab and cd are conjugate in H. -/
set_option maxHeartbeats 2000000 in
theorem odd_isConj_iff (a b c d : H) : IsConj (coord a b z) (coord c d z) ↔
    IsConj (a*b) (c*d) := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := isConj_iff.mp h
    rw [←coord_eta w] at hw
    rcases c2_cases w.right with he | ho
    · rw [he,even_odd] at hw
      obtain ⟨ha,hb,_⟩ := (coord_eq_iff _ _ _ _ _ _).mp hw
      apply isConj_iff.mpr
      refine ⟨w.left 1,?_⟩
      rw [←ha,←hb]
      group
    · rw [ho,odd_odd] at hw
      obtain ⟨ha,hb,_⟩ := (coord_eq_iff _ _ _ _ _ _).mp hw
      apply isConj_iff.mpr
      refine ⟨w.left 1*a⁻¹,?_⟩
      rw [←ha,←hb]
      group
  · intro h
    obtain ⟨x,hx⟩ := isConj_iff.mp h
    apply isConj_iff.mpr
    refine ⟨coord x (c⁻¹*x*a) 1,?_⟩
    rw [even_odd]
    apply (coord_eq_iff _ _ _ _ _ _).mpr
    refine ⟨by group,?_,rfl⟩
    calc
      c⁻¹*x*a*b*x⁻¹ = c⁻¹*(x*(a*b)*x⁻¹) := by group
      _ = d := by rw [hx]; group

set_option maxHeartbeats 2000000 in
lemma isConj_parity {x y : W H} (h : IsConj x y) : x.right=y.right := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hh := congrArg RegularWreathProduct.right hg
  simp only [RegularWreathProduct.mul_right,RegularWreathProduct.inv_right] at hh
  simpa [mul_comm,mul_left_comm] using hh

set_option maxHeartbeats 2000000 in
abbrev ClassTarget (H : Type*) [Group H] := Sym2 (ConjClasses H) ⊕ ConjClasses H

set_option maxHeartbeats 2000000 in
def classRaw (w : W H) : ClassTarget H :=
  if w.right=1 then .inl (Sym2.mk (ConjClasses.mk (w.left 1)) (ConjClasses.mk (w.left z)))
  else .inr (ConjClasses.mk (w.left 1*w.left z))
set_option maxHeartbeats 2000000 in
lemma class_even (a b : H) : classRaw (coord a b 1)=
    .inl (Sym2.mk (ConjClasses.mk a) (ConjClasses.mk b)) := by simp [classRaw,coord,zn]
set_option maxHeartbeats 2000000 in
lemma class_odd (a b : H) : classRaw (coord a b z)=
    .inr (ConjClasses.mk (a*b)) := by simp [classRaw,coord,zn]

set_option maxHeartbeats 2000000 in
lemma class_rel_iff (x y : W H) : IsConj x y ↔ classRaw x=classRaw y := by
  rw [←coord_eta x,←coord_eta y]
  rcases c2_cases x.right with hx | hx <;> rcases c2_cases y.right with hy | hy
  · simp only [hx,hy,class_even,Sum.inl.injEq,Sym2.eq_iff,ConjClasses.mk_eq_mk_iff_isConj]
    exact even_isConj_iff _ _ _ _
  · simp only [hx,hy,class_even,class_odd,Sum.inl_ne_inr,iff_false]
    intro h
    have hh := isConj_parity h
    exact zn (by simpa [coord] using hh.symm)
  · simp only [hx,hy,class_even,class_odd,Sum.inr_ne_inl,iff_false]
    intro h
    have hh := isConj_parity h
    exact zn (by simpa [coord] using hh)
  · simp only [hx,hy,class_odd,Sum.inr.injEq,ConjClasses.mk_eq_mk_iff_isConj]
    exact odd_isConj_iff _ _ _ _

set_option maxHeartbeats 2000000 in
def classMap : ConjClasses (W H) → ClassTarget H :=
  Quotient.lift classRaw (fun x y h => (class_rel_iff x y).mp h)

/- English main conjugacy theorem: The conjugacy classes of H wreath C2 are
canonically in bijection with unordered pairs of conjugacy classes of H (even
branch), together with one conjugacy class of H (odd branch). The odd label is
the conjugacy class of ab. The theorem has no finiteness assumption. -/
set_option maxHeartbeats 2000000 in
def wreathConjClassesEquiv : ConjClasses (W H) ≃ ClassTarget H :=
  Equiv.ofBijective classMap ⟨by
    intro x y h
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact Quotient.sound ((class_rel_iff x y).mpr h),
    by
      intro x
      rcases x with s | c
      · refine Sym2.inductionOn s (fun c d => ?_)
        refine ⟨ConjClasses.mk (coord c.out d.out 1),?_⟩
        change classRaw (coord c.out d.out 1)=_
        rw [class_even]
        have hc : ConjClasses.mk c.out=c := Quotient.out_eq' c
        have hd : ConjClasses.mk d.out=d := Quotient.out_eq' d
        exact congrArg Sum.inl (congrArg₂ Sym2.mk hc hd)
      · refine ⟨ConjClasses.mk (coord c.out 1 z),?_⟩
        change classRaw (coord c.out 1 z)=_
        rw [class_odd,mul_one]
        exact congrArg Sum.inr (Quotient.out_eq' c)⟩

/- English: For a finite group H with c conjugacy classes, H wreath C2 has
choose(c+1,2)+c conjugacy classes. This follows by counting the proved bijection. -/
set_option maxHeartbeats 2000000 in
theorem wreath_class_card [Fintype H] : Nat.card (ConjClasses (W H)) =
    Nat.choose (Nat.card (ConjClasses H)+1) 2 + Nat.card (ConjClasses H) := by
  classical
  letI : Fintype (ConjClasses H) := Fintype.ofFinite _
  rw [Nat.card_congr (wreathConjClassesEquiv (H:=H)),Nat.card_sum]
  rw [Nat.card_eq_fintype_card,Sym2.card,Nat.card_eq_fintype_card]

end WreathConjugacy

/- English: Actual wreath conjugacy classes are unordered pairs of lower
classes at even parity, and one lower class at odd parity. -/
set_option maxHeartbeats 2000000 in
theorem WreathConjugacyClasses {H : Type*} [Group H] :
    Nonempty (ConjClasses (WreathCubic.W H) ≃ WreathConjugacy.ClassTarget H) :=
  ⟨WreathConjugacy.wreathConjClassesEquiv⟩

end
end

/- SOURCE WreathProofs.WreathConjugacyLabels; origin=root; SHA256 584ce24fa1d63b955d7d8f659321555c12ca410b471d934ebb4aa284eab9d8e6
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathConjugacyLabels.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section
noncomputable section
namespace WreathConjugacyLabels

/- English: Equivalences induce equivalences on unordered pairs by mapping
each entry; the inverse maps each entry through the inverse equivalence. -/
set_option maxHeartbeats 2000000 in
def sym2Equiv {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv s := by
    refine Sym2.inductionOn s (fun a b => ?_)
    simp
  right_inv s := by
    refine Sym2.inductionOn s (fun a b => ?_)
    simp

/- English main label theorem: The explicit recursive tree labels ConjLabels n
are equivalent to the actual conjugacy classes of A_n. The base is the trivial
group. At each successor, the actual wreath conjugacy bijection gives an unordered
pair of lower classes or one lower class; apply the inductive equivalence. -/
set_option maxHeartbeats 2000000 in
def actualConjLabels : (n : ℕ) →
    ConjClasses (WreathTreeMixed.A n) ≃ WreathTreeMixed.ConjLabels n
  | 0 => by
    change ConjClasses PUnit ≃ PUnit
    exact (ConjClasses.mkEquiv (α:=PUnit)).symm
  | n+1 => by
    change ConjClasses (WreathCubic.W (WreathTreeMixed.A n)) ≃
      Sym2 (WreathTreeMixed.ConjLabels n) ⊕ WreathTreeMixed.ConjLabels n
    exact (WreathConjugacy.wreathConjClassesEquiv (H:=WreathTreeMixed.A n)).trans
      (Equiv.sumCongr (sym2Equiv (actualConjLabels n)) (actualConjLabels n))

end WreathConjugacyLabels

/- English: The recursive conjugacy labels classify actual tower conjugacy classes. -/
set_option maxHeartbeats 2000000 in
theorem WreathConjugacyLabels (n : ℕ) :
    Nonempty (ConjClasses (WreathTreeMixed.A n) ≃ WreathTreeMixed.ConjLabels n) :=
  ⟨WreathConjugacyLabels.actualConjLabels n⟩

end
end

/- SOURCE WreathProofs.WreathPartialLabels; origin=root; SHA256 d8d32fe0835cec3d92bcf0746e126bd7556085a784fadb5bc5e956da7ad6bac3
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathPartialLabels.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section
noncomputable section
namespace WreathPartialLabels
open WreathCubic WreathPartialOrbits WreathTreeMixed WreathTowerDoubleCosets

/- English: Equality of subgroup data transports conjugation orbits without
changing the representative. This avoids an opaque dependent cast in the recursion. -/
set_option maxHeartbeats 2000000 in
def partialConjCongr {H : Type*} [Group H] (K L : Subgroup H) (h : K=L) :
    Quotient (partialConjSetoid K) ≃ Quotient (partialConjSetoid L) :=
  Quotient.congr (Equiv.refl _) (by intro a b; subst L; rfl)
set_option maxHeartbeats 2000000 in
@[simp] lemma partialConjCongr_mk {H : Type*} [Group H]
    (K L : Subgroup H) (h : K=L) (a : H) :
    partialConjCongr K L h (Quotient.mk'' a)=Quotient.mk'' a := rfl

set_option maxHeartbeats 2000000 in
def imageOrbitEquiv {H : Type*} [Group H] (K : Subgroup H) :
    Quotient (partialConjSetoid (K.map leftHom)) ≃ Quotient (wreathSetoid K) :=
  Quotient.congr (Equiv.refl _) (by
    intro x y
    change (∃ k : K.map leftHom,(k : W H)*y*(k : W H)⁻¹=x) ↔
      (∃ k : K,leftHom (k : H)*y*(leftHom (k : H))⁻¹=x)
    constructor
    · rintro ⟨⟨w,hw⟩,h⟩
      obtain ⟨a,ha,rfl⟩ := hw
      exact ⟨⟨a,ha⟩,h⟩
    · rintro ⟨k,h⟩
      exact ⟨⟨leftHom (k:H),⟨k,k.property,rfl⟩⟩,h⟩)

set_option maxHeartbeats 2000000 in
def cosetLabelsEquiv (s d : ℕ) :
    Quotient (QuotientGroup.rightRel (gapRange s d)) ≃ CosetLabels s d :=
  (Quotient.congr (Equiv.refl _) (by
    intro a b
    exact (Iff.of_eq (congrFun (congrFun
      (DoubleCoset.rel_bot_eq_right_group_rel (gapRange s d)) a) b)).symm)).trans
    (leftCosetEquiv s d)

/- English: Convert the canonical odd invariant y=ba to the second coordinate
of the prescribed representative (ell,b;swap), where ell is recursiveCosetRep.
The map (l,y)↦(l,y ell(l)⁻¹) has inverse (l,b)↦(l,b ell(l)). -/
set_option maxHeartbeats 2000000 in
def oddNormalize (s d : ℕ) : CosetLabels s d × A (s+d) ≃ CosetLabels s d × A (s+d) where
  toFun p := (p.1,p.2*(recursiveCosetRep s d p.1)⁻¹)
  invFun p := (p.1,p.2*recursiveCosetRep s d p.1)
  left_inv p := by apply Prod.ext; rfl; dsimp; group
  right_inv p := by apply Prod.ext; rfl; dsimp; group

/- English: All partial-conjugation orbits have exactly the explicit recursive
labels. The base classification is the proved actualConjLabels; the odd label
records the normalized second coordinate matching the explicit representative. -/
set_option maxHeartbeats 2000000 in
def partialLabelsEquiv (s : ℕ) :
    (d : ℕ) → Quotient (partialConjSetoid (gapRange s d)) ≃ PartialConjLabels s d
  | 0 =>
    (partialConjCongr _ _ (gapRange_zero s)).trans
      (WreathTowerEmbeddings.partialTopEquivConjClasses.trans
        (WreathConjugacyLabels.actualConjLabels s))
  | d+1 =>
    (partialConjCongr _ _ (gapRange_succ s d)).trans
      (((imageOrbitEquiv (gapRange s d)).trans (wreathOrbitRecurrence (gapRange s d))).trans
        (Equiv.sumCongr
          (Equiv.prodCongr (partialLabelsEquiv s d) (Equiv.refl _))
          ((Equiv.prodCongr (cosetLabelsEquiv s d) (Equiv.refl _)).trans (oddNormalize s d))))

/- English: Evaluation on even root coordinates is the lower orbit label and
unchanged second coordinate. -/
set_option maxHeartbeats 2000000 in
theorem partialLabelsEquiv_even (s d : ℕ) (a b : A (s+d)) :
    partialLabelsEquiv s (d+1) (Quotient.mk'' (coord a b 1)) =
      Sum.inl (partialLabelsEquiv s d (Quotient.mk'' a),b) := by
  change (Equiv.sumCongr
    (Equiv.prodCongr (partialLabelsEquiv s d) (Equiv.refl _))
    ((Equiv.prodCongr (cosetLabelsEquiv s d) (Equiv.refl _)).trans (oddNormalize s d)))
      (wreathClassRaw (gapRange s d) (coord a b 1)) = _
  rw [WreathPartialOrbits.class_even]
  rfl

/- English: Evaluation on an odd root records the coset label l(a) and
ba ell(l(a))⁻¹. In particular the representative (ell(l),b;swap) has label (l,b). -/
set_option maxHeartbeats 2000000 in
theorem partialLabelsEquiv_odd (s d : ℕ) (a b : A (s+d)) :
    partialLabelsEquiv s (d+1) (Quotient.mk'' (coord a b z)) =
      Sum.inr (cosetLabelsEquiv s d (Quotient.mk'' a),
        b*a*(recursiveCosetRep s d (cosetLabelsEquiv s d (Quotient.mk'' a)))⁻¹) := by
  change (Equiv.sumCongr
    (Equiv.prodCongr (partialLabelsEquiv s d) (Equiv.refl _))
    ((Equiv.prodCongr (cosetLabelsEquiv s d) (Equiv.refl _)).trans (oddNormalize s d)))
      (wreathClassRaw (gapRange s d) (coord a b z)) = _
  rw [WreathPartialOrbits.class_odd]
  rfl

/- English: The statement defines base representatives directly by finite tree
recursion, with Sym2.out selecting an ordering of each explicit unordered pair.
The following lemmas verify their labels; no conjugacy-classification theorem
is used to define a representative. -/
set_option maxHeartbeats 2000000 in
lemma actualConjLabels_even (s : ℕ) (a b : WreathTreeMixed.A s) :
    WreathConjugacyLabels.actualConjLabels (s+1) (ConjClasses.mk (coord a b 1)) =
      Sum.inl (Sym2.mk
        (WreathConjugacyLabels.actualConjLabels s (ConjClasses.mk a))
        (WreathConjugacyLabels.actualConjLabels s (ConjClasses.mk b))) := by
  change (Equiv.sumCongr
    (WreathConjugacyLabels.sym2Equiv (WreathConjugacyLabels.actualConjLabels s))
    (WreathConjugacyLabels.actualConjLabels s)) (WreathConjugacy.classRaw (coord a b 1)) = _
  rw [WreathConjugacy.class_even]
  simp [WreathConjugacyLabels.sym2Equiv]

set_option maxHeartbeats 2000000 in
lemma actualConjLabels_odd (s : ℕ) (a b : WreathTreeMixed.A s) :
    WreathConjugacyLabels.actualConjLabels (s+1) (ConjClasses.mk (coord a b WreathCubic.z)) =
      Sum.inr (WreathConjugacyLabels.actualConjLabels s (ConjClasses.mk (a*b))) := by
  change (Equiv.sumCongr
    (WreathConjugacyLabels.sym2Equiv (WreathConjugacyLabels.actualConjLabels s))
    (WreathConjugacyLabels.actualConjLabels s))
      (WreathConjugacy.classRaw (coord a b WreathCubic.z)) = _
  rw [WreathConjugacy.class_odd]
  rfl

/- Direct recursive base representatives carry exactly their prescribed actual
conjugacy label. Sym2.out only orders the already explicit unordered label. -/
set_option maxHeartbeats 2000000 in
lemma baseConjRep_spec : ∀ (s : ℕ) (l : ConjLabels s),
    WreathConjugacyLabels.actualConjLabels s (ConjClasses.mk (baseConjRep s l))=l := by
  intro s
  induction s with
  | zero =>
    intro l
    change (_ : PUnit)=_
    exact Subsingleton.elim _ _
  | succ s ih =>
    rintro (l | l)
    · rw [baseConjRep,actualConjLabels_even,ih,ih]
      exact congrArg Sum.inl (Quot.out_eq l)
    · rw [baseConjRep,actualConjLabels_odd,mul_one,ih]



/- English main representative theorem: Each displayed recursive partial
representative has its exact prescribed label under the genuine orbit equivalence.
All representatives are the direct recursive data imported from the candidate statement. -/
set_option maxHeartbeats 2000000 in
theorem partialRep_spec (s : ℕ) : ∀ (d : ℕ) (l : PartialConjLabels s d),
    partialLabelsEquiv s d (Quotient.mk'' (partialRep s d l))=l := by
  intro d
  induction d with
  | zero =>
    intro l
    change WreathConjugacyLabels.actualConjLabels s (ConjClasses.mk (baseConjRep s l))=l
    exact baseConjRep_spec s l
  | succ d ih =>
    rintro (⟨l,b⟩ | ⟨l,b⟩)
    · rw [partialRep,partialLabelsEquiv_even,ih]
    · rw [partialRep,partialLabelsEquiv_odd]
      have hl : cosetLabelsEquiv s d (Quotient.mk'' (recursiveCosetRep s d l))=l :=
        recursiveCosetRep_spec s d l
      rw [hl]
      simp
      rfl

end WreathPartialLabels

/- English: All actual partial-conjugation orbits have the explicit labels,
with no assumed base-classification input. -/
set_option maxHeartbeats 2000000 in
theorem WreathPartialLabels (s d : ℕ) :
    Nonempty (Quotient (WreathPartialOrbits.partialConjSetoid
      (WreathTowerDoubleCosets.gapRange s d)) ≃ WreathTreeMixed.PartialConjLabels s d) :=
  ⟨WreathPartialLabels.partialLabelsEquiv s d⟩

end
end

/- SOURCE TowerMixedQuotient; origin=source; SHA256 bcd0fbad22517b7ac353bdef9025de3fa7f598fb3c7ca7d8e8179c554a246d47
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/source/TowerMixedQuotient.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
open scoped Classical
namespace WreathTowerMixedQuotient
open WreathTreeMixed WreathTowerDoubleCosets WreathTowerNested WreathPartialOrbits

/- English: The actual mixed relation uses the specified embeddings in both endpoint groups. -/
set_option maxHeartbeats 2000000 in
abbrev mixedRelation (m n p q : Nat) (hpm : p ≤ m) (hpn : p ≤ n)
    (hqm : q ≤ m) (hqn : q ≤ n) :=
  MixedOrbitSlice.relation (towerInclusion hpm) (towerInclusion hpn)
    (towerInclusion hqm) (towerInclusion hqn)

/- English: The actual partial-conjugation relation equals forward conjugation
 by one element of the abstract smaller tower level. Inverting that element
 reconciles the reverse-witness convention of the actual orbit setoid. -/
set_option maxHeartbeats 2000000 in
theorem partial_iff (s m : Nat) (hsm : s ≤ m) (r r' : A m) :
    partialConjSetoid (levelSub s m hsm) r r' ↔
      ∃ c : A s, r'=towerInclusion hsm c*r*(towerInclusion hsm c)⁻¹ := by
  constructor
  · rintro ⟨⟨k,⟨c,rfl⟩⟩,hk⟩
    change towerInclusion hsm c*r'*(towerInclusion hsm c)⁻¹=r at hk
    refine ⟨c⁻¹,?_⟩
    simp only [map_inv,inv_inv]
    rw [←hk]
    group
  · rintro ⟨c,hc⟩
    refine ⟨⟨towerInclusion hsm (c⁻¹),⟨c⁻¹,rfl⟩⟩,?_⟩
    change towerInclusion hsm (c⁻¹)*r'*(towerInclusion hsm (c⁻¹))⁻¹=r
    rw [hc]
    simp only [map_inv,inv_inv]
    group

/- English: The residual slice of an actual overlap representative is exactly
 the actual smaller-level partial-conjugation quotient in A_m. -/
set_option maxHeartbeats 2000000 in
theorem overlap_slice_iff (m p q d : Nat) (hpm : p ≤ m) (hqm : q ≤ m)
    (x : OverlapLabels (max p q) d) (r r' : A m) :
    (mixedRelation m (max p q+d) p q hpm (by omega) hqm (by omega)).r
      (r,doubleRep p q d (Sum.inl x)) (r',doubleRep p q d (Sum.inl x)) ↔
    partialConjSetoid (levelSub (min p q) m (by omega)) r r' := by
  rw [partial_iff]
  apply MixedOrbitSlice.conjugation_slice_iff
    (towerInclusion hpm) (towerInclusion (show p ≤ max p q+d by omega))
    (towerInclusion hqm) (towerInclusion (show q ≤ max p q+d by omega))
    (doubleRep p q d (Sum.inl x))
    (towerInclusion (min_le_left p q)) (towerInclusion (min_le_right p q))
    (towerInclusion (show min p q ≤ m by omega))
  · intro c
    exact (congrArg (fun f : A (min p q) →* A m => f c)
      (inclusion_trans (min_le_left p q) hpm)).symm
  · intro c
    exact (congrArg (fun f : A (min p q) →* A m => f c)
      (inclusion_trans (min_le_right p q) hqm)).symm
  · intro a b
    exact WreathMixedSlices.overlap_pairs p q d x a b

/- English: An actual disjoint slice identifies only equal A_m elements. -/
set_option maxHeartbeats 2000000 in
theorem disjoint_slice_iff (m p q d : Nat) (hpm : p ≤ m) (hqm : q ≤ m)
    (x : DisjointLabels p q d) (r r' : A m) :
    (mixedRelation m (max p q+d) p q hpm (by omega) hqm (by omega)).r
      (r,doubleRep p q d (Sum.inr x)) (r',doubleRep p q d (Sum.inr x)) ↔ r=r' := by
  apply MixedOrbitSlice.trivial_slice_iff
    (towerInclusion hpm) (towerInclusion (show p ≤ max p q+d by omega))
    (towerInclusion hqm) (towerInclusion (show q ≤ max p q+d by omega))
    (doubleRep p q d (Sum.inr x))
  intro a b h
  exact WreathMixedSlices.disjoint_pairs p q d x a b h

/- English: Overlap labels carry an actual partial-conjugation orbit; disjoint
 labels carry an unrestricted endpoint group element. -/
set_option maxHeartbeats 2000000 in
def ResidualLabels (m p q d : Nat) (hpm : p ≤ m) (hqm : q ≤ m) :
    (OverlapLabels (max p q) d ⊕ DisjointLabels p q d) → Type
  | Sum.inl _ => Quotient (partialConjSetoid (levelSub (min p q) m (by omega)))
  | Sum.inr _ => A m

/- English: A representative inside a partial orbit may be chosen arbitrarily;
 the resulting mixed orbit is independent of that choice. -/
set_option maxHeartbeats 2000000 in
def residualRep (m p q d : Nat) (hpm : p ≤ m) (hqm : q ≤ m) :
    (i : OverlapLabels (max p q) d ⊕ DisjointLabels p q d) →
      ResidualLabels m p q d hpm hqm i → A m
  | Sum.inl _,l => l.out
  | Sum.inr _,g => g

/- English: This is the actual orbit-fibre decomposition, before recursive
 partial-conjugation labels are applied. All representative completeness,
 distinctness and residual classifications are already proved inputs. -/
set_option maxHeartbeats 2000000 in
def residualQuotientEquivGap (m p q d : Nat) (hpm : p ≤ m) (hqm : q ≤ m) :
    (Σ i, ResidualLabels m p q d hpm hqm i) ≃
      Quotient (mixedRelation m (max p q+d) p q hpm (by omega) hqm (by omega)) := by
  apply MixedOrbitSlice.representativesEquiv
    (towerInclusion hpm) (towerInclusion (show p ≤ max p q+d by omega))
    (towerInclusion hqm) (towerInclusion (show q ≤ max p q+d by omega))
    (doubleRep p q d) (ResidualLabels m p q d hpm hqm) (residualRep m p q d hpm hqm)
  · intro k
    obtain ⟨i,a,⟨a,rfl⟩,b,⟨b,rfl⟩,hk⟩ := doubleRep_cover p q d k
    exact ⟨i,a,b,hk⟩
  · intro i j h
    exact doubleRep_distinct p q d i j h
  · intro i g
    rcases i with x | x
    · refine ⟨Quotient.mk _ g,?_⟩
      apply (overlap_slice_iff m p q d hpm hqm x g _).mpr
      exact Quotient.exact (Quotient.out_eq' (Quotient.mk _ g)).symm
    · exact ⟨g,(disjoint_slice_iff m p q d hpm hqm x g g).mpr rfl⟩
  · intro i l l' h
    rcases i with x | x
    · have hr := (overlap_slice_iff m p q d hpm hqm x l.out l'.out).mp h
      have he := Quotient.sound hr
      exact (Quotient.out_eq' l).symm.trans (he.trans (Quotient.out_eq' l'))
    · exact (disjoint_slice_iff m p q d hpm hqm x l l').mp h

/- English: Transport the exact recursive double-coset representative only
 along the equality of its ambient level; this retains its prescribed coordinates. -/

/- English: Equality of ambient levels transports the actual residual quotient
 equivalence without making any new representative choices. -/
set_option maxHeartbeats 2000000 in
def residualQuotientEquivAtGap (m p q d n : Nat) (hpm : p ≤ m) (hqm : q ≤ m)
    (hn : max p q+d=n) :
    (Σ i, ResidualLabels m p q d hpm hqm i) ≃
      Quotient (mixedRelation m n p q hpm (by omega) hqm (by omega)) := by
  subst n
  exact residualQuotientEquivGap m p q d hpm hqm

/- English: The forward residual quotient map is represented by the specified
 recursive double-coset representative and the chosen representative of its partial orbit. -/
set_option maxHeartbeats 2000000 in
theorem residualQuotientEquivAtGap_spec (m p q d n : Nat)
    (hpm : p ≤ m) (hqm : q ≤ m) (hn : max p q+d=n)
    (i : OverlapLabels (max p q) d ⊕ DisjointLabels p q d)
    (l : ResidualLabels m p q d hpm hqm i) :
    Quotient.mk (mixedRelation m n p q hpm (by omega) hqm (by omega))
      (residualRep m p q d hpm hqm i l,doubleRepAtGap p q d n hn i) =
    residualQuotientEquivAtGap m p q d n hpm hqm hn ⟨i,l⟩ := by
  subst n
  rfl

/- English: The same actual orbit decomposition at an arbitrary valid upper
 level n, transported along n=max(p,q)+(n-max(p,q)). -/
set_option maxHeartbeats 2000000 in
def residualQuotientEquiv (m n p q : Nat) (hpm : p ≤ m) (hpn : p ≤ n)
    (hqm : q ≤ m) (hqn : q ≤ n) :
    (Σ i, ResidualLabels m p q (n-max p q) hpm hqm i) ≃
      Quotient (mixedRelation m n p q hpm hpn hqm hqn) :=
  residualQuotientEquivAtGap m p q (n-max p q) n hpm hqm (by omega)

/- English: Transport the actual partial-orbit labels to an equal ambient
 level through a representative-preserving subgroup congruence. -/
set_option maxHeartbeats 2000000 in
def partialLabelsAtGap (s d m : Nat) (hm : s+d=m) :
    Quotient (partialConjSetoid (levelSub s m (by omega))) ≃ PartialConjLabels s d := by
  subst m
  exact (WreathPartialLabels.partialConjCongr _ _ (levelSub_at_gap s d)).trans
    (WreathPartialLabels.partialLabelsEquiv s d)

/- English: Transport the actual coordinate-recursive partial-conjugation
 representative along equality of ambient levels. -/

/- English: The transported recursive partial representative has exactly
 its prescribed actual partial-orbit label. -/
set_option maxHeartbeats 2000000 in
theorem partialRepAtGap_spec (s d m : Nat) (hm : s+d=m)
    (l : PartialConjLabels s d) :
    partialLabelsAtGap s d m hm (Quotient.mk _ (partialRepAtGap s d m hm l)) = l := by
  subst m
  change WreathPartialLabels.partialLabelsEquiv s d
    (Quotient.mk'' (WreathPartialLabels.partialRep s d l)) = l
  exact WreathPartialLabels.partialRep_spec s d l

/- English: All actual smaller-subgroup partial orbits have the prescribed
 recursive tree labels, using the proved whole-group conjugacy classification. -/
set_option maxHeartbeats 2000000 in
def partialLabelsAt (s m : Nat) (hsm : s ≤ m) :
    Quotient (partialConjSetoid (levelSub s m hsm)) ≃ PartialConjLabels s (m-s) :=
  partialLabelsAtGap s (m-s) m (Nat.add_sub_of_le hsm)

/- English: The inequality-indexed partial representative is literally the
 transported recursive partialRep, not quotient.out. -/

/- English: The prescribed partial representative evaluates to the exact
 recursive label under the actual orbit equivalence. -/
set_option maxHeartbeats 2000000 in
theorem partialRepAt_spec (s m : Nat) (hsm : s ≤ m) (l : PartialConjLabels s (m-s)) :
    partialLabelsAt s m hsm (Quotient.mk _ (partialRepAt s m hsm l)) = l :=
  partialRepAtGap_spec s (m-s) m (Nat.add_sub_of_le hsm) l

/- English: The actual overlap-slice classification transports to equal
 upper levels without changing its coordinate-recursive double representative. -/
set_option maxHeartbeats 2000000 in
theorem overlap_slice_iff_atGap (m p q d n : Nat) (hpm : p ≤ m) (hqm : q ≤ m)
    (hn : max p q+d=n) (x : OverlapLabels (max p q) d) (r r' : A m) :
    (mixedRelation m n p q hpm (by omega) hqm (by omega)).r
      (r,doubleRepAtGap p q d n hn (Sum.inl x))
      (r',doubleRepAtGap p q d n hn (Sum.inl x)) ↔
    partialConjSetoid (levelSub (min p q) m (by omega)) r r' := by
  subst n
  exact overlap_slice_iff m p q d hpm hqm x r r'

/- English: A sum of two constant-family products is the dependent sum over
 the overlap/disjoint tag. -/
set_option maxHeartbeats 2000000 in
def sigmaSumEquiv (X Y U V : Type) :
    (X × U) ⊕ (Y × V) ≃ (Σ i : X ⊕ Y, match i with | Sum.inl _ => U | Sum.inr _ => V) where
  toFun := fun x => match x with
    | Sum.inl (a,b) => ⟨Sum.inl a,b⟩
    | Sum.inr (a,b) => ⟨Sum.inr a,b⟩
  invFun := fun x => match x with
    | ⟨Sum.inl a,b⟩ => Sum.inl (a,b)
    | ⟨Sum.inr a,b⟩ => Sum.inr (a,b)
  left_inv x := by rcases x with ⟨a,b⟩ | ⟨a,b⟩ <;> rfl
  right_inv x := by rcases x with ⟨a,b⟩; cases a <;> rfl

/- English: Reindex the actual residual families by the prescribed recursive
 partial-conjugation labels, without changing the double-coset label. -/
set_option maxHeartbeats 2000000 in
def mixedResidualIndexEquiv (m n p q : Nat) (hpm : p ≤ m) (hqm : q ≤ m) :
    MixedLabels m n p q ≃
      (Σ i, ResidualLabels m p q (n-max p q) hpm hqm i) where
  toFun x := match x with
    | Sum.inl (i,l) => ⟨Sum.inl i,(partialLabelsAt (min p q) m (by omega)).symm l⟩
    | Sum.inr (i,g) => ⟨Sum.inr i,g⟩
  invFun x := match x with
    | ⟨Sum.inl i,l⟩ => Sum.inl (i,partialLabelsAt (min p q) m (by omega) l)
    | ⟨Sum.inr i,g⟩ => Sum.inr (i,g)
  left_inv x := by
    rcases x with ⟨i,l⟩ | ⟨i,g⟩
    · change Sum.inl (i,partialLabelsAt (min p q) m (by omega)
        ((partialLabelsAt (min p q) m (by omega)).symm l)) = _
      rw [Equiv.apply_symm_apply]
    · rfl
  right_inv x := by
    rcases x with ⟨i,l⟩
    rcases i with i | i
    · exact congrArg
        (fun u : Quotient (partialConjSetoid (levelSub (min p q) m (by omega))) =>
          @Sigma.mk _ (ResidualLabels m p q (n-max p q) hpm hqm) (Sum.inl i) u)
        ((partialLabelsAt (min p q) m (by omega)).symm_apply_apply l)
    · rfl

/- English: The fully recursive MixedLabels are equivalent to the actual
 mixed orbit quotient. No quotient-classification hypothesis is assumed. -/
set_option maxHeartbeats 2000000 in
def mixedQuotientEquiv (m n p q : Nat) (hpm : p ≤ m) (hpn : p ≤ n)
    (hqm : q ≤ m) (hqn : q ≤ n) :
    MixedLabels m n p q ≃
      Quotient (MixedOrbitSlice.relation (towerInclusion hpm) (towerInclusion hpn)
        (towerInclusion hqm) (towerInclusion hqn)) :=
  (mixedResidualIndexEquiv m n p q hpm hqm).trans
    (residualQuotientEquiv m n p q hpm hpn hqm hqn)

/- English: These are the actual prescribed mixed representatives. Their second
 coordinate is always the coordinate-recursive double-coset representative. The
 upper coordinate also uses the actual recursive partialRep; only its base conjugacy
 class representative is a permitted choice. -/

/- English: Each specified mixed representative evaluates under the actual
 orbit quotient to precisely its recursive MixedLabels index. -/
set_option maxHeartbeats 2000000 in
theorem mixedRepresentative_spec (m n p q : Nat)
    (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n)
    (l : MixedLabels m n p q) :
    Quotient.mk (MixedOrbitSlice.relation (towerInclusion hpm) (towerInclusion hpn)
      (towerInclusion hqm) (towerInclusion hqn))
      (mixedRepresentative m n p q hpm hpn hqm hqn l) =
    mixedQuotientEquiv m n p q hpm hpn hqm hqn l := by
  rcases l with ⟨i,l⟩ | ⟨i,g⟩
  · let y := (partialLabelsAt (min p q) m (by omega)).symm l
    have hy : Quotient.mk (partialConjSetoid (levelSub (min p q) m (by omega)))
        (partialRepAt (min p q) m (by omega) l) = y := by
      apply (partialLabelsAt (min p q) m (by omega)).injective
      rw [partialRepAt_spec]
      exact ((partialLabelsAt (min p q) m (by omega)).apply_symm_apply l).symm
    have hr : partialConjSetoid (levelSub (min p q) m (by omega))
        (partialRepAt (min p q) m (by omega) l) y.out :=
      Quotient.exact (hy.trans (Quotient.out_eq' y).symm)
    have hflat := (overlap_slice_iff_atGap m p q (n-max p q) n hpm hqm (by omega)
      i (partialRepAt (min p q) m (by omega) l) y.out).mpr hr
    exact (Quotient.sound hflat).trans
      (residualQuotientEquivAtGap_spec m p q (n-max p q) n hpm hqm (by omega) (Sum.inl i) y)
  · exact residualQuotientEquivAtGap_spec m p q (n-max p q) n hpm hqm (by omega)
      (Sum.inr i) g

end WreathTowerMixedQuotient

end
end

/- SOURCE TreeMixedCard; origin=prior-art; SHA256 d2c70403724ea8f8fd0da1bf36d7a93f126230fa5ee2fca8cb9a7eb9171d50c9
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/agents/prior-art/TreeMixedCard.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathTreeMixed

/- Group orders, conjugacy-label counts, and interval products. These are
cardinalities of the explicit types, with no assertion about actual Hom spaces. -/

set_option maxHeartbeats 2000000 in
@[simp] theorem card_C2 : Nat.card C2 = 2 := by
  change Nat.card (ZMod 2) = 2
  simp

set_option maxHeartbeats 2000000 in
@[simp] theorem N_zero : N 0 = 1 := by simp [N, A]
set_option maxHeartbeats 2000000 in
theorem N_pos (n : ℕ) : 0 < N n := Nat.card_pos
set_option maxHeartbeats 2000000 in
@[simp] theorem N_succ (n : ℕ) : N (n+1) = 2 * N n ^ 2 := by
  change Nat.card ((IteratedWreathProduct C2 n) ≀ᵣ C2) = _
  rw [RegularWreathProduct.card, card_C2]
  simp only [N, A]
  ring

/- Every conjugacy-label set is nonempty, so its cardinal is at least one. -/
set_option maxHeartbeats 2000000 in
theorem c_pos (n : ℕ) : 0 < c n := by
  have ne : ∀ n, Nonempty (ConjLabels n) := by
    intro n
    induction n with
    | zero => exact ⟨PUnit.unit⟩
    | succ n ih => exact ⟨Sum.inr (Classical.choice ih)⟩
  let := ne n
  exact Nat.card_pos

/- The tower order factors as N(a+d)=N(a)·2^d·product_(j=a)^(a+d−1) N(j). -/
set_option maxHeartbeats 2000000 in
theorem N_gap (a d : ℕ) : N (a+d) = N a * 2^d * Pgap a d := by
  induction d with
  | zero => simp [Pgap]
  | succ d ih =>
    calc
      N (a+(d+1)) = 2 * N (a+d)^2 := by rw [Nat.add_succ, N_succ]
      _ = (N a * 2^d * Pgap a d) * (2*N (a+d)) := by rw [← ih]; ring
      _ = N a * 2^(d+1) * Pgap a (d+1) := by rw [Pgap, pow_succ]; ring

/- Explicit left-coset labels have cardinal 2^d·Pgap(a,d). -/
set_option maxHeartbeats 2000000 in
theorem cosetLabels_card (a d : ℕ) :
    Nat.card (CosetLabels a d) = 2^d * Pgap a d := by
  induction d with
  | zero => simp [CosetLabels, Pgap]
  | succ d ih =>
    change Nat.card (CosetLabels a d × A (a+d) × C2) = _
    rw [Nat.card_prod, Nat.card_prod, card_C2, ih, Pgap, pow_succ]
    simp only [N]
    ring

/- Denominator-free exact coset-index formula. -/
set_option maxHeartbeats 2000000 in
theorem cosetLabels_card_mul (a d : ℕ) :
    Nat.card (CosetLabels a d) * N a = N (a+d) := by
  rw [cosetLabels_card, N_gap]
  ring

/- The cardinality equals the integer quotient of the two group orders. -/
set_option maxHeartbeats 2000000 in
theorem cosetLabels_card_div (a d : ℕ) :
    Nat.card (CosetLabels a d) = N (a+d) / N a := by
  rw [← cosetLabels_card_mul a d, Nat.mul_div_cancel _ (N_pos a)]

/- Overlap labels have the explicit interval-product cardinal. -/
set_option maxHeartbeats 2000000 in
theorem overlapLabels_card (a d : ℕ) :
    Nat.card (OverlapLabels a d) = Pgap a d := by
  induction d with
  | zero => simp [OverlapLabels, Pgap]
  | succ d ih =>
    change Nat.card (OverlapLabels a d × A (a+d)) = _
    rw [Nat.card_prod, ih]
    rfl

/- Partial-conjugacy labels satisfy F+P=P(c+2^d), avoiding subtraction. -/
set_option maxHeartbeats 2000000 in
theorem partialConjLabels_card_add (a d : ℕ) :
    Nat.card (PartialConjLabels a d) + Pgap a d = Pgap a d * (c a + 2^d) := by
  induction d with
  | zero => simp [PartialConjLabels, Pgap, c]
  | succ d ih =>
    change Nat.card ((PartialConjLabels a d × A (a+d)) ⊕
      (CosetLabels a d × A (a+d))) + _ = _
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, cosetLabels_card, Pgap, pow_succ]
    change Nat.card (PartialConjLabels a d) * N (a+d) +
      (2^d * Pgap a d) * N (a+d) + Pgap a d * N (a+d) = _
    nlinarith [congrArg (fun x => x * N (a+d)) ih]

/- Exact partial-conjugacy-label count F=P(c+2^d−1). -/
set_option maxHeartbeats 2000000 in
theorem partialConjLabels_card (a d : ℕ) :
    Nat.card (PartialConjLabels a d) = Pgap a d * (c a + 2^d - 1) := by
  have h := partialConjLabels_card_add a d
  have hc := c_pos a
  have hs : c a + 2^d - 1 + 1 = c a + 2^d :=
    Nat.sub_add_cancel (le_trans hc (Nat.le_add_right (c a) (2^d)))
  have hr : Pgap a d * (c a + 2^d - 1) + Pgap a d =
      Pgap a d * (c a + 2^d) := by nlinarith [congrArg (fun x => Pgap a d * x) hs]
  omega

/- The disjoint/overlap labels partition group order with respective
weights Np·Nq and Nmax. This is arithmetic of labels only. -/
set_option maxHeartbeats 2000000 in
theorem disjointLabels_card_identity (p q d : ℕ) :
    Nat.card (DisjointLabels p q d) * (N p * N q) +
      Nat.card (OverlapLabels (max p q) d) * N (max p q) = N (max p q+d) := by
  induction d with
  | zero => simp [DisjointLabels, OverlapLabels]
  | succ d ih =>
    have hp : p ≤ max p q+d := le_trans (le_max_left p q) (Nat.le_add_right _ _)
    have hq : q ≤ max p q+d := le_trans (le_max_right p q) (Nat.le_add_right _ _)
    have hcp := cosetLabels_card_mul p (max p q+d-p)
    have hcq := cosetLabels_card_mul q (max p q+d-q)
    rw [Nat.add_sub_of_le hp] at hcp
    rw [Nat.add_sub_of_le hq] at hcq
    change Nat.card ((DisjointLabels p q d × A (max p q+d)) ⊕
      (CosetLabels q (max p q+d-q) × CosetLabels p (max p q+d-p))) * _ +
      Nat.card (OverlapLabels (max p q) d × A (max p q+d)) * _ = _
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.add_succ, N_succ]
    change (Nat.card (DisjointLabels p q d) * N (max p q+d) +
      Nat.card (CosetLabels q (max p q+d-q)) * Nat.card (CosetLabels p (max p q+d-p))) * _ +
      (Nat.card (OverlapLabels (max p q) d) * N (max p q+d)) * _ = _
    nlinarith [congrArg (fun x => x * N (max p q+d)) ih,
      congrArg (fun x => x * (Nat.card (CosetLabels p (max p q+d-p)) * N p)) hcq]

/- The disjoint-label cardinal is the exact nonnegative quotient β. -/
set_option maxHeartbeats 2000000 in
theorem disjointLabels_card_div (p q d : ℕ) :
    Nat.card (DisjointLabels p q d) =
      (N (max p q+d) - Nat.card (OverlapLabels (max p q) d) * N (max p q)) /
        (N p * N q) := by
  have h := disjointLabels_card_identity p q d
  have hs : N (max p q+d) -
      Nat.card (OverlapLabels (max p q) d) * N (max p q) =
      Nat.card (DisjointLabels p q d) * (N p*N q) := by omega
  rw [hs, Nat.mul_div_cancel _ (Nat.mul_pos (N_pos p) (N_pos q))]

/- Interval products concatenate. -/
set_option maxHeartbeats 2000000 in
theorem Pgap_add (a d e : ℕ) :
    Pgap a (d+e) = Pgap a d * Pgap (a+d) e := by
  induction e with
  | zero => simp [Pgap]
  | succ e ih =>
    rw [Nat.add_succ, Pgap, ih, Pgap]
    simp only [Nat.add_assoc]
    ring

set_option maxHeartbeats 2000000 in
theorem P_mul (a b e : ℕ) (hab : a ≤ b) (hbe : b ≤ e) :
    P a b * P b e = P a e := by
  unfold P
  have hsum : (b-a)+(e-b) = e-a := by omega
  rw [← hsum, Pgap_add, Nat.add_sub_of_le hab]

set_option maxHeartbeats 2000000 in
theorem P_swap (m n p q : ℕ) (hpm : p ≤ m) (hpn : p ≤ n)
    (_hqm : q ≤ m) (_hqn : q ≤ n) :
    P p m * P q n = P (min p q) m * P (max p q) n := by
  rcases le_total p q with h | h
  · simp [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h,
      ← P_mul q p m h hpm, ← P_mul q p n h hpn]
    ring

/- A second denominator-free partial-conjugacy count isolates c−1. -/
set_option maxHeartbeats 2000000 in
theorem partialConjLabels_card_scaled (a d : ℕ) :
    Nat.card (PartialConjLabels a d) * N a =
      N (a+d) + (c a - 1) * Pgap a d * N a := by
  rw [partialConjLabels_card, N_gap]
  have hc : 1 ≤ c a := c_pos a
  have hs : c a + 2^d - 1 = (c a-1)+2^d := Nat.sub_add_comm hc
  rw [hs]
  ring

/- The proposed mixed-basis label set has the expected direct-sum count. -/
set_option maxHeartbeats 2000000 in
theorem mixedLabels_card (m n p q : ℕ) :
    Nat.card (MixedLabels m n p q) =
      Nat.card (OverlapLabels (max p q) (n-max p q)) *
        Nat.card (PartialConjLabels (min p q) (m-min p q)) +
      Nat.card (DisjointLabels p q (n-max p q)) * N m := by
  unfold MixedLabels
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod]
  rfl

/- Multiplying the mixed-label count by NpNq yields the symmetric closed
formula with no division. This is solely a cardinal statement about labels. -/
set_option maxHeartbeats 2000000 in
theorem mixedLabels_card_scaled (m n p q : ℕ)
    (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n) :
    Nat.card (MixedLabels m n p q) * (N p * N q) =
      N m * N n + (c (min p q)-1) * P p m * P q n * (N p*N q) := by
  have hs : min p q ≤ m := le_trans (min_le_left p q) hpm
  have ht : max p q ≤ n := max_le hpn hqn
  have hst : N (min p q) * N (max p q) = N p * N q := by
    rcases le_total p q with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, mul_comm]
  have ho := overlapLabels_card (max p q) (n-max p q)
  have hd := disjointLabels_card_identity p q (n-max p q)
  rw [Nat.add_sub_of_le ht] at hd
  have hf := partialConjLabels_card_scaled (min p q) (m-min p q)
  rw [Nat.add_sub_of_le hs] at hf
  have hr := P_swap m n p q hpm hpn hqm hqn
  rw [mixedLabels_card]
  rw [mul_assoc (c (min p q)-1) (P p m) (P q n), hr]
  unfold P
  rw [← hst]
  rw [← hst] at hd
  rw [← ho]
  nlinarith [congrArg (fun x => x * N m) hd,
    congrArg (fun x => x * Nat.card (OverlapLabels (max p q) (n-max p q)) * N (max p q)) hf]

/- The exact integer mixed-label formula. No Hom-space equivalence is
asserted; the separate basis theorem is needed to transport this count. -/
set_option maxHeartbeats 2000000 in
theorem mixedLabels_card_closed (m n p q : ℕ)
    (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n) :
    Nat.card (MixedLabels m n p q) =
      N m * N n / (N p * N q) +
        (c (min p q)-1) * P p m * P q n := by
  have h := mixedLabels_card_scaled m n p q hpm hpn hqm hqn
  have hn : 0 < N p * N q := Nat.mul_pos (N_pos p) (N_pos q)
  have hdiv := congrArg (fun x => x / (N p*N q)) h
  simpa only [Nat.mul_div_cancel _ hn, Nat.add_mul_div_right _ _ hn, Nat.mul_div_cancel _ hn] using hdiv

/- Rational symmetric version of the explicit label count, matching the
English displayed formula. This still counts labels, not actual Hom spaces. -/
set_option maxHeartbeats 2000000 in
theorem mixedLabels_card_rational (m n p q : ℕ)
    (hpm : p ≤ m) (hpn : p ≤ n) (hqm : q ≤ m) (hqn : q ≤ n) :
    (Nat.card (MixedLabels m n p q) : ℚ) =
      ((N m * N n : ℕ) : ℚ) / ((N p * N q : ℕ) : ℚ) *
        (1 + ((c (min p q)-1 : ℕ) : ℚ) / (2 : ℚ)^(m+n-p-q)) := by
  have hp := N_gap p (m-p)
  have hq := N_gap q (n-q)
  rw [Nat.add_sub_of_le hpm] at hp
  rw [Nat.add_sub_of_le hqn] at hq
  change N m = N p * 2^(m-p) * P p m at hp
  change N n = N q * 2^(n-q) * P q n at hq
  have he : (m-p)+(n-q) = m+n-p-q := by omega
  have hpow : 2^(m-p) * 2^(n-q) = (2 : ℕ)^(m+n-p-q) := by rw [← pow_add, he]
  have hprod : N m * N n = (N p*N q) * 2^(m+n-p-q) * (P p m*P q n) := by
    rw [hp,hq]
    calc
      _ = (N p*N q) * (2^(m-p)*2^(n-q)) * (P p m*P q n) := by ring
      _ = _ := by rw [hpow]
  have hs := mixedLabels_card_scaled m n p q hpm hpn hqm hqn
  have hsQ : (Nat.card (MixedLabels m n p q) : ℚ) * (N p*N q : ℕ) =
      (N m*N n : ℕ) + ((c (min p q)-1 : ℕ) : ℚ) *
        (P p m : ℚ) * (P q n : ℚ) * (N p*N q : ℕ) := by exact_mod_cast hs
  have hpQ : ((N m*N n : ℕ) : ℚ) =
      ((N p*N q : ℕ) : ℚ) * (2 : ℚ)^(m+n-p-q) * ((P p m : ℚ)*(P q n : ℚ)) := by
    exact_mod_cast hprod
  have hn : ((N p*N q : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (N_pos p) (N_pos q)).ne'
  have htwo : (2 : ℚ)^(m+n-p-q) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hn).mpr at hsQ
  rw [hsQ,hpQ]
  field_simp

end WreathTreeMixed

end
end

/- SOURCE WreathProofs.WreathMixedHomBasis; origin=root; SHA256 b2d165d23e3abf8888d2f888cc0ed83d91515f57c499c4f98c466fdb75374ae6
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathMixedHomBasis.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathMixedHom
open WreathTreeMixed WreathTowerMixedQuotient WreathHomBridge

/- English: This is the Hom of the actual all-group-algebra-balanced tensor
bimodules Bp=k[Am] tensor_{k[Ap]} k[An] and Bq, with the first-branch inclusions.
Its linear maps commute with both exterior group-algebra actions. -/
set_option maxHeartbeats 2000000 in
abbrev Hom (k : Type*) [CommRing k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :=
  actualSpanHom (towerInclusion hpm) (towerInclusion hpn)
    (towerInclusion hqm) (towerInclusion hqn) k

set_option maxHeartbeats 2000000 in
instance finiteTarget (m n q : ℕ) (hqm : q≤m) (hqn : q≤n) :
    Finite (MixedBalancedQuotient.target (towerInclusion hqm) (towerInclusion hqn)).carrier := by
  apply Finite.of_surjective (fun x : A m × A n =>
    MackeyDiagrams.Biset.pair (indBiset (towerInclusion hqm))
      (resBiset (towerInclusion hqn)) x.1 x.2)
  intro y
  induction y using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

/- English: The explicitly recursive mixed labels index an actual basis of
all maps between the actual balanced tensor bimodules. No orbit-classification
hypothesis is supplied here: the tower quotient equivalence is already proved. -/
set_option maxHeartbeats 2000000 in
def basis (k : Type*) [CommRing k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :
    Module.Basis (MixedLabels m n p q) k (Hom k m n p q hpm hpn hqm hqn) :=
  (actualSpanBasis (towerInclusion hpm) (towerInclusion hpn)
    (towerInclusion hqm) (towerInclusion hqn) k).reindex
      (mixedQuotientEquiv m n p q hpm hpn hqm hqn).symm

/- English: The integer closed dimension is NmNn/(NpNq)+(c_min−1)P(p,m)P(q,n),
where P is the explicit interval product of tower orders. -/
set_option maxHeartbeats 2000000 in
theorem dimension (k : Type*) [Field k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :
    Module.finrank k (Hom k m n p q hpm hpn hqm hqn) =
      N m*N n/(N p*N q)+(c (min p q)-1)*P p m*P q n := by
  rw [Module.finrank_eq_nat_card_basis (basis k m n p q hpm hpn hqm hqn)]
  exact mixedLabels_card_closed m n p q hpm hpn hqm hqn

/- English: The same dimension is the displayed symmetric rational expression.
The natural-number quantities are cast into Q before the divisions. -/
set_option maxHeartbeats 2000000 in
theorem dimension_rational (k : Type*) [Field k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :
    (Module.finrank k (Hom k m n p q hpm hpn hqm hqn) : ℚ) =
      ((N m*N n : ℕ) : ℚ)/((N p*N q : ℕ) : ℚ) *
        (1+((c (min p q)-1 : ℕ) : ℚ)/(2:ℚ)^(m+n-p-q)) := by
  rw [Module.finrank_eq_nat_card_basis (basis k m n p q hpm hpn hqm hqn)]
  exact mixedLabels_card_rational m n p q hpm hpn hqm hqn

/- English: The c appearing in the formula counts actual conjugacy classes,
not merely unverified recursive candidates. -/
set_option maxHeartbeats 2000000 in
theorem c_eq_conjClasses (n : ℕ) : c n=Nat.card (ConjClasses (A n)) :=
  (Nat.card_congr (WreathConjugacyLabels.actualConjLabels n)).symm
end WreathMixedHom

/- English mixed-Hom theorem: actual recursive basis and exact integer dimension. -/
set_option maxHeartbeats 2000000 in
theorem WreathMixedHomBasis (k : Type*) [Field k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :
    Nonempty (Module.Basis (WreathTreeMixed.MixedLabels m n p q) k
      (WreathMixedHom.Hom k m n p q hpm hpn hqm hqn)) ∧
    Module.finrank k (WreathMixedHom.Hom k m n p q hpm hpn hqm hqn) =
      WreathTreeMixed.N m*WreathTreeMixed.N n/(WreathTreeMixed.N p*WreathTreeMixed.N q)+
        (WreathTreeMixed.c (min p q)-1)*WreathTreeMixed.P p m*WreathTreeMixed.P q n :=
  ⟨⟨WreathMixedHom.basis k m n p q hpm hpn hqm hqn⟩,
    WreathMixedHom.dimension k m n p q hpm hpn hqm hqn⟩

end
end

/- SOURCE WreathProofs.WreathMixedHomAverageBasis; origin=root; SHA256 4de5cb5eaf9d3ce182b962e582e1ca924fe9d31fea9bacff625c8d1468940c99
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/WreathMixedHomAverageBasis.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace WreathMixedHom
open WreathTreeMixed WreathTowerMixedQuotient WreathHomBridge
local instance (n : ℕ) : Fintype (A n) := Fintype.ofFinite _

/- English: Over a characteristic-zero field the precise full subgroup
averages in the English proof, including their stabilizer multiplicities,
form a basis of the actual mixed tensor-product Hom space. -/
set_option maxHeartbeats 2000000 in
def averageBasis (k : Type*) [Field k] [CharZero k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :
    Module.Basis (MixedLabels m n p q) k (Hom k m n p q hpm hpn hqm hqn) :=
  actualFullAverageBasis (towerInclusion hpm) (towerInclusion hpn)
    (towerInclusion hqm) (towerInclusion hqn)
    (mixedQuotientEquiv m n p q hpm hpn hqm hqn)
    (mixedRepresentative m n p q hpm hpn hqm hqn)

/- English: The basis map indexed by (d,r), evaluated at 1 tensor 1, is
exactly the vector sum_h [hr,dh^-1]. Tensor-bimodule linearity then gives the
English formula f(g tensor k)=sum_h ghr tensor dh^-1k on every pure tensor. -/
set_option maxHeartbeats 2000000 in
theorem averageBasis_generator (k : Type*) [Field k] [CharZero k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) (l : MixedLabels m n p q) :
    tensorEquiv k (indBiset (towerInclusion hqm)) (resBiset (towerInclusion hqn))
      ((averageBasis k m n p q hpm hpn hqm hqn l).val
        (tensorPure k (indBiset (towerInclusion hpm)) (resBiset (towerInclusion hpn))
          (Finsupp.single (1 : A m) 1) (Finsupp.single (1 : A n) 1))) =
    MixedAverageBasis.fullAverage (towerInclusion hpm) (towerInclusion hpn)
      (towerInclusion hqm) (towerInclusion hqn) k
      (mixedRepresentative m n p q hpm hpn hqm hqn l) :=
  actualFullAverageBasis_generator (towerInclusion hpm) (towerInclusion hpn)
    (towerInclusion hqm) (towerInclusion hqn)
    (mixedQuotientEquiv m n p q hpm hpn hqm hqn)
    (mixedRepresentative m n p q hpm hpn hqm hqn)
    (mixedRepresentative_spec m n p q hpm hpn hqm hqn) l
/- English: The prescribed basis maps have exactly the displayed English
formula on every pure tensor, with no omitted stabilizer factor. -/
set_option maxHeartbeats 2000000 in
theorem averageBasis_pure (k : Type*) [Field k] [CharZero k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n)
    (l : MixedLabels m n p q) (g : A m) (h : A n) :
    tensorEquiv k (indBiset (towerInclusion hqm)) (resBiset (towerInclusion hqn))
      ((averageBasis k m n p q hpm hpn hqm hqn l).val
        (tensorPure k (indBiset (towerInclusion hpm)) (resBiset (towerInclusion hpn))
          (Finsupp.single g 1) (Finsupp.single h 1))) =
      ∑ a : A p, Finsupp.single
        (MixedBalancedQuotient.pair (towerInclusion hqm) (towerInclusion hqn)
          (g*towerInclusion hpm a*(mixedRepresentative m n p q hpm hpn hqm hqn l).1,
            (mixedRepresentative m n p q hpm hpn hqm hqn l).2*(towerInclusion hpn a)⁻¹*h)) 1 :=
  actualFullAverageBasis_pure (towerInclusion hpm) (towerInclusion hpn)
    (towerInclusion hqm) (towerInclusion hqn)
    (mixedQuotientEquiv m n p q hpm hpn hqm hqn)
    (mixedRepresentative m n p q hpm hpn hqm hqn)
    (mixedRepresentative_spec m n p q hpm hpn hqm hqn) l g h
end WreathMixedHom

/- English: Complete prescribed full-average basis and its exact formula on
all pure tensors, for every permitted quadruple of tower levels. -/
set_option maxHeartbeats 2000000 in
theorem WreathMixedHomAverageBasis (k : Type*) [Field k] [CharZero k] (m n p q : ℕ)
    (hpm : p≤m) (hpn : p≤n) (hqm : q≤m) (hqn : q≤n) :
    letI : Fintype (WreathTreeMixed.A p) := Fintype.ofFinite _
    ∃ b : Module.Basis (WreathTreeMixed.MixedLabels m n p q) k
        (WreathMixedHom.Hom k m n p q hpm hpn hqm hqn),
      ∀ l (g : WreathTreeMixed.A m) (h : WreathTreeMixed.A n),
        WreathHomBridge.tensorEquiv k
          (WreathTreeMixed.indBiset (WreathTreeMixed.towerInclusion hqm))
          (WreathTreeMixed.resBiset (WreathTreeMixed.towerInclusion hqn))
          ((b l).val (WreathHomBridge.tensorPure k
            (WreathTreeMixed.indBiset (WreathTreeMixed.towerInclusion hpm))
            (WreathTreeMixed.resBiset (WreathTreeMixed.towerInclusion hpn))
            (Finsupp.single g 1) (Finsupp.single h 1))) =
        ∑ a : WreathTreeMixed.A p, Finsupp.single
          (MixedBalancedQuotient.pair (WreathTreeMixed.towerInclusion hqm)
            (WreathTreeMixed.towerInclusion hqn)
            (g*WreathTreeMixed.towerInclusion hpm a*
              (WreathTowerMixedQuotient.mixedRepresentative m n p q hpm hpn hqm hqn l).1,
              (WreathTowerMixedQuotient.mixedRepresentative m n p q hpm hpn hqm hqn l).2*
                (WreathTreeMixed.towerInclusion hpn a)⁻¹*h)) 1 := by
  letI : Fintype (WreathTreeMixed.A p) := Fintype.ofFinite _
  exact ⟨WreathMixedHom.averageBasis k m n p q hpm hpn hqm hqn,
    WreathMixedHom.averageBasis_pure k m n p q hpm hpn hqm hqn⟩

end
end

/- SOURCE WreathProofs.MixedAverageInvariant; origin=root; SHA256 0f5e33cba43d0242c0bf731d90f8be43b5f0f6f610be553ea509e875bb930ec3
   Exact original source: /home/lazyinspirit/Projects/open-math-agents/.oma/wreath-exploration/lean/WreathProofs/MixedAverageInvariant.lean
   Source-attributed declarations; checker-syntax changes are recorded in sanitization.json. -/
section

noncomputable section
namespace MixedAverageBasis
open MackeyDiagrams WreathHomBridge MixedBalancedQuotient
universe u v
variable {P Q G H : Type u} [Group P] [Group Q] [Group G] [Group H]
variable (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
variable (R : Type v) [CommRing R] [Fintype P] [Finite (target qG qH).carrier]

/- English: The full subgroup average depends only on the mixed orbit, so
changing any representative within its prescribed orbit leaves its basis map unchanged. -/
set_option maxHeartbeats 2000000 in
theorem fullAverage_of_related {x y : G × H}
    (h : (MixedOrbitSlice.relation pG pH qG qH).r x y) :
    fullAverage pG pH qG qH R x=fullAverage pG pH qG qH R y := by
  obtain ⟨p,hp⟩ := (pair_orbit_iff pG pH qG qH x y).mpr h
  unfold fullAverage
  rw [← hp]
  simp only [←(target qG qH).mul_act,Prod.mk_mul_mk,←map_mul]
  exact (Equiv.sum_comp (Equiv.mulRight p)
    (fun a : P => Finsupp.single ((target qG qH).act (pG a,pH a) (pair qG qH x)) (1:R))).symm
end MixedAverageBasis

universe uMixed vMixed
/- English: Full averaging is invariant under the actual mixed orbit relation. -/
set_option maxHeartbeats 2000000 in
theorem MixedAverageInvariant {P Q G H : Type uMixed} [Group P] [Group Q] [Group G] [Group H]
    (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
    (R : Type vMixed) [CommRing R] [Fintype P] [Finite (MixedBalancedQuotient.target qG qH).carrier]
    (x y : G × H) (h : (MixedOrbitSlice.relation pG pH qG qH).r x y) :
    MixedAverageBasis.fullAverage pG pH qG qH R x=MixedAverageBasis.fullAverage pG pH qG qH R y :=
  MixedAverageBasis.fullAverage_of_related pG pH qG qH R h

end
end

/- Full endpoint axiom audits. -/

namespace WreathHomBridge
open MackeyDiagrams WreathTreeMixed MixedBalancedQuotient
universe uSplit vSplit
set_option maxHeartbeats 2000000 in
lemma exterior_pair_formula {Q G H : Type uSplit} [Group Q] [Group G] [Group H]
    (qG : Q →* G) (qH : Q →* H) (g : G) (h : H) (x : G×H) :
    (target qG qH).act (g,h) (pair qG qH x)=pair qG qH (g*x.1,x.2*h⁻¹) := by
  change Quotient.mk (Biset.balance (indBiset qG) (resBiset qH))
    ((indBiset qG).act (g,1) x.1,(resBiset qH).act (1,h) x.2)=_
  congr 1
  ext <;> simp [indBiset,resBiset]

/- The prescribed full-average basis has the required formula directly on
every balanced pair, without transporting the basis through a second module. -/
set_option maxHeartbeats 2000000 in
lemma fullAverageBasis_pair_formula {P Q G H : Type uSplit}
    [Group P] [Group Q] [Group G] [Group H]
    (pG : P →* G) (pH : P →* H) (qG : Q →* G) (qH : Q →* H)
    {k : Type vSplit} [Field k] [CharZero k]
    [Fintype P] [Finite (target qG qH).carrier]
    {L : Type*} (e : L ≃ Quotient (MixedOrbitSlice.relation pG pH qG qH))
    (rep : L → G×H) (hrep : ∀ l,Quotient.mk _ (rep l)=e l)
    (l : L) (g : G) (h : H) :
    (MixedAverageBasis.fullAverageBasis pG pH qG qH (k:=k) e rep l).val
      (Finsupp.single (pair pG pH (g,h)) 1)=
      ∑ p:P,Finsupp.single (pair qG qH (g*pG p*(rep l).1,(rep l).2*(pH p)⁻¹*h)) 1 := by
  let f := MixedAverageBasis.fullAverageBasis pG pH qG qH (k:=k) e rep l
  have hp : (spanSource pG pH).act (g,h⁻¹) (spanPoint pG pH)=pair pG pH (g,h) := by
    change (target pG pH).act (g,h⁻¹) (pair pG pH (1,1))=_
    rw [exterior_pair_formula]
    simp
  have hf := f.property (g,h⁻¹) (Finsupp.single (spanPoint pG pH) 1)
  rw [Biset.actLinear_single,hp] at hf
  change f.val (Finsupp.single (pair pG pH (g,h)) 1)=_
  rw [hf]
  change (target qG qH).actLinear k (g,h⁻¹)
    ((MixedAverageBasis.fullAverageBasis pG pH qG qH (k:=k) e rep l).val
      (Finsupp.single (spanPoint pG pH) 1))=_
  rw [MixedAverageBasis.fullAverageBasis_generator pG pH qG qH e rep hrep l]
  simp only [MixedAverageBasis.fullAverage,map_sum,Biset.actLinear_single,
    MixedBalancedQuotient.act_pair,exterior_pair_formula]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simp [mul_assoc]
end WreathHomBridge

/- Local companion proof of the exact candidate statement type. The imported
statement is a preparation copy; this does not assert reviewed upstream registration. -/
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_07776.main := by
  intro m n p q hpm hpn hqm hqn hne
  letI : Fintype (WreathTreeMixed.A p) := Fintype.ofFinite _
  let b := MixedAverageBasis.fullAverageBasis
    (WreathTreeMixed.towerInclusion hpm) (WreathTreeMixed.towerInclusion hpn)
    (WreathTreeMixed.towerInclusion hqm) (WreathTreeMixed.towerInclusion hqn) (k:=ℂ)
    (WreathTowerMixedQuotient.mixedQuotientEquiv m n p q hpm hpn hqm hqn)
    (WreathTowerMixedQuotient.mixedRepresentative m n p q hpm hpn hqm hqn)
  refine ⟨⟨b,?_⟩,?_⟩
  · intro l g h
    exact WreathHomBridge.fullAverageBasis_pair_formula
      (WreathTreeMixed.towerInclusion hpm) (WreathTreeMixed.towerInclusion hpn)
      (WreathTreeMixed.towerInclusion hqm) (WreathTreeMixed.towerInclusion hqn)
      (WreathTowerMixedQuotient.mixedQuotientEquiv m n p q hpm hpn hqm hqn)
      (WreathTowerMixedQuotient.mixedRepresentative m n p q hpm hpn hqm hqn)
      (WreathTowerMixedQuotient.mixedRepresentative_spec m n p q hpm hpn hqm hqn) l g h
  · exact (Module.finrank_eq_nat_card_basis b).trans
      (WreathTreeMixed.mixedLabels_card_closed m n p q hpm hpn hqm hqn)
