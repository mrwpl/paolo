import DelPezzo.MinimalReductionProposal
import DelPezzo.ContractionIntersections
import MMP.AlgebraicGeometry.Intersection.Nef

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo
namespace CastelnuovoSurface

variable {k : Type u} [Field k] (A : CastelnuovoSurface k)

/-- The native degree-two canonical-divisor predicate on this smooth surface. -/
abbrev IsCanonical (K : Divisor A.X) : Prop :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  K.IsCanonicalDivisor A.s 2

/-- Nefness tested on every closed integral curve over the ground field. -/
abbrev Nef (D : Divisor A.X) : Prop :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  D.IsNef k A.s

/-- Integer degree of the invertible sheaf of D on the actual integral prime curve. -/
noncomputable def primeDegree (D : Divisor A.X) (P : MMP.Mori.PrimeDivisor A.X) : ℤ :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k A.s) A.surface.2.2 P
  D.degreeOn k A.s P.idealSheaf.subschemeι hP.2.le
    (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D)

/-- Intersection of the two genuine divisorial sheaves on the surface. -/
noncomputable def divisorPair (D F : Divisor A.X) : ℤ :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm F).isInvertibleModule_divisorialSheaf
  surfacePair A.s A.surface.2.2.le D.divisorialSheaf F.divisorialSheaf

/-- Actual sections over the whole surface with scalars restricted along its structure map. -/
noncomputable def divisorSections (D : Divisor A.X) : ModuleCat.{u} k :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ A.s.appTop).hom).obj
    ((SheafOfModules.evaluation A.X.ringCatSheaf (Opposite.op (⊤ : A.X.Opens))).obj D.divisorialSheaf)

/-- Conventional coherent Euler characteristic of the divisorial sheaf of D. -/
noncomputable def divisorEuler (D : Divisor A.X) : ℤ :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible A.X D.divisorialSheaf
  eulerCharacteristic k A.s D.divisorialSheaf

end CastelnuovoSurface

/-- Non-nefness for every canonical representative on a surface with q = P₂ = 0. -/
def CanonicalNonNefStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
    (K : Divisor A.X), A.IsCanonical K → ¬ A.Nef K

/-- On the minimal surface the same prime has negative canonical degree and nonnegative square. -/
def MinimalCanonicalNegativeCurveStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k),
    A.IsMinimal → ∀ (K : Divisor A.X), A.IsCanonical K → ∃ C : MMP.Mori.PrimeDivisor A.X,
      A.primeDegree K C < 0 ∧ 0 ≤ A.primeDegree (Finsupp.single C 1) C

/-- Both degree conditions and the section bound on the same integral prime. -/
def MinimalCanonicalNegativeSectionsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k),
    A.IsMinimal → ∀ (K : Divisor A.X), A.IsCanonical K → ∃ C : MMP.Mori.PrimeDivisor A.X,
      A.primeDegree K C < 0 ∧ 0 ≤ A.primeDegree (Finsupp.single C 1) C ∧
      FiniteDimensional k (A.divisorSections (Finsupp.single C 1)) ∧
      2 ≤ Module.finrank k (A.divisorSections (Finsupp.single C 1))

/-- One terminal surface over k works for every canonical representative on it. -/
def CanonicalNegativeModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k),
    ∃ B : CastelnuovoSurface k, Relation.ReflTransGen CastelnuovoSurface.PointStep A B ∧
      Scheme.BirationalOver A.s B.s ∧ B.IsMinimal ∧
      ∀ (K : Divisor B.X), B.IsCanonical K → ∃ C : MMP.Mori.PrimeDivisor B.X,
        B.primeDegree K C < 0 ∧ 0 ≤ B.primeDegree (Finsupp.single C 1) C ∧
        FiniteDimensional k (B.divisorSections (Finsupp.single C 1)) ∧
        2 ≤ Module.finrank k (B.divisorSections (Finsupp.single C 1))

end DelPezzo
