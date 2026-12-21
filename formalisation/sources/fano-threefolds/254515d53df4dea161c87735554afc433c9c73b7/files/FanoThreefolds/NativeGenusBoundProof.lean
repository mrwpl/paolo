import FanoThreefolds.NativeGenusBoundImageIndex
import FanoThreefolds.NativeGenusBoundImageLine
import FanoThreefolds.NativeGenusBoundContractedDegree

/-! A line on a regular hyperplane section gives a line on the
polarized image. Its product estimate contradicts the equality
forced by the two successive hyperplane cuts. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (degreeOn)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound
namespace Ratio
open Flag

attribute [local instance] recognitionDivisorInvertible
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance imageContradictionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C S X : Scheme.{u}} {m : ℕ}

private theorem ambient_line (s : X ⟶ Spec (.of k)) [IsProper s]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X L)
    (f : S ⟶ X) [IsClosedImmersion f] (i : C ⟶ S) [IsClosedImmersion i]
    [IsIntegral C] [IsProper (i ≫ f ≫ s)] (d : topologicalKrullDim C = 1)
    (deg : letI := isInvertible_pullbackObj f L
           degreeOn k (f ≫ s) i d.le ((Scheme.Modules.pullback f).obj L) = 1) :
    ∃ (D : X.IdealSheafData) (_ : IsIntegral D.subscheme)
      (dd : topologicalKrullDim D.subscheme = 1), degreeOn k s D.subschemeι dd.le L = 1 := by
  let φ := i ≫ f
  letI : IsClosedImmersion φ := inferInstanceAs (IsClosedImmersion (i ≫ f))
  letI : IsProper (φ ≫ s) := by
    dsimp only [φ]
    rw [Category.assoc]
    exact inferInstanceAs (IsProper (i ≫ f ≫ s))
  have nc : ¬ ∃ x : X, Set.range φ = {x} := by
    rintro ⟨x,hx⟩
    have same (c : C) : φ c = x := by
      have mem : φ c ∈ Set.range φ := ⟨c,rfl⟩
      rwa [hx,Set.mem_singleton_iff] at mem
    letI : Subsingleton C := ⟨fun a b =>
      φ.isClosedEmbedding.injective ((same a).trans (same b).symm)⟩
    have dz : topologicalKrullDim C = 0 := topologicalKrullDim_eq_zero_of_subsingleton
    exact (by decide : (1 : WithBot ℕ∞) ≠ 0) (d.symm.trans dz)
  have emb : IsClosedImmersion (φ ∣_ (⊤ : X.Opens)) := inferInstance
  have meet : ∃ c : C, φ c ∈ (⊤ : X.Opens) := ⟨genericPoint C,trivial⟩
  obtain ⟨int,_,_,dd,eq⟩ := Point.degree_image_eq s φ d nc ⊤ emb meet L amp
  have one : degreeOn k s φ d.le L = 1 :=
    (MMP.Mori.degreeOn_pullback_eq_degreeOn_comp (f ≫ s) s f i rfl d.le L).symm.trans deg
  exact ⟨φ.ker,int,dd,eq.trans one⟩

variable [IsAlgClosed k] [CharZero k]

private theorem incompatible (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (data : ImageData s dx L) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ L ⊗ L))
    (rank : 4 * sections s (pointLineClass L) = sections s ((2 : ℤ) • pointLineClass L) + 5)
    (D : X.IdealSheafData) [IsIntegral D.subscheme] [IsProper (D.subschemeι ≫ s)]
    (dd : topologicalKrullDim D.subscheme = 1) (deg : degreeOn k s D.subschemeι dd.le L = 1) :
    False := by
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  obtain ⟨e⟩ := sq
  have anti : degreeOn k s D.subschemeι dd.le (sheafDual (canonicalBundle s)) = 2 :=
    (residual_degree_tensor_add s D.subschemeι dd.le L L _ e.symm).symm.trans
      ((congrArg₂ (· + ·) deg deg).trans (by decide))
  have improved := data.line D dd deg anti
  omega

set_option maxHeartbeats 450000 in
theorem no_image (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (pol : cutTwist j 1 ≅ L) :
    ¬ ImageData s dx L := by
  intro data
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  obtain ⟨t,reg,vd,sm,dd⟩ := image_member s 1 dx L data.ample j pol
  let D := zeroScheme X L (t.eval (op ⊤))
  obtain ⟨sq,rank⟩ := image_index s dx L data j pol t reg vd sm dd
  obtain ⟨l,one⟩ := data.primitive
  obtain ⟨B,int,d,p,deg⟩ := image_surface_line s dx L data.ample sq l one t reg ⟨vd,sm,dd⟩
  letI : IsIntegral B.subscheme := int
  letI : IsProper (B.subschemeι ≫ D.subschemeι ≫ s) := p
  obtain ⟨J,ij,dj,lj⟩ := ambient_line s L data.ample D.subschemeι B.subschemeι d deg
  letI : IsIntegral J.subscheme := ij
  letI : IsProper (J.subschemeι ≫ s) := properCutProjection s J
  exact incompatible s dx L data sq rank J dj lj

end Ratio

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible

/-- The intrinsic genus bound and the full list of possible genera. -/
theorem genusBoundStatement_proved : GenusBoundStatement.{u} := by
  apply Ratio.genusBound_of_no_image
  intro K _ _ _ X m j _ _ _ dx
  exact Ratio.no_image (j ≫ projToSpecCoeff K m) dx (cutTwist j 1) j (Iso.refl _)

end FanoThreefolds.PanelE.GenusBound
