import FanoThreefolds.PanelEAnticanonical
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
import FanoThreefolds.PanelEImageTarget
import FanoThreefolds.PanelECompleteSystem
import FanoThreefolds.PanelEImageGeometry

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

set_option maxHeartbeats 600000 in
/-- The complete system of a generated primitive anticanonical bundle has degree one
or two onto its actual scheme-theoretic image, including when the image is singular. -/
theorem anticanonicalImageDegreeOfGenerationStatement_proved :
    AnticanonicalImageDegreeOfGenerationStatement.{u} := by
  classical
  refine fun k _ _ _ X s _ _ dx ample rho index generated => ?_
  let A := sheafDual (canonicalBundle s)
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dx
  obtain ⟨m, j, count, hj, triangle, ⟨pol⟩, complete⟩ :=
    anticanonicalFiniteMapOfGenerationStatement_proved k X s dx ample rho index generated
  letI : IsFinite j := hj
  let f := j.toImage
  let i := j.imageι
  let p := projToSpecCoeff k m
  let q := i ≫ p
  let T : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let L : j.image.Modules := (Scheme.Modules.pullback i).obj T
  have fac : f ≫ i = j := j.toImage_imageι
  have hf : f ≫ q = s := (Category.assoc f i p).symm.trans ((congrArg (· ≫ p) fac).trans triangle)
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion j.ker.subschemeι)
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ p))
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI : IsDominant f := inferInstanceAs (IsDominant j.toImage)
  letI : IsFinite (f ≫ i) := by rw [fac]; exact hj
  letI : IsFinite f := IsFinite.of_comp f i
  letI : Surjective f := surjective_of_isIntegralHom_of_isDominant f
  have dy : topologicalKrullDim j.image = 3 := (topologicalKrullDim_eq_of_isFinite_of_isDominant f).symm.trans dx
  let cmp : (Scheme.Modules.pullback (f ≫ i)).obj T ≅ A := (Scheme.Modules.pullbackCongr fac).app T ≪≫ pol
  have onto : Function.Surjective (pullbackSectionTop (f ≫ i) T) := by rw [fac]; exact complete.2
  have bound := anticanonicalImage_degreeOver_le_two q dy i rfl f s dx hf A (Iso.refl A) ample cmp onto
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k m)) T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule j.image L := isInvertible_pullbackObj i T
  have product := anticanonicalImage_degree_product s dx q dy f hf L A
    ((Scheme.Modules.pullbackComp f i).app T ≪≫ cmp) (Iso.refl A) ample
  have positive : 0 < degreeOver f := by
    by_contra! h
    have h0 : degreeOver f = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at product
    have pos := selfIntersectionNumber_pos k s (𝟙 X) 3 dx A ample
    rw [anticanonicalVolume_eq_twice_sections_sub_six s dx A (Iso.refl A) ample] at pos
    omega
  exact ⟨m, j, count, hj, triangle, ⟨pol⟩, complete, inferInstance, inferInstanceAs (IsIntegral j.image),
    f, inferInstance, inferInstance, fac, f.surjective, by omega⟩

end FanoThreefolds.PanelE

section
open AlgebraicGeometry CategoryTheory Opposite


namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A scheme-theoretic base subscheme of the complete anticanonical system has
dimension at most one. This includes arbitrary nonreduced closed immersions. -/
theorem anticanonicalBaseSubscheme_dimension_le_one {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    ∀ (Z : Scheme.{u}) (r : Z ⟶ X) [IsClosedImmersion r],
      (∀ v : Γ(A, ⊤), pullbackGlobalSections r A v = 0) → topologicalKrullDim Z ≤ 1 := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index Z r hr vanishes => ?_
  letI : IsClosedImmersion r := hr
  obtain ⟨t,b,_,_,_,_,_,_,hC,_,_⟩ := exists_anticanonicalRegularPair s dim ample rho index
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  obtain ⟨g,hg⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X A (t.eval (op ⊤)) r).1
    (vanishes (t.eval (op ⊤)))
  change g ≫ i = r at hg
  letI : IsClosedImmersion (g ≫ i) := hg.symm ▸ hr
  letI hgclosed : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  have vb : pullbackGlobalSections (g ≫ i) A b = 0 := by rw [hg]; exact vanishes b
  have vz : pullbackGlobalSections g G (z.eval (op ⊤)) = 0 :=
    (congrArg (fun x => pullbackGlobalSections g G x)
      (Stacks.SheafOfModules.sectionsOfTop_eval_top G (pullbackGlobalSections i A b))).trans
        ((Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff g i A b).1 vb)
  obtain ⟨h,hh⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme D.subscheme G _ g).1 vz
  change h ≫ j = g at hh
  letI : IsClosedImmersion (h ≫ j) := hh.symm ▸ hgclosed
  letI : IsClosedImmersion h := IsClosedImmersion.of_comp_isClosedImmersion h j
  change topologicalKrullDim C.subscheme = 1 at hC
  exact h.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hC.le

end FanoThreefolds.PanelE
end
