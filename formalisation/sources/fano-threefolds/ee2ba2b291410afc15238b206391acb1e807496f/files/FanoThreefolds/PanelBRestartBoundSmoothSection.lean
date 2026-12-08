import FanoThreefolds.PanelBPrimitiveLinearSystem
import FanoThreefolds.GenerationMembers
import MMP.AlgebraicGeometry.Bertini.ReducedGeneralMember
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniRationalMember
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinateSquare
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistSectionTransport
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
import StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import Mathlib.LinearAlgebra.Dual.Lemmas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
open MMP.Threefold.Bridges (systemSection systemFamily)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  FanoThreefolds.PanelB.recognitionFixedMonoidal globalSectionsModule

/-- Impose the single hyperplane avoidance that ensures smooth Bertini supplies
a nonzero section of the given sheaf, even for a redundant generating system. -/
private theorem smooth_nonzero_section_of_immersive_family
    (B : Stacks.Bertini.FamilyDivisors.{u,u}) [Infinite B.k] [Smooth B.toBase]
    (x : B.X) (gen : B.Generates)
    (immersive : ∀ (m : ℕ) (b : Module.Basis (Fin (m + 1)) B.k B.V),
      B.IsImmersive b (B.generatesBy_basis gen b)) :
    ∃ v : B.V, B.sectionOf v ≠ 0 ∧
      Smooth ((Stacks.Divisors.zeroScheme B.X B.L (B.sectionOf v)).subschemeι ≫ B.toBase) := by
  classical
  obtain ⟨v₀,hv₀⟩ := exists_mem_nvCover_of_generatesStalks B.sectionOf gen x
  rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hv₀
  have nz : B.ψ v₀ ≠ 0 := by
    intro eq
    apply hv₀
    rw [show B.sectionOf v₀ = 0 from eq, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨χ,hχ⟩ := Module.Projective.exists_dual_ne_zero B.k nz
  let ℓ : B.V →ₗ[B.k] B.k := χ.comp B.ψ
  have hn : ℓ ≠ 0 := fun eq => hχ (LinearMap.congr_fun eq v₀)
  obtain ⟨v,sm,avoid⟩ := B.exists_smooth_zeroScheme_sectionOf gen immersive
    (fun _ : Unit => ℓ) (fun _ => hn)
  refine ⟨v, ?_, sm⟩
  intro vanish
  apply avoid ()
  exact (congrArg χ (show B.ψ v = 0 from vanish)).trans (map_zero χ)

/-- Basis change is done on an abstract family before specializing to the embedded coordinates. -/
private theorem smooth_nonzero_section_of_immersive_basis
    (B : Stacks.Bertini.FamilyDivisors.{u,u}) [Infinite B.k] [Smooth B.toBase]
    (x : B.X) {n : ℕ} (b : Module.Basis (Fin (n + 1)) B.k B.V)
    (hb : B.GeneratesBy b) (imm : B.IsImmersive b hb) :
    ∃ w : Γ(B.L, ⊤), w ≠ 0 ∧ Smooth ((zeroScheme B.X B.L w).subschemeι ≫ B.toBase) := by
  let gen := (B.generates_iff_generatesBy_basis b).mpr hb
  have independent (m : ℕ) (b' : Module.Basis (Fin (m + 1)) B.k B.V) :
      B.IsImmersive b' (B.generatesBy_basis gen b') :=
    (B.isImmersive_congr_basis' b b' hb (B.generatesBy_basis gen b')).mp imm
  obtain ⟨v,hv,sm⟩ := smooth_nonzero_section_of_immersive_family B x gen independent
  exact ⟨B.sectionOf v,hv,sm⟩

set_option maxHeartbeats 600000 in
/-- The coordinates of the supplied closed immersion give an immersive basis for its actual polarization. -/
private theorem polarized_immersion_coordinates {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (triangle : j ≫ projToSpecCoeff k n = X ↘ Spec (.of k))
    (pol : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅ H) :
    ∃ a : Fin (n + 1) → Γ(H, ⊤),
      let B := systemFamily (k := k) a
      let b := Pi.basisFun k (Fin (n + 1))
      ∃ hb : B.GeneratesBy b, B.IsImmersive b hb := by
  classical
  let s := X ↘ Spec (.of k)
  let S := Spec (.of k)
  let m := (polynomialComparison k n).iso
  let g := j ≫ m.inv
  let M := projectiveSpaceTwistingSheaf n S
  let T := pullbackTuple g (universalTupleOver n S)
  let e₀ : (Scheme.Modules.pullback m.inv).obj M ≅ twistingSheaf (polyGrading k n) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k n)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k n 1
  let e : (Scheme.Modules.pullback g).obj M ≅ H :=
    (Scheme.Modules.pullbackComp j m.inv).symm.app _ ≪≫ (Scheme.Modules.pullback j).mapIso e₀ ≪≫ pol
  let a (i : Fin (n + 1)) : Γ(H, ⊤) := e.hom.app ⊤ (T.coord i)
  letI : Stacks.Ample.IsInvertibleModule X T.bundle := T.isInvertible
  have gen : GeneratesStalks a :=
    Stacks.ProductFamilyTwist.generatesStalks_congr (show T.bundle ≅ H from e) T.generates
  let B := systemFamily (k := k) a
  let b := Pi.basisFun k (Fin (n + 1))
  have coord (i : Fin (n + 1)) : B.sectionOf (b i) = a i := by
    change systemSection (k := k) a (Pi.basisFun k (Fin (n + 1)) i) = a i
    simp [Pi.basisFun_apply,systemSection,Fintype.linearCombination_apply_single]
  have hb : B.GeneratesBy b := by
    change GeneratesStalks (fun i => B.sectionOf (b i))
    rw [funext coord]
    exact gen
  have hg : g ≫ pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) = s := by
    rw [← Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k n]
    simpa [g,m] using triangle
  have fac : g = toProjectiveSpaceOver (fun i => B.sectionOf (b i)) hb s :=
    (eq_toProjectiveSpaceOver_iff _ hb s g).mpr ⟨hg,e,fun i => (coord i).symm⟩
  have imm : B.IsImmersive b hb :=
    (B.isImmersive_iff_isImmersion_toProjectiveSpaceOver b hb).mpr (by
      change IsImmersion (toProjectiveSpaceOver (fun i => B.sectionOf (b i)) hb s)
      rw [← fac]
      exact inferInstanceAs (IsImmersion (j ≫ m.inv)))
  exact ⟨a,hb,imm⟩

/-- Smooth Bertini in the original polarization of a supplied polynomial
projective embedding. Linear normality of the embedding is unnecessary. -/
theorem smooth_section_of_polarized_closedImmersion {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s] [Nonempty X]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (triangle : j ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅ H) :
    ∃ w : Γ(H, ⊤), w ≠ 0 ∧ Smooth ((zeroScheme X H w).subschemeι ≫ s) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  obtain ⟨a,hb,imm⟩ := polarized_immersion_coordinates H j triangle pol
  let B := systemFamily (k := k) a
  let b := Pi.basisFun k (Fin (n + 1))
  letI : Infinite B.k := inferInstanceAs (Infinite k)
  letI : Smooth B.toBase := inferInstanceAs (Smooth s)
  exact smooth_nonzero_section_of_immersive_basis B
    (Classical.choice (inferInstance : Nonempty X)) b hb imm

/-- Bertini on the actual complete embedding gives a smooth integral member
of the supplied polarization over the original field. -/
theorem primitive_smooth_hyperplane {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (large : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧ IsRegularSection X.sheaf.obj X.ringCatSheaf.2 t ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      Smooth (D.subschemeι ≫ s) ∧ IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 := by
  classical
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  obtain ⟨j,hj,tr,⟨e⟩,_⟩ := primitive_completeEmbedding_of_three_le s hd H ample sq gen large
  letI : IsClosedImmersion j := hj
  obtain ⟨w,hw,sm⟩ := smooth_section_of_polarized_closedImmersion s H j tr e
  let t := Stacks.Divisors.sectionsOfTop H w
  have ev : t.eval (op ⊤) = w := Stacks.Divisors.sectionsOfTop_eval_top H w
  have reg := isRegularSection_of_eval_top_ne_zero H t (ev.trans_ne hw)
  let D := zeroScheme X H (t.eval (op ⊤))
  letI hsm : Smooth (D.subschemeι ≫ s) := by
    change Smooth ((zeroScheme X H (t.eval (op ⊤))).subschemeι ≫ s)
    rw [ev]
    exact sm
  letI : ConnectedSpace D.subscheme := generationMemberConnected s hd H ample sq t reg
  have integral : IsIntegral D.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (D.subschemeι ≫ s)
  letI eff : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  exact ⟨t,ev.trans_ne hw,reg,hsm,integral,
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D eff (d := 2) hd⟩

end FanoThreefolds.PanelB.DegreeBound
