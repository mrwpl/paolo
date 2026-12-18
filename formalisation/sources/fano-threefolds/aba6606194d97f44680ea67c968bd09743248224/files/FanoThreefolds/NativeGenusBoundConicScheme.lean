import FanoThreefolds.NativeGenusBoundConicStandard
import FanoThreefolds.NativeGenusBoundConicQuadric
import FanoThreefolds.NativeGenusBoundMovingConic
import FanoThreefolds.NativeGenusBoundPolarSheaf

/-! The moving marking conic is the actual base scheme of projection
from its plane. Both its embedding and its polarization are retained. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic markingConic_integral)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n : ℕ} {Y T : Scheme.{u}}

theorem equations_factor [IsIntegral Y] [IsIntegral T]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion g]
    (h : ∀ d : ℕ, ∀ F : polyGrading k n d, PanelG.RegularCut.equationIdeal F ≤ j.ker →
      PanelG.RegularCut.equationIdeal F ≤ g.ker) : j.ker ≤ g.ker := by
  have hη : g (genericPoint T) ∈ j.ker.support := by
    apply j.range_subset_ker_support
    apply in_image_of_prime_le j
    intro G hG
    rw [← sum_homogeneousComponent G]
    apply Ideal.sum_mem
    intro d _
    let F : polyGrading k n d := ⟨homogeneousComponent d G,homogeneousComponent_mem d G⟩
    have hf : F.val ∈ (j (genericPoint Y)).asHomogeneousIdeal :=
      homogeneousComponent_mem_of_mem (j (genericPoint Y)).asHomogeneousIdeal.isHomogeneous hG d
    let P (e : ℕ) : Prop := ∀ H : polyGrading k n e,
      PanelG.RegularCut.equationIdeal H ≤ g.ker → ∀ x : T, H.val ∈ (g x).asHomogeneousIdeal
    have mem : P d := Eq.mp (congrArg P (Nat.mul_one d))
      (show P (d * 1) from mem_imagePrime_of_equation g d)
    exact mem F (h d F (equation_of_generic j d F hf)) (genericPoint T)
  have support : Set.range g ⊆ (j.ker.support : Set (AlgebraicGeometry.Proj (polyGrading k n))) := by
    rintro _ ⟨y,rfl⟩
    exact ((genericPoint_specializes y).map g.continuous).mem_closed j.ker.support.isClosed hη
  refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    (Closeds.closure_le.mpr support)).trans ?_
  simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
    (Scheme.IdealSheafData.map_vanishingIdeal g (⊤ : Closeds T)).symm.le

private theorem pullback_plane {P : Scheme.{u}} (j : Y ⟶ P) [IsClosedImmersion j]
    (e : T ⟶ P) [IsClosedImmersion e] (I : T.IdealSheafData) (h : j.ker.comap e = I) :
    ∃ f : I.subscheme ⟶ Y, IsClosedImmersion f ∧ f ≫ j = I.subschemeι ≫ e ∧
      f.ker = e.ker.comap j := by
  let g := I.subschemeι ≫ e
  have eq : g.ker = j.ker ⊔ e.ker := by
    change (I.subschemeι ≫ e).ker = _
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι]
    exact (congrArg (fun J => J.map e) h.symm).trans
      (Stacks.IdealSheaf.map_comap_of_isClosedImmersion e j.ker)
  have sub : j.ker ≤ g.ker := le_sup_left.trans eq.ge
  let f := IsClosedImmersion.lift j g sub
  have fac : f ≫ j = g := IsClosedImmersion.lift_fac j g sub
  letI : IsClosedImmersion (f ≫ j) := fac.symm ▸ (inferInstance : IsClosedImmersion g)
  refine ⟨f,IsClosedImmersion.of_comp_isClosedImmersion f j,fac,?_⟩
  have eqn : f.ker.map j = (e.ker.comap j).map j := by
    rw [← Scheme.Hom.ker_comp,fac,eq,Stacks.IdealSheaf.map_comap_of_isClosedImmersion,sup_comm]
  simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using
    congrArg (fun J => J.comap j) eqn

theorem plane_section [IsIntegral Y] [CharZero k]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (x y z : Fin (n+1) → k) (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (onY : LiesOn (equations j) x y z)
    (F : polyGrading k n 2) (each : PanelG.RegularCut.equationIdeal F ≤ j.ker)
    (hit : aeval x F.val = 0) (nz : aeval y F.val ≠ 0) :
    ∃ f : (standard k).subscheme ⟶ Y, IsClosedImmersion f ∧
      f ≫ j = (standard k).subschemeι ≫ embedding (planeRows x y z) span ∧
      ∃ (r : ℕ) (L : Fin r → One k n), LinearIndependent k L ∧ f.ker = hyperplaneSystem j L := by
  let e := embedding (planeRows x y z) span
  let I := standard k
  letI : IsIntegral I.subscheme := markingConic_integral k
  have sub : j.ker ≤ (I.subschemeι ≫ e).ker := by
    apply equations_factor
    exact fun _ G van => standard_image_vanishing x y z span G (onY G.val (equation_mem j G van))
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι] at sub
  have cut : (PanelG.RegularCut.equationIdeal F).comap e = I :=
    selected_plane_cut x y z F span hit (onY F.val (equation_mem j F each)) nz
  have pull : j.ker.comap e = I := le_antisymm
    (Scheme.IdealSheafData.le_map_iff_comap_le.mp sub)
    (cut.ge.trans (Scheme.IdealSheafData.comap_mono e each))
  obtain ⟨f,closed,fac,ker⟩ := pullback_plane j e I pull
  obtain ⟨r,L,ind,row⟩ := plane_equations (planeRows x y z) span
  refine ⟨f,closed,fac,r,L,ind,?_⟩
  have row' : e.ker = ⨆ i, PanelG.RegularCut.equationIdeal (L i) := row
  rw [ker,row',(Scheme.IdealSheafData.map_gc j).l_iSup] <;> rfl

theorem plane_polarization (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (s : Y ⟶ Spec (.of k)) (overk : j ≫ projToSpecCoeff k n = s)
    (b : Fin (n+1) → One k 2) (span : Submodule.span k (Set.range b) = ⊤)
    (f : (standard k).subscheme ⟶ Y)
    (fac : f ≫ j = (standard k).subschemeι ≫ embedding b span) :
    f ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2 ∧
    Nonempty ((Scheme.Modules.pullback f).obj (PanelG.RegularCut.cutTwist j 1) ≅
      PanelG.RegularCut.cutTwist (standard k).subschemeι 1) := by
  constructor
  · rw [← overk,← Category.assoc,fac,Category.assoc,embedding_over]
  · let T := twistingSheaf (polyGrading k n) (1 : ℤ)
    exact ⟨(Scheme.Modules.pullbackComp f j).app T ≪≫
      (Scheme.Modules.pullbackCongr fac).app T ≪≫
      ((Scheme.Modules.pullbackComp (standard k).subschemeι (embedding b span)).app T).symm ≪≫
      (Scheme.Modules.pullback (standard k).subschemeι).mapIso (twistIso b span 1)⟩

set_option maxHeartbeats 650000 in
/-- At volume at least eighteen one obtains a closed immersion of
the fixed smooth conic in the supplied threefold. Its ideal is generated
by linear forms and it retains the universal marked lifting property. -/
theorem moving_plane [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+7)) :
    letI := chartAlgebra j a
    ∃ (ρ : chart j a →ₐ[k] k) (x y z : Fin (n+7) → k)
      (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
      (f : (standard k).subscheme ⟶ Y),
      x a = 1 ∧ (∀ t, ρ (coordRatio j a t) = x t) ∧
      LiesOn (equations j) x y z ∧ Moves (equations j) (coordRatio j a) ρ y z ∧
      IsClosedImmersion f ∧
      f ≫ j = (standard k).subschemeι ≫ embedding (planeRows x y z) span ∧
      ∃ (r : ℕ) (L : Fin r → One k (n+6)), LinearIndependent k L ∧
        f.ker = hyperplaneSystem j L := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI := chartAlgebra j a
  obtain ⟨ρ,x,y,z,p,_,F,xa,acts,_,_,_,rep,_,each,avoid,⟨i,l,nz⟩,onY,moves⟩ :=
    moving_conic s dim v large j comp a
  have hit (t) : aeval x (F t).val = 0 :=
    (rep 2 (F t)).mpr (mem_imagePrime_of_equation j 2 (F t) (each t)
      (p (genericPoint (Spec (.of k)))))
  have along (t) : aeval (binary x y z) (F t).val = 0 := onY _ (equation_mem j (F t) (each t))
  have avoid' : ∀ b : Fin (n+7) → k, b a = 0 → (∀ t, aeval b (F t).val = 0) →
      (∀ t, directional x b (F t).val = 0) → b = 0 := by
    simpa only [Algebra.algebraMap_self_apply] using avoid k
  obtain ⟨t,good⟩ := nonzero_restriction x y z a i l xa nz F hit along avoid'
  have span := planeRows_span a i l x y z xa nz
  obtain ⟨f,closed,fac,ker⟩ := plane_section j x y z span onY (F t) (each t) (hit t) good
  exact ⟨ρ,x,y,z,span,f,xa,acts,onY,moves,closed,fac,ker⟩

end FanoThreefolds.PanelE.GenusBound.Conic
