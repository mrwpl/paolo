import FanoThreefolds.NativeGenusBoundConicChart
import FanoThreefolds.NativeGenusBoundConicParameter

/-! Parametrize the actual embedded integral curve of degree two with
the specified original-field mark as parameter zero. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n : ℕ} {Y T : Scheme.{u}} {J : Type}

def Avoids (a : Fin (n+1)) (x : Fin (n+1) → k) (F : J → polyGrading k n 2) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin (n+1) → K), b a = 0 →
    (∀ i, aeval b (F i).val = 0) →
    (∀ i, directional (fun j => algebraMap k K (x j)) b (F i).val = 0) → b = 0

/-- Degree on the original curve and degree in the composed projective
embedding use the same pullback invertible sheaf and structure map. -/
theorem embedded_degree (s : Y ⟶ Spec (.of k)) [IsProper s]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (comm : j ≫ projToSpecCoeff k n = s) (pol : PanelG.RegularCut.cutTwist j 1 ≅ H)
    (i : T ⟶ Y) [IsClosedImmersion i] (dim : topologicalKrullDim T = 1)
    (deg : degreeOn k s i dim.le H = 2) :
    invertibleCurveDegree k ((i ≫ j) ≫ projToSpecCoeff k n) dim.le
      (PanelG.RegularCut.cutTwist (i ≫ j) 1) = 2 := by
  let L : (AlgebraicGeometry.Proj (polyGrading k n)).Modules := twistingSheaf (polyGrading k n) 1
  let M : T.Modules := PanelG.RegularCut.cutTwist (i ≫ j) 1
  letI : Stacks.Ample.IsInvertibleModule T M := PanelG.RegularCut.cutTwistInvertible _ _
  let N := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule T N := isInvertible_pullbackObj i H
  let e : M ≅ N :=
    ((Scheme.Modules.pullbackComp i j).app L).symm ≪≫ (Scheme.Modules.pullback i).mapIso pol
  have base (p q : T ⟶ Spec (.of k)) [IsProper p] [IsProper q] (eq : p = q) :
      invertibleCurveDegree k p dim.le M = invertibleCurveDegree k q dim.le M := by
    cases eq
    rfl
  exact (base ((i ≫ j) ≫ projToSpecCoeff k n) (i ≫ s) (by rw [Category.assoc,comm])).trans
    ((invertibleCurveDegree_eq_of_iso k (i ≫ s) dim.le e).trans deg)

set_option maxHeartbeats 650000 in
theorem embedded_coordinates [IsAlgClosed k] [IsIntegral T]
    (j : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (dim : topologicalKrullDim T = 1)
    (deg : invertibleCurveDegree k (j ≫ projToSpecCoeff k n) dim.le
      (PanelG.RegularCut.cutTwist j 1) = 2)
    (a : Fin (n+1)) (x : Fin (n+1) → k) (xa : x a = 1) (p : T) (rep : presents k (j p) x)
    (F : J → polyGrading k n 2) (each : ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker)
    (avoid : Avoids a x F) :
    ∃ (i l : Fin (n+1)) (y z : Fin (n+1) → k), minor a i l x y z ≠ 0 ∧
      ∀ (d : ℕ) (G : polyGrading k n d), aeval (binary x y z) G.val = 0 ↔
        PanelG.RegularCut.equationIdeal G ≤ j.ker := by
  letI : Nonempty (subschemeChart j a) := by
    refine ⟨⟨p,?_⟩⟩
    let L : polyGrading k n 1 := ⟨MvPolynomial.X a,isHomogeneous_X k a⟩
    change L.val ∉ (j p).asHomogeneousIdeal
    intro mem
    have bad : aeval x (MvPolynomial.X a : MvPolynomial (Fin (n+1)) k) = 0 :=
      (rep 1 L).mpr mem
    rw [aeval_X,xa] at bad
    exact one_ne_zero bad
  letI := chartAlgebra j a
  let δ (i) := coordRatio j a i - algebraMap k (chart j a) (x i)
  obtain ⟨ρ,acts⟩ := mark_evaluation j a x xa p rep
  have mark (l) : ρ (δ l) = 0 := by simp only [δ,map_sub,acts,ρ.commutes,
    Algebra.algebraMap_self_apply,sub_self]
  have pivot : δ a = 0 := by simp only [δ,normalized_self,xa,map_one,sub_self]
  have varies : ∃ i, δ i ≠ 0 := varying_coordinate j a dim x
  have atx (i) : aeval x (F i).val = 0 :=
    (rep 2 (F i)).mpr (mem_imagePrime_of_equation j 2 (F i) (each i) p)
  have normalizedPoint :
      (fun l => algebraMap k (chart j a) (x l) + δ l) = coordRatio j a := by
    funext l
    dsimp only [δ]
    rw [add_comm,sub_add_cancel]
  have along (i) : aeval (fun l => algebraMap k (chart j a) (x l) + δ l) (F i).val = 0 := by
    rw [normalizedPoint,evaluate_ratios]
    exact (QuadricNet.equationIdeal_le_iff_chart j a (F i)).mp (each i)
  have no : ∀ b : Fin (n+1) → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional x b (F i).val = 0) → b = 0 := by
    simpa only [Algebra.algebraMap_self_apply] using avoid k
  obtain ⟨i,l,u,v,piv,ind,coord⟩ := affine_plane a x δ pivot varies ρ mark
    (chart_rank j a dim deg x xa p rep) F atx along no
  obtain ⟨t,polar⟩ := some_polar a x δ pivot varies F atx along avoid
  obtain ⟨r,s,b,c,w,h,good⟩ :=
    frame a i l x u v δ ρ mark piv ind coord (F t) (atx t) (along t) polar
  obtain ⟨y,z,nz,eqs⟩ := parametrization good xa
  refine ⟨r,s,y,z,nz,fun d G => ?_⟩
  rw [eqs d G,normalizedPoint,evaluate_ratios]
  exact (QuadricNet.equationIdeal_le_iff_chart j a G).symm

end FanoThreefolds.PanelE.GenusBound.Conic
