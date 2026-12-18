import FanoThreefolds.NativeGenusBoundResolvedMap
import FanoThreefolds.NativeGenusBoundSubsystemMap
import FanoThreefolds.LowGenusTargets
import FanoThreefolds.APIFanoVanishingProof
import MMP.AlgebraicGeometry.Morphisms.FiniteCoverTrace
import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.Leray
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LerayFirstCohomologyExactness
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! Vanishing of irregularity on the image of the subsystem.
The comparison on the source uses the smooth resolution of the
graph. Descent to the normal image uses Stein factorization and trace. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Z W : Scheme.{u}}

section Up

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Stacks.SchemeCohomology.sheafOfModules_abelian
  Stacks.Cohomology.enoughInjectives_sheafOfModules_ringCatSheaf

set_option maxHeartbeats 450000 in
private theorem acyclic_h1 (s : Y ⟶ Spec (.of k)) (b : W ⟶ Y) (unit : IsIso b.c)
    (acyclic : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward b).rightDerived i).obj
      (SheafOfModules.unit W.ringCatSheaf)))
    (h : Subsingleton (cohomologyOverField k s (SheafOfModules.unit Y.ringCatSheaf) 1)) :
    Subsingleton (cohomologyOverField k (b ≫ s) (SheafOfModules.unit W.ringCatSheaf) 1) := by
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let E : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let P := (Scheme.Modules.pushforward b).obj E
  let η : O ⟶ P := _root_.SheafOfModules.unitToPushforwardObjUnit b.toRingCatSheafHom
  letI : IsIso η := isIso_unitToPushforwardObjUnit_of_isIso_c b unit
  have zero : IsZero (Hgroup Y.ringCatSheaf ⊤ 1 O) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      ((cohomologyOverFieldAddEquivHgroup k s O 1).toEquiv.subsingleton_congr.mp h)
  have direct : IsZero (Hgroup Y.ringCatSheaf ⊤ 1 P) :=
    zero.of_iso ((Hfunctor Y.ringCatSheaf ⊤ 1).mapIso (asIso η)).symm
  have top : IsZero (Hgroup W.ringCatSheaf ⊤ 1 E) := direct.of_iso
    (Stacks.LeraySections.schemeCohomologyIsoOfVanishingHigherDirectImages b acyclic 1)
  exact (cohomologyOverFieldAddEquivHgroup k (b ≫ s) E 1).toEquiv.subsingleton_congr.mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mp top)

end Up

private theorem summand_h1 (q : Z ⟶ Spec (.of k)) (O P : Z.Modules)
    (η : O ⟶ P) (τ : P ⟶ O) (split : η ≫ τ = 𝟙 O)
    (h : Subsingleton (cohomologyOverField k q P 1)) :
    Subsingleton (cohomologyOverField k q O 1) := by
  let F := (SheafOfModules.evaluation Z.ringCatSheaf (op (⊤ : Z.Opens))).rightDerived 1
  have retract : F.map η ≫ F.map τ = 𝟙 (F.obj O) := by rw [← F.map_comp,split,F.map_id]
  have fixed (x : F.obj O) : F.map τ (F.map η x) = x := ConcreteCategory.congr_hom retract x
  refine ⟨fun x y => ?_⟩
  have eq : F.map η x = F.map η y := h.elim _ _
  exact (fixed x).symm.trans ((congrArg (fun z => F.map τ z) eq).trans (fixed y))

variable [CharZero k]

set_option maxHeartbeats 500000 in
private theorem finite_h1 (q : Z ⟶ Spec (.of k)) [IsVariety k q] [IsProper q] [IsNormal Z]
    (b : W ⟶ Z) [IsFinite b] [Surjective b] [IsVariety k (b ≫ q)]
    (h : Subsingleton (cohomologyOverField k (b ≫ q) (SheafOfModules.unit W.ringCatSheaf) 1)) :
    Subsingleton (cohomologyOverField k q (SheafOfModules.unit Z.ringCatSheaf) 1) := by
  let E : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let O : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let P := (Scheme.Modules.pushforward b).obj E
  let η : O ⟶ P := _root_.SheafOfModules.unitToPushforwardObjUnit b.toRingCatSheafHom
  obtain ⟨τ,split⟩ := MMP.Mori.exists_unitToPushforwardObjUnit_comp_eq_id q (b ≫ q) b rfl
  letI : E.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (b ≫ q)
  letI : E.IsQuasicoherent := inferInstance
  let e := (cohomologyOverFieldPushforwardIsoOfIsAffineHom k b q E 1).toLinearEquiv
  exact summand_h1 q O P η τ split (e.toEquiv.subsingleton_congr.mp h)

set_option maxHeartbeats 500000 in
theorem proper_dominant_h1 (p : W ⟶ Spec (.of k)) [IsVariety k p]
    (q : Z ⟶ Spec (.of k)) [IsVariety k q] [IsProper q] [IsNormal Z]
    (f : W ⟶ Z) [IsProper f] [IsDominant f] (tri : f ≫ q = p)
    (h : Subsingleton (cohomologyOverField k p (SheafOfModules.unit W.ringCatSheaf) 1)) :
    Subsingleton (cohomologyOverField k q (SheafOfModules.unit Z.ringCatSheaf) 1) := by
  obtain ⟨T,a,b,⟨stein⟩,_,_,_,_,finite,v,_⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety p q f tri
  letI : IsFinite b := finite
  letI : IsVariety k (b ≫ q) := v
  letI : IsDominant (a ≫ b) := stein.comp ▸ (inferInstance : IsDominant f)
  letI : IsDominant b := IsDominant.of_comp a b
  letI : Surjective b := inferInstance
  apply finite_h1 q b
  change Subsingleton (structureSheafH1 W) at h
  change Subsingleton (structureSheafH1 T)
  exact ⟨fun x y => leraySmulEdge_injective a stein.structureSheaf (h.elim _ _)⟩

/-- A dominant rational map from a smooth projective variety
with vanishing irregularity to a smooth projective variety
forces vanishing irregularity on the target. -/
theorem rational_image_h1 (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (q : Z ⟶ Spec (.of k)) [vz : IsProjectiveVariety k q] [Smooth q]
    (U : Y.Opens) (g : U.toScheme ⟶ Z) [IsDominant g] (tri : g ≫ q = U.ι ≫ s)
    (h : Subsingleton (cohomologyOverField k s (SheafOfModules.unit Y.ringCatSheaf) 1)) :
    Subsingleton (cohomologyOverField k q (SheafOfModules.unit Z.ringCatSheaf) 1) := by
  obtain ⟨T,b,f,v,_,pf,dom,sq,unit,acyclic⟩ := resolve_dominant s q U g tri
  letI : IsVariety k (b ≫ s) := v
  letI : IsVariety k q := vz.toIsVariety
  letI : IsProper q := isProper_of_isProjectiveMorphism q vz.isProjective
  letI : IsNormal Z := isNormal_of_isRegular Z (isRegular_of_smooth_over_field q)
  letI : IsProper f := pf
  letI : IsDominant f := dom
  exact proper_dominant_h1 (b ≫ s) q f sq (acyclic_h1 s b unit acyclic h)

/-- Apply the comparison to the domain of the actual anticanonical
subsystem, without requiring it to be basepoint free on Y. -/
theorem system_irregularity [IsAlgClosed k] {m : ℕ} {d : ℤ}
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dy : topologicalKrullDim Y = 3)
    (v : LowGenus.AtVolume s dy d)
    (q : Z ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    (w : Fin (m+1) → Γ(sheafDual (canonicalBundle s),⊤)) :
    let H : Y.Modules := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let U := systemDomain H w
    ∀ (g : U.toScheme ⟶ Z) [IsDominant g], g ≫ q = U.ι ≫ s →
      Subsingleton (cohomologyOverField k q (SheafOfModules.unit Z.ringCatSheaf) 1) := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let U := systemDomain H w
  refine fun g _ tri => rational_image_h1 s q U g tri ?_
  exact PanelG.API20261207.fanoStructureSheafVanishingStatement_proved k Y s dy v.1 1 (by decide)

end
end FanoThreefolds.PanelE.GenusBound.Ratio
