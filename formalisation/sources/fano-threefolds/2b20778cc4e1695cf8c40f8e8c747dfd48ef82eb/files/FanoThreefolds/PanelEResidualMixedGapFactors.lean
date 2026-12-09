import FanoThreefolds.PanelEResidualMixedGapWeil
import StacksFrontier.AlgebraicGeometry.Properties.AmpleExternalTensorProduct
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import FanoThreefolds.PanelEPointSteinCurve
import FanoThreefolds.PanelEResidualProductGeometry
import FanoThreefolds.PanelEPointCentreGeometry

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori
open Stacks.Ample (tensorPowModule)
open Stacks.SheafOfModules (schemeTensor pullbackPicardHom pullbackPicardHom_picardClass)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual external tensor product has the sum of the two indicated pullback classes. -/
theorem residualMixed_external_class {X P S : Scheme.{u}} (s : X ⟶ S) (p : P ⟶ S)
    (L : X.Modules) (U : P.Modules) [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule P U] :
    let V := Stacks.AmpleExternalTensor.externalTensor s p L U
    letI := Stacks.AmpleExternalTensor.isInvertibleModule_externalTensor s p L U
    pointLineClass V = pullbackPicardHom (pullback.fst s p) (pointLineClass L) +
      pullbackPicardHom (pullback.snd s p) (pointLineClass U) := by
  intro V
  let f := pullback.fst s p
  let g := pullback.snd s p
  exact (Stacks.SheafOfModules.picardClass_schemeTensor (pullback s p) _ _ _ _).trans
    (congrArg₂ (· + ·) (pullbackPicardHom_picardClass f L _).symm
      (pullbackPicardHom_picardClass g U _).symm)

theorem residualMixed_member_coordinates {W : Scheme.{u}} [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] [IsIntegral W] (cart : ∀ D : Divisor W, D.IsCartier)
    (K D : Divisor W) (s t : D.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : W.picardGroup) (dclass : residualMixedWeilPicard cart D = x)
    (kclass : residualMixedWeilPicard cart K = -x - (2 : ℤ) • y) (m b : ℕ) :
    residualMixedWeilPicard cart (residualMixedWeil K (D.zeroDivisor s hs) (D.zeroDivisor t ht) m b) =
      (2*(b:ℤ)-(m:ℤ)) • x - (2*(m:ℤ)) • y := by
  rw [residualMixed_members_class, dclass, kclass]
  simp only [← natCast_zsmul]
  module

/-- The ample difference required for the union-of-centres restriction theorem. The
positive multiple is the literal Cartier Weil divisor mD−E of the two original members. -/
theorem residualMixed_ambient_ample {S X P : Scheme.{u}} [IsAffine S]
    (s : X ⟶ S) (p : P ⟶ S) (A : X.Modules) (U : P.Modules)
    [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule P U]
    (ampA : Stacks.Ample.IsAmple X A) (ampU : Stacks.Ample.IsAmple P U)
    [IsLocallyNoetherian (pullback s p)] [IsNormal (pullback s p)]
    [CompactSpace (pullback s p : Scheme.{u}).carrier] [IsIntegral (pullback s p)]
    (cart : ∀ V : Divisor (pullback s p), V.IsCartier) (K D : Divisor (pullback s p))
    (s₁ s₂ : D.divisorialSubmodule ⊤) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0)
    (dclass : residualMixedWeilPicard cart D = pullbackPicardHom (pullback.fst s p) (pointLineClass A))
    (kclass : residualMixedWeilPicard cart K = -pullbackPicardHom (pullback.fst s p) (pointLineClass A) -
      (2 : ℤ) • pullbackPicardHom (pullback.snd s p) (pointLineClass U))
    (c : ℚ) (positive : 0 < c) (bound : c ≤ 3/2) :
    (Divisor.toQDivisor D - (Divisor.toQDivisor K + (c/2) • Divisor.toQDivisor
      (D.zeroDivisor s₁ h₁ + D.zeroDivisor s₂ h₂))).IsAmple := by
  obtain ⟨m,b,hm,hb,ratio⟩ := residualMixed_denominator c positive bound
  let W := pullback s p
  let E := residualMixedWeil K (D.zeroDivisor s₁ h₁) (D.zeroDivisor s₂ h₂) m b
  let Z := m • D - E
  let r := 2*m - 2*b
  let v := 2*m
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hv : 1 ≤ v := by dsimp [v]; omega
  let L := tensorPowModule X A (r : ℤ)
  let N := tensorPowModule P U (v : ℤ)
  let G := Stacks.AmpleExternalTensor.externalTensor s p L N
  letI : Stacks.Ample.IsInvertibleModule W G :=
    Stacks.AmpleExternalTensor.isInvertibleModule_externalTensor s p L N
  letI : Stacks.Ample.IsInvertibleModule W Z.divisorialSheaf := (cart Z).isInvertibleModule_divisorialSheaf
  have ampleG : Stacks.Ample.IsAmple W G := Stacks.AmpleExternalTensor.isAmple_externalTensor_of_isAffine
    s p L N (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple A r hr ampA)
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple U v hv ampU)
  have ec := residualMixed_member_coordinates cart K D s₁ s₂ h₁ h₂ _ _ dclass kclass m b
  change residualMixedWeilPicard cart E = _ at ec
  have gc : pointLineClass G = pullbackPicardHom (pullback.fst s p) ((r : ℤ) • pointLineClass A) +
      pullbackPicardHom (pullback.snd s p) ((v : ℤ) • pointLineClass U) := by
    rw [show pointLineClass G = _ from residualMixed_external_class s p L N]
    rw [show pointLineClass L = _ from PanelB.DegreeBound.amplePower_picardClass A (r:ℤ),
      show pointLineClass N = _ from PanelB.DegreeBound.amplePower_picardClass U (v:ℤ)]
  have zeq : residualMixedWeilPicard cart Z = pointLineClass G := by
    have rr : (r : ℤ) = 2*(m:ℤ)-2*(b:ℤ) := by dsimp [r]; omega
    have vv : (v : ℤ) = 2*(m:ℤ) := by dsimp [v]
    dsimp only [Z]
    rw [map_sub, map_nsmul, dclass, ec, gc, map_zsmul, map_zsmul, rr, vv]
    simp only [← natCast_zsmul]
    module
  obtain ⟨e⟩ := (W.picardClass_eq_iff Z.divisorialSheaf G _ _).1 zeq
  have equal := (residualMixed_weil_equalities D K (D.zeroDivisor s₁ h₁) (D.zeroDivisor s₂ h₂)
    m b c ratio).2
  exact ⟨m, hm, Z, equal, cart Z, (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).2 ampleG⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.Ample (tensorPowModule)
open Stacks.SheafOfModules (schemeTensor)
open Stacks.SheafOfModules.Invertible (tensorPower tensorPower_isInvertible)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem mixed_curve_power_class {C : Scheme.{u}} (H : C.Modules)
    [Stacks.Ample.IsInvertibleModule C H] (n : ℤ) :
    let F := tensorPower C.presheaf C.ringCatSheaf.2 H n
    letI := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 H n
    pointLineClass F = n • pointLineClass H := by
  let F := tensorPower C.presheaf C.ringCatSheaf.2 H n
  letI := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 H n
  have e : F ≅ tensorPowModule C H n := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso C H n
  exact ((C.picardClass_eq_iff F (tensorPowModule C H n) _ _).2 ⟨e⟩).trans
    (PanelB.DegreeBound.amplePower_picardClass H n)

/-- The positivity estimate on the actual Stein curve gives an ample line of class
m[ω]−n[L], preserving the actual tensor powers used in the curve degree comparison. -/
theorem residualMixed_curve_factor {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsCurve k p] [IsProper p] [IsGorenstein C]
    (dim : topologicalKrullDim C = 1) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (amp : Scheme.Modules.IsAmple C L) (zero : Subsingleton Γ(L, ⊤))
    (m n : ℤ) (hm : 0 < m) (hn : n < 2*m) :
    letI : IsIntegral C := (inferInstance : IsCurve k p).toIsIntegral
    let W := Stacks.Duality.dualizingSheafOverField p
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p dim
    ∃ (F : C.Modules) (inv : Stacks.Ample.IsInvertibleModule C F),
      letI := inv
      Stacks.Ample.IsAmple C F ∧ pointLineClass F = m • pointLineClass W - n • pointLineClass L := by
  letI : IsIntegral C := (inferInstance : IsCurve k p).toIsIntegral
  let W := Stacks.Duality.dualizingSheafOverField p
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k p dim
  let M := tensorPower C.presheaf C.ringCatSheaf.2 W m
  let N := tensorPower C.presheaf C.ringCatSheaf.2 L (-n)
  letI hM := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 W m
  letI hN := tensorPower_isInvertible C.presheaf C.ringCatSheaf.2 L (-n)
  let F := schemeTensor C M N
  letI inv : Stacks.Ample.IsInvertibleModule C F :=
    (Stacks.SheafOfModules.isInvertible_schemeTensor C M N
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hM)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hN)).toAlgebraicGeometry
  refine ⟨F, inv, (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple C F).1
    (sectionlessCurve_dualizingTwist_ample p dim L amp zero m n hm hn), ?_⟩
  have add : pointLineClass F = pointLineClass M + pointLineClass N :=
    Stacks.SheafOfModules.picardClass_schemeTensor C M N _ _
  rw [add, show pointLineClass M = _ from mixed_curve_power_class W m,
    show pointLineClass N = _ from mixed_curve_power_class L (-n), neg_smul, sub_eq_add_neg]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori
open Stacks.Ample (tensorPowModule)
open Stacks.SheafOfModules (schemeTensor pullbackPicardHom pullbackPicardHom_picardClass
  pullbackPicardHom_comp_apply)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Positivity on the Stein curve and the other factor survives on the closed centre with
the prescribed two projection triangles. -/
theorem residualMixed_centre_external {k : Type u} [Field k] [IsAlgClosed k]
    {C X P Q : Scheme.{u}} (s : X ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k))
    (b : C ⟶ X) [AlgebraicGeometry.IsCurve k (b ≫ s)] [IsGorenstein C] [IsProper (b ≫ s)]
    (dim : topologicalKrullDim C = 1)
    (i : Q ⟶ pullback s p) [IsClosedImmersion i] (h : Q ⟶ C)
    (factorization : h ≫ b = i ≫ pullback.fst s p) (L : C.Modules) (U : P.Modules)
    [Stacks.Ample.IsInvertibleModule C L] [Stacks.Ample.IsInvertibleModule P U]
    (ampL : Scheme.Modules.IsAmple C L) (zero : Subsingleton Γ(L, ⊤))
    (ampU : Stacks.Ample.IsAmple P U) (m n : ℤ) (hm : 0 < m) (hn : n < 2*m)
    (v : ℕ) (hv : 0 < v) :
    letI : IsIntegral C := (inferInstance : AlgebraicGeometry.IsCurve k (b ≫ s)).toIsIntegral
    let Wc := Stacks.Duality.dualizingSheafOverField (b ≫ s)
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace k (b ≫ s) dim
    ∃ (G : Q.Modules) (inv : Stacks.Ample.IsInvertibleModule Q G),
      letI := inv
      Stacks.Ample.IsAmple Q G ∧ pointLineClass G =
        m • pullbackPicardHom h (pointLineClass Wc) - n • pullbackPicardHom h (pointLineClass L) +
          (v:ℤ) • pullbackPicardHom (i ≫ pullback.snd s p) (pointLineClass U) := by
  letI : IsIntegral C := (inferInstance : AlgebraicGeometry.IsCurve k (b ≫ s)).toIsIntegral
  let Wc := Stacks.Duality.dualizingSheafOverField (b ≫ s)
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k (b ≫ s) dim
  obtain ⟨F, invF, ampF, fc⟩ := residualMixed_curve_factor (b ≫ s) dim L ampL zero m n hm hn
  letI := invF
  let N := tensorPowModule P U (v : ℤ)
  have ampN : Stacks.Ample.IsAmple P N := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple U v hv ampU
  obtain ⟨j, closed, first, second, ampG⟩ :=
    ampleOn_factored_product s p b i h factorization F N ampF ampN
  let E := Stacks.AmpleExternalTensor.externalTensor (b ≫ s) p F N
  letI : Stacks.Ample.IsInvertibleModule (pullback (b ≫ s) p) E :=
    Stacks.AmpleExternalTensor.isInvertibleModule_externalTensor (b ≫ s) p F N
  let G := (Scheme.Modules.pullback j).obj E
  letI invG : Stacks.Ample.IsInvertibleModule Q G := isInvertible_pullbackObj j E
  refine ⟨G, invG, (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q G).1 ampG, ?_⟩
  have ec : pointLineClass E = pullbackPicardHom (pullback.fst (b ≫ s) p) (pointLineClass F) +
      pullbackPicardHom (pullback.snd (b ≫ s) p) (pointLineClass N) :=
    residualMixed_external_class (b ≫ s) p F N
  have nc : pointLineClass N = (v : ℤ) • pointLineClass U :=
    PanelB.DegreeBound.amplePower_picardClass U _
  calc
    pointLineClass G = pullbackPicardHom j (pointLineClass E) := (pullbackPicardHom_picardClass j E _).symm
    _ = pullbackPicardHom h (pointLineClass F) +
          pullbackPicardHom (i ≫ pullback.snd s p) (pointLineClass N) := by
      rw [ec, map_add, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply, first, second]
    _ = _ := by simp only [fc, nc, map_sub, map_zsmul]

/-- The two original Cartier members give the literally cleared minimal-centre hypothesis
on the integral centre. The isomorphism with the dualizing line pulled back from its Stein
curve is part of the result. -/
theorem residualMixed_centre_gap {k : Type u} [Field k] [IsAlgClosed k]
    {C X P Q : Scheme.{u}} (s : X ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k))
    (b : C ⟶ X) [AlgebraicGeometry.IsCurve k (b ≫ s)] [IsGorenstein C] [IsProper (b ≫ s)]
    (dim : topologicalKrullDim C = 1) [IsIntegral Q]
    (i : Q ⟶ pullback s p) [IsClosedImmersion i] (h : Q ⟶ C) [IsIso h.c]
    (factorization : h ≫ b = i ≫ pullback.fst s p) (A : X.Modules) (U : P.Modules)
    [Stacks.Ample.IsInvertibleModule X A] [Stacks.Ample.IsInvertibleModule P U]
    (ampU : Stacks.Ample.IsAmple P U)
    (ampL : Scheme.Modules.IsAmple C ((Scheme.Modules.pullback b).obj A))
    (zero : Subsingleton Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback b).obj A), ⊤))
    [IsLocallyNoetherian (pullback s p)] [IsNormal (pullback s p)]
    [CompactSpace (pullback s p : Scheme.{u}).carrier] [IsIntegral (pullback s p)]
    (cart : ∀ V : Divisor (pullback s p), V.IsCartier) (K D : Divisor (pullback s p))
    (s₁ s₂ : D.divisorialSubmodule ⊤) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0)
    (dclass : residualMixedWeilPicard cart D = pullbackPicardHom (pullback.fst s p) (pointLineClass A))
    (kclass : residualMixedWeilPicard cart K = -pullbackPicardHom (pullback.fst s p) (pointLineClass A) -
      (2 : ℤ) • pullbackPicardHom (pullback.snd s p) (pointLineClass U))
    (c : ℚ) (positive : 0 < c) (bound : c ≤ 3/2) :
    let H := (Scheme.Modules.pullback h).obj (Stacks.Duality.dualizingSheafOverField (b ≫ s))
    let boundary := (c/2) • Divisor.toQDivisor (D.zeroDivisor s₁ h₁ + D.zeroDivisor s₂ h₂)
    ∃ N : Q.CartierDivisor, Nonempty (MMP.CartierDivisor.sheaf N ≅ H) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ E : Divisor (pullback s p),
        Divisor.toQDivisor E = (m : ℚ) • (Divisor.toQDivisor K + boundary) ∧ E.IsCartier ∧
        ∃ V : Q.CartierDivisor, Stacks.Ample.IsAmple Q (MMP.CartierDivisor.sheaf V) ∧
          Nonempty (MMP.CartierDivisor.sheaf (m • N - V) ≅ (Scheme.Modules.pullback i).obj E.divisorialSheaf) := by
  letI : IsIntegral C := (inferInstance : AlgebraicGeometry.IsCurve k (b ≫ s)).toIsIntegral
  let Wc := Stacks.Duality.dualizingSheafOverField (b ≫ s)
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k (b ≫ s) dim
  let H := (Scheme.Modules.pullback h).obj Wc
  let L := (Scheme.Modules.pullback b).obj A
  letI : Stacks.Ample.IsInvertibleModule Q H := isInvertible_pullbackObj h Wc
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj b A
  have zeroC : Subsingleton Γ(L, ⊤) := ⟨fun t u =>
    (Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c h L).1 (zero.elim _ _)⟩
  obtain ⟨m,b₀,hm,hb,ratio⟩ := residualMixed_denominator c positive bound
  let n := 2*(b₀:ℤ) - (m:ℤ)
  let v := 2*m
  have mv : (v : ℤ) = 2*(m:ℤ) := by dsimp [v]
  have hn : n < 2*(m:ℤ) := by dsimp [n]; omega
  obtain ⟨G, invG, ampG, gc⟩ := residualMixed_centre_external s p b dim i h factorization L U ampL zeroC
    ampU (m:ℤ) n (by exact_mod_cast hm) hn v (by dsimp [v]; omega)
  letI := invG
  let E := residualMixedWeil K (D.zeroDivisor s₁ h₁) (D.zeroDivisor s₂ h₂) m b₀
  let T := (Scheme.Modules.pullback i).obj E.divisorialSheaf
  letI := (cart E).isInvertibleModule_divisorialSheaf
  letI : Stacks.Ample.IsInvertibleModule Q T := isInvertible_pullbackObj i E.divisorialSheaf
  have ec := residualMixed_member_coordinates cart K D s₁ s₂ h₁ h₂ _ _ dclass kclass m b₀
  have lcomp : pullbackPicardHom h (pointLineClass L) =
      pullbackPicardHom i (pullbackPicardHom (pullback.fst s p) (pointLineClass A)) := by
    rw [show pointLineClass L = _ from (pullbackPicardHom_picardClass b A _).symm,
      ← pullbackPicardHom_comp_apply, factorization, pullbackPicardHom_comp_apply]
  have tc : pointLineClass T = n • pullbackPicardHom h (pointLineClass L) -
      (v : ℤ) • pullbackPicardHom (i ≫ pullback.snd s p) (pointLineClass U) := by
    change residualMixedWeilPicard cart E = _ at ec
    calc
      pointLineClass T = pullbackPicardHom i (residualMixedWeilPicard cart E) :=
        (pullbackPicardHom_picardClass i E.divisorialSheaf _).symm
      _ = _ := by rw [ec, map_sub, map_zsmul, map_zsmul, ← lcomp, pullbackPicardHom_comp_apply, mv]
  have hc : pointLineClass H = pullbackPicardHom h (pointLineClass Wc) :=
    (pullbackPicardHom_picardClass h Wc _).symm
  have mixedClass : pointLineClass (tensorPowModule Q H (m:ℤ)) = pointLineClass T + pointLineClass G := by
    calc
      _ = (m : ℤ) • pointLineClass H := PanelB.DegreeBound.amplePower_picardClass H (m : ℤ)
      _ = (m : ℤ) • pullbackPicardHom h (pointLineClass Wc) :=
        congrArg (fun z : Q.picardGroup => (m : ℤ) • z) hc
      _ = _ := by rw [tc, gc]; abel
  obtain ⟨mixed⟩ := (Q.picardClass_eq_iff (tensorPowModule Q H (m:ℤ)) (schemeTensor Q T G) _ _).1
    (mixedClass.trans (Stacks.SheafOfModules.picardClass_schemeTensor Q T G _ _).symm)
  obtain ⟨N, ⟨eN⟩⟩ := MMP.CartierDivisor.exists_nonempty_iso_sheaf H
  refine ⟨N, ⟨eN.symm⟩, m, hm, E,
    (residualMixed_weil_equalities D K (D.zeroDivisor s₁ h₁) (D.zeroDivisor s₂ h₂) m b₀ c ratio).1,
    cart E, ?_⟩
  exact residualCentre_cartier_gap_for H T G N eN.symm m ampG mixed

end FanoThreefolds.PanelE

end

