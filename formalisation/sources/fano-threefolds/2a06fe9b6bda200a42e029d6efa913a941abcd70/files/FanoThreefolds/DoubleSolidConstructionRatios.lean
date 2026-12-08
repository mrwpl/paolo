import FanoThreefolds.DoubleSolidConstructionRootChart
import StacksFrontier.AlgebraicGeometry.Divisors.TensorTrivialization
import FanoThreefolds.DoubleSolidConstructionSymmetricFrame
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartGradedTriple

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf evalAt evalAt_smul)
open Stacks.FundamentalGroup (dualSectionsHom pullbackDualSheafIso)
open Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one)
open Stacks.RingedSpace (pullbackUnit)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidPullTwist_invertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryTwist_invertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryLine_invertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryBaseLine_invertible

namespace FanoThreefolds

private theorem solid_res_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (a : Γ(N,⊤)) (U : Y.Opens) :
    resT (f ⁻¹ᵁ U) (pullbackGlobalSections f N a) =
      pullbackUnit f.toLRSHom.toShHom N (op U) (resT U a) := by
  have h := Stacks.Divisors.map_pullbackGlobalSections f N (U := U) (U' := f ⁻¹ᵁ U) le_rfl a
  exact h.trans (by
    unfold Scheme.Modules.pullbackSection
    rw [show (homOfLE (le_refl (f ⁻¹ᵁ U))).op = 𝟙 _ from Subsingleton.elim _ _]
    exact ConcreteCategory.congr_hom
      (((Scheme.Modules.pullback f).obj N).presheaf.map_id (op (f ⁻¹ᵁ U)))
      (pullbackUnit f.toLRSHom.toShHom N (op U) (resT U a)))

private theorem solid_eval_polar {X Y : Scheme.{u}} (f : X ⟶ Y) {H N : Y.Modules}
    (e : H ≅ dualSheaf N) (free : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} N)
    (U : Y.Opens) (s : Γ(H,U)) (b : Γ(N,U)) :
    evalAt ((Scheme.Modules.pullback f).obj N)
      ((((Scheme.Modules.pullback f).mapIso e ≪≫ pullbackDualSheafIso f N free).hom).val.app
        (op (f ⁻¹ᵁ U)) (pullbackUnit f.toLRSHom.toShHom H (op U) s))
      (pullbackUnit f.toLRSHom.toShHom N (op U) b) =
      f.app U (evalAt N (e.hom.val.app (op U) s) b) := by
  let a := pullbackUnit f.toLRSHom.toShHom H (op U) s
  let v := pullbackUnit f.toLRSHom.toShHom N (op U) b
  change evalAt _ ((pullbackDualSheafIso f N free).hom.val.app (op (f ⁻¹ᵁ U))
    (((Scheme.Modules.pullback f).map e.hom).val.app (op (f ⁻¹ᵁ U)) a)) v = _
  exact (congrArg (fun x => evalAt _ ((pullbackDualSheafIso f N free).hom.val.app
    (op (f ⁻¹ᵁ U)) x) v)
    (Scheme.Modules.unit_app_val_app_naturality f e.hom U s)).trans
    (doubleSolid_evalPullbackDual f N free U _ b)

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

noncomputable def doubleSolidTwicePullSection (n : ℤ) (U : (DoubleSolidBase k).Opens)
    (s : Γ(doubleSolidTwist k n,U)) : Γ(doubleSolidAuxiliaryTwist F n, doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ U) :=
  pullbackUnit (doubleSolidAuxiliaryProjection F).toLRSHom.toShHom _ (op (quarticDoubleProjection F ⁻¹ᵁ U))
    (pullbackUnit (quarticDoubleProjection F).toLRSHom.toShHom _ (op U) s)

/-- A pulled-back base coordinate evaluates on a pulled-back local vector
through the actual morphism of the entire tower. -/
theorem doubleSolid_eval_base_coordinate (i : Fin 4) (U : (DoubleSolidBase k).Opens)
    (b : Γ(doubleSolidTwist k (-1),U)) :
    evalAt _ ((doubleSolidAuxiliaryPolarDual F).hom.val.app (op (doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ U))
      (resT _ (doubleSolidAuxiliaryCoordinates F i.castSucc)))
      (doubleSolidTwicePullSection F (-1) U b) =
      (doubleSolidAuxiliaryBaseMap F).app U (evalAt (doubleSolidTwist k 1)
        ((doubleSolidBaseNegativeDualIso k).hom.val.app (op U) b) (resT U (doubleSolidBaseCoord i))) := by
  let π := quarticDoubleProjection F
  let q := doubleSolidAuxiliaryProjection F
  let N := doubleSolidTwist k (-1)
  let x := doubleSolidBaseCoord (k := k) i
  let hπ := doubleSolid_finiteFreeOfInvertible (doubleSolidPullTwist π (-1))
  let eπ := (Scheme.Modules.pullback π).mapIso (doubleSolidBasePositiveDualIso k) ≪≫
    pullbackDualSheafIso π N (doubleSolid_finiteFreeOfInvertible N)
  let V := π ⁻¹ᵁ U
  let W := q ⁻¹ᵁ V
  let H := doubleSolidTwist k 1
  let Hπ := doubleSolidPullTwist π 1
  let eval (c : Γ(doubleSolidAuxiliaryTwist F 1,W)) :=
    evalAt (doubleSolidAuxiliaryTwist F (-1))
      ((doubleSolidAuxiliaryPolarDual F).hom.val.app (op W) c)
      (doubleSolidTwicePullSection F (-1) U b)
  have lifted := (solid_res_pullback q Hπ (pullbackGlobalSections π H x) V).trans
    (congrArg (pullbackUnit q.toLRSHom.toShHom Hπ (op V)) (solid_res_pullback π H x U))
  simp only [doubleSolidAuxiliaryCoordinates, Fin.lastCases_castSucc]
  refine (congrArg eval lifted).trans ?_
  exact (solid_eval_polar q eπ hπ V _ _).trans
    (congrArg (q.app (π ⁻¹ᵁ U)) ((solid_eval_polar π (doubleSolidBasePositiveDualIso k)
      (doubleSolid_finiteFreeOfInvertible N) U (resT U x) b).trans
      (congrArg (π.app U) (doubleSolidBasePositiveDualIso_eval k U (resT U x) b))))

/-- The fifth coordinate evaluates to the normalized local fourth root itself. -/
theorem doubleSolid_eval_root_coordinate (U : (DoubleSolidBase k).Opens)
    (b : Γ(doubleSolidTwist k (-1),U)) :
    evalAt _ ((doubleSolidAuxiliaryPolarDual F).hom.val.app (op (doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ U))
      (resT _ (doubleSolidAuxiliaryCoordinates F (Fin.last 4))))
      (doubleSolidTwicePullSection F (-1) U b) =
      doubleSolidAuxiliaryChartRoot F U
        (((MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).symmetricPieceIsoTensorPower 1).inv.val.app
          (op U) b) := by
  let q := doubleSolidAuxiliaryProjection F
  let π := quarticDoubleProjection F
  let V := π ⁻¹ᵁ U
  let W := q ⁻¹ᵁ V
  let e := doubleSolidAuxiliaryPolarDual F
  let u := dualSectionsHom _ (doubleSolidAuxiliaryRootFunctional F)
  have top : e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) u) = u :=
    congrArg (fun f : _ ⟶ dualSheaf (doubleSolidAuxiliaryTwist F (-1)) => f.val.app (op ⊤) u) e.inv_hom_id
  have comp : e.hom.val.app (op W) (resT W (doubleSolidAuxiliaryRootSection F)) = resT W u :=
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : W ≤ ⊤)).op _).trans
      (congrArg (fun c : Γ(dualSheaf (doubleSolidAuxiliaryTwist F (-1)),⊤) =>
        resT (L := dualSheaf (doubleSolidAuxiliaryTwist F (-1))) W c) top)
  simp only [doubleSolidAuxiliaryCoordinates, Fin.lastCases_last]
  let frame := doubleSolidTwicePullSection F (-1) U b
  refine ((congrArg (fun c : Γ(dualSheaf (doubleSolidAuxiliaryTwist F (-1)),W) =>
      evalAt (doubleSolidAuxiliaryTwist F (-1)) c frame) comp).trans
    (doubleSolid_evalFunctional _ (doubleSolidAuxiliaryRootFunctional F) W frame)).trans ?_
  let a := pullbackUnit π.toLRSHom.toShHom (doubleSolidTwist k (-1)) (op U) b
  let odd := doubleSolidAuxiliaryOddInclusion F
  let adj := Scheme.Modules.pullbackPushforwardAdjunction q
  have eq : adj.unit.app _ ≫ (Scheme.Modules.pushforward q).map ((adj.homEquiv _ _).symm odd) = odd :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply odd)
  have val := congrArg (fun m : doubleSolidPullTwist π (-1) ⟶
      (Scheme.Modules.pushforward q).obj (_root_.SheafOfModules.unit (DoubleSolidAuxiliaryCover F).ringCatSheaf)
      => m.val.app (op V) a) eq
  refine val.trans ?_
  let S := MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))
  let f := (S.symmetricPieceIsoTensorPower 1).inv
  let i := (doubleSolidAuxiliaryPieceIso F 1).hom
  let B := MMP.Mori.cyclicCoverSituation (doubleSolidPullTwist π (-1))
  let g := (B.symmetricPieceIsoTensorPower 1).hom ≫
    cyclicDoubleOddInclusion (doubleSolidPullTwist π (-1)) (doubleSolidAuxiliaryPairing F)
  exact congrArg (fun z => (i ≫ g).val.app (op V) z)
    (Scheme.Modules.unit_app_val_app_naturality π f U b)

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.RingedSpace (pullbackUnit)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidPullTwist_invertible
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryBaseLine_invertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryLine_invertible

namespace FanoThreefolds

theorem doubleSolid_frame_iso {X : Scheme.{u}} {L M : X.Modules} (e : L ≅ M) (U : X.Opens)
    (b : Γ(L,U)) (hb : Function.Bijective (fun a : Γ(X,U) => a • b)) :
    Function.Bijective (fun a : Γ(X,U) => a • e.hom.app U b) := by
  let f := ((_root_.SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso e).toLinearEquiv
  have eq : (fun a : Γ(X,U) => a • e.hom.app U b) =
      f ∘ (fun a : Γ(X,U) => a • b) := funext fun a => (e.hom.app_smul a b).symm
  rw [eq]
  exact f.bijective.comp hb

/-- The unit section on the entire preimage, in the scalar module of the source scheme. -/
noncomputable def doubleSolidPulledFrame {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N : Y.Modules) (U : Y.Opens) (b : Γ(N,U)) : Γ((Scheme.Modules.pullback f).obj N,f ⁻¹ᵁ U) :=
  pullbackUnit f.toLRSHom.toShHom N (op U) b

theorem doubleSolid_frame_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (N : Y.Modules) [N.IsQuasicoherent] (U : Y.affineOpens) (b : Γ(N,U.1))
    (hb : Function.Bijective (fun a : Γ(Y,U.1) => a • b)) :
    Function.Bijective (fun r : Γ(X, f ⁻¹ᵁ U.1) =>
      r • doubleSolidPulledFrame f N U.1 b) := by
  let V := f ⁻¹ᵁ U.1
  let m : Γ((Scheme.Modules.pullback f).obj N,V) := doubleSolidPulledFrame f N U.1 b
  let h := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(Y,U.1) Γ(N,U.1) b) hb
  have hb' : h.symm b = 1 := h.symm_apply_eq.mpr (one_smul _ _).symm
  obtain ⟨g,hg⟩ := Stacks.Divisors.exists_linearEquiv_pullbackSection f N U.2 (U.2.preimage f) le_rfl h.symm
  have unit : g m = 1 := by
    have hm : Scheme.Modules.pullbackSection f N U.1 V le_rfl b = m := by
      unfold Scheme.Modules.pullbackSection
      rw [show (homOfLE (le_refl V)).op = 𝟙 _ from Subsingleton.elim _ _]
      exact ConcreteCategory.congr_hom (((Scheme.Modules.pullback f).obj N).presheaf.map_id (op V)) m
    exact (congrArg g hm.symm).trans ((hg b).trans
      ((congrArg (f.appLE U.1 V le_rfl).hom hb').trans (f.appLE U.1 V le_rfl).hom.map_one))
  have form (r : Γ(X,V)) : g (r • m) = r := (g.map_smul r m).trans (by rw [unit, smul_eq_mul, mul_one])
  exact ⟨fun {r s} eq => (form r).symm.trans ((congrArg g eq).trans (form s)),
    fun y => ⟨g y, g.injective (form (g y))⟩⟩

private theorem solid_evenOdd_frame {Y : Scheme.{u}} (N : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.2 N]
    (σ : (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (2 : ℤ) ⟶ _root_.SheafOfModules.unit Y.ringCatSheaf)
    (U : Y.Opens) (c : Γ(N,U)) (hc : Function.Bijective (fun a : Γ(Y,U) => a • c)) :
    let p := MMP.Mori.cyclicCoverToBase N 2 σ
    let y : Γ(MMP.Mori.cyclicCover N 2 σ, p ⁻¹ᵁ U) := (cyclicDoubleOddInclusion N σ).val.app (op U) c
    Function.Bijective (fun e : Γ(Y,U) × Γ(Y,U) => p.app U e.1 + p.app U e.2 * y) := by
  intro p y
  let ev := Equiv.ofBijective _ hc
  let A := fun pair : Γ(Y,U) × Γ(N,U) => p.app U pair.1 +
    cyclicDoubleOddFunction N σ U pair.2
  let E := (Equiv.refl Γ(Y,U)).prodCongr ev
  have eq : A ∘ E = (fun e : Γ(Y,U) × Γ(Y,U) => p.app U e.1 + p.app U e.2 * y) := by
    funext e
    exact congrArg (fun z : (MMP.Mori.cyclicCover N 2 σ).presheaf.obj (op (p ⁻¹ᵁ U)) =>
      p.app U e.1 + z) (((cyclicDoubleOddInclusion N σ).val.app (op U)).hom.map_smul e.2 c)
  have bij : Function.Bijective (A ∘ E) := (cyclicDoubleEvenOdd_bijective N σ U).comp E.bijective
  exact eq ▸ bij

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

noncomputable abbrev doubleSolidFrameRoot (U : (DoubleSolidBase k).Opens) (b : Γ(doubleSolidTwist k (-1),U)) :=
  doubleSolidAuxiliaryChartRoot F U
    (((MMP.Mori.cyclicCoverSituation (doubleSolidTwist k (-1))).symmetricPieceIsoTensorPower 1).inv.val.app (op U) b)

/-- On every affine frame of the original negative hyperplane twist, the
auxiliary scheme really has the coordinate ring of a monic quartic, with
its displayed new odd coordinate as the polynomial variable. -/
theorem doubleSolid_auxiliary_fourth_chart (U : (DoubleSolidBase k).affineOpens) (b : Γ(doubleSolidTwist k (-1),U.1))
    (hb : Function.Bijective (fun a : Γ(DoubleSolidBase k,U.1) => a • b)) :
    ∃ a : Γ(DoubleSolidBase k,U.1),
      let e := eval₂RingHom ((doubleSolidAuxiliaryBaseMap F).app U.1).hom (doubleSolidFrameRoot F U.1 b)
      Function.Surjective e ∧ RingHom.ker e = Ideal.span {Polynomial.X ^ 4 - C a} := by
  let N₀ := doubleSolidTwist k (-1)
  let π := quarticDoubleProjection F
  let q := doubleSolidAuxiliaryProjection F
  let N := doubleSolidPullTwist π (-1)
  let S := MMP.Mori.cyclicCoverSituation N₀
  let B := MMP.Mori.cyclicCoverSituation N
  let e₁ := S.symmetricPieceIsoTensorPower 1
  let z := e₁.inv.val.app (op U.1) b
  let c : Γ(doubleSolidTwist k (-2),U.1) := (doubleSolidAuxiliaryBaseSquareIso k).hom.val.app (op U.1)
    ((S.symmetricAlgebra.mul 1 1).app (op U.1) z z)
  let w := oddFunction π (quarticOddInclusion F) U.1 c
  let t := doubleSolidFrameRoot F U.1 b
  let V := π ⁻¹ᵁ U.1
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase _ 2 _
  letI : N₀.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_of_isInvertible N₀
  have hz := doubleSolid_frame_iso e₁.symm U.1 b hb
  have hc := doubleSolid_frame_iso (doubleSolidAuxiliaryBaseSquareIso k) U.1 _
    (doubleSolid_symmetricSquare_frame N₀ U z hz)
  let adj : N ≅ N := (Scheme.Modules.pullback π).mapIso e₁.symm ≪≫
    doubleSolidAuxiliaryPieceIso F 1 ≪≫ B.symmetricPieceIsoTensorPower 1
  let v : Γ(N,V) := doubleSolidPulledFrame π N₀ U.1 b
  let b' : Γ(N,V) := adj.hom.app V v
  have hb' := doubleSolid_frame_iso adj V v (doubleSolid_frame_pullback π N₀ U b hb)
  have coordinate : (cyclicDoubleOddInclusion N (doubleSolidAuxiliaryPairing F)).val.app (op V) b' = t := by
    let g := (doubleSolidAuxiliaryPieceIso F 1).hom ≫ (B.symmetricPieceIsoTensorPower 1).hom ≫
      cyclicDoubleOddInclusion N (doubleSolidAuxiliaryPairing F)
    exact congrArg (fun v => g.val.app (op V) v) (Scheme.Modules.unit_app_val_app_naturality π e₁.inv U.1 b)
  have hq := solid_evenOdd_frame N (doubleSolidAuxiliaryPairing F) V b' hb'
  dsimp only at hq
  rw [coordinate] at hq
  let a := doubleSolidOddProduct F U.1 c c
  refine ⟨a, ?_⟩
  exact doubleSolid_fourthRootPresentation (π.app U.1).hom (q.app V).hom w t a
    (solid_evenOdd_frame (doubleSolidTwist k (-2)) (doubleSolidQuarticPairing F) U.1 c hc)
    hq (doubleSolidAuxiliaryChartRoot_mul F U.1 z z) (quarticOddInclusion_mul F U.1 c c)

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf evalAt evalAt_smul evalAt_smul_right)
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one X_mem_smul)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidAuxiliaryTwist_invertible

namespace FanoThreefolds

noncomputable abbrev doubleSolidStandardOpen (k : Type u) [Field k] (i : Fin 4) : (DoubleSolidBase k).Opens :=
  Proj.basicOpen (polyGrading k 3) (MvPolynomial.X i)

private theorem baseOpen_eq (k : Type u) [Field k] (i : Fin 4) :
    nvOpen (doubleSolidTwist k 1) (doubleSolidBaseCoord i) = doubleSolidStandardOpen k i := by
  apply SetLike.coe_injective
  exact Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
    (polyGrading k 3) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k)
    Nat.one_pos 1 ⟨MvPolynomial.X i, X_mem_one k 3 i⟩

private theorem baseFraction_mul (k : Type u) [Field k] (i j : Fin 4) :
    (Proj.awayToSection (polyGrading k 3) (MvPolynomial.X i)).hom (coordFracAt k 3 i j) •
      resT (doubleSolidStandardOpen k i) (doubleSolidBaseCoord i) =
      resT (doubleSolidStandardOpen k i) (doubleSolidBaseCoord j) := by
  let A := polyGrading k 3
  let U := doubleSolidStandardOpen k i
  let r : Γ(DoubleSolidBase k,U) := (Proj.awayToSection A (MvPolynomial.X i)).hom (coordFracAt k 3 i j)
  let sectionOf (f : A 1) : Γ(doubleSolidTwist k 1,U) :=
    resT U (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection A 1 f)
  let xi : A 1 := ⟨MvPolynomial.X i, X_mem_one k 3 i⟩
  let p : A 1 := ⟨(MvPolynomial.X i)^1, Stacks.MorphismToProj.HomogeneousRatios.pow_mem (X_mem_one k 3 i) 1⟩
  have px : p = xi := Subtype.ext (pow_one _)
  have h : r • sectionOf p = sectionOf ⟨MvPolynomial.X j, X_mem_one k 3 j⟩ :=
    Stacks.AlgebraicGeometry.ProjChartGradedTriple.awayToSection_smul_degreeSection
      (𝒜 := A) (X_mem_one k 3 i) Nat.one_pos 1 (X_mem_one k 3 j) (X_mem_smul k 3 j)
  exact (congrArg (fun f => r • sectionOf f) px.symm).trans h

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

noncomputable abbrev doubleSolidRestrictedRatio (i : Fin 4) (j : Fin 5) :
    Γ(DoubleSolidAuxiliaryCover F, doubleSolidAuxiliaryBaseMap F ⁻¹ᵁ doubleSolidStandardOpen k i) :=
  resO (doubleSolidAuxiliary_coordinate_open F i).ge (ratio (doubleSolidAuxiliaryCoordinates F) i.castSucc j)

set_option maxRecDepth 6000 in
/-- The first four actual projective ratios are the original affine coordinates;
the fifth is a frame of the monic quartic chart over that affine base. -/
theorem doubleSolid_auxiliary_projective_chart (i : Fin 4) :
    let U := doubleSolidStandardOpen k i
    (∀ j : Fin 4, doubleSolidRestrictedRatio F i j.castSucc = (doubleSolidAuxiliaryBaseMap F).app U
      ((Proj.awayToSection (polyGrading k 3) (MvPolynomial.X i)).hom (coordFracAt k 3 i j))) ∧
    ∃ a : Γ(DoubleSolidBase k,U),
      let f := Polynomial.eval₂RingHom ((doubleSolidAuxiliaryBaseMap F).app U).hom
        (doubleSolidRestrictedRatio F i (Fin.last 4))
      Function.Surjective f ∧ RingHom.ker f = Ideal.span {Polynomial.X ^ 4 - Polynomial.C a} := by
  intro U
  let p := doubleSolidAuxiliaryBaseMap F
  let W := p ⁻¹ᵁ U
  let H := doubleSolidTwist k 1
  let N := doubleSolidTwist k (-1)
  let e := doubleSolidBaseNegativeDualIso k
  obtain ⟨b', norm, basis⟩ := doubleSolid_dualFrame H (doubleSolidBaseCoord i) (baseOpen_eq k i).ge
  let b : Γ(N,U) := e.inv.val.app (op U) b'
  have img : e.hom.val.app (op U) b = b' :=
    congrArg (fun t : dualSheaf H ⟶ dualSheaf H => t.val.app (op U) b') e.inv_hom_id
  let frame := doubleSolidTwicePullSection F (-1) U b
  let polar := doubleSolidAuxiliaryPolarDual F
  let value := fun c : Γ(doubleSolidAuxiliaryTwist F 1,W) =>
    evalAt (doubleSolidAuxiliaryTwist F (-1)) (polar.hom.val.app (op W) c) frame
  let s := doubleSolidAuxiliaryCoordinates F
  have linear (r : Γ(DoubleSolidAuxiliaryCover F,W)) (c : Γ(doubleSolidAuxiliaryTwist F 1,W)) :
      value (r • c) = r * value c := by
    exact (congrArg (fun v : Γ(dualSheaf (doubleSolidAuxiliaryTwist F (-1)),W) =>
      evalAt (doubleSolidAuxiliaryTwist F (-1)) v frame) (polar.hom.app_smul r c)).trans
      (evalAt_smul _ r _ frame)
  have ci (j : Fin 4) : value (resT W (s j.castSucc)) =
      p.app U (evalAt H b' (resT U (doubleSolidBaseCoord j))) :=
    (doubleSolid_eval_base_coordinate F j U b).trans (congrArg
      (fun a : Γ(dualSheaf H,U) => p.app U (evalAt H a (resT U (doubleSolidBaseCoord j)))) img)
  have vi : value (resT W (s i.castSucc)) = 1 :=
    (ci i).trans ((congrArg (p.app U).hom norm).trans (p.app U).hom.map_one)
  have ratios (j : Fin 5) : doubleSolidRestrictedRatio F i j = value (resT W (s j)) := by
    have h := congrArg value (resO_ratio_smul s (doubleSolidAuxiliary_coordinate_open F i).ge j)
    exact (by simpa only [linear, vi, mul_one, doubleSolidRestrictedRatio] using h)
  constructor
  · intro j
    refine (ratios j.castSucc).trans ((ci j).trans (congrArg (p.app U) ?_))
    let r : Γ(DoubleSolidBase k,U) :=
      (Proj.awayToSection (polyGrading k 3) (MvPolynomial.X i)).hom (coordFracAt k 3 i j)
    exact (congrArg (evalAt H b') (baseFraction_mul k i j).symm).trans
      ((evalAt_smul_right H r b' _).trans ((congrArg (r * ·) norm).trans (mul_one r)))
  · have hroot := (ratios (Fin.last 4)).trans (doubleSolid_eval_root_coordinate F U b)
    have hu : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (X_mem_one k 3 i) Nat.one_pos
    rw [hroot]
    exact doubleSolid_auxiliary_fourth_chart F ⟨U,hu⟩ b (doubleSolid_frame_iso e.symm U b' basis)

end FanoThreefolds

end

