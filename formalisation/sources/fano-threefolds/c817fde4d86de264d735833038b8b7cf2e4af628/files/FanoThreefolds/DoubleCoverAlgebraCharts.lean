module
public import MMP.AlgebraicGeometry.Divisor.CyclicCoverCharts
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Algebra
import all MMP.AlgebraicGeometry.Singularities.CyclicCover.Algebra

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open MMP.Mori (cyclicCoverAlgebraIncl cyclicCoverAlgebraIncl_self)

universe u
namespace FanoThreefolds

variable {S : Scheme.{u}} (N : S.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property N]
  (σ : (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (2 : ℤ) ⟶
    _root_.SheafOfModules.unit S.ringCatSheaf)

/-- The cyclic algebra's homogeneous inclusions commute with restriction. -/
theorem cyclicDoublePiece_restrict (n : ℕ) (U V : S.Opens) (h : V ≤ U)
    (x : ((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (n : ℤ)).val.obj (op U)) :
    cyclicCoverAlgebraIncl N 2 σ n V
        (((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (n : ℤ)).val.map (homOfLE h).op x) =
      (MMP.Mori.cyclicCover N 2 σ).presheaf.map
        (homOfLE ((MMP.Mori.cyclicCoverToBase N 2 σ).preimage_mono h)).op
        (cyclicCoverAlgebraIncl N 2 σ n U x) :=
  MMP.Mori.incl_nat N 2 σ n U V h x

/-- The homogeneous inclusion, assembled into an actual morphism of sheaves of modules. -/
noncomputable def cyclicDoublePieceHom (n : ℕ) :
    (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (MMP.Mori.cyclicCoverToBase N 2 σ)).obj
        (_root_.SheafOfModules.unit (MMP.Mori.cyclicCover N 2 σ).ringCatSheaf) := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    let M : ModuleCat.{u} (S.ringCatSheaf.obj.obj U) :=
      ((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (n : ℤ)).val.obj U
    let A : ModuleCat.{u} (S.ringCatSheaf.obj.obj U) :=
      ((Scheme.Modules.pushforward (MMP.Mori.cyclicCoverToBase N 2 σ)).obj
        (_root_.SheafOfModules.unit (MMP.Mori.cyclicCover N 2 σ).ringCatSheaf)).val.obj U
    exact ConcreteCategory.ofHom (X := M) (Y := A)
      { toFun := cyclicCoverAlgebraIncl N 2 σ n U.unop
        map_add' := (MMP.Mori.cyclicCoverAlgebra_decomposition N 2 (by decide) σ U.unop).2.1 n
        map_smul' := (MMP.Mori.cyclicCoverAlgebra_decomposition N 2 (by decide) σ U.unop).2.2.1 n }
  · intro U V f
    ext x
    exact cyclicDoublePiece_restrict N σ n U.unop V.unop f.unop.le x

/-- Inclusion of the odd coordinate into the actual direct-image algebra. -/
noncomputable def cyclicDoubleOddInclusion :
    N ⟶ (Scheme.Modules.pushforward (MMP.Mori.cyclicCoverToBase N 2 σ)).obj
      (_root_.SheafOfModules.unit (MMP.Mori.cyclicCover N 2 σ).ringCatSheaf) :=
  ((MMP.Mori.cyclicCoverSituation N).symmetricPieceIsoTensorPower 1).inv ≫ cyclicDoublePieceHom N σ 1

private theorem cyclicDoubleDegreeZero (U : S.Opens)
    (x : ((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece 0).val.obj (op U)) :
    cyclicCoverAlgebraIncl N 2 σ 0 U x =
      (MMP.Mori.cyclicCoverToBase N 2 σ).app U
        ((MMP.Mori.cyclicCoverSituation N).symmetricPieceZeroIso.hom.val.app (op U) x) := by
  let D := MMP.Mori.cyclicCoverSituation N
  let r := D.symmetricPieceZeroIso.hom.val.app (op U) x
  have h := _root_.SheafOfModules.GradedAlgebra.eq_smul_one_of_isoUnit D.symmetricAlgebra
    D.symmetricPieceZeroIso D.symmetricPieceZeroIso_hom_one (op U) x r rfl
  have e : D.totalFunction 0 U x = (D.totalSpaceToBase.app U).hom r :=
    (congrArg (D.totalFunction 0 U) h.symm).trans (D.totalFunction_smul_one U r)
  exact congrArg (fun y => (MMP.Mori.cyclicCoverIdeal N 2
    σ).subschemeι.app (D.totalSpaceToBase ⁻¹ᵁ U) y) e

/-- Odd sections interpreted in the ring of actual functions on the preimage. -/
noncomputable def cyclicDoubleOddFunction (U : S.Opens) (x : Γ(N, U)) :
    (MMP.Mori.cyclicCover N 2 σ).presheaf.obj (op ((MMP.Mori.cyclicCoverToBase N 2 σ) ⁻¹ᵁ U)) :=
  (cyclicDoubleOddInclusion N σ).val.app (op U) x

theorem cyclicDoubleOddFunction_apply (U : S.Opens) (x : Γ(N, U)) :
    cyclicDoubleOddFunction N σ U x = cyclicCoverAlgebraIncl N 2 σ 1 U
      (((MMP.Mori.cyclicCoverSituation N).symmetricPieceIsoTensorPower 1).inv.val.app (op U) x) :=
  rfl

/-- Every function on the preimage has a unique even part and odd part. -/
theorem cyclicDoubleEvenOdd_bijective (U : S.Opens) :
    Function.Bijective (fun a : Γ(S, U) × Γ(N, U) =>
      (MMP.Mori.cyclicCoverToBase N 2 σ).app U a.1 +
        cyclicDoubleOddFunction N σ U a.2) := by
  let D := MMP.Mori.cyclicCoverSituation N
  let α : Fin 2 → Type u := fun i => (D.symmetricAlgebra.piece ((i : ℕ) : ℤ)).val.obj (op U)
  let e₀ := ((_root_.SheafOfModules.evaluation S.ringCatSheaf (op U)).mapIso
    D.symmetricPieceZeroIso).toLinearEquiv
  let e₁ := ((_root_.SheafOfModules.evaluation S.ringCatSheaf (op U)).mapIso
    (D.symmetricPieceIsoTensorPower 1)).toLinearEquiv
  let e : ((i : Fin 2) → α i) ≃ Γ(S, U) × Γ(N, U) :=
    (piFinTwoEquiv α).trans (e₀.toEquiv.prodCongr e₁.toEquiv)
  let A := fun a : Γ(S, U) × Γ(N, U) =>
    (MMP.Mori.cyclicCoverToBase N 2 σ).app U a.1 +
      cyclicDoubleOddFunction N σ U a.2
  have fac : (fun v => ∑ i : Fin 2, cyclicCoverAlgebraIncl N 2 σ (i : ℕ) U (v i)) = A ∘ e := by
    funext v
    rw [Fin.sum_univ_two]
    change cyclicCoverAlgebraIncl N 2 σ 0 U (v 0) + cyclicCoverAlgebraIncl N 2 σ 1 U (v 1) =
      (MMP.Mori.cyclicCoverToBase N 2 σ).app U (e₀ (v 0)) +
        cyclicDoubleOddFunction N σ U (e₁ (v 1))
    have odd : cyclicDoubleOddFunction N σ U (e₁ (v 1)) =
        cyclicCoverAlgebraIncl N 2 σ 1 U (v 1) :=
      (cyclicDoubleOddFunction_apply N σ U (e₁ (v 1))).trans
        (congrArg (cyclicCoverAlgebraIncl N 2 σ 1 U) (e₁.symm_apply_apply (v 1)))
    exact congrArg₂
      (fun a b : (MMP.Mori.cyclicCover N 2 σ).presheaf.obj
        (op ((MMP.Mori.cyclicCoverToBase N 2 σ) ⁻¹ᵁ U)) => a + b)
      (cyclicDoubleDegreeZero N σ U (v 0)) odd.symm
  have hj := (MMP.Mori.cyclicCoverAlgebra_decomposition N 2 (by decide) σ U).1
  rw [fac] at hj
  change Function.Bijective A
  exact ⟨fun {x y} eq => by
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact congrArg e (hj.1 eq),
    fun z => by obtain ⟨a, ha⟩ := hj.2 z; exact ⟨e a, ha⟩⟩

/-- Multiplication of the two odd components is the supplied symmetric-square pairing. -/
theorem cyclicDoubleOdd_mul (U : S.Opens) (x y : Γ(N, U)) :
    cyclicDoubleOddFunction N σ U x *
      cyclicDoubleOddFunction N σ U y =
      (MMP.Mori.cyclicCoverToBase N 2 σ).app U (σ.val.app (op U)
        (((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.mul 1 1).app (op U)
          (((MMP.Mori.cyclicCoverSituation N).symmetricPieceIsoTensorPower 1).inv.val.app (op U) x)
          (((MMP.Mori.cyclicCoverSituation N).symmetricPieceIsoTensorPower 1).inv.val.app (op U) y))) := by
  let e := ((MMP.Mori.cyclicCoverSituation N).symmetricPieceIsoTensorPower 1).inv.val.app (op U)
  rw [cyclicDoubleOddFunction_apply, cyclicDoubleOddFunction_apply]
  have h := ((MMP.Mori.cyclicCoverAlgebra_decomposition N 2 (by decide) σ U).2.2.2.1
    1 1 (e x) (e y)).trans (MMP.Mori.cyclicCoverAlgebraIncl_self N 2 σ U _)
  first
  | exact h
  | simpa only [e, Nat.cast_one, eqToHom_refl] using h

end FanoThreefolds
end
