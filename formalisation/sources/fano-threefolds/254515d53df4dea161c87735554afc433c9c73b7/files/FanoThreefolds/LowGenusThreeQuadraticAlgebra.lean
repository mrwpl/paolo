import FanoThreefolds.PanelEGenusTwoSexticRecognition

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AffineAlgebraEquivalence (pushforwardAlgebra)

universe u

namespace FanoThreefolds.LowGenus

private noncomputable abbrev coverModule {X S : Scheme.{u}} (p : X ⟶ S) :=
  (Scheme.Modules.pushforward p).obj (doubleCoverStructure X)

private theorem map_mul_of_even_odd
    {R B C M : Type*} [CommRing R] [CommRing B] [CommRing C]
    (a : R →+* B) (b : R →+* C) (f : B →+ C) (j : M → B)
    (base : ∀ r, f (a r) = b r) (scalar : ∀ r x, f (a r * x) = b r * f x)
    (cover : Function.Surjective (fun t : R × M => a t.1 + j t.2))
    (odd : ∀ x y, f (j x * j y) = f (j x) * f (j y)) :
    ∀ s t, f (s * t) = f s * f t := by
  intro s t
  obtain ⟨⟨r,x⟩,rfl⟩ := cover s
  obtain ⟨⟨q,y⟩,rfl⟩ := cover t
  simp only [add_mul, mul_add, map_add, mul_comm (j x) (a q), scalar, odd, base]
  ring

/-- An even/odd module splitting and its multiplication identify the actual sheaf of algebras. -/
theorem cyclicAlgebra_of_oddProduct {X S : Scheme.{u}} (π : X ⟶ S) (N : S.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property N]
    (σ : (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (2 : ℤ) ⟶ doubleCoverStructure S)
    (i : N ⟶ coverModule π) (B : coverModule π ≅ doubleCoverStructure S ⊞ N)
    (evenId : biprod.inl ≫ B.inv = doubleCoverUnitHom π)
    (oddId : biprod.inr ≫ B.inv = i)
    (product : ∀ (U : S.Opens) (x y : Γ(N,U)),
      let D := MMP.Mori.cyclicCoverSituation N
      let h := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
      doubleCoverSectionFunction π i U x * doubleCoverSectionFunction π i U y =
        π.app U (σ.val.app (op U) ((D.symmetricAlgebra.mul 1 1).app (op U) (h x) (h y)))) :
    Nonempty (pushforwardAlgebra π ≅ MMP.Mori.cyclicCoverAlgebra N 2 σ) := by
  classical
  let p := MMP.Mori.cyclicCoverToBase N 2 σ
  let j := cyclicDoubleOddInclusion N σ
  let T := doubleCoverPushforwardIso N σ
  let e : coverModule p ≅ coverModule π := T ≪≫ B.symm
  have even : doubleCoverUnitHom p ≫ e.hom = doubleCoverUnitHom π := by
    calc
      doubleCoverUnitHom p ≫ e.hom = (biprod.inl ≫ T.inv) ≫ e.hom :=
        congrArg (fun f : doubleCoverStructure S ⟶ coverModule p => f ≫ e.hom)
          (doubleCoverPushforwardIso_even N σ).symm
      _ = biprod.inl ≫ B.inv := by simp [e]
      _ = _ := evenId
  have odd : j ≫ e.hom = i := by
    calc
      j ≫ e.hom = (biprod.inr ≫ T.inv) ≫ e.hom :=
        congrArg (fun f : N ⟶ coverModule p => f ≫ e.hom) (doubleCoverPushforwardIso_odd N σ).symm
      _ = biprod.inr ≫ B.inv := by simp [e]
      _ = _ := oddId
  let φ (U : S.Opens) : Γ(MMP.Mori.cyclicCover N 2 σ,p ⁻¹ᵁ U) →+ Γ(X,π ⁻¹ᵁ U) :=
    (e.hom.val.app (op U)).hom.toAddMonoidHom
  have hbase (U : S.Opens) (r : Γ(S,U)) : φ U (p.app U r) = π.app U r :=
    congrArg (fun f : doubleCoverStructure S ⟶ coverModule π => f.val.app (op U) r) even
  have hodd (U : S.Opens) (x : Γ(N,U)) :
      φ U (cyclicDoubleOddFunction N σ U x) = doubleCoverSectionFunction π i U x :=
    congrArg (fun f : N ⟶ coverModule π => f.val.app (op U) x) odd
  have hone (U : S.Opens) : φ U 1 = 1 :=
    (congrArg (φ U) (p.app U).hom.map_one.symm).trans ((hbase U 1).trans (π.app U).hom.map_one)
  have hmul (U : S.Opens) := map_mul_of_even_odd (p.app U).hom (π.app U).hom (φ U)
    (cyclicDoubleOddFunction N σ U) (hbase U)
    (fun r x => (e.hom.val.app (op U)).hom.map_smul r x) (cyclicDoubleEvenOdd_bijective N σ U).2
    (fun x y => (congrArg (φ U) (cyclicDoubleOdd_mul N σ U x y)).trans <|
      ((hbase U _).trans (product U x y).symm).trans <|
        congrArg₂ (fun v w : Γ(X,π ⁻¹ᵁ U) => v*w) (hodd U x).symm (hodd U y).symm)
  let A := pushforwardAlgebra p
  let C := pushforwardAlgebra π
  let f : A ⟶ C := Stacks.RelativeSpec.AlgebraSheaf.homOfMultiplicative
    (A := A) (B := C) e.hom (fun U => hone U.unop) (fun U => hmul U.unop)
  letI (U : S.Opensᵒᵖ) : IsIso (f.right.hom.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (((_root_.SheafOfModules.evaluation S.ringCatSheaf U).mapIso e).toLinearEquiv.bijective)
  letI : IsIso f.right.hom := NatIso.isIso_of_isIso_app _
  let iso : A ≅ C := Under.isoMk (ObjectProperty.isoMk _ (asIso f.right.hom)) (Under.w f)
  exact ⟨iso.symm⟩

end FanoThreefolds.LowGenus
