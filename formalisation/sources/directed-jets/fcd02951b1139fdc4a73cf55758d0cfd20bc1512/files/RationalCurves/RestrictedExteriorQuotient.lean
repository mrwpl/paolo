import RationalCurves.KernelOnBigOpen
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorPowerTopLocallyFree

/-! Pass from restriction of the quotient to its pullback, descend
the map and detect nonvanishing on a line frame. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800

variable {X C Y : Scheme.{u}} [IsIntegral C] {A S : C.Modules}

theorem nonzero [A.IsLineBundle] (t : A ⟶ S) [Mono t] : t ≠ 0 := by
  intro ht
  have e : 𝟙 A = 0 := (cancel_mono t).mp (by rw [ht,Category.id_comp,Limits.zero_comp])
  let x := genericPoint C
  obtain ⟨W,_,hw,v,hv⟩ := exists_frame_le A (show x ∈ (⊤ : C.Opens) from trivial)
  have : Nonempty W := ⟨x,hw⟩
  let a := hv.coordEquiv le_rfl
  obtain ⟨w,hw'⟩ := a.surjective 1
  have z : w = 0 := congrArg (fun u : A ⟶ A => u.app W w) e
  exact one_ne_zero (α := Γ(C,W)) (hw'.symm.trans (by rw [z,map_zero]))

variable (f : C ⟶ X) (U : C.Opens) (hu : Nonempty U)
  (l : Y ⟶ X) (g : U.toScheme ⟶ Y) (e : U.ι ≫ f = g ≫ l)
  {M L : X.Modules} [L.IsLineBundle] {D : Y.Modules}
  (p : (Scheme.Modules.pullback l).obj M ⟶ D) (s : ℕ)
  (a : moduleExteriorPower Y D s ≅ (Scheme.Modules.pullback l).obj L)
  (φ : moduleExteriorPower X M s ⟶ L)
  (h : (Scheme.Modules.pullback l).map φ = quotient l p s a)
  (q : (Scheme.Modules.pullback f).obj M ⟶ S)
  (b : S.restrict U.ι ≅ (Scheme.Modules.pullback g).obj D)
  (hb : (restrictFunctor U.ι).map q ≫ b.hom =
    ((restrictFunctorIsoPullback U.ι).app _).hom ≫ BaseSquare.transported f U.ι l g e M p)

include hu h hb in
theorem factor [Epi q] [(moduleExteriorPower C S s).IsLineBundle] :
    ∃ t : moduleExteriorPower C S s ⟶ (Scheme.Modules.pullback f).obj L,
      moduleExteriorMap C s q ≫ t = alongCurve f s φ ∧ Mono t ∧ t ≠ 0 ∧
        IsIso ((Scheme.Modules.pullback U.ι).map t) := by
  let v := restrictFunctorIsoPullback U.ι
  let z := (v.app S).symm ≪≫ b
  have e' : (Scheme.Modules.pullback U.ι).map q ≫ z.hom =
      BaseSquare.transported f U.ι l g e M p := by
    rw [← cancel_epi (v.hom.app _), ← Category.assoc,← v.hom.naturality, Category.assoc]
    change _ ≫ (v.app S).hom ≫ (v.app S).inv ≫ b.hom = _
    rw [Iso.hom_inv_id_assoc]
    exact hb
  have := epi s q
  let c := compare f U.ι l g e s a z
  obtain ⟨t,ht,hm,hi⟩ := descend hu (moduleExteriorMap C s q)
    (alongCurve f s φ) c (agrees f U.ι l g e p s a φ h q z e')
  exact ⟨t,ht,hm,nonzero t,by rw [hi]; infer_instance⟩

end
end RationalCurves.Wedge
