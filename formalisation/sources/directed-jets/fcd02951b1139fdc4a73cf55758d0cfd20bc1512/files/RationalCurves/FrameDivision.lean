import RationalCurves.TwistedFrame

/-! Tensor division on an arbitrary open when the second line is
trivial there. The first line need only have frames locally. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

variable {M L : Y.Modules} {U V W : Y.Opens} {e : Γ(L,U)}

theorem tensor_res (h : V ≤ U) (x : Γ(M,U)) (y : Γ(L,U)) :
    (moduleTensor M L).res h (moduleTensorSection x y) =
      moduleTensorSection (M.res h x) (L.res h y) :=
  moduleTensorSection_restrict (homOfLE h) x y

theorem tensor_bij {b : Γ(M,V)} (f : IsFrame M V b) (g : IsFrame L U e)
    (h : W ≤ V) (a : W ≤ U) :
    Function.Bijective (fun t : Γ(M,W) => moduleTensorSection t (L.res a e)) := by
  let n := Twist.subchart (Twist.chart g) a
  let m := Twist.subchart (Twist.chart f) h
  let E := (m.tensor n).coord W le_rfl
  have eq : ∀ t : Γ(M,W), E (moduleTensorSection t (L.res a e)) = m.coord W le_rfl t := by
    intro t
    rw [show E = (m.tensor n).coord W le_rfl from rfl, m.tensor_pure]
    change _ * g.coord a (L.res a e) = _
    rw [g.coord_frame,mul_one]
  constructor
  · intro p q hp
    apply (m.coord W le_rfl).injective
    exact (eq p).symm.trans ((congrArg E hp).trans (eq q))
  · intro z
    obtain ⟨s,hs⟩ := (m.coord W le_rfl).surjective (E z)
    exact ⟨s,E.injective ((eq s).trans hs)⟩

theorem divide (M : Y.Modules) [M.IsLineBundle] (g : IsFrame L U e)
    (z : Γ(moduleTensor M L,U)) : ∃ t : Γ(M,U), moduleTensorSection t e = z := by
  choose W hW hx v hv using fun x : U => exists_frame_le M x.property
  have hc : U ≤ iSup W := fun x y => Opens.mem_iSup.mpr ⟨⟨x,y⟩,hx ⟨x,y⟩⟩
  let P := moduleTensor M L
  choose t ht using fun x => (tensor_bij (hv x) g le_rfl (hW x)).surjective (P.res (hW x) z)
  change ∀ x, moduleTensorSection (t x) (L.res (hW x) e) = P.res (hW x) z at ht
  have ht' (x : U) {A : Y.Opens} (a : A ≤ W x) :
      moduleTensorSection (M.res a (t x)) (L.res (a.trans (hW x)) e) =
        P.res (a.trans (hW x)) z := by
    rw [← L.res_res a (hW x),← tensor_res,ht x,P.res_res]
  have comp : TopCat.Presheaf.IsCompatible M.presheaf W t := by
    intro x y
    exact (tensor_bij (hv x) g (inf_le_left : W x ⊓ W y ≤ W x)
      (inf_le_left.trans (hW x))).injective
      ((ht' x inf_le_left).trans (ht' y inf_le_right).symm)
  let Q : TopCat.Sheaf Ab Y := ⟨_,M.isSheaf⟩
  obtain ⟨s,hs,-⟩ := Q.existsUnique_gluing' W U (fun x => homOfLE (hW x)) hc t comp
  refine ⟨s,?_⟩
  let N : TopCat.Sheaf Ab Y := ⟨_,P.isSheaf⟩
  refine N.eq_of_locally_eq' W U (fun x => homOfLE (hW x)) hc _ _ (fun x => ?_)
  change P.res (hW x) _ = P.res (hW x) z
  rw [tensor_res,show M.res (hW x) s = t x from hs x]
  exact ht x

end
end RationalCurves.Fibre
