import RationalCurves.DensityOfSections
import RationalCurves.WedgeQuotient

/-! Kill a kernel on the entire integral scheme by testing maps
to the line bundle on a nonempty open. Descend through the epi
and prove injectivity of the resulting map of lines. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3400

variable {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} (hu : Nonempty U)
  {A N L : C.Modules} [L.IsLineBundle]

include hu in
theorem detected {p q : A ⟶ L}
    (e : (Scheme.Modules.pullback U.ι).map p = (Scheme.Modules.pullback U.ι).map q) :
    p = q := by
  let h := restrictFunctorIsoPullback U.ι
  have he : (restrictFunctor U.ι).map p = (restrictFunctor U.ι).map q := by
    rw [← cancel_mono (h.hom.app L),h.hom.naturality,h.hom.naturality,e]
  have hV (V : C.Opens) : p.app (U ⊓ V) = q.app (U ⊓ V) := by
    have a := congrArg (fun r => r.app (U.ι ⁻¹ᵁ V)) he
    change p.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) = q.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) at a
    rwa [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι] at a
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  let S : TopCat.Sheaf Ab C := ⟨_,L.isSheaf⟩
  let W : V → C.Opens := fun _ => U ⊓ V
  by_cases hv : Nonempty V
  · have hw : Nonempty (U ⊓ V : C.Opens) := Set.nonempty_coe_sort.mpr
      (nonempty_preirreducible_inter U.isOpen V.isOpen (Set.nonempty_coe_sort.mp hu)
        (Set.nonempty_coe_sort.mp hv))
    apply DirectImage.line_injective L (inf_le_right : U ⊓ V ≤ V) hw
    rw [← Pfaffian.res_apply,← Pfaffian.res_apply,hV]
  · exact S.eq_of_locally_eq' W V (fun _ => homOfLE inf_le_right)
      (fun x hx => (hv ⟨⟨x,hx⟩⟩).elim) _ _ (fun x => (hv ⟨x⟩).elim)

variable (q : A ⟶ N) [Epi q] (ψ : A ⟶ L)
  (a : (Scheme.Modules.pullback U.ι).obj N ≅ (Scheme.Modules.pullback U.ι).obj L)
  (h : (Scheme.Modules.pullback U.ι).map q ≫ a.hom = (Scheme.Modules.pullback U.ι).map ψ)

include hu h in
theorem kill : kernel.ι q ≫ ψ = 0 := by
  apply detected hu
  rw [Functor.map_comp,← h,← Category.assoc,← Functor.map_comp,kernel.condition,
    Functor.map_zero,zero_comp,Functor.map_zero]

include hu h in
theorem descend [N.IsLineBundle] :
    ∃ t : N ⟶ L, q ≫ t = ψ ∧ Mono t ∧ (Scheme.Modules.pullback U.ι).map t = a.hom := by
  let t := Abelian.epiDesc q ψ (kill hu q ψ a h)
  have ht : q ≫ t = ψ := Abelian.comp_epiDesc _ _ _
  let F := Scheme.Modules.pullback U.ι
  have : F.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (pullbackPushforwardAdjunction U.ι)
  have e : F.map t = a.hom := by
    apply (cancel_epi (F.map q)).mp
    rw [← F.map_comp,ht,h]
  refine ⟨t,ht,⟨?_⟩,e⟩
  intro Z g b he
  apply detected hu
  apply (cancel_mono a.hom).mp
  rw [← e,← F.map_comp,← F.map_comp,he]

end
end RationalCurves.Wedge
