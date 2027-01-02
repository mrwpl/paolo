import RationalCurves.JetsOverCurve

/-! Identify two quotient sheaves by testing their kernels
on a basis. Only the first needs sectionwise lifts on this basis. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace RationalCurves.QuotientBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {G : X.Opens → Prop}
  (cover : ∀ U : X.Opens, ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ G V)
  {M N L : X.Modules}

include cover in
theorem zero (q : M ⟶ N) (h : ∀ V : X.Opens, G V → ∀ s : Γ(M,V), q.app V s = 0) :
    q = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  choose V hv using fun x : U => cover U x.val x.property
  have hc : U ≤ iSup V := fun x hx => TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨x,hx⟩,(hv ⟨x,hx⟩).1⟩
  let S : TopCat.Sheaf Ab X := ⟨_,N.isSheaf⟩
  refine S.eq_of_locally_eq' V U (fun x => homOfLE (hv x).2.1) hc _ _ (fun x => ?_)
  have a := (hv x).2.1
  have e := PresheafOfModules.naturality_apply q.val (homOfLE a).op s
  refine e.symm.trans ?_
  change q.app (V x) (M.res a s) = N.res a 0
  rw [h _ (hv x).2.2]
  exact (map_zero (N.presheaf.map (homOfLE a).op).hom).symm

include cover in
theorem epi (q : M ⟶ N)
    (surj : ∀ V : X.Opens, G V → Function.Surjective (q.app V)) : Epi q := by
  apply Preadditive.epi_of_cancel_zero
  intro Z g eq
  apply zero cover
  intro V hg s
  obtain ⟨u,rfl⟩ := surj V hg s
  exact congrArg (fun t : M ⟶ Z => t.app V u) eq

include cover in
theorem annihilates (q : M ⟶ N) (p : M ⟶ L)
    (h : ∀ V : X.Opens, G V → ∀ s : Γ(M,V), q.app V s = 0 → p.app V s = 0) :
    kernel.ι q ≫ p = 0 := by
  apply zero cover
  intro V hg s
  exact h V hg ((kernel.ι q).app V s)
    (congrArg (fun t : kernel q ⟶ N => t.app V s) (kernel.condition q))

include cover in
theorem compare (q : M ⟶ N) (p : M ⟶ L) [Epi p]
    (surj : ∀ V : X.Opens, G V → Function.Surjective (q.app V))
    (h : ∀ V : X.Opens, G V → ∀ s : Γ(M,V), q.app V s = 0 ↔ p.app V s = 0) :
    ∃ e : N ≅ L, q ≫ e.hom = p := by
  have := epi cover q surj
  let a := annihilates cover q p fun V hg s => (h V hg s).mp
  let b := annihilates cover p q fun V hg s => (h V hg s).mpr
  refine ⟨⟨Abelian.epiDesc q p a,Abelian.epiDesc p q b,?_,?_⟩,Abelian.comp_epiDesc q p a⟩
  · rw [← cancel_epi q,← Category.assoc,Abelian.comp_epiDesc,Abelian.comp_epiDesc,Category.comp_id]
  · rw [← cancel_epi p,← Category.assoc,Abelian.comp_epiDesc,Abelian.comp_epiDesc,Category.comp_id]

end
end RationalCurves.QuotientBasis
