import RationalCurves.TestRescaling
import RationalCurves.ParameterSubstitution

/-! When the two ambient tuples differ by a change of frame, the
universal property yields the change in the independent parameters. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {D E R S : Type u} {I U : Type} [Fintype I] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k : ℕ}

def Transports (α : D →+* R) (β : E →+* R) (c : R)
    (x : I → Trunc (Parameters k U D) (k+1)) (y : I → Trunc (Parameters k U E) (k+1))
    (φ : Parameters k U R →ₐ[R] Parameters k U R) : Prop :=
  ∀ b, φ (map β (block y b)) = C c * map α (block x b)

variable {x : I → Trunc (Parameters k U D) (k+1)}
  {y : I → Trunc (Parameters k U E) (k+1)}
  {α : D →+* R} {β : E →+* R} {c : R}
  {φ : Parameters k U R →ₐ[R] Parameters k U R}

theorem Transports.unique (h : Transports α β c x y φ) (g : Generates y)
    {ψ} (h' : Transports α β c x y ψ) : φ = ψ :=
  g.unique β fun i => (h i).trans (h' i).symm

theorem extend_parameters (β : E →+* R) (g : Parameters k U E →+* Parameters k U R)
    (he : g.comp C = C.comp β) :
    ∃ φ : Parameters k U R →ₐ[R] Parameters k U R, ∀ p, φ (map β p) = g p := by
  let φ : Parameters k U R →ₐ[R] Parameters k U R := aeval (fun i => g (X i))
  have e : φ.toRingHom.comp (map β) = g := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,map_C]
      exact (φ.commutes (β b)).trans (DFunLike.congr_fun he b).symm
    · intro i
      rw [RingHom.comp_apply,map_X]
      exact aeval_X _ _
  exact ⟨φ, DFunLike.congr_fun e⟩

theorem transport_exists {K : Type u} [Field K] {A J : Type*} {e : ℕ}
    (F : Family K D I A J e) (G : Family K E I A J e)
    (α : D →+* R) (β : E →+* R) (c : R)
    (base : α.comp F.κ = β.comp G.κ) (seed : ∀ j, β (G.s j) = c * α (F.s j))
    (eq : F.G = G.G) (poly : ∀ a, ∃ n, (F.G a).IsHomogeneous n)
    (forms : F.ω = G.ω) (hx : F.IsChart x) (hy : G.IsChart y) :
    ∃! φ, Transports α β c x y φ := by
  let z := multiply (C c) (push (map α) (k+1) ∘ x)
  have hx' : F.test (C.comp α) (push (map α) (k+1) ∘ x) := by
    have e : (map α : Parameters k U D →+* Parameters k U R).comp C =
        C.comp α := RingHom.ext fun _ => map_C _ _
    rw [← e]
    exact F.test_push _ _ _ hx.1
  have hz : G.test (C.comp β) z := by
    have he : (C.comp α).comp F.κ = (C.comp β : E →+* Parameters k U R).comp G.κ := by
      rw [RingHom.comp_assoc,base,RingHom.comp_assoc]
    refine F.test_transport G _ _ _ he ?_ eq poly forms _ hx'
    intro j
    rw [RingHom.comp_apply,seed,map_mul,RingHom.comp_apply]
  obtain ⟨g,hg,_⟩ := hy.classifies _ (G.vanishing_record hz)
  have hgc : g.comp C = C.comp β := by
    apply RingHom.ext
    intro b
    have he := DFunLike.congr_fun hg (C b)
    rw [RingHom.comp_apply,record_C,record_C] at he
    exact he
  obtain ⟨φ,hφ⟩ := extend_parameters β g hgc
  have hf : Transports α β c x y φ := by
    intro b
    rw [hφ]
    have he := DFunLike.congr_fun hg (X b)
    rw [RingHom.comp_apply,record_X,record_X] at he
    rw [he,show block z b = _ from multiply_block _ _ _,block_push]
  exact ⟨φ,hf,fun ψ hψ => hψ.unique hy.surjective hf⟩

end
end RationalCurves.Jets
