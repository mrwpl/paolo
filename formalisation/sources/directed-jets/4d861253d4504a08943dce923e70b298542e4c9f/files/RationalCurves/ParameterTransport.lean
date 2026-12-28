import RationalCurves.TupleTransport

/-! The coordinate changes form a cocycle and commute with restriction
of the coefficient ring. The latter statement allows arbitrary pullback. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {D E R S : Type u} {I U : Type} [Fintype I] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k : ℕ}

variable {x : I → Trunc (Parameters k U D) (k+1)}
  {y : I → Trunc (Parameters k U E) (k+1)}
  {α : D →+* R} {β : E →+* R} {c : R}
  {φ : Parameters k U R →ₐ[R] Parameters k U R}

theorem Transports.self (α : D →+* R) (x : I → Trunc (Parameters k U D) (k+1)) :
    Transports α α 1 x x (AlgHom.id R _) := by
  intro i
  rw [map_one,one_mul]
  rfl

theorem Transports.comp {T : Type u} [CommRing T]
    {z : I → Trunc (Parameters k U T) (k+1)}
    {γ : T →+* R} {d : R} {ψ : Parameters k U R →ₐ[R] Parameters k U R}
    (h : Transports α β c x y φ) (h' : Transports β γ d y z ψ) :
    Transports α γ (c*d) x z (φ.comp ψ) := by
  intro i
  rw [AlgHom.comp_apply,h' i,map_mul,h i,show φ (C d) = C d from φ.commutes d,
    map_mul,mul_assoc,mul_left_comm]

theorem Transports.naturality (h : Transports α β c x y φ)
    (g : Generates y) (f : R →+* S) {ψ : Parameters k U S →ₐ[S] Parameters k U S}
    (h' : Transports (f.comp α) (f.comp β) (f c) x y ψ) (p : Parameters k U R) :
    map f (φ p) = ψ (map f p) := by
  let F := (map f : Parameters k U R →+* Parameters k U S).comp φ.toRingHom
  let G := ψ.toRingHom.comp (map f)
  have hc (r : R) : F (C r) = G (C r) := by
    change map f (φ (C r)) = ψ (map f (C r))
    rw [show φ (C r) = C r from φ.commutes r, map_C]
    exact (ψ.commutes _).symm
  have he (q : Parameters k U E) : F (map β q) = G (map β q) := by
    refine g.induct q (fun z => F (map β z) = G (map β z)) ?_ ?_ ?_ ?_
    · intro e; rw [map_C,hc]
    · intro i
      change map f (φ (map β (block y i))) = ψ (map f (map β (block y i)))
      rw [h i,map_mul,map_C,map_map,map_map,h' i]
    · intro a b ha hb; rw [map_add,map_add,map_add,ha,hb]
    · intro a b ha hb; rw [map_mul,map_mul,map_mul,ha,hb]
  have e : F = G := by
    apply MvPolynomial.ringHom_ext hc
    intro i
    simpa only [map_X] using he (X i)
  exact DFunLike.congr_fun e p

end
end RationalCurves.Jets
