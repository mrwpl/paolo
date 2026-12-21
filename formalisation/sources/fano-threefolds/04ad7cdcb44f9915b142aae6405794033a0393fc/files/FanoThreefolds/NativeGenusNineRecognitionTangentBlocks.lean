import FanoThreefolds.NativeGenusNineRecognitionJetSpan

open Module MvPolynomial
universe u v w t s
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound.Products Sym Leading

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W] {T : Type t} [AddCommGroup T] [Module k T]
  {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]

theorem Leading.Witnesses.map {z w : V} {b l : Six V} (test : Witnesses k z b l w)
    (e : V ≃ₗ[k] T) : Witnesses k (e z) (e ∘ b) (e ∘ l) (e w) := by
  refine ⟨(e.map_eq_zero_iff).not.mpr test.nz,?_,?_,?_,?_⟩
  · intro P hz hw hb hl
    have all : P.comap e.toLinearMap = ⊤ := test.span _ hz hw hb hl
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (show x ∈ P.comap e.toLinearMap from all.ge Submodule.mem_top)
  · intro x
    obtain ⟨ρ,hz,hb⟩ := test.free x
    exact ⟨ρ.comp e.symm.toLinearMap,by simpa using hz,
      by simpa [Function.comp_def] using hb⟩
  · obtain ⟨ρ,hz,hb,hl,hw⟩ := test.point
    refine ⟨ρ.comp e.symm.toLinearMap,by simpa using hz,?_,?_,by simpa using hw⟩
    · simpa [Function.comp_def] using hb
    · simpa [Function.comp_def] using hl
  · obtain ⟨ρ,x,d,hz,hb,ind,ne,eq⟩ := test.tangent
    refine ⟨ρ.comp e.symm.toLinearMap,x,d,by simpa using hz,?_,ind,ne,?_⟩
    · simpa [Function.comp_def] using hb
    · simpa [Function.comp_def] using eq

/-- Transfer the adjugate identities between any two readings of the same
linear system, using the product reading only in degree two. -/
theorem Sym.Graph.transfer {D : Type s} [CommRing D] [IsDomain D] [Algebra k D]
    (μ : V →ₗ[k] V →ₗ[k] T) (A : V →ₗ[k] R) (B : T →ₗ[k] R)
    (ib : Function.Injective B) (mul : ∀ x y, B (μ x y) = A x * A y)
    (C : V →ₗ[k] D) (E : T →ₗ[k] D) (prod : ∀ x y, E (μ x y) = C x * C y)
    {z w : V} {b l : Six V} (nz : C z ≠ 0) (h : Graph (A z) (A ∘ b) (A ∘ l) (A w)) :
    Graph (C z) (C ∘ b) (C ∘ l) (C w) := by
  apply graph_of_trace nz
  · funext i
    have id : minor μ b i = μ z (l i) := ib
      ((minor_read μ A B mul _ _).trans ((congrFun h.cof_b i).trans (mul z (l i)).symm))
    exact (minor_read μ C E prod _ _).symm.trans ((congrArg E id).trans (prod _ _))
  · have eq : entry μ b l 0 0 = μ z w := by
      apply ib
      rw [entry_read μ A B mul,h.mix,mul,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact (entry_read μ C E prod b l 0 0).symm.trans ((congrArg E eq).trans (prod z w))

/-- Recover the two symmetric blocks and both scalar coordinates on the
original section space. The lifting hypothesis only concerns points of the
given net off the exceptional Veronese. -/
theorem tangent_blocks [IsAlgClosed k] [CharZero k]
    (μ : V →ₗ[k] V →ₗ[k] T) (A : V →ₗ[k] R) (B : T →ₗ[k] R)
    (ia : Function.Injective A) (ib : Function.Injective B)
    (mul : ∀ x y, B (μ x y) = A x * A y)
    (U : Seven k →ₗ[k] V) (inj : Function.Injective U)
    (r : Seven k →ₗ[k] PlaneForms k 2) (onto : Function.Surjective r)
    (I : Seven k →ₗ[k] W) (J : W →ₗ[k] V) (ij : Function.Injective J)
    (jets : Jets U r A I J)
    (φ : MvPolynomial (Fin 7) k →ₐ[k] R)
    (read : ∀ L : Seven k, A (U L) = φ L.val)
    (Q : Vec (Quad k)) (ind : LinearIndependent k Q) (avoid : Slice.AvoidsPlanes Q)
    (van : ∀ i, φ (Q i).val = 0)
    (lift : ∀ (f : Frame r) (π : Seven k →ₗ[k] k), π f.z = 0 →
      cubic (π ∘ f.y) ≠ 0 → (∀ i, onForms π (Q i).val = 0) →
      ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra k D)
        (d : V →ₗ[k] D) (h : T →ₗ[k] D),
        PrimeReading μ (U f.z) d h ∧ cubic (fun i => d (U (f.y i))) ≠ 0) :
    ∃ (z : V) (b l : Six V) (w : V),
      Witnesses k z b l w ∧ Graph (A z) (A ∘ b) (A ∘ l) (A w) := by
  obtain ⟨f⟩ := frame_exists r onto
  have hv (i) : quadOnPlane r (Q i) = 0 := by
    refine leading_equation φ ((PlaneForms k 2).subtype.comp r) (LinearMap.id : R →ₗ[k] R)
      jets.read2 Function.injective_id ?_ (Q i) (van i)
    intro x y
    exact ⟨A (U x) * A (U y),congrArg₂ (· * ·) (read x) (read y),jets.mul2 x y⟩
  obtain ⟨a,p,rel⟩ := f.decompose onto Q hv
  have hQ : Q = fun i => f.relation (a i,p i) := funext rel
  rw [hQ] at ind avoid van lift
  have mono : Function.Injective (fun L : Seven k => φ L.val) :=
    fun x y h => inj (ia ((read x).trans (h.trans (read y).symm)))
  have li := f.independent_rows a p ind φ mono van
  obtain ⟨n⟩ := f.net a p li avoid
  obtain ⟨π,zero,ns,point⟩ := f.nonsingular_point a p n
  obtain ⟨D,dc,dom,alg,d,h,prime,rank⟩ := lift f π zero ns point
  obtain ⟨e,l,eq,_,co⟩ := f.recover_block a n p μ A B ib mul U inj φ read van prime rank
  change cof (A ∘ act e.symm.toLinearMap (U ∘ f.y)) = A (U f.z) • (A ∘ l) at co
  rw [act_map] at co
  let b := U ∘ act e.symm.toLinearMap f.y
  obtain ⟨w,graph⟩ := complete_graph μ A B ia ib mul prime
    ((map_ne_zero_iff U inj).mpr f.nz) b l co
  exact ⟨_,b,l,w,jets.generate f onto n e eq l w graph inj ij,graph⟩

end FanoThreefolds.PanelE.GenusNineRecognition
