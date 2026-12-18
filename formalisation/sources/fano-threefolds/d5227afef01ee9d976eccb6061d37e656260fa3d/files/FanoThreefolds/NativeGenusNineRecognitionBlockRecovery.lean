import FanoThreefolds.NativeGenusNineRecognitionCofactorAction
import FanoThreefolds.NativeGenusNineRecognitionPrimeReading

open Module MvPolynomial
universe u v w s t
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {r : Seven k →ₗ[k] PlaneForms k 2}
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]
  {R : Type s} [CommRing R] [IsDomain R] [Algebra k R]
  {D : Type t} [CommRing D] [IsDomain D] [Algebra k D]

theorem Frame.li_mod (f : Frame r) (U : Seven k →ₗ[k] V) (inj : Function.Injective U)
    (d : V →ₗ[k] D) (ker : LinearMap.ker d = Submodule.span k {U f.z}) :
    LinearIndependent k (d ∘ (U ∘ f.y)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have van : U (∑ i, c i • f.y i) ∈ LinearMap.ker d := by
    apply LinearMap.mem_ker.mpr
    simpa only [map_sum,map_smul,Function.comp_apply] using hc
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (ker.le van)
  have rel : (c,(0 : k)) = (0,t) := by
    apply f.combine_bijective.1
    change (∑ i, c i • f.y i) + (0 : k) • f.z = Fintype.linearCombination k f.y 0 + t • f.z
    rw [zero_smul,add_zero,map_zero,zero_add]
    exact inj (ht.symm.trans (map_smul U t _).symm)
  exact fun i => congrFun (congrArg Prod.fst rel) i

/-- Cofactors expressed using a prescribed product on sections. -/
def minor (μ : V →ₗ[k] V →ₗ[k] W) (x : Six V) (i : Fin 6) :=
  let u := positions i
  μ (x u.1) (x u.2.1) - μ (x u.2.2.1) (x u.2.2.2)

theorem minor_read (μ : V →ₗ[k] V →ₗ[k] W) (A : V →ₗ[k] R) (B : W →ₗ[k] R)
    (mul : ∀ x y, B (μ x y) = A x * A y) (x : Six V) (i : Fin 6) :
    B (minor μ x i) = cof (A ∘ x) i := by
  rw [cof_positions]
  simp only [minor,map_sub,mul,diffProd,Function.comp_apply]

theorem orthogonal_restrict (μ : V →ₗ[k] V →ₗ[k] W)
    (A : V →ₗ[k] R) (B : W →ₗ[k] R) (ib : Function.Injective B)
    (mul : ∀ x y, B (μ x y) = A x * A y)
    {z : V} {d : V →ₗ[k] D} {h : W →ₗ[k] D} (pr : PrimeReading μ z d h)
    (a : Vec (Six k)) (x : Six V) (p : Vec V)
    (van : ∀ i, (∑ j, a i j • cof (A ∘ x) j) + A z * A (p i) = 0) :
    Orthogonal a (cof (d ∘ x)) := by
  intro i
  have rel : (∑ j, a i j • minor μ x j) + μ z (p i) = 0 := by
    apply ib
    rw [map_zero,map_add,map_sum,mul]
    simp only [map_smul,minor_read μ A B mul]
    exact van i
  have eq := congrArg h rel
  rw [map_add,map_sum,pr.prod,pr.vanish,zero_mul,add_zero,map_zero] at eq
  simpa only [map_smul,minor_read μ d h pr.prod] using eq

theorem Frame.restrict_relations (f : Frame r) (a : Vec (Six k)) (p : Vec (Seven k))
    (μ : V →ₗ[k] V →ₗ[k] W) (A : V →ₗ[k] R) (B : W →ₗ[k] R) (ib : Function.Injective B)
    (mul : ∀ x y, B (μ x y) = A x * A y)
    (U : Seven k →ₗ[k] V) (φ : MvPolynomial (Fin 7) k →ₐ[k] R)
    (read : ∀ L : Seven k, A (U L) = φ L.val)
    (van : ∀ t, φ (f.relation (a t,p t)).val = 0)
    {d : V →ₗ[k] D} {h : W →ₗ[k] D} (pr : PrimeReading μ (U f.z) d h) :
    Orthogonal a (cof (d ∘ (U ∘ f.y))) := by
  apply orthogonal_restrict μ A B ib mul pr a (U ∘ f.y) (U ∘ p)
  intro i
  have eq : A ∘ (U ∘ f.y) = (fun j => φ (f.Y j)) := funext fun j => read (f.y j)
  rw [eq,Function.comp_apply,read,read]
  exact (f.evaluate φ (a i) (p i)).symm.trans (van i)

theorem Frame.recover_block (f : Frame r) (a : Vec (Six k)) (n : Net a) (p : Vec (Seven k))
    (μ : V →ₗ[k] V →ₗ[k] W) (A : V →ₗ[k] R) (B : W →ₗ[k] R) (ib : Function.Injective B)
    (mul : ∀ x y, B (μ x y) = A x * A y)
    (U : Seven k →ₗ[k] V) (inj : Function.Injective U)
    (φ : MvPolynomial (Fin 7) k →ₐ[k] R)
    (read : ∀ L : Seven k, A (U L) = φ L.val)
    (van : ∀ t, φ (f.relation (a t,p t)).val = 0)
    {d : V →ₗ[k] D} {h : W →ₗ[k] D} (pr : PrimeReading μ (U f.z) d h)
    (nz : cubic (fun i => d (U (f.y i))) ≠ 0) :
    ∃ (e : Six k ≃ₗ[k] Six k) (l : Six V),
      e.toLinearMap = cofactorAction n.T ∧
      let b := act e.symm.toLinearMap (U ∘ f.y)
      LinearIndependent k (d ∘ b) ∧ cof (A ∘ b) = A (U f.z) • (A ∘ l) := by
  have orth := f.restrict_relations a p μ A B ib mul U φ read van pr
  have ind := f.li_mod U inj d pr.kernel
  obtain ⟨e,he,zero⟩ := n.recover _ orth ind nz
  let b := act e.symm.toLinearMap (U ∘ f.y)
  have eq : act e.symm.toLinearMap (d ∘ (U ∘ f.y)) = d ∘ b := act_map _ _ _
  rw [eq] at zero
  have cut (i) : h (minor μ b i) = 0 :=
    (minor_read μ d h pr.prod b i).trans (congrFun zero i)
  choose l hl using fun i => pr.divide _ (cut i)
  refine ⟨e,l,he,?_,?_⟩
  · change LinearIndependent k (d ∘ b)
    rw [← eq]
    exact act_li e.symm _ ind
  · funext i
    exact (minor_read μ A B mul b i).symm.trans ((congrArg B (hl i).symm).trans
      ((mul _ _).trans (mul_comm _ _)))

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
