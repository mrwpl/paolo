import FanoThreefolds.NativeGenusNineRecognitionCofactorPlane
import FanoThreefolds.NativeGenusNineRecognitionRegularNet
import FanoThreefolds.NativeGenusNineRecognitionCoefficientAction

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {r : Seven k →ₗ[k] PlaneForms k 2}
  {V : Type v} [AddCommGroup V] [Module k V]
  {D : Type v} [CommRing D] [IsDomain D] [Algebra k D]

def Orthogonal (a : Vec (Six k)) (x : Six V) : Prop :=
  ∀ i, ∑ j, a i j • x j = 0

/-- The coefficient rows remain independent on discarding all terms
containing the seventh variable. The input is injective only in degree one. -/
theorem Frame.independent_rows (f : Frame r) (a : Vec (Six k)) (p : Vec (Seven k))
    (ind : LinearIndependent k (fun i => f.relation (a i,p i)))
    (φ : MvPolynomial (Fin 7) k →ₐ[k] D)
    (inj : Function.Injective (fun x : Seven k => φ x.val))
    (van : ∀ i, φ (f.relation (a i,p i)).val = 0) :
    LinearIndependent k a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have pair : ∑ i, c i • (a i,p i) = (0,∑ i, c i • p i) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.smul_fst] using hc
    · simp only [Prod.snd_sum,Prod.smul_snd]
  let w := ∑ i, c i • p i
  have eq : ∑ i, c i • f.relation (a i,p i) = f.relation (0,w) := by
    dsimp only [w]
    rw [← pair]
    simp only [map_sum,map_smul]
  have rel : φ (f.relation (0,w)).val = 0 := by
    rw [← eq,Submodule.coe_sum,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Submodule.coe_smul,map_smul,van,smul_zero]
  rw [f.evaluate] at rel
  have mul : φ f.z.val * φ w.val = 0 := by
    simpa only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add] using rel
  have nz : φ f.z.val ≠ 0 :=
    fun h => f.nz (inj (h.trans (map_zero φ).symm))
  have hw : w = 0 := inj (((mul_eq_zero.mp mul).resolve_left nz).trans (map_zero φ).symm)
  rw [hw,show (0, (0 : Seven k)) = (0 : Six k × Seven k) from rfl,map_zero] at eq
  exact Fintype.linearIndependent_iff.mp ind c eq

structure Net (a : Vec (Six k)) where
  T : Vec k →ₗ[k] Six k
  inj : Function.Injective T
  image : ∀ x : Six k, x ∈ LinearMap.range T ↔ Orthogonal a x
  free : ∀ x, x ≠ 0 → cof (T x) ≠ 0

theorem Frame.net (f : Frame r) (a : Vec (Six k)) (p : Vec (Seven k))
    (ind : LinearIndependent k a)
    (avoid : Slice.AvoidsPlanes (fun i => f.relation (a i,p i))) : Nonempty (Net a) := by
  let M : Matrix (Fin 3) (Fin 6) k := Matrix.of a
  let N := LinearMap.ker M.mulVecLin
  have onto : Function.Surjective M.mulVecLin :=
    LinearIndependent.mulVec_surjective (M:=M) ind
  have dim : finrank k (Vec k) = finrank k N := by
    have e := M.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at e
    change 3 + finrank k N = 6 at e
    rw [show finrank k (Vec k) = 3 from finrank_fin_fun k]
    omega
  let g : Vec k ≃ₗ[k] N := LinearEquiv.ofFinrankEq _ _ dim
  let T := N.subtype.comp g.toLinearMap
  have inj : Function.Injective T := fun _ _ h => g.injective (Subtype.ext h)
  have im (x : Six k) : x ∈ LinearMap.range T ↔ Orthogonal a x := by
    have o : x ∈ N ↔ Orthogonal a x :=
      ⟨fun h i => congrFun (show M.mulVecLin x = 0 from h) i,
        fun h => LinearMap.mem_ker.mpr (funext fun i => h i)⟩
    refine Iff.trans ?_ o
    constructor
    · rintro ⟨u,rfl⟩
      exact (g u).property
    · intro hx
      exact ⟨g.symm ⟨x,hx⟩,congrArg Subtype.val (g.apply_symm_apply ⟨x,hx⟩)⟩
  refine ⟨T,inj,im,fun x nx => ?_⟩
  exact f.no_rank_one a p avoid (T x) ((im _).mp ⟨x,rfl⟩) ((map_ne_zero_iff T inj).mpr nx)

variable {a : Vec (Six k)}

theorem Net.expand (n : Net a) (x : Six V) (h : Orthogonal a x) :
    ∃ u : Vec V, act n.T u = x := by
  refine act_collapse n.T x ?_ n.inj
  intro l
  apply (n.image _).mpr
  intro i
  have eq := congrArg l (h i)
  simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using eq

theorem Net.nonsingular [CharZero k] [IsAlgClosed k] (n : Net a) :
    ∃ y : Six k, cubic y ≠ 0 ∧ Orthogonal a (cof y) := by
  obtain ⟨x,hx⟩ := invertible_member n.T n.free
  refine ⟨cof (n.T x),?_,?_⟩
  · rw [cubic_cof]
    exact pow_ne_zero 2 hx
  · rw [cof_cof]
    exact (n.image _).mp (Submodule.smul_mem _ _ ⟨x,rfl⟩)

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
