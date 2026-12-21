import FanoThreefolds.NativeGenusNineRecognitionCofactorAction

open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {r : Seven k →ₗ[k] PlaneForms k 2}

abbrev PlaneRing (k : Type u) [Field k] := MvPolynomial (Fin 3) k

theorem Frame.reframe (f : Frame r) (e : Six k ≃ₗ[k] Six k) :
    ∃ s : Seven k →ₗ[k] PlaneForms k 2, ∃ g : Frame s,
      g.y = act e.symm.toLinearMap f.y ∧ g.z = f.z := by
  obtain ⟨s,hy,hz⟩ := f.assign (act e.toLinearMap (r ∘ f.y)) 0
  have test : s ∘ act e.symm.toLinearMap f.y = r ∘ f.y := by
    rw [← act_map,show s ∘ f.y = act e.toLinearMap (r ∘ f.y) from funext hy,act_inverse]
  refine ⟨s,⟨act e.symm.toLinearMap f.y,f.z,?_,hz,f.nz⟩,rfl,rfl⟩
  exact fun i => (congrArg Subtype.val (congrFun test i)).trans (f.read_y i)

private theorem relation_range (onto : Function.Surjective r)
    {s : Seven k →ₗ[k] PlaneForms k 2} (g : Frame s) (hz : r g.z = 0)
    (van : cof (fun i => (r (g.y i)).val) = 0) :
    LinearMap.range g.relation = LinearMap.ker (quadOnPlane r) := by
  letI : Module.Finite k (Seven k) := Module.Finite.of_basis (PanelB.LinearSection.variableBasis k 6)
  letI : Module.Finite k (Quad k) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 7) k 2)
  have inc : LinearMap.range g.relation ≤ LinearMap.ker (quadOnPlane r) := by
    rintro _ ⟨⟨a,p⟩,rfl⟩
    let R := (PlaneForms k 2).subtype.comp r
    have zero : R g.z = 0 := congrArg Subtype.val hz
    have hc : cof (fun i => R (g.y i)) = 0 := van
    change onForms R (g.relation (a,p)).val = 0
    rw [g.evaluate_z R zero,hc]
    simp
  apply Submodule.eq_of_le_of_finrank_le inc
  rw [LinearMap.finrank_range_of_inj g.injective,finrank_prod,seven_dim]
  exact (quadOnPlane_dim r onto).trans (by simp [Six])

/-- The inverse cofactor change cannot also carry the exceptional
Veronese into the rank-one cone. Otherwise the two 13-dimensional
spaces of quadrics would coincide. -/
theorem Frame.inverse_cof_ne [CharZero k] [IsAlgClosed k] (f : Frame r)
    (onto : Function.Surjective r) {a : Vec (Six k)} (n : Net a)
    (e : Six k ≃ₗ[k] Six k) (eq : e.toLinearMap = cofactorAction n.T) :
    cof (act e.symm.toLinearMap (sq (MvPolynomial.X : Vec (PlaneRing k)))) ≠ 0 := by
  obtain ⟨s,g,hy,hz⟩ := f.reframe e
  intro zero
  let R := (PlaneForms k 2).subtype.comp r
  have v : R ∘ g.y = act e.symm.toLinearMap (sq MvPolynomial.X) := by
    have val : R ∘ f.y = sq MvPolynomial.X := funext f.read_y
    rw [hy,← act_map,val]
  have same : LinearMap.range f.relation = LinearMap.range g.relation := by
    rw [f.kernel onto]
    exact (relation_range onto g ((congrArg r hz).trans f.read_z) ((congrArg cof v).trans zero)).symm
  obtain ⟨x,nx⟩ := invertible_member n.T n.free
  obtain ⟨π,hπ,hp⟩ := f.assign (cof (n.T x)) 0
  have b : π ∘ g.y = sq x := by
    have val : π ∘ f.y = e (sq x) := (funext hπ).trans
      ((cofactor_scalar n.T x).symm.trans (LinearMap.congr_fun eq.symm (sq x)))
    rw [hy,act_dual,val]
    exact e.symm_apply_apply _
  have vanish (i : Fin 6) : cof (cof (n.T x)) i = 0 := by
    have mem : f.relation (Pi.single i 1,0) ∈ LinearMap.range g.relation :=
      same.le (LinearMap.mem_range_self _ _)
    obtain ⟨⟨c,p⟩,h⟩ := mem
    have hz' : π g.z = 0 := (congrArg π hz).trans hp
    have van : onForms π (g.relation (c,p)).val = 0 := by
      rw [g.evaluate_z π hz']
      change (∑ j, c j • cof (π ∘ g.y) j) = 0
      rw [b,cof_sq]
      simp
    rw [h,f.evaluate_z π hp] at van
    change Fintype.linearCombination k (cof (π ∘ f.y)) (Pi.single i 1) = 0 at van
    rw [Fintype.linearCombination_apply_single,one_smul,show π ∘ f.y = cof (n.T x) from funext hπ] at van
    exact van
  have h := (cof_cof (n.T x)).symm.trans (show cof (cof (n.T x)) = 0 from funext vanish)
  exact nx ((congrArg cubic ((smul_eq_zero.mp h).resolve_left nx)).trans (by simp [cubic]))

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
