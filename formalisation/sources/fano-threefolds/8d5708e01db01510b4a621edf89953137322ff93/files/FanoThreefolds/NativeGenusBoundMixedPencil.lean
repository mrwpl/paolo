import FanoThreefolds.NativeGenusBoundDerivativePencil

/-! Completeness of derivatives along a curve with a degree-one
pencil. The argument uses only the actual kernels of restriction
to its points, both for the line bundle and for the vector bundle. -/

open Module

universe u v w z t a b c
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type v} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {F : Type w} [AddCommGroup F] [Module k F]

/-- A vector divisible by every member of a pencil of injections
is zero. Use a dependent family of quotients to find a nonzero
subspace on which one pencil member factors through another. -/
theorem pencil_detect (x y : F →ₗ[k] E) (yi : Function.Injective y)
    (inj : ∀ c : k, Function.Injective (x - c • y))
    (s : E) (all : ∀ c : k, s ∈ LinearMap.range (x - c • y)) : s = 0 := by
  classical
  by_contra ne
  letI : FiniteDimensional k F := FiniteDimensional.of_injective y yi
  choose w hw using (show ∀ c : k, ∃ a, (x - c • y) a = s from all)
  have dep := Module.Finite.not_linearIndependent_of_infinite (R:=k) w
  rw [linearIndependent_iff_notMem_span] at dep
  obtain ⟨c,hc'⟩ := not_forall.mp dep
  have hc := not_not.mp hc'
  let D := Submodule.span k (w '' (Set.univ \ {c}))
  let z := x - c • y
  let g := z.comp D.subtype
  have sc : s ∈ LinearMap.range g := ⟨⟨w c,hc⟩,hw c⟩
  have pre : D ≤ (LinearMap.range g).comap y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    have diff : b - c ≠ 0 := sub_ne_zero.mpr (show b ≠ c from hb.2)
    have wb : w b ∈ D := Submodule.subset_span ⟨b,hb,rfl⟩
    have mb : z (w b) ∈ LinearMap.range g := ⟨⟨w b,wb⟩,rfl⟩
    apply ((LinearMap.range g).smul_mem_iff diff).mp
    have id : (b - c) • y (w b) = z (w b) - s := by
      rw [← hw b]
      simp only [z,LinearMap.sub_apply,LinearMap.smul_apply,sub_smul]
      abel
    rw [id]
    exact (LinearMap.range g).sub_mem mb sc
  let q := (y.comp D.subtype).codRestrict (LinearMap.range g) (fun a => pre a.property)
  obtain ⟨h,hh⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have nz : w c ≠ 0 := by
    intro eq
    apply ne
    rw [← hw c,eq,map_zero]
  letI : Nontrivial D := ⟨⟨⟨w c,hc⟩,0,fun eq => nz (congrArg Subtype.val eq)⟩⟩
  obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue (h.comp q)
  obtain ⟨a,ha⟩ := hr.exists_hasEigenvector
  have rel : y a = r • z a := by
    have e : h (q a) = r • a := ha.apply_eq_smul
    have e' : g.rangeRestrict (h (q a)) = q a := LinearMap.ext_iff.mp hh _
    have e'' : g (h (q a)) = y a := congrArg Subtype.val e'
    exact e''.symm.trans ((congrArg g e).trans (map_smul g r a))
  have az : (a : F) ≠ 0 := fun eq => ha.2 (Subtype.ext eq)
  by_cases r0 : r = 0
  · rw [r0,zero_smul] at rel
    exact az (yi (rel.trans (map_zero _).symm))
  have eq : (x - (c + r⁻¹) • y) a = 0 := by
    have rel' : z a = r⁻¹ • y a := by rw [rel,inv_smul_smul₀ r0]
    rw [LinearMap.sub_apply,LinearMap.smul_apply,add_smul,← sub_sub,← rel']
    exact sub_self _
  exact az (inj _ (eq.trans (map_zero _).symm))

variable {Q : Type z} [AddCommGroup Q] [Module k Q]
    {V : Type t} [AddCommGroup V] [Module k V]
    {W : Type a} [AddCommGroup W] [Module k W]
    {L : Type b} [AddCommGroup L] [Module k L]
    {N : Type c} [AddCommGroup N] [Module k N]
    (A : Q →ₗ[k] F →ₗ[k] E) (B : Q →ₗ[k] N →ₗ[k] L)
    (r : V →ₗ[k] L) (μ : V →ₗ[k] V →ₗ[k] W) (K : Submodule k W) (δ : K →ₗ[k] E)

/-- The exact fibre statement for a derivative δ on the space K of
quadrics containing the curve. The linear forms restrict by r.
A and B are multiplication by the same pencil on two bundles. -/
def MixedPencil : Prop :=
  ∀ d : Q, d ≠ 0 →
    (∀ s : E, ∃ w : K, s - δ w ∈ LinearMap.range (A d)) ∧
    ∀ w : K, δ w ∈ LinearMap.range (A d) ↔
      w.val ∈ mixedSpace μ (LinearMap.ker r) ((LinearMap.range (B d)).comap r)

private theorem shift_product (inj : ∀ d : Q, d ≠ 0 → Function.Injective (A d))
    (onto : Function.Surjective r) (prime : ∀ u v, r u = 0 → μ u v ∈ K)
    (fibre : MixedPencil A B r μ K δ)
    (x d : Q) (dn : d ≠ 0) (ind : ∀ c : k, x - c • d ≠ 0)
    (u v : V) (hu : r u = 0) (hv : r v ∈ LinearMap.range (B d)) :
    ∃ z, A x z ∈ LinearMap.range δ ∧ A d z = δ ⟨μ u v,prime u v hu⟩ := by
  let w : K := ⟨μ u v,prime u v hu⟩
  have div : δ w ∈ LinearMap.range (A d) :=
    ((fibre d dn).2 w).mpr (mixed_mem μ (x:=u) (y:=v) (LinearMap.mem_ker.mpr hu) hv)
  obtain ⟨z,hz⟩ := div
  obtain ⟨q,hq⟩ := hv
  obtain ⟨t,ht⟩ := onto (B x q)
  let w' : K := ⟨μ u t,prime u t hu⟩
  refine ⟨z,⟨w',Eq.symm (sub_eq_zero.mp ?_)⟩,hz⟩
  apply pencil_detect (A x) (A d) (inj d dn) (fun c => by rw [← map_smul,← map_sub]; exact inj _ (ind c))
  intro c
  let b := x - c • d
  have ht' : r (t - c • v) ∈ LinearMap.range (B b) := by
    refine ⟨q,?_⟩
    simp only [b,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,ht,hq]
  have mem : δ (w' - c • w) ∈ LinearMap.range (A b) := by
    apply ((fibre b (ind c)).2 _).mpr
    change μ u t - c • μ u v ∈ _
    rw [← map_smul,← map_sub]
    exact mixed_mem μ (x:=u) (y:=t - c • v) (LinearMap.mem_ker.mpr hu) ht'
  have main : A x z - δ w' = A b z - δ (w' - c • w) := by
    simp only [b,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hz]
    abel
  rw [← map_smul,← map_sub,main]
  exact (LinearMap.range (A b)).sub_mem ⟨z,rfl⟩ mem

/-- Fibrewise mixed relations imply surjectivity on global sections.
No choice of splitting of the vector bundle is necessary. -/
theorem mixedPencil_surjective (inj : ∀ d : Q, d ≠ 0 → Function.Injective (A d))
    (onto : Function.Surjective r) (prime : ∀ u v, r u = 0 → μ u v ∈ K)
    (fibre : MixedPencil A B r μ K δ)
    (x y : Q) (xn : x ≠ 0) (yn : y ∉ Submodule.span k {x}) :
    Function.Surjective δ := by
  apply LinearMap.range_eq_top.mp
  apply pencil_span _ (A x) (A y)
  · intro s
    obtain ⟨w,z,hz⟩ := (fibre x xn).1 s
    exact ⟨z,w,by rw [hz,sub_sub_cancel]⟩
  intro c z h
  let d := y - c • x
  let X := Submodule.span k {x}
  have inX : x ∈ X := Submodule.subset_span (Set.mem_singleton x)
  have out : d ∉ X := by
    intro mem
    have add := X.add_mem mem (X.smul_mem c inX)
    apply yn
    change y - c • x + c • x ∈ X at add
    rwa [sub_add_cancel] at add
  have dn : d ≠ 0 := fun eq => out (eq.symm ▸ X.zero_mem)
  have ind (b : k) : x - b • d ≠ 0 := by
    intro eq
    have eq' := sub_eq_zero.mp eq
    by_cases b0 : b = 0
    · rw [b0,zero_smul] at eq'
      exact xn eq'
    exact out ((X.smul_mem_iff b0).mp (eq' ▸ inX))
  let G := (LinearMap.range δ).comap (A x)
  let H := (G.map (A d)).comap δ
  have le : mixedSpace μ (LinearMap.ker r) ((LinearMap.range (B d)).comap r) ≤ H.map K.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u,v⟩,rfl⟩
    have hu : r u = 0 := LinearMap.mem_ker.mp u.property
    obtain ⟨z',hz',eq⟩ := shift_product A B r μ K δ inj onto prime fibre x d dn ind
      u v hu v.property
    exact ⟨⟨μ u v,prime u v hu⟩,⟨z',hz',eq⟩,rfl⟩
  obtain ⟨w,hw⟩ := h
  have eq : δ w = A d z := by
    simp only [d,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    exact hw
  have zero := ((fibre d dn).2 w).mp ⟨z,eq.symm⟩
  obtain ⟨v,hv,eqv⟩ := le zero
  have vw : v = w := Subtype.ext eqv
  subst v
  obtain ⟨z',hz',eq'⟩ := hv
  exact (inj d dn (eq'.trans eq)) ▸ (show A x z' ∈ LinearMap.range δ from hz')

end
end FanoThreefolds.PanelE.GenusBound.Ratio
