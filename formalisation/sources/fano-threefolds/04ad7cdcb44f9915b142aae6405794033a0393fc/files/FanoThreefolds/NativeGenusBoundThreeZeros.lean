import FanoThreefolds.PanelEGenusTwoBaseCurves
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroDegreeZero

/-! Rigidity of an automorphism preserving a degree-one pencil.
A section of degree one has at most one zero. Three distinct fixed points
therefore force the two eigenvalues on the pencil to agree. -/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace FanoThreefolds.PanelE.GenusBound.Movable

private theorem three_lines {k V X : Type*} [Field k] [AddCommGroup V] [Module k V]
    (K : X → Submodule k V) (P : X → Prop) (σ : X → X) (T : V →ₗ[k] V)
    (rank : 2 ≤ Module.finrank k V)
    (ratio : ∀ x, P x → ∀ v w, w ∉ K x → ∃ a : k, v - a • w ∈ K x)
    (unique : ∀ v : V, v ≠ 0 → ∀ x y, v ∈ K x → v ∈ K y → x = y)
    (tr : ∀ x v, T v ∈ K x ↔ v ∈ K (σ x))
    (p q r : X) (hp : P p) (hq : P q) (hr : P r) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (fp : σ p = p) (fq : σ q = q) (fr : σ r = r) :
    ∀ x, P x → σ x = x := by
  have has (x : X) (hx : P x) : ∃ v : V, v ≠ 0 ∧ v ∈ K x := by
    obtain ⟨f,ind⟩ := exists_linearIndependent_of_le_finrank rank
    by_cases h : f 0 ∈ K x
    · exact ⟨_,ind.ne_zero 0,h⟩
    obtain ⟨c,hc⟩ := ratio x hx (f 1) (f 0) h
    refine ⟨_,?_,hc⟩
    intro hz
    apply ind.notMem_span 1
    rw [sub_eq_zero.mp hz]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, by simp, rfl⟩)
  have line (x y : X) (hy : P y) (ne : x ≠ y) (fx : σ x = x)
      (v : V) (nz : v ≠ 0) (vx : v ∈ K x) : ∃ a : k, T v = a • v := by
    obtain ⟨a,ay⟩ := ratio y hy (T v) v (fun vy => ne (unique v nz x y vx vy))
    have tx : T v ∈ K x := (tr x v).mpr (by rwa [fx])
    refine ⟨a,sub_eq_zero.mp ?_⟩
    by_contra h
    exact ne (unique _ h x y ((K x).sub_mem tx ((K x).smul_mem a vx)) ay)
  obtain ⟨s,ns,sp⟩ := has p hp
  obtain ⟨t,nt,tq⟩ := has q hq
  obtain ⟨a,as'⟩ := line p q hq pq fp s ns sp
  obtain ⟨b,bt⟩ := line q p hp pq.symm fq t nt tq
  obtain ⟨c,cr⟩ := ratio r hr s t (fun h => qr (unique t nt q r tq h))
  have nc : c ≠ 0 := by
    intro e
    rw [e,zero_smul,sub_zero] at cr
    exact pr (unique s ns p r sp cr)
  have trr : T (s - c • t) ∈ K r := (tr r _).mpr (by rwa [fr])
  have rel : T (s - c • t) - a • (s - c • t) = ((a-b)*c) • t := by
    rw [map_sub,map_smul,as',bt,smul_sub,smul_smul,smul_smul,
      show (a-b)*c = a*c - c*b by ring,sub_smul]
    abel
  have van := (K r).sub_mem trr ((K r).smul_mem a cr)
  rw [rel] at van
  have zero : ((a-b)*c) • t = 0 := by
    by_contra h
    exact qr (unique _ h q r ((K q).smul_mem _ tq) van)
  have ab : a = b :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nt)).resolve_right nc)
  subst b
  intro x hx
  by_cases e : q = x
  · subst x
    exact fq
  obtain ⟨d,dx⟩ := ratio x hx s t (fun h => e (unique t nt q x tq h))
  have nz : s - d • t ≠ 0 := by
    intro hz
    exact pq (unique s ns p q sp (by rw [sub_eq_zero.mp hz]; exact (K q).smul_mem _ tq))
  refine unique _ nz (σ x) x ((tr x _).mp ?_) dx
  rw [map_sub,map_smul,as',bt,smul_comm d a,← smul_sub]
  exact (K x).smul_mem _ dx

variable {k : Type u} [Field k] {C : Scheme.{u}} (s : C ⟶ Spec (.of k))

private noncomputable def zeroAt (L : C.Modules) (x : C) :
    Submodule k (globalSectionsOverField k s L) where
  carrier := {v | (L.presheaf.Γgerm x).hom v ∈ Stacks.ModuleStalk.maximalSmul L x}
  zero_mem' := by
    change (L.presheaf.Γgerm x).hom 0 ∈ Stacks.ModuleStalk.maximalSmul L x
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro v w hv hw
    exact (congrArg (fun z => z ∈ Stacks.ModuleStalk.maximalSmul L x)
      (map_add (L.presheaf.Γgerm x).hom (show Γ(L, ⊤) from v) (show Γ(L, ⊤) from w))).mpr
        ((Stacks.ModuleStalk.maximalSmul L x).add_mem hv hw)
  smul_mem' := by
    intro a v hv
    let act (b : Γ(C, ⊤)) (z : Γ(L, ⊤)) : Γ(L, ⊤) := b • z
    change (L.presheaf.Γgerm x).hom
      (act (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ _).hom a) v) ∈ Stacks.ModuleStalk.maximalSmul L x
    simp only [appLE_top_top_eq_appTop]
    exact (congrArg (fun z => z ∈ Stacks.ModuleStalk.maximalSmul L x)
      (Stacks.ModuleStalk.Γgerm_smul L x (baseRingMap s a) v)).mpr
        ((Stacks.ModuleStalk.maximalSmul L x).smul_mem _ hv)

private theorem mem_zeroAt (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (x : C) (v : globalSectionsOverField k s L) :
    v ∈ zeroAt s L x ↔ x ∈ (zeroScheme C L v).support :=
  not_iff_not.mp (((Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff C L v x).symm).trans
    (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L v x))

private noncomputable def pullAction (σ : C ⟶ C) (hs : σ ≫ s = s)
    (L : C.Modules) (e : (Scheme.Modules.pullback σ).obj L ≅ L) :
    globalSectionsOverField k s L →ₗ[k] globalSectionsOverField k s L where
  toFun v := e.hom.app ⊤ (pullbackSectionTop σ L v)
  map_add' v w := by
    exact (congrArg (fun z => e.hom.app ⊤ z) (pullbackSectionTop_add σ L v w)).trans
      (map_add (e.hom.app ⊤).hom (pullbackSectionTop σ L v) (pullbackSectionTop σ L w))
  map_smul' a v := by
    let act (b : Γ(C, ⊤)) (z : Γ(L, ⊤)) : Γ(L, ⊤) := b • z
    change e.hom.app ⊤ (pullbackSectionTop σ L
        (act (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ _).hom a) v)) =
      act (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ _).hom a)
        (e.hom.app ⊤ (pullbackSectionTop σ L v))
    simp only [appLE_top_top_eq_appTop]
    have key := pullbackSectionTop_smul σ L (baseRingMap s a) v
    rw [baseRingMap_comp s s σ hs] at key
    exact (congrArg (fun z => e.hom.app ⊤ z) key).trans
      (Scheme.Modules.Hom.app_smul e.hom (baseRingMap s a) _)

private theorem unique_zero {k : Type u} [Field k]
    {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k)) [IsProper f]
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (dim : topologicalKrullDim Y ≤ 1)
    (deg : invertibleCurveDegree k f dim L = 1) (v : Γ(L, ⊤)) (nv : v ≠ 0) :
    ((zeroScheme Y L v).support : Set Y).Subsingleton := by
  let t := Stacks.SheafOfModules.sectionsOfTop L v
  have ev : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top L _
  let D := zeroScheme Y L v
  letI : IsIso (D.subschemeι ≫ f) := by
    exact (congrArg (fun b : Γ(L, ⊤) => IsIso ((zeroScheme Y L b).subschemeι ≫ f)) ev).mp
      (DegreeOnePreparation.isIso_zeroScheme_of_invertibleCurveDegree_one f dim L t (ev.trans_ne nv) deg)
  have inj := (D.subschemeι ≫ f).isOpenEmbedding.injective
  intro x hx y hy
  exact congrArg D.subschemeι (inj (Subsingleton.elim ((D.subschemeι ≫ f) ⟨x,hx⟩)
    ((D.subschemeι ≫ f) ⟨y,hy⟩)))

variable [IsAlgClosed k] [IsCurve k s] [IsProper s]

/-- The fixed-point statement for a degree-one pencil on the actual curve. -/
theorem fixed_on_closed (gen : genus s = 0) (σ : C ⟶ C) (hs : σ ≫ s = s)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (degree : invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (f := s)).le L = 1)
    (e : (Scheme.Modules.pullback σ).obj L ≅ L) (p q r : C)
    (hp : IsClosed ({p} : Set C)) (hq : IsClosed ({q} : Set C)) (hr : IsClosed ({r} : Set C))
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (fp : σ p = p) (fq : σ q = q) (fr : σ r = r) :
    ∀ x : C, IsClosed ({x} : Set C) → σ x = x := by
  haveI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k s
  haveI := isInvertible_pullbackObj σ L
  have d := (IsCurve.topologicalKrullDim_eq_one (f := s)).le
  refine three_lines (zeroAt s L) (fun x => IsClosed ({x} : Set C)) σ
    (pullAction s σ hs L e) ?_ ?_ ?_ ?_ p q r hp hq hr pq pr qr fp fq fr
  · have eq := finrank_cohomologyOverField_zero_eq_degree_add_one_of_genus_zero k s d L gen
      (by rw [degree]; decide)
    rw [degree] at eq
    rw [finrank_globalSectionsOverField]
    omega
  · intro x hx v w hw
    rw [mem_zeroAt] at hw
    let a := pointOfClosedPoint s x hx
    have ax : a (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply _ _ _ _
    have xn := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L w x).mpr hw
    obtain ⟨b,hb⟩ := sectionRatio_at_rationalPoint s L v w a (pointOfClosedPoint_comp _ _ _)
      (ax.symm ▸ xn)
    rw [ax] at hb
    exact ⟨b,(mem_zeroAt s L x _).mpr hb⟩
  · intro v nz x y vx vy
    exact unique_zero s L d degree v nz ((mem_zeroAt s L x v).mp vx) ((mem_zeroAt s L y v).mp vy)
  · intro x v
    rw [mem_zeroAt,mem_zeroAt]
    let u : Γ(L, ⊤) := v
    have eq : zeroScheme C L (e.hom.app ⊤ (pullbackSectionTop σ L u)) =
        zeroScheme C ((Scheme.Modules.pullback σ).obj L) (pullbackGlobalSections σ L u) :=
      (congrArg (fun z : Γ((Scheme.Modules.pullback σ).obj L, ⊤) =>
        zeroScheme C L (e.hom.app ⊤ z)) (pullbackGlobalSections_eq_pullbackSectionTop σ L u).symm).trans
          (Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections σ L u))
    exact (iff_of_eq (congrArg (fun D : C.IdealSheafData => x ∈ D.support) eq)).trans
      (panelE_mem_zero_pullback σ L u x)

end FanoThreefolds.PanelE.GenusBound.Movable
