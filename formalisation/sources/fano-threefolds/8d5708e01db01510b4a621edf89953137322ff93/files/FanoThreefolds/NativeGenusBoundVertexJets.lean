import FanoThreefolds.PanelEFiniteProjectionChart

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open ConeVertex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem fieldSpan_of_chartGenerators {k A L : Type u} [Field k] [CommRing A]
    [Field L] [Algebra k A] [Algebra A L] [Algebra k L] [IsScalarTower k A L]
    [IsFractionRing A L] {m : ℕ} (x : Fin m → A)
    (h : Algebra.adjoin k (Set.range x) = ⊤) :
    IntermediateField.adjoin k (Set.range fun j => algebraMap A L (x j)) = ⊤ := by
  let D := IntermediateField.adjoin k (Set.range fun j => algebraMap A L (x j))
  have contain : Algebra.adjoin k (Set.range x) ≤ D.toSubalgebra.comap
      (IsScalarTower.toAlgHom k A L) := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  have mem (p : A) : algebraMap A L p ∈ D := contain
    (by rw [h]; trivial : p ∈ Algebra.adjoin k (Set.range x))
  apply top_unique
  intro z _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective A z
  exact D.div_mem (mem p) (mem q)

set_option maxHeartbeats 600000 in
private theorem normalized_chart_coordinates
    {k A B L K : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [CommRing B] [Field L] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Algebra A L] [Algebra B L]
    [IsScalarTower A B L] [IsFractionRing A L] [IsFractionRing B L]
    [IsDomain B] [IsIntegrallyClosed B] [Algebra.IsIntegral A B]
    {m : ℕ} (a : Fin m → K) (o : Fin m) (one : a o = 1)
    (slopes : IntermediateField.adjoin k (Set.range a) = ⊤)
    (chart : coneRing k a ≃ₐ[k] A) (x : Fin m → A)
    (hchart : ∀ i, chart ⟨Polynomial.C (a i) * Polynomial.X,Algebra.subset_adjoin ⟨i,rfl⟩⟩ = x i) :
    ∃ F : normalConeRing k a ≃ₐ[k] B, ∀ i, F (generator k a i) = algebraMap A B (x i) := by
  let T := coneRing k a
  letI : Algebra T A := chart.toRingHom.toAlgebra
  letI : Algebra T B := ((algebraMap A B).comp chart.toRingHom).toAlgebra
  letI : Algebra T L := ((algebraMap A L).comp chart.toRingHom).toAlgebra
  letI : IsScalarTower T A B := .of_algebraMap_eq' rfl
  letI : IsScalarTower T B L := .of_algebraMap_eq fun t => IsScalarTower.algebraMap_apply A B L (chart t)
  letI : IsScalarTower k T B := .of_algebraMap_eq fun z => by
    change algebraMap k B z = algebraMap A B (chart (algebraMap k T z))
    rw [chart.commutes, ← IsScalarTower.algebraMap_apply k A B]
  letI : Algebra.IsIntegral T A := ⟨fun z => by
    obtain ⟨t,rfl⟩ := chart.surjective z
    exact isIntegral_algebraMap (x := t)⟩
  letI : Algebra.IsIntegral T B := Algebra.IsIntegral.trans A
  letI : IsFractionRing T L := IsFractionRing.of_ringEquiv_left chart.toRingEquiv (fun _ => rfl)
  let e₁ : integralClosure T (Polynomial K) ≃ₐ[T] integralClosure T (FractionRing T) :=
    coneNormalizationEquiv k a o one slopes
  let e₂ : integralClosure T (FractionRing T) ≃ₐ[T] integralClosure T L :=
    (IsLocalization.algEquiv (nonZeroDivisors (↥T)) (FractionRing T) L).mapIntegralClosure
  letI : IsIntegralClosure B (↥T) L := IsIntegralClosure.of_isIntegrallyClosed B (↥T) L
  letI : IsScalarTower (↥T) (↥(integralClosure T L)) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e₃ : B ≃ₐ[T] integralClosure T L :=
    IsIntegralClosure.equiv (R := ↥T) (A := B) (B := L) (A' := ↥(integralClosure T L))
  let E := (e₁.trans e₂).trans e₃.symm
  let E' : (normalConeRing k a) ≃+* B := E.toRingEquiv
  have constants (z : k) : E' (algebraMap k _ z) = algebraMap k B z := by
    change E (algebraMap T (integralClosure T (Polynomial K)) (algebraMap k T z)) = algebraMap k B z
    exact (E.commutes _).trans (IsScalarTower.algebraMap_apply k T B z).symm
  refine ⟨AlgEquiv.ofRingEquiv (R := k) (f := E') constants, fun i => ?_⟩
  let t : T := ⟨Polynomial.C (a i) * Polynomial.X,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  change E (algebraMap T (integralClosure T (Polynomial K)) t) = algebraMap A B (x i)
  exact (E.commutes t).trans (congrArg (algebraMap A B) (hchart i))

private theorem finite_of_succ_rank (k V : Type u) [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (rank : Module.finrank k V = n + 1) : Module.Finite k V :=
  Module.finite_of_finrank_pos (by rw [rank]; exact Nat.zero_lt_succ n)

private theorem normalized_jet_bound {k K B : Type u} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] [CommRing B] [Algebra k B] {n m : ℕ}
    (a : Fin m → K) (ind : LinearIndependent k a) (w : Fin m → B)
    (E : normalConeRing k a ≃ₐ[k] B) (he : ∀ i, E (generator k a i) = w i)
    (jets : ∀ z : B →ₐ[k] k, (∀ i, z (w i) = 0) →
      Module.finrank k (B ⧸ RingHom.ker z.toRingHom ^ 2) = n + 1) : m ≤ n := by
  let z : B →ₐ[k] k := (vertexValue (k := k) a).comp E.symm.toAlgHom
  let J := RingHom.ker z.toRingHom
  have van (i : Fin m) : z (w i) = 0 := by
    rw [← he i]
    change vertexValue a (E.symm (E (generator k a i))) = 0
    rw [E.symm_apply_apply]
    exact generator_mem a i
  have eq : J = (vertexIdeal k a).map (E : normalConeRing k a →+* B) := by
    ext b
    rw [Ideal.mem_map_iff_of_surjective (E : normalConeRing k a →+* B) E.surjective]
    constructor
    · intro hb
      exact ⟨E.symm b,hb,E.apply_symm_apply b⟩
    · rintro ⟨x,hx,hxb⟩
      change E x = b at hxb
      subst b
      change vertexValue a (E.symm (E x)) = 0
      rw [E.symm_apply_apply]
      exact hx
  let bridge := Ideal.quotientEquivAlg (vertexIdeal k a ^ 2) (J ^ 2) E (by rw [Ideal.map_pow,eq])
  have rank : Module.finrank k (normalConeRing k a ⧸ vertexIdeal k a ^ 2) = n + 1 :=
    bridge.toLinearEquiv.finrank_eq.trans (jets z van)
  letI : Module.Finite k (normalConeRing k a ⧸ vertexIdeal k a ^ 2) :=
    finite_of_succ_rank k (normalConeRing k a ⧸ vertexIdeal k a ^ 2) rank
  have bound := independent_succ_le_jetRank a ind
  change m + 1 ≤ Module.finrank k (normalConeRing k a ⧸ vertexIdeal k a ^ 2) at bound
  rw [rank] at bound
  exact Nat.le_of_succ_le_succ bound

set_option maxHeartbeats 800000 in
/-- Dimension drop under projection would create a normalized cone vertex
above the centre with too many independent first jets. It suffices to
control the normalized affine ring over this one rational point. -/
theorem regular_vertex_no_drop
    {k A B L : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field L] [Algebra k A] [Algebra k B]
    [Algebra k L] [Algebra A B] [Algebra A L] [Algebra B L]
    [IsScalarTower k A B] [IsScalarTower k A L] [IsScalarTower A B L]
    [IsFractionRing A L] [IsFractionRing B L] [IsIntegrallyClosed B]
    [Algebra.IsIntegral A B]
    {n m : ℕ} (x : Fin m → A) (gen : Algebra.adjoin k (Set.range x) = ⊤)
    (ind : LinearIndependent k x) (o : Fin m) (excess : n < m)
    (jets : ∀ z : B →ₐ[k] k, (∀ i, z (algebraMap A B (x i)) = 0) →
      Module.finrank k (B ⧸ RingHom.ker z.toRingHom ^ 2) = n + 1) :
    ¬ Algebra.trdeg k (directionField k (fun j => algebraMap A L (x j)) o) < Algebra.trdeg k L := by
  classical
  let v := fun j => algebraMap A L (x j)
  have inj := IsFractionRing.injective A L
  have v_ind : LinearIndependent k v :=
    ind.map' (IsScalarTower.toAlgHom k A L).toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  have nz : v o ≠ 0 := v_ind.ne_zero o
  intro drop
  let K := directionField k v o
  let a := directionCoordinate k v o
  have span := fieldSpan_of_chartGenerators (L := L) x gen
  obtain ⟨e,he⟩ := projectionChart_coneEquiv k v o nz span drop
  let g := IsScalarTower.toAlgHom k A L
  have gen_map : Algebra.adjoin k (Set.range v) = g.range := by
    have image : g '' Set.range x = Set.range v := (Set.range_comp ..).symm
    rw [← image, Algebra.adjoin_image, gen, Algebra.map_top]
  let lift := (Subalgebra.equivOfEq _ _ gen_map).trans
    (AlgEquiv.ofInjective g inj).symm
  have slopes : IntermediateField.adjoin k (Set.range a) = ⊤ :=
    subtypeSlopes_generate k (fun j => v j / v o)
  have one : a o = 1 := Subtype.ext (div_self nz)
  have hchart (i : Fin m) :
      (e.trans lift) ⟨Polynomial.C (a i) * Polynomial.X,Algebra.subset_adjoin ⟨i,rfl⟩⟩ = x i := by
    let r := AlgEquiv.ofInjective g inj
    let t : coneRing k a := ⟨Polynomial.C (a i) * Polynomial.X,Algebra.subset_adjoin ⟨i,rfl⟩⟩
    let q := Subalgebra.equivOfEq _ _ gen_map
    apply r.injective
    exact (r.apply_symm_apply (q (e t))).trans (Subtype.ext (he i))
  obtain ⟨E,coord⟩ := normalized_chart_coordinates (k := k) (A := A) (B := B) (K := ↥K) (L := L)
    a o one slopes (e.trans lift) x hchart
  have lin : LinearIndependent k a := by
    let f := ((LinearMap.mulRight k (v o)).comp (directionField k v o).val.toLinearMap)
    apply LinearIndependent.of_comp f
    have eq : f ∘ a = v := funext fun j => div_mul_cancel₀ (v j) nz
    exact eq.symm ▸ v_ind
  exact (Nat.not_le_of_gt excess) (normalized_jet_bound a lin (fun i => algebraMap A B (x i)) E coord jets)

end FanoThreefolds.PanelE.GenusBound.Point
