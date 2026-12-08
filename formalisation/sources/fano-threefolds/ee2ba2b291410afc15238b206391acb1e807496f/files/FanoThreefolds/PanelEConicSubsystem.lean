import FanoThreefolds.PanelERegularPairIdealSquare
import FanoThreefolds.PanelEPrimitiveBaseGeometry
import FanoThreefolds.PanelBSectionNormality
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
import FanoThreefolds.PanelELowRankQuadrics
import FanoThreefolds.PanelEAnticanonical
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u
namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance conicDivisionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Dividing an ideal contained after multiplication in the square of a nested Cartier
centre by the equation of the first Cartier divisor forces containment in the centre.
The centre is the literal kernel of the composite into the original scheme. -/
theorem nestedCartier_le_of_mul_le_square {X : Scheme.{u}} (D : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (B : D.subscheme.IdealSheafData)
    (hB : IsEffectiveCartierDivisor B) (Q : X.IdealSheafData) :
    let m := B.subschemeι ≫ D.subschemeι
    Q * D ≤ m.ker ^ 2 → Q ≤ m.ker := by
  intro m incl
  letI : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (B.subschemeι ≫ D.subschemeι))
  apply AlgebraicGeometry.IdealSheafData.le_of_stalk_le
  intro x
  by_cases onCentre : x ∈ Set.range m
  · obtain ⟨b, rfl⟩ := onCentre
    have inclStalk := AlgebraicGeometry.IdealSheafData.stalk_mono incl (m b)
    rw [AlgebraicGeometry.IdealSheafData.stalk_mul,
      AlgebraicGeometry.IdealSheafData.stalk_pow] at inclStalk
    have colon := nestedCartier_square_colon_at_point D hD B hB b
    intro a ha
    apply colon.le
    exact Submodule.mem_colon.mpr fun z hz => inclStalk (Ideal.mul_mem_mul ha hz)
  · have rangeEq : (m.ker.support : Set X) = Set.range m := by
      rw [m.support_ker, m.isClosedEmbedding.isClosed_range.closure_eq]
    have outside : x ∉ m.ker.support := fun hx => onCentre (rangeEq ▸ hx)
    rw [(AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support _ x).2 outside]
    exact le_top

private theorem conicZeroIdeal {X Y : Scheme.{u}} (m : Y ⟶ X) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (v : Γ(L, ⊤)) :
    pullbackGlobalSections m L v = 0 ↔ zeroScheme X L v ≤ m.ker :=
  (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L v m).trans
    (factorsThrough_ideal_iff_ideal_le_ker _ m)

private theorem conicDifference_le {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (I : X.IdealSheafData) (a b : Γ(L,⊤))
    (ha : zeroScheme X L a ≤ I) (hb : zeroScheme X L b ≤ I) :
    zeroScheme X L (a-b) ≤ I := by
  let i := I.subschemeι
  let R := recognitionRestriction s L i
  have criterion (v : Γ(L,⊤)) : R v = 0 ↔ zeroScheme X L v ≤ I := by
    change pullbackSectionTop I.subschemeι L v = 0 ↔ _
    rw [← pullbackGlobalSections_eq_pullbackSectionTop, conicZeroIdeal, I.ker_subschemeι]
  apply (criterion _).mp
  exact (map_sub R a b).trans (sub_eq_zero.mpr (((criterion a).mpr ha).trans ((criterion b).mpr hb).symm))

private theorem conicSquareInvertible {X : Scheme.{u}} (H : X.Modules)
    [i : Stacks.Ample.IsInvertibleModule X H] :
    Stacks.Ample.IsInvertibleModule X (H ⊗ H) := by
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ H i
  exact Stacks.InvertibleBridge.isInvertible_iff.mpr
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.2 H H)

private theorem conicFactorOnFirstCut {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (reg : IsRegularSection X.presheaf X.ringCatSheaf.property t)
    (u v w : Γ(H,⊤)) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    PanelB.polarizationProduct G (pullbackSectionTop i H u) (pullbackSectionTop i H w) =
      PanelB.polarizationProduct G (pullbackSectionTop i H v) (pullbackSectionTop i H v) →
    ∃ d : Γ(H,⊤), PanelB.polarizationProduct H u w - PanelB.polarizationProduct H v v =
      PanelB.polarizationProduct H d (t.eval (op ⊤)) := by
  intro i G rel
  let cmp := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i H H
  let R := recognitionRestriction s (H ⊗ H) i
  have equal : R (PanelB.polarizationProduct H u w) = R (PanelB.polarizationProduct H v v) := by
    apply Scheme.Modules.hom_app_injective cmp (op ⊤)
    exact (PanelB.polarizationProduct_pullbackSectionTop i H u w).trans
      (rel.trans (PanelB.polarizationProduct_pullbackSectionTop i H v v).symm)
  let z := PanelB.polarizationProduct H u w - PanelB.polarizationProduct H v v
  have raw : pullbackSectionTop i (H ⊗ H) z = 0 :=
    (map_sub R _ _).trans (sub_eq_zero.mpr equal)
  obtain ⟨w₀,seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H t reg H
  have unit : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (H ⊗ H)).app ⊤ z = 0 := raw
  obtain ⟨d,hd⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ z unit
  exact ⟨d,hd.symm.trans (PanelB.polarizationProduct_section_arrow H t d)⟩

/-- For an invertible sheaf on the original scheme, let D be the zero scheme of a
regular section t and let B be any effective Cartier divisor on D. If the three
sections u,v,w vanish on B and satisfy the binary-quadrics relation on D, then
uw-v² is d times t on X for an original section d whose pullback to B vanishes. -/
theorem conicRelation_exists_quotient_vanishing {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (reg : IsRegularSection X.presheaf X.ringCatSheaf.property t)
    (u v w : Γ(H,⊤)) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    ∀ (B : D.subscheme.IdealSheafData), IsEffectiveCartierDivisor B →
    let m := B.subschemeι ≫ D.subschemeι
    pullbackGlobalSections m H u = 0 → pullbackGlobalSections m H v = 0 →
    pullbackGlobalSections m H w = 0 →
    PanelB.polarizationProduct G (pullbackSectionTop D.subschemeι H u) (pullbackSectionTop D.subschemeι H w) =
      PanelB.polarizationProduct G (pullbackSectionTop D.subschemeι H v) (pullbackSectionTop D.subschemeι H v) →
    ∃ d : Γ(H,⊤), PanelB.polarizationProduct H u w - PanelB.polarizationProduct H v v =
      PanelB.polarizationProduct H d (t.eval (op ⊤)) ∧ pullbackGlobalSections m H d = 0 := by
  intro D G B hB m hu hv hw rel
  letI : Stacks.Ample.IsInvertibleModule X (H ⊗ H) := conicSquareInvertible H
  have hD : IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  obtain ⟨d,hd⟩ := conicFactorOnFirstCut s H t reg u v w rel
  refine ⟨d,hd,(conicZeroIdeal m H d).mpr ?_⟩
  apply nestedCartier_le_of_mul_le_square D hD B hB
  have product (a b : Γ(H,⊤)) : zeroScheme X (H ⊗ H) (PanelB.polarizationProduct H a b) =
      zeroScheme X H a * zeroScheme X H b := zeroSchemeTensor_productIdeals H H a b
  have product_le (a b : Γ(H,⊤)) (az : pullbackGlobalSections m H a = 0)
      (bz : pullbackGlobalSections m H b = 0) :
      zeroScheme X (H ⊗ H) (PanelB.polarizationProduct H a b) ≤ m.ker ^ 2 := by
    rw [product, pow_two]
    exact mul_le_mul' ((conicZeroIdeal m H a).1 az) ((conicZeroIdeal m H b).1 bz)
  have sq := conicDifference_le s (H ⊗ H) (m.ker ^ 2) _ _
    (product_le u w hu hw) (product_le v v hv hv)
  exact ((congrArg (zeroScheme X (H ⊗ H)) hd).trans (product d (t.eval (op ⊤)))).symm.le.trans sq

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds.PanelE

private theorem pointFrameSquare_ne_zero {k : Type u} [Field k]
    (L : (Spec (.of k)).Modules) [Stacks.Ample.IsInvertibleModule (Spec (.of k)) L]
    (b : Γ(L, ⊤)) (hb : b ≠ 0) : PanelB.polarizationProduct L b b ≠ 0 := by
  let Z := Spec (.of k)
  letI : Stacks.SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2
      (inferInstance : Stacks.Ample.IsInvertibleModule Z L)
  have somewhere : (Stacks.Ample.nonvanishingLocus L b).Nonempty :=
    (congrArg (fun S : Set Z => S.Nonempty)
      (nonvanishingLocus_sectionsOfTop_eq (X := Z) L b)).mp
      (nonempty_nonvanishingLocus_of_ne_zero (X := Z) L b hb)
  obtain ⟨x,hx⟩ := somewhere
  let L₂ := Scheme.Modules.tensorObj L L
  have full : x ∈ Stacks.Ample.nonvanishingLocus L₂ (PanelB.polarizationProduct L b b) :=
    (Stacks.SectionProduct.nonvanishingLocus_tensorSectionsAt L L b b).symm.subset ⟨hx,hx⟩
  intro h
  have empty := (congrArg (Stacks.Ample.nonvanishingLocus L₂) h).trans
    (Stacks.Ample.nonvanishingLocus_zero L₂)
  exact empty.subset full

private theorem tensorProduct_scalarCoordinates {k : Type u} [Field k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) (L : Z.Modules)
    (e : globalSectionsOverField k g L ≃ₗ[k] k) (x y : globalSectionsOverField k g L) :
    (show globalSectionsOverField k g (Scheme.Modules.tensorObj L L) from
      PanelB.polarizationProduct L x y) =
      (e x * e y) • (show globalSectionsOverField k g (Scheme.Modules.tensorObj L L) from
        PanelB.polarizationProduct L (e.symm 1) (e.symm 1)) := by
  let b := e.symm 1
  let ground := PanelB.ellipticGroundHom g
  have eqv (v : globalSectionsOverField k g L) : e v • b = v := by
    apply e.injective
    simp [b, smul_eq_mul]
  have both := Stacks.SectionProduct.tensorSectionsAt_smul_smul L L
    (ground (e x)) (ground (e y)) (show Γ(L,⊤) from b) (show Γ(L,⊤) from b)
  have p : (show globalSectionsOverField k g (Scheme.Modules.tensorObj L L) from
      PanelB.polarizationProduct L (e x • b) (e y • b)) =
      (e x * e y) • (show globalSectionsOverField k g (Scheme.Modules.tensorObj L L) from
        PanelB.polarizationProduct L b b) := by
    change _ = ground (e x * e y) • (show Γ(Scheme.Modules.tensorObj L L,⊤) from
      PanelB.polarizationProduct L b b)
    rw [map_mul]
    exact both
  rw [eqv, eqv] at p
  exact p

private theorem conicScalarRelation {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (R : V →ₗ[k] W) (x y z : V) (β : W)
    (u v w : k) (eq : x - y = z) (hx : R x = u • β) (hy : R y = v • β)
    (hz : R z = w • β) : (u - v - w) • β = 0 := by
  have h : u • β - v • β = w • β :=
    (congrArg₂ (fun a b : W => a - b) hx.symm hy.symm).trans
      ((R.map_sub x y).symm.trans ((congrArg (fun a : V => R a) eq).trans hz))
  rw [sub_smul, sub_smul, h, sub_self]

/-- Four independent anticanonical sections cannot satisfy a conic equation modulo
the first section with a linear quotient in their span. All products are taken in
the actual tensor square on the threefold. -/
theorem anticanonicalFourSections_no_conic_relation {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProjectiveVariety k f] [Smooth f] (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle f)
    letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber f = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ L : X.picardGroup, X.picardClass H cls = n • L} 1 →
    ∀ q : Fin 4 → globalSectionsOverField k f H, LinearIndependent k q →
    ∀ d : globalSectionsOverField k f H, d ∈ Submodule.span k (Set.range q) →
      PanelB.polarizationProduct H (q 1) (q 3) - PanelB.polarizationProduct H (q 2) (q 2) ≠
      PanelB.polarizationProduct H d (q 0) := by
  classical
  let H := sheafDual (canonicalBundle f)
  letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
  refine fun ample rho index q ind d mem relation => ?_
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp mem
  let V (i : Fin 4) : MvPolynomial (Fin 4) k := MvPolynomial.X i
  let linear := ∑ i : Fin 4, MvPolynomial.C (c i) * V i
  let F := V 1 * V 3 - V 2 * V 2 - linear * V 0
  have variableHom (i) : (V i).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k i
  have linearHom : linear.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
      (fun i _ => (variableHom i).C_mul (c i))
  have hom : F.IsHomogeneous 2 :=
    (MvPolynomial.homogeneousSubmodule (Fin 4) k 2).sub_mem
      ((MvPolynomial.homogeneousSubmodule (Fin 4) k 2).sub_mem
        ((variableHom 1).mul (variableHom 3)) ((variableHom 2).mul (variableHom 2)))
      (linearHom.mul (variableHom 0))
  have evaluate (y : Fin 4 → k) : MvPolynomial.eval y F =
      y 1 * y 3 - y 2 * y 2 - (∑ i, c i * y i) * y 0 := by
    simp [F,linear,V]
  have nonzero : F ≠ 0 := by
    intro h
    have atPoint := evaluate (Pi.single (2 : Fin 4) (1 : k))
    rw [h, map_zero] at atPoint
    norm_num [Pi.single_apply, Fin.sum_univ_four] at atPoint
  obtain ⟨p,_,e,escaped⟩ :=
    anticanonicalFourSections_avoid_homogeneous_quadric f dim ample rho index q ind F hom nonzero
  let g := p ≫ f
  let L := (Scheme.Modules.pullback p).obj H
  letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) L := isInvertible_pullbackObj p H
  let L₂ := Scheme.Modules.tensorObj L L
  let r := recognitionRestriction f H p
  let a := e.toLinearMap.comp r
  let b : globalSectionsOverField k g L := e.symm 1
  let β : globalSectionsOverField k g L₂ := PanelB.polarizationProduct L b b
  have bn : (show Γ(L,⊤) from b) ≠ 0 := by
    change e.symm (1 : k) ≠ 0
    exact e.symm.map_ne_zero_iff.mpr one_ne_zero
  have βn : β ≠ 0 := pointFrameSquare_ne_zero L b bn
  let R := (globalSectionsOverFieldMap k g
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso p H H).hom).hom.comp
      (recognitionRestriction f (Scheme.Modules.tensorObj H H) p)
  have product (s t : globalSectionsOverField k f H) :
      R (PanelB.polarizationProduct H s t) = (a s * a t) • β :=
    (PanelB.polarizationProduct_pullbackSectionTop p H s t).trans
      (tensorProduct_scalarCoordinates g L e (r s) (r t))
  let m (s t : globalSectionsOverField k f H) : globalSectionsOverField k f (Scheme.Modules.tensorObj H H) :=
    PanelB.polarizationProduct H s t
  have hrel : m (q 1) (q 3) - m (q 2) (q 2) = m d (q 0) := relation
  have zero := conicScalarRelation R (m (q 1) (q 3)) (m (q 2) (q 2)) (m d (q 0)) β
    (a (q 1) * a (q 3)) (a (q 2) * a (q 2)) (a d * a (q 0)) hrel
    (product (q 1) (q 3)) (product (q 2) (q 2)) (product d (q 0))
  have value : ∑ i, c i * a (q i) = a d := by
    calc
      _ = ∑ i, a (c i • q i) :=
        Finset.sum_congr rfl (fun i _ => (a.map_smul (c i) (q i)).symm)
      _ = a (∑ i, c i • q i) := (map_sum a (fun i => c i • q i) Finset.univ).symm
      _ = a d := congrArg (fun v : globalSectionsOverField k f H => a v) hc
  apply escaped
  rw [evaluate]
  change a (q 1) * a (q 3) - a (q 2) * a (q 2) - (∑ i, c i * a (q i)) * a (q 0) = 0
  rw [value]
  exact (smul_eq_zero.mp zero).resolve_right βn

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Lift a basis of a second restriction kernel across a surjection whose
kernel is generated by a specified nonzero vector. Adjoining that vector
gives a basis of the kernel of the composite. -/
theorem lift_restrictionKernel_basis {k V W Z : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (f : V →ₗ[k] W) (g : W →ₗ[k] Z) (onto : Function.Surjective f)
    (t : V) (nz : t ≠ 0) (ker : LinearMap.ker f = Submodule.span k {t})
    {n : ℕ} (b : Fin n → W) (ind : LinearIndependent k b)
    (span : Submodule.span k (Set.range b) = LinearMap.ker g) :
    ∃ c : Fin n → V, (∀ i, f (c i) = b i) ∧
      LinearIndependent k (Fin.cons t c : Fin (n+1) → V) ∧
      Submodule.span k (Set.range (Fin.cons t c : Fin (n+1) → V)) = LinearMap.ker (g.comp f) := by
  classical
  choose c hc using fun i => onto (b i)
  have ft : f t = 0 := by
    change t ∈ LinearMap.ker f
    rw [ker]
    exact Submodule.subset_span (Set.mem_singleton t)
  have gb (i : Fin n) : g (b i) = 0 := by
    change b i ∈ LinearMap.ker g
    rw [← span]
    exact Submodule.subset_span ⟨i,rfl⟩
  let q : Fin (n+1) → V := Fin.cons t c
  refine ⟨c,hc,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro a h j
    have split : a 0 • t + ∑ i : Fin n, a i.succ • c i = 0 := by
      simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] using h
    have down : ∑ i : Fin n, a i.succ • b i = 0 := by
      simpa only [map_add,map_sum,map_smul,hc,ft,smul_zero,zero_add,map_zero] using
        congrArg f split
    have tail := Fintype.linearIndependent_iff.mp ind (fun i : Fin n => a i.succ) down
    refine Fin.cases ?_ tail j
    have head : a 0 • t = 0 := by
      simpa only [tail,zero_smul,Finset.sum_const_zero,add_zero] using split
    exact (smul_eq_zero.mp head).resolve_right nz
  · change Submodule.span k (Set.range q) = LinearMap.ker (g.comp f)
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change g (f t) = 0
        rw [ft,map_zero]
      · change g (f (c j)) = 0
        rw [hc,gb]
    · intro d hd
      have down : f d ∈ Submodule.span k (Set.range b) := by
        rw [span]
        exact hd
      obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp down
      let v := ∑ i, a i • c i
      have fv : f v = f d := by simpa only [v,map_sum,map_smul,hc] using ha
      have rem : d - v ∈ LinearMap.ker f := by
        change f (d-v) = 0
        rw [map_sub,fv,sub_self]
      rw [ker,Submodule.mem_span_singleton] at rem
      obtain ⟨z,hz⟩ := rem
      let S := Submodule.span k (Set.range q)
      have tv : t ∈ S := Submodule.subset_span ⟨0,rfl⟩
      have cs (i : Fin n) : c i ∈ S := Submodule.subset_span ⟨i.succ,rfl⟩
      have hv : v ∈ S := S.sum_mem (fun i _ => S.smul_mem (a i) (cs i))
      have diff : d-v ∈ S := hz ▸ S.smul_mem z tv
      simpa only [sub_add_cancel] using S.add_mem diff hv

private theorem composite_zero_iff_restrict_twice {X D B : Scheme.{u}}
    (i : D ⟶ X) (j : B ⟶ D) (A : X.Modules) (w : Γ(A,⊤)) :
    pullbackGlobalSections (j ≫ i) A w = 0 ↔
      pullbackSectionTop j ((Scheme.Modules.pullback i).obj A) (pullbackSectionTop i A w) = 0 := by
  let e := (Scheme.Modules.pullbackComp j i).app A
  rw [pullbackGlobalSections_eq_pullbackSectionTop]
  have comp := pullbackSectionTop_comp j i A w
  constructor
  · intro van
    rw [←comp,van,map_zero]
  · intro van
    apply Scheme.Modules.inv_app_injective e (op ⊤)
    exact (comp.trans van).trans (e.inv.val.app (op ⊤)).hom.map_zero.symm

set_option maxHeartbeats 800000 in
/-- On a nonzero anticanonical member, an independent triple spanning the kernel of
restriction to an effective Cartier divisor on that member cannot satisfy the conic
equation in the tensor square of the restricted anticanonical bundle. -/
theorem anticanonicalMember_threeSectionKernel_no_conic {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
    let D := zeroScheme X A (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj A
    ∀ (B : D.subscheme.IdealSheafData), IsEffectiveCartierDivisor B →
    ∀ b : Fin 3 → globalSectionsOverField k (i ≫ s) G, LinearIndependent k b →
      Submodule.span k (Set.range b) = LinearMap.ker (recognitionRestriction (i ≫ s) G B.subschemeι) →
      PanelB.polarizationProduct G (b 0) (b 2) ≠ PanelB.polarizationProduct G (b 1) (b 1) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp rho index t nz => ?_
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  refine fun B cart b ind span rel => ?_
  let f := recognitionRestriction s A i
  let g := recognitionRestriction (i ≫ s) G B.subschemeι
  let t₀ : globalSectionsOverField k s A := t.eval (op ⊤)
  obtain ⟨sur,ker⟩ := anticanonicalMemberKernel s dim A (Iso.refl _) amp t nz
  have onto : Function.Surjective f := by
    intro a
    obtain ⟨v,hv⟩ := sur a
    exact ⟨v,(pullbackGlobalSections_eq_pullbackSectionTop i A v).symm.trans hv⟩
  obtain ⟨c,hc,ind4,span4⟩ := lift_restrictionKernel_basis f g onto t₀ nz ker b ind span
  let j := B.subschemeι
  let m := j ≫ i
  have pull (a : Fin 3) : pullbackSectionTop i A (c a) = b a := hc a
  have van (a : Fin 3) : pullbackGlobalSections m A (c a) = 0 := by
    apply (composite_zero_iff_restrict_twice i j A (c a)).2
    rw [pull]
    change b a ∈ LinearMap.ker g
    rw [←span]
    exact Submodule.subset_span ⟨a,rfl⟩
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  have liftedRelation : PanelB.polarizationProduct G (pullbackSectionTop i A (c 0))
        (pullbackSectionTop i A (c 2)) =
      PanelB.polarizationProduct G (pullbackSectionTop i A (c 1))
        (pullbackSectionTop i A (c 1)) :=
    (congrArg₂ (PanelB.polarizationProduct G) (pull 0) (pull 2)).trans
      (rel.trans (congrArg₂ (PanelB.polarizationProduct G) (pull 1) (pull 1)).symm)
  obtain ⟨d,quot,vd⟩ := conicRelation_exists_quotient_vanishing s A t reg (c 0) (c 1) (c 2)
    B cart (van 0) (van 1) (van 2) liftedRelation
  have member : (d : globalSectionsOverField k s A) ∈
      Submodule.span k (Set.range (Fin.cons t₀ c : Fin 4 → globalSectionsOverField k s A)) := by
    rw [span4]
    exact (composite_zero_iff_restrict_twice i j A d).1 vd
  exact anticanonicalFourSections_no_conic_relation s dim amp rho index
    (Fin.cons t₀ c) ind4 d member quot

end FanoThreefolds.PanelE
end
