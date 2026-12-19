import FanoThreefolds.NativeGenusBoundThreeZeros
import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback

/-! Three marked points rigidify an actual genus-zero normalization. -/

open CategoryTheory AlgebraicGeometry

universe u

namespace FanoThreefolds.PanelE.GenusBound.Movable

private theorem comap_fixed {C T : Scheme.{u}} (σ : C ⟶ C) [IsIso σ]
    (z : T ⟶ C) (fix : z ≫ σ = z) : z.ker.comap σ = z.ker := by
  have le (f : C ⟶ C) (hf : z ≫ f = z) : z.ker.comap f ≤ z.ker := by
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
    exact (Scheme.IdealSheafData.map_ker z f |>.trans (congrArg Scheme.Hom.ker hf)).ge
  have hi : z ≫ inv σ = z := by
    rw [← cancel_mono σ,Category.assoc,IsIso.inv_hom_id,Category.comp_id,fix]
  refine le_antisymm (le σ fix) ?_
  have h := Scheme.IdealSheafData.comap_mono σ (le (inv σ) hi)
  change (z.ker.comap (inv σ)).comap σ ≤ z.ker.comap σ at h
  rw [← Scheme.IdealSheafData.comap_comp,IsIso.hom_inv_id,Scheme.IdealSheafData.comap_id] at h
  exact h

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
  (s : C ⟶ Spec (.of k)) [IsCurve k s] [IsProper s] [Smooth s]

/-- An automorphism over the original field fixing three distinct closed points
of a smooth proper integral curve of genus zero is the identity. -/
theorem rigid_three_points (gen : genus s = 0)
    (σ : C ⟶ C) [IsIso σ] (hs : σ ≫ s = s)
    (p q r : C)
    (hp : IsClosed ({p} : Set C)) (hq : IsClosed ({q} : Set C)) (hr : IsClosed ({r} : Set C))
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (fp : σ p = p) (fq : σ q = q) (fr : σ r = r) : σ = 𝟙 C := by
  let z := pointOfClosedPoint s p hp
  have hz : z ≫ s = 𝟙 _ := pointOfClosedPoint_comp s p hp
  have fix : z ≫ σ = z := by
    refine ext_of_apply_closedPoint_eq s ?_ hz ?_
    · rw [Category.assoc,hs,hz]
    · let t : Spec (.of k) := IsLocalRing.closedPoint k
      change σ (z t) = z t
      have zt : z t = p := pointOfClosedPoint_apply s p hp t
      exact (congrArg (fun c : C => σ c) zt).trans (fp.trans zt.symm)
  let D := z.ker
  let L := Stacks.Divisors.divisorSheaf D
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_ker_pointOfClosedPoint k s hp
  letI : Stacks.Ample.IsInvertibleModule C L := Stacks.Divisors.isInvertible_divisorSheaf D
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ s).appTop) :=
    isIso_ΓSpecIso_inv_comp_appTop_subschemeι_ker_pointOfClosedPoint k s hp
  have deg := invertibleCurveDegree_divisorSheaf_eq_one k s
    (IsCurve.topologicalKrullDim_eq_one (f := s)).le D
  have same : D.comap σ = D := comap_fixed σ z fix
  letI : Stacks.Divisors.IsPullbackDefined σ D := by
    change Stacks.Divisors.IsEffectiveCartierDivisor (D.comap σ)
    rw [same]
    infer_instance
  let e : (Scheme.Modules.pullback σ).obj L ≅ L :=
    Stacks.Divisors.invertibleSheafPullbackIso σ D ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf same)
  have fixed := fixed_on_closed s gen σ hs L deg e p q r hp hq hr pq pr qr fp fq fr
  letI : LocallyOfFiniteType (σ ≫ s) := by rw [hs]; infer_instance
  exact ext_of_apply_eq s Set.univ isOpen_univ.isLocallyClosed dense_univ
    (fun x _ h => fixed x h) (hs.trans (Category.id_comp s).symm)

/-- If a reparametrization of a normalization has the same three marked values
and each marked fibre is a singleton, the parametrized maps coincide. -/
theorem three_marks {X : Scheme.{u}} (gen : genus s = 0)
    (f g : C ⟶ X) (σ : C ⟶ C) [IsIso σ] (hs : σ ≫ s = s) (lift : σ ≫ f = g)
    (x : Fin 3 → C) (closed : ∀ i, IsClosed ({x i} : Set C)) (distinct : Function.Injective x)
    (single : ∀ i y, f y = f (x i) → y = x i) (agree : ∀ i, g (x i) = f (x i)) :
    g = f := by
  have fix (i : Fin 3) : σ (x i) = x i := single i _ (by
    rw [← Scheme.Hom.comp_apply, lift]
    exact agree i)
  have idσ := rigid_three_points s gen σ hs (x 0) (x 1) (x 2) (closed 0) (closed 1)
    (closed 2) (distinct.ne (by decide)) (distinct.ne (by decide)) (distinct.ne (by decide))
    (fix 0) (fix 1) (fix 2)
  rw [← lift,idσ,Category.id_comp]

end FanoThreefolds.PanelE.GenusBound.Movable
