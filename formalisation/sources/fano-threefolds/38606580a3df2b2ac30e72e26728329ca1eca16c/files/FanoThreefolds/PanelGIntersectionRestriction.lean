module

public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport
import all StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelG.RegularCut

/-- Compute mixed intersections in stages for two closed immersions, including a
nonreduced or reducible source. At each term of the defining Euler difference the
two successive pullbacks of the line bundles agree with the composite pullback. -/
public theorem intersectionNumber_composite_restrict {k : Type u} [Field k]
    {P X Z : Scheme.{u}} (p : P ⟶ Spec (.of k)) [IsProper p]
    (j : X ⟶ P) [IsClosedImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℕ) (hd : topologicalKrullDim Z ≤ n) (L : Fin n → P.Modules)
    [∀ t, AlgebraicGeometry.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 (L t)] :
    intersectionNumber k p (i ≫ j) n hd L =
      intersectionNumber k (j ≫ p) i n hd (fun t => (Scheme.Modules.pullback j).obj (L t)) := by
  classical
  rw [intersectionNumber_eq_sum_chiOverField, intersectionNumber_eq_sum_chiOverField]
  refine Finset.sum_congr rfl fun T _ => congrArg (_ * ·) ?_
  let B (t : Fin n) := (Scheme.Modules.pullback (i ≫ j)).obj (L t)
  let C (t : Fin n) := (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj (L t))
  have iso (t : Fin n) : B t ≅ C t := ((Scheme.Modules.pullbackComp i j).app (L t)).symm
  have weights : (fun t : Fin n => ((if t ∈ T then 1 else 0 : ℕ) : ℤ)) =
      (fun t : Fin n => if t ∈ T then (1 : ℤ) else 0) := funext fun t => by split_ifs <;> rfl
  have cmp := AlgebraicGeometry.twistedSheafFamilyIso B C iso (fun t => if t ∈ T then 1 else 0)
    (Iso.refl (_root_.SheafOfModules.unit Z.ringCatSheaf))
  rw [weights] at cmp
  rw [Category.assoc]
  exact chiOverField_eq_of_iso k (i ≫ j ≫ p) cmp

/-- The value along a supplied source can be computed on that source with its
restricted line bundles. The source can be disconnected. -/
public theorem intersectionNumber_restricted_source {k : Type u} [Field k]
    {P X : Scheme.{u}} (p : P ⟶ Spec (.of k)) [IsProper p]
    (j : X ⟶ P) [IsClosedImmersion j] (n : ℕ) (hd : topologicalKrullDim X ≤ n)
    (L : Fin n → P.Modules)
    [∀ t, AlgebraicGeometry.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 (L t)] :
    intersectionNumber k p j n hd L =
      intersectionNumber k (j ≫ p) (𝟙 X) n hd (fun t => (Scheme.Modules.pullback j).obj (L t)) := by
  simpa only [Category.id_comp] using intersectionNumber_composite_restrict p j (𝟙 X) n hd L

/-- Replacing the source by an isomorphic scheme over the same ambient scheme
preserves every mixed intersection, without irreducibility hypotheses. -/
public theorem intersectionNumber_of_iso_over {k : Type u} [Field k]
    {P X Y : Scheme.{u}} (p : P ⟶ Spec (.of k)) [IsProper p]
    (j : X ⟶ P) [IsClosedImmersion j] (e : Y ≅ X) (b : Y ⟶ P) [IsClosedImmersion b]
    (triangle : e.hom ≫ j = b) (n : ℕ) (hx : topologicalKrullDim X ≤ n)
    (hy : topologicalKrullDim Y ≤ n) (L : Fin n → P.Modules)
    [∀ t, AlgebraicGeometry.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 (L t)] :
    intersectionNumber k p b n hy L = intersectionNumber k p j n hx L := by
  subst b
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  exact (intersectionNumber_composite_restrict p j e.hom n hy L).trans
    ((intersectionNumber_eq_intersectionNumber_id k (j ≫ p) e.hom n hy hx
      (fun t => (Scheme.Modules.pullback j).obj (L t))).trans
      (intersectionNumber_restricted_source p j n hx L).symm)

end FanoThreefolds.PanelG.RegularCut
