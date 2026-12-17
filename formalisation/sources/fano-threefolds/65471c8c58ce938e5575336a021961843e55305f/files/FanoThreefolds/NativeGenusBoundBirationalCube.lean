import FanoThreefolds.NativeGenusBoundMixedRestriction
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DominantPullback
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem stalk_iso_iff (f : X ⟶ Y) (x : X) {y : Y} (eq : f.base x = y) :
    Function.Bijective ((eq ▸ f.stalkMap x).hom) ↔ IsIso (f.stalkMap x) := by
  cases eq
  exact (ConcreteCategory.isIso_iff_bijective _).symm

/-- The field degree detects birationality, including for proper maps
that contract curves or divisors. -/
theorem degree_one_iff_isBirational [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] [LocallyOfFiniteType f] : degreeOver f = 1 ↔ IsBirational f := by
  letI : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap f).toAlgebra
  have gen : f (genericPoint X) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  rw [degreeOver_eq_finrank f rfl,Algebra.finrank_eq_one_iff_bijective_algebraMap]
  change Function.Bijective (dominantFunctionFieldMap f) ↔ _
  have cmp : Function.Bijective (dominantFunctionFieldMap f) ↔ IsIso (f.stalkMap (genericPoint X)) := by
    unfold dominantFunctionFieldMap
    exact stalk_iso_iff f (genericPoint X) gen
  rw [cmp]
  simp only [isBirational_iff,genericPoints_eq_singleton,Set.bijOn_singleton,
    Set.mem_singleton_iff,forall_eq,gen,true_and]

noncomputable def cube (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X = 3)
    (a : X.picardGroup) : ℤ :=
  picardIntersection k s (𝟙 X) 3 dim.le (fun _ => a)

theorem class_cube (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X = 3)
    (L : X.Modules) [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    cube s dim (X.picardClass L hL) = selfIntersectionNumber k s (𝟙 X) 3 dim.le L :=
  picardIntersection_picardClass k s (𝟙 X) 3 dim.le (fun _ => L)

/-- A dominant map multiplies the cube of a Picard class by its
function-field degree. -/
theorem cube_pullback [IsIntegral X] [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [LocallyOfFiniteType f] (dx : topologicalKrullDim X = 3)
    (dy : topologicalKrullDim Y = 3) (a : Y.picardGroup) :
    cube (f ≫ s) dx (schemePullbackClassHom f a) = (degreeOver f : ℤ) * cube s dy a := by
  obtain ⟨L,hl,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf a
  let M : Y.Modules := L
  letI := hl.toAlgebraicGeometry
  let N := (Scheme.Modules.pullback f).obj M
  have h := DelPezzo.CubicPicard.pullbackClass_of_iso f M N hl inferInstance (Iso.refl _)
  change cube (f ≫ s) dx (schemePullbackClassHom f (Y.picardClass M hl)) =
    (degreeOver f : ℤ) * cube s dy (Y.picardClass M hl)
  rw [h]
  exact (class_cube (f ≫ s) dx N).trans
    ((selfIntersectionNumber_pullback_of_isDominant k (f ≫ s) s f rfl 3 dx dy M).trans
      (congrArg (fun t => (degreeOver f : ℤ) * t) (class_cube s dy M).symm))

private theorem add_first {G : Type*} [AddCommGroup G]
    (P : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ) (a b x y : G) :
    P ![a + b,x,y] = P ![a,x,y] + P ![b,x,y] := by
  classical
  have eq (z : G) : Function.update ![a,x,y] 0 z = ![z,x,y] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [eq] using P.map_update_add ![a,x,y] 0 a b

private theorem cyclic_pair (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X = 3)
    (x y z : X.picardGroup) :
    let P := picardIntersection k s (𝟙 X) 3 dim.le
    P ![y,z,x] = P ![x,y,z] := by
  let q : Fin 3 → X.picardGroup := ![x,y,z]
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  have eq : (fun j => q (σ j)) = ![y,z,x] := by
    funext j
    fin_cases j <;> simp [q,σ,Equiv.swap_apply_def]
  have perm := intersectionNumber_comp_perm k s (𝟙 X) 3 dim.le (fun i => picardRep (q i)) σ
  change picardIntersection k s (𝟙 X) 3 dim.le (fun i => q (σ i)) =
    picardIntersection k s (𝟙 X) 3 dim.le q at perm
  rw [eq] at perm
  exact perm

/-- A telescoping difference of cubes, using three surface pairings. -/
theorem cube_decrement (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X = 3)
    (A B E : X.picardGroup) (split : A + (2 : ℤ) • E = B) :
    let P := picardIntersection k s (𝟙 X) 3 dim.le
    cube s dim A = cube s dim B - 2 * (P ![E,A,A] + P ![E,A,B] + P ![E,B,B]) := by
  let P := picardIntersection k s (𝟙 X) 3 dim.le
  have step (x y : X.picardGroup) : P ![B,x,y] = P ![A,x,y] + 2 * P ![E,x,y] := by
    rw [← split,two_zsmul,add_first,add_first,two_mul]
  have diag (x : X.picardGroup) : cube s dim x = P ![x,x,x] := by
    have eq : (![x,x,x] : Fin 3 → X.picardGroup) = fun _ => x := by
      funext i
      fin_cases i <;> rfl
    rw [eq]
    rfl
  change cube s dim A = cube s dim B - 2 * (P ![E,A,A] + P ![E,A,B] + P ![E,B,B])
  rw [diag,diag]
  have h₁ : P ![A,A,B] = P ![B,A,A] := cyclic_pair s dim B A A
  have h₂ : P ![A,B,B] = P ![B,A,B] := cyclic_pair s dim B A B
  rw [step B B,h₂,step A B,h₁,step A A]
  ring

end FanoThreefolds.PanelE.GenusBound.Point
