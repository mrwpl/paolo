import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory

universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance tensorSquareModulesMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A sheaf isomorphic to the tensor square of a line bundle has eight times its cubic
self-intersection. All intersections use three copies on the identity closed immersion. -/
theorem cube_of_tensorSquare {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X ≤ 3)
    (H A : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    [hA : Stacks.Ample.IsInvertibleModule X A] (e : A ≅ H ⊗ H) :
    selfIntersectionNumber k s (𝟙 X) 3 hd A = 8 * selfIntersectionNumber k s (𝟙 X) 3 hd H := by
  let c := Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf
  let hHH := Stacks.SheafOfModules.isInvertible_schemeTensor X H H hH hH
  have ha : c A hA = (2 : ℤ) • c H hH := calc
    c A hA = c (Stacks.SheafOfModules.schemeTensor X H H) hHH :=
      (Stacks.SheafOfModules.picardClass_eq_iff X.presheaf X.ringCatIsSheaf _ _ _ _).mpr ⟨e⟩
    _ = c H hH + c H hH := Stacks.SheafOfModules.picardClass_schemeTensor X H H hH hH
    _ = (2 : ℤ) • c H hH := (two_zsmul _).symm
  let B := picardIntersection k s (𝟙 X) 3 hd
  have evalA : B (fun _ => c A hA) = selfIntersectionNumber k s (𝟙 X) 3 hd A :=
    picardIntersection_picardClass k s (𝟙 X) 3 hd (fun _ => A)
  have evalH : B (fun _ => c H hH) = selfIntersectionNumber k s (𝟙 X) 3 hd H :=
    picardIntersection_picardClass k s (𝟙 X) 3 hd (fun _ => H)
  rw [← evalA, ← evalH, ha]
  have scale := B.map_smul_univ (fun _ => (2 : ℤ)) (fun _ => c H hH)
  simpa using scale

end FanoThreefolds
