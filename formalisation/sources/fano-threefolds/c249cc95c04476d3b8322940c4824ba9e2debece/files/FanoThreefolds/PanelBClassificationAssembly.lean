import FanoThreefolds.PanelBClassificationProposal
import FanoThreefolds.PanelBIndexTwoGenerator
import FanoThreefolds.DegreeOneRecognition
import FanoThreefolds.DoubleSolidRecognition
import FanoThreefolds.IntrinsicRecognition
import FanoThreefolds.QuadricsRecognition

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u

namespace FanoThreefolds.PanelB.DegreeBound

@[instance_reducible] noncomputable local instance caseTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The four completed recognition theorems on their supplied polarization. -/
theorem primitive_models_through_degree_four {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)))
    (small : selfIntersectionNumber k s (𝟙 X) 3 hd.le H ≤ 4) :
    let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
    (d = 1 ∧ DegreeOne.HasPolarizedWeightedSextic s H) ∨
    (d = 2 ∧ HasPolarizedDoubleSolid s H) ∨
    (d = 3 ∧ HasPolarizedCubicPresentation s H) ∨
    (d = 4 ∧ HasPolarizedTwoQuadrics s H) := by
  let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
  have positive : 1 ≤ d := (lower_bound_and_delta s hd H ample square).1
  change d ≤ 4 at small
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with one | two | three | four
  · exact Or.inl ⟨one,(DegreeOne.intrinsicDegreeOneRecognitionStatement_proved
      k X s hd H h ample gen square one).2⟩
  · exact Or.inr (Or.inl ⟨two,(intrinsicQuarticDoubleSolidStatement_proved
      k X s hd H ample square two).2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨three,(intrinsicCubicRecognitionStatement_proved
      k X s hd H ample square three).2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨four,(intrinsicTwoQuadricsRecognitionStatement_proved
      k X s hd H ample square four).2.2⟩))

/-- At anticanonical volume at most 32 the rank-one index-two surface-section
bound is unnecessary: the actual models can already be recognized. -/
theorem rankOneIndexTwo_models_of_volume_le_32 {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (a : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (sheafDual (canonicalBundle s)))
    (amp : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s))) (rho : MMP.Mori.picardNumber s = 1)
    (index : IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup,
      X.picardClass (sheafDual (canonicalBundle s)) a = r • l} 2)
    (volume : selfIntersectionNumber k s (𝟙 X) 3 hd.le (sheafDual (canonicalBundle s)) ≤ 32) :
    ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
      (i : Stacks.Ample.IsInvertibleModule X H), letI := i
      let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
      Scheme.Modules.IsAmple X H ∧ Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
      Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) ∧
      ((d = 1 ∧ DegreeOne.HasPolarizedWeightedSextic s H) ∨
       (d = 2 ∧ HasPolarizedDoubleSolid s H) ∨ (d = 3 ∧ HasPolarizedCubicPresentation s H) ∨
       (d = 4 ∧ HasPolarizedTwoQuadrics s H)) := by
  obtain ⟨H,h,i,ample,gen,square,_,cube⟩ := rankOneIndexTwoGenerator s hd a amp rho index
  letI : Stacks.Ample.IsInvertibleModule X H := i
  refine ⟨H,h,i,ample,gen,square,primitive_models_through_degree_four s hd H h ample square gen ?_⟩
  omega

/-- Exact dependency of five-model recognition on the two outstanding
geometric results. Neither premise is an assumed classification of this X. -/
theorem rankOneIndexTwoModel_of_bound_and_degreeFive
    (bound : PrimitiveIndexTwoDegreeBoundStatement.{u})
    (v5 : PrimitiveDegreeFiveRecognitionStatement.{u}) : RankOneIndexTwoModelStatement.{u} := by
  intro k _ _ _ X s _ _ hd anti a amp rho index
  obtain ⟨H,h,i,ample,gen,square,degree⟩ :=
    rankOneExactIndexTwoAllowedDegrees_of_primitiveBound bound k X s hd a amp rho index
  letI : Stacks.Ample.IsInvertibleModule X H := i
  refine ⟨H,h,i,ample,gen,square,?_⟩
  by_cases five : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨five,(v5 k X s hd H h ample square five gen).2.2⟩)))
  · rcases primitive_models_through_degree_four s hd H h ample square gen (by omega) with a | b | c | e
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))

end FanoThreefolds.PanelB.DegreeBound
