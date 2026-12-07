import FanoThreefolds.PanelBRestartBoundCombined
import FanoThreefolds.TensorSquareCube

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u
namespace FanoThreefolds.PanelB.DegreeBound

@[instance_reducible] noncomputable local instance generatorTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- For an integral generator, the positive coefficient of a class is its greatest
positive divisor in the group. This uses injectivity as well as surjectivity. -/
private theorem greatest_of_positive_generator {P : Type*} [AddCommGroup P] {h a : P}
    (gen : Function.Bijective (zmultiplesHom P h)) {n : ℤ} (hn : 0 < n) (eq : a = n • h) :
    IsGreatest {r : ℤ | 0 < r ∧ ∃ l : P, a = r • l} n := by
  refine ⟨⟨hn,h,eq⟩,?_⟩
  rintro r ⟨_,l,hl⟩
  obtain ⟨m,hm⟩ := gen.surjective l
  change m • h = l at hm
  have mult : n = r*m := by
    apply gen.injective
    change n • h = (r*m) • h
    rw [mul_zsmul,hm,← eq,hl]
  exact Int.le_of_dvd hn ⟨m,mult⟩

/-- The exact index in the integral Picard group picks out the ample primitive
square root. Its ordinary triple intersection measures the anticanonical volume. -/
theorem rankOneIndexTwoGenerator {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (a : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (sheafDual (canonicalBundle s)))
    (ample : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s))) (rho : MMP.Mori.picardNumber s = 1)
    (index : IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup,
      X.picardClass (sheafDual (canonicalBundle s)) a = r • l} 2) :
    ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
      (i : Stacks.Ample.IsInvertibleModule X H), letI := i
      Scheme.Modules.IsAmple X H ∧
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
      Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) ∧
      1 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le (sheafDual (canonicalBundle s)) =
        8 * selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by
  let A := sheafDual (canonicalBundle s)
  obtain ⟨H,h,ampH,gen,n,hn,root⟩ := rankOneFanoPrimitiveGeneratorStatement_proved k X s hd ample rho
  letI i : Stacks.Ample.IsInvertibleModule X H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).1 h
  have coefficient := (tensorPowerIso_iff_picardClass_eq_zsmul A H a h n).1 root
  obtain rfl : n = 2 := (greatest_of_positive_generator gen hn coefficient).unique index
  obtain ⟨e⟩ := tensor_square_of_picard_root A H a h coefficient
  exact ⟨H,h,i,ampH,gen,⟨e⟩,(lower_bound_and_delta s hd H ampH ⟨e⟩).1,cube_of_tensorSquare s hd.le H A e⟩

end FanoThreefolds.PanelB.DegreeBound
