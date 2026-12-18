import FanoThreefolds.PanelBDegreeOneIntegralMember
import FanoThreefolds.DegreeOneRegularPairCartier
import FanoThreefolds.DegreeOneRegularPairTarget

/-! Successive integral Cartier cuts of the supplied degree-one polarization. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u

namespace FanoThreefolds.DegreeOneResume

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance pairMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A genuine pair of successive integral Cartier cuts, with a lifted second
section, scalar curve constants, genus one and actual polarization degree one. -/
theorem exists_degreeOne_integral_regular_pair {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj H
      letI := isInvertible_pullbackObj i H
      IsIntegral D.subscheme ∧ ∃ z : G.sections, z.eval (op ⊤) ≠ 0 ∧
        IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z ∧
        (∃ b : Γ(H, ⊤), pullbackGlobalSections i H b = z.eval (op ⊤)) ∧
        let C := zeroScheme D.subscheme G (z.eval (op ⊤))
        let j := C.subschemeι
        let q := j ≫ i ≫ s
        let N := (Scheme.Modules.pullback j).obj G
        letI := isInvertible_pullbackObj j G
        IsIntegral C.subscheme ∧ ∃ dim : topologicalKrullDim C.subscheme = 1,
          Module.finrank k (cohomologyOverField k q
            (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 ∧
          genus q = 1 ∧ invertibleCurveDegree k q dim.le N = 1 := by
  let : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have rankH : Module.finrank k (globalSectionsOverField k s H) = 3 := by
    have count := indexTwoSectionCount s hd H ample square
    rw [cube] at count
    omega
  let : Nontrivial (globalSectionsOverField k s H) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (v : Γ(H, ⊤))
  have ht : t.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne hv
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let p := i ≫ s
  let G := (Scheme.Modules.pullback i).obj H
  let : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  let : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  let : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  have integralD : IsIntegral D.subscheme := degreeOneMemberIntegral s hd H ample square cube t ht
  have cartierD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  obtain ⟨dimD,_⟩ := degreeOneMemberDegree s hd H ample square cube t ht
  obtain ⟨onto,rank⟩ := restriction_to_regular_member s H t reg
    (recognitionConstantRank s) (recognitionStructureCohomology s hd H ample square 1 (by decide))
  have rankG : Module.finrank k (globalSectionsOverField k p G) = 2 := by
    change Module.finrank k (globalSectionsOverField k p G) + 1 =
      Module.finrank k (globalSectionsOverField k s H) at rank
    omega
  let : Nontrivial (globalSectionsOverField k p G) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : globalSectionsOverField k p G)
  let z := Stacks.SheafOfModules.sectionsOfTop G (w : Γ(G, ⊤))
  have hz : z.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans_ne hw
  have regZ := isRegularSection_of_eval_top_ne_zero G z hz
  obtain ⟨b,hb⟩ := onto (z.eval (op ⊤))
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let q := j ≫ i ≫ s
  let N := (Scheme.Modules.pullback j).obj G
  let : IsClosedImmersion j := IsClosedImmersion.instSubschemeι C
  let : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  let : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  obtain ⟨dimC,constants,genusOne,degreeC⟩ :=
    quadricsRegularSectionCurve s hd H ample square t reg z regZ
  rw [cube] at degreeC
  change topologicalKrullDim C.subscheme = 1 at dimC
  change invertibleCurveDegree k q dimC.le N = 1 at degreeC
  let : Nonempty C.subscheme := by
    apply not_isEmpty_iff.mp
    intro empty
    have bot := (topologicalKrullDim_eq_bot_iff_isEmpty C.subscheme).mpr empty
    exact (by decide : (1 : WithBot ℕ∞) ≠ ⊥) (dimC.symm.trans bot)
  have cartierC : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).mpr regZ
  have ampleG := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i H ample
  have cmD := cartierCutCohenMacaulay D cartierD
    (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field s))
  have numericC : selfIntersectionNumber k p j 1 dimC.le G = 1 :=
    (intersectionNumber_one_eq_invertibleCurveDegree k p j dimC.le G).trans degreeC
  have integralC : IsIntegral C.subscheme :=
    cartierIntegralOfDegreeOne p 1 dimD C cartierC G ampleG cmD dimC numericC
  exact ⟨t,ht,reg,integralD,z,hz,regZ,⟨b,hb⟩,integralC,dimC,constants,genusOne,degreeC⟩

end FanoThreefolds.DegreeOneResume

namespace FanoThreefolds.PanelB.DegreeOne

/-- A degree-one integral regular pair on the actual original polarized threefold. -/
theorem regularPairStatement_proved : RegularPairStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample square cube
  exact FanoThreefolds.DegreeOneResume.exists_degreeOne_integral_regular_pair s hd H ample square cube

end FanoThreefolds.PanelB.DegreeOne
