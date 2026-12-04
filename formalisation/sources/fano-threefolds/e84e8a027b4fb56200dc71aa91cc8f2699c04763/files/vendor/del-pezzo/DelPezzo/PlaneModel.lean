import DelPezzo.Contraction
import DelPezzo.MinimalDelPezzo
import DelPezzo.MinimalReduction
import DelPezzo.PlaneModelComposition
import DelPezzo.PlaneModelPointStep
import DelPezzo.PlaneModelQuadric

open CategoryTheory AlgebraicGeometry

universe u

namespace DelPezzo

private abbrev ampleOn {k : Type u} [Field k] (A : CastelnuovoSurface k) : Prop :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  HasAmpleAnticanonicalDivisor A.s

private theorem planeAlternative {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (A : CastelnuovoSurface k) :
    ampleOn A → IsSplitQuadricOver A.s ∨ HasBirationalPlaneMorphism A.s := by
  classical
  refine (measure (fun B : CastelnuovoSurface k => B.curveTestedHodgeRank)).wf.induction
    (C := fun B => ampleOn B → IsSplitQuadricOver B.s ∨ HasBirationalPlaneMorphism B.s) A ?_
  intro C ih ample
  letI : AlgebraicGeometry.IsProjectiveVariety k C.s := C.surface.1
  letI : Smooth C.s := C.surface.2.1
  letI : IsLocallyNoetherian C.X := LocallyOfFiniteType.isLocallyNoetherian C.s
  letI : IsNormal C.X := isNormal_of_isRegular C.X (isRegular_of_smooth_over_field C.s)
  letI : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.s
  by_cases hmin : C.IsMinimal
  · obtain (⟨e, he⟩ | hquad) :=
      minimalDelPezzoStatement_proved k C.X C.s C.surface ample hmin
    · exact Or.inr (hasBirationalPlaneMorphism_of_iso e he)
    · exact Or.inl hquad
  · apply Or.inr
    obtain ⟨E, hE⟩ : ∃ E : MMP.Mori.PrimeDivisor C.X, MMP.Mori.IsMinusOneCurve C.s E := by
      by_contra hnone
      exact hmin (fun E hE => hnone ⟨E, hE⟩)
    obtain ⟨Y, sY, hY, ampleY, π, hπ, _⟩ :=
      contractionStatement_proved k C.X C.s C.surface ample E hE
    let B : CastelnuovoSurface k := ⟨Y, sY, hY,
      pointBlowdownH1Descent_proved k C.X Y C.s sY C.surface hY E.idealSheaf π hπ C.h1,
      pointBlowdownBicanonicalDescent_proved k C.X Y C.s sY C.surface hY E.idealSheaf π hπ C.p2⟩
    have step := CastelnuovoSurface.pointStep_of_isPointBlowdown C B E π hE hπ
    have drop := CastelnuovoSurface.pointStep_curveTestedHodgeRank_lt C B step
    obtain hquad | hplane := ih B drop ampleY
    · exact hasBirationalPlaneMorphism_of_pointBlowdown_splitQuadric hπ hquad
    · exact hasBirationalPlaneMorphism_comp C.surface hY π hπ.2.2.1 hπ.1 hplane

/-- Every del Pezzo surface over the given field is the split quadric over that field
or admits a birational morphism over that field to the polynomial projective plane. -/
theorem splitQuadric_or_hasBirationalPlaneMorphism {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface s) :
    letI : AlgebraicGeometry.IsProjectiveVariety k s := hX.1
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    HasAmpleAnticanonicalDivisor s → IsSplitQuadricOver s ∨ HasBirationalPlaneMorphism s := by
  refine fun ample => ?_
  let A : CastelnuovoSurface k := ⟨X, s, hX,
    (cohomologyStatement_proved k X s hX ample).1 1 (by decide),
    bicanonicalVanishingStatement_proved k X s hX ample⟩
  exact planeAlternative A ample

/-- Book Proposition 2.14, with its birational morphism over the original ground field. -/
theorem planeModelStatement_proved : PlaneModelStatement.{u} := by
  intro k _ _ _ X s hX
  exact fun ample hquad =>
    (splitQuadric_or_hasBirationalPlaneMorphism s hX ample).resolve_left hquad

end DelPezzo
