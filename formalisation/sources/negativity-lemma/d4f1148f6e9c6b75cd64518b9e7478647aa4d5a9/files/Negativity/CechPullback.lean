import Negativity.CartierPresentation

/-!
Pullback of a rational transition function that is a regular unit near a
point of an integral curve. This construction does not attempt to restrict a
possibly vanishing divisor equation to a curve in its support. Instead it
uses the unit's germ, the morphism on stalks, and the curve's function field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The image in the curve's function field of a regular function defined
on a neighborhood of the image of `c`. -/
def regularGermImage {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (U : Y.Opens) (hy : i.base c ∈ U)
    (a : Γ(Y, U)) : C.functionField :=
  algebraMap (C.presheaf.stalk c) C.functionField
    (i.stalkMap c (Y.presheaf.germ U (i.base c) hy a))

/-- The stalk-based construction equals the generic value of the pulled-back
regular section on the preimage open. -/
theorem regularGermImage_eq_germToFunctionField
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (U : Y.Opens) (hy : i.base c ∈ U)
    (a : Γ(Y, U)) :
    letI : Nonempty (i ⁻¹ᵁ U) := ⟨⟨c, hy⟩⟩
    regularGermImage i c U hy a =
      C.germToFunctionField (i ⁻¹ᵁ U) (i.app U a) := by
  letI : Nonempty (i ⁻¹ᵁ U) := ⟨⟨c, hy⟩⟩
  unfold regularGermImage
  rw [i.germ_stalkMap_apply U c hy a]
  exact C.algebraMap_germ_eq_germToFunctionField hy (i.app U a)

/-- The image depends only on the rational function represented by `a`,
not on its open neighborhood or regular representative. -/
theorem regularGermImage_eq_of_sameRational
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    (U V : Y.Opens) (hu : i.base c ∈ U) (hv : i.base c ∈ V)
    (a : Γ(Y, U)) (b : Γ(Y, V))
    (hab : (letI : Nonempty U := ⟨⟨i.base c, hu⟩⟩
            letI : Nonempty V := ⟨⟨i.base c, hv⟩⟩
            Y.germToFunctionField U a = Y.germToFunctionField V b)) :
    regularGermImage i c U hu a = regularGermImage i c V hv b := by
  letI : Nonempty U := ⟨⟨i.base c, hu⟩⟩
  letI : Nonempty V := ⟨⟨i.base c, hv⟩⟩
  have hstalk : Y.presheaf.germ U (i.base c) hu a =
      Y.presheaf.germ V (i.base c) hv b := by
    apply (IsFractionRing.injective
      (Y.presheaf.stalk (i.base c)) Y.functionField)
    simpa only [Y.algebraMap_germ_eq_germToFunctionField] using hab
  simp [regularGermImage, hstalk]

/-- Equal rational functions on `Y` have equal pulled-back generic values
even when represented by units near different points of the integral curve.
The nonempty preimages both contain the curve's generic point. -/
theorem regularGermImage_eq_of_sameRational_differentPoints
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c d : C)
    (U V : Y.Opens) (hu : i.base c ∈ U) (hv : i.base d ∈ V)
    (a : Γ(Y, U)) (b : Γ(Y, V))
    (hab : (letI : Nonempty U := ⟨⟨i.base c, hu⟩⟩
            letI : Nonempty V := ⟨⟨i.base d, hv⟩⟩
            Y.germToFunctionField U a = Y.germToFunctionField V b)) :
    regularGermImage i c U hu a = regularGermImage i d V hv b := by
  have hηU : i.base (genericPoint C) ∈ U := by
    have hnonempty : Nonempty (i ⁻¹ᵁ U) := ⟨⟨c, hu⟩⟩
    exact ((genericPoint_spec C).mem_open_set_iff
      (i ⁻¹ᵁ U).isOpen).mpr (by simpa using hnonempty)
  have hηV : i.base (genericPoint C) ∈ V := by
    have hnonempty : Nonempty (i ⁻¹ᵁ V) := ⟨⟨d, hv⟩⟩
    exact ((genericPoint_spec C).mem_open_set_iff
      (i ⁻¹ᵁ V).isOpen).mpr (by simpa using hnonempty)
  calc
    regularGermImage i c U hu a =
        regularGermImage i (genericPoint C) U hηU a := by
      rw [regularGermImage_eq_germToFunctionField,
        regularGermImage_eq_germToFunctionField]
    _ = regularGermImage i (genericPoint C) V hηV b := by
      apply regularGermImage_eq_of_sameRational
      exact hab
    _ = regularGermImage i d V hv b := by
      rw [regularGermImage_eq_germToFunctionField,
        regularGermImage_eq_germToFunctionField]

/-- A proposed pullback value for a rational function regular and invertible
near the image of `c`. -/
def IsPullbackRegularUnitValue {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (h : Y.functionField)
    (v : C.functionField) : Prop :=
  ∃ U : Y.Opens, ∃ hy : i.base c ∈ U,
    ∃ a : Γ(Y, U), IsUnit a ∧
      (letI : Nonempty U := ⟨⟨i.base c, hy⟩⟩
       Y.germToFunctionField U a = h) ∧
      v = regularGermImage i c U hy a

/-- A regular-unit transition has a unique pullback value in the curve's
function field. This is the local choice-independence needed by the Čech
cocycle construction. -/
theorem existsUnique_pullbackRegularUnitValue
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) {h : Y.functionField}
    (hh : IsRegularUnitAt h (i.base c)) :
    ∃! v : C.functionField, IsPullbackRegularUnitValue i c h v := by
  obtain ⟨U, hu, a, ha, heq⟩ := hh
  refine ⟨regularGermImage i c U hu a,
    ⟨U, hu, a, ha, heq, rfl⟩, ?_⟩
  intro v hv
  obtain ⟨V, hv', b, hb, heq', rfl⟩ := hv
  exact regularGermImage_eq_of_sameRational i c V U hv' hu b a
    (heq'.trans heq.symm)

/-- The canonical pullback of a rational function that is a regular unit
near the image of `c`. It is defined by unique local representatives. -/
def pullbackRegularUnitAt {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (h : Y.functionField)
    (hh : IsRegularUnitAt h (i.base c)) : C.functionField :=
  Classical.choose (existsUnique_pullbackRegularUnitValue i c hh)

theorem pullbackRegularUnitAt_spec {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (h : Y.functionField)
    (hh : IsRegularUnitAt h (i.base c)) :
    IsPullbackRegularUnitValue i c h (pullbackRegularUnitAt i c h hh) :=
  (Classical.choose_spec (existsUnique_pullbackRegularUnitValue i c hh)).1

/-- A pulled-back regular unit is nonzero even if a defining equation of
the original divisor vanishes identically on the curve. -/
theorem pullbackRegularUnitAt_ne_zero {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (h : Y.functionField)
    (hh : IsRegularUnitAt h (i.base c)) :
    pullbackRegularUnitAt i c h hh ≠ 0 := by
  obtain ⟨U, hy, a, ha, _, heq⟩ := pullbackRegularUnitAt_spec i c h hh
  rw [heq]
  have h₁ : IsUnit (Y.presheaf.germ U (i.base c) hy a) :=
    ha.map (Y.presheaf.germ U (i.base c) hy).hom
  have h₂ : IsUnit (i.stalkMap c (Y.presheaf.germ U (i.base c) hy a)) :=
    h₁.map (i.stalkMap c).hom
  exact (h₂.map (algebraMap (C.presheaf.stalk c) C.functionField)).ne_zero

/-- Pulling back a regular unit along a scheme morphism gives a rational
function that is itself regular and invertible near the curve point. This
is the actual unit condition required for a Čech line-bundle cocycle. -/
theorem pullbackRegularUnitAt_isRegularUnitAt
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C) (h : Y.functionField)
    (hh : IsRegularUnitAt h (i.base c)) :
    IsRegularUnitAt (pullbackRegularUnitAt i c h hh) c := by
  obtain ⟨U, hy, a, ha, _, heq⟩ := pullbackRegularUnitAt_spec i c h hh
  letI : Nonempty (i ⁻¹ᵁ U) := ⟨⟨c, hy⟩⟩
  refine ⟨i ⁻¹ᵁ U, hy, i.app U a, ?_, ?_⟩
  · exact ha.map (i.app U).hom
  · rw [heq]
    exact (regularGermImage_eq_germToFunctionField i c U hy a).symm

/-- Pullback of a regular rational unit is independent of which point of
the integral curve was used to evaluate its germ. -/
theorem pullbackRegularUnitAt_eq
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c d : C) (h : Y.functionField)
    (hc : IsRegularUnitAt h (i.base c))
    (hd : IsRegularUnitAt h (i.base d)) :
    pullbackRegularUnitAt i c h hc = pullbackRegularUnitAt i d h hd := by
  obtain ⟨U, hu, a, _, hea, hca⟩ := pullbackRegularUnitAt_spec i c h hc
  obtain ⟨V, hv, b, _, heb, hdb⟩ := pullbackRegularUnitAt_spec i d h hd
  rw [hca, hdb]
  exact regularGermImage_eq_of_sameRational_differentPoints
    i c d U V hu hv a b (hea.trans heb.symm)

/-- A rational function regular and invertible at some point of the curve
has a well-defined generic pullback. -/
def HasRegularUnitPullback {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (h : Y.functionField) : Prop :=
  ∃ c : C, IsRegularUnitAt h (i.base c)

/-- Pullback of a rational transition unit to the function field of an
integral curve. The point used to construct it is immaterial. -/
def pullbackRegularUnit {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (h : Y.functionField)
    (hh : HasRegularUnitPullback i h) : C.functionField :=
  pullbackRegularUnitAt i (Classical.choose hh) h (Classical.choose_spec hh)

theorem pullbackRegularUnit_eq_at {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (h : Y.functionField)
    (hh : HasRegularUnitPullback i h)
    (c : C) (hc : IsRegularUnitAt h (i.base c)) :
    pullbackRegularUnit i h hh = pullbackRegularUnitAt i c h hc :=
  pullbackRegularUnitAt_eq i (Classical.choose hh) c h
    (Classical.choose_spec hh) hc

theorem pullbackRegularUnit_ne_zero {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (h : Y.functionField)
    (hh : HasRegularUnitPullback i h) :
    pullbackRegularUnit i h hh ≠ 0 :=
  pullbackRegularUnitAt_ne_zero i (Classical.choose hh) h
    (Classical.choose_spec hh)

/-- Pullback of regular transition units respects multiplication at a
common point. No rational divisor equation is evaluated on the curve. -/
theorem pullbackRegularUnitAt_mul {Y C : Scheme.{u}}
    [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    (h j : Y.functionField)
    (hh : IsRegularUnitAt h (i.base c))
    (hj : IsRegularUnitAt j (i.base c))
    (hhj : IsRegularUnitAt (h * j) (i.base c)) :
    pullbackRegularUnitAt i c (h * j) hhj =
      pullbackRegularUnitAt i c h hh * pullbackRegularUnitAt i c j hj := by
  obtain ⟨U, hu, a, _, hea, hpa⟩ := pullbackRegularUnitAt_spec i c h hh
  obtain ⟨V, hv, b, _, heb, hpb⟩ := pullbackRegularUnitAt_spec i c j hj
  obtain ⟨W, hw, d, _, hed, hpd⟩ := pullbackRegularUnitAt_spec i c (h * j) hhj
  letI : Nonempty U := ⟨⟨i.base c, hu⟩⟩
  letI : Nonempty V := ⟨⟨i.base c, hv⟩⟩
  letI : Nonempty W := ⟨⟨i.base c, hw⟩⟩
  have heq : Y.presheaf.germ W (i.base c) hw d =
      Y.presheaf.germ U (i.base c) hu a *
        Y.presheaf.germ V (i.base c) hv b := by
    apply (IsFractionRing.injective
      (Y.presheaf.stalk (i.base c)) Y.functionField)
    simp only [map_mul, Y.algebraMap_germ_eq_germToFunctionField]
    exact hed.trans (congrArg₂ (· * ·) hea.symm heb.symm)
  rw [hpd, hpa, hpb]
  unfold regularGermImage
  rw [heq]
  simp

/-- The rational transition function of a Cartier divisor pulled back to
an integral curve at a point lying in both charts. Its construction uses
only the regular unit on the overlap, so it is valid if the whole curve lies
in the divisor's support. -/
def CartierPresentation.transitionPullback
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y y' : Y) (hy : i.base c ∈ P.chart y)
    (hy' : i.base c ∈ P.chart y') : C.functionField :=
  pullbackRegularUnitAt i c (P.equation y / P.equation y')
    (P.transition y y' (i.base c) hy hy')

theorem CartierPresentation.transitionPullback_ne_zero
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y y' : Y) (hy : i.base c ∈ P.chart y)
    (hy' : i.base c ∈ P.chart y') :
    P.transitionPullback i c y y' hy hy' ≠ 0 :=
  pullbackRegularUnitAt_ne_zero i c _ _

theorem CartierPresentation.transitionPullback_isRegularUnitAt
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y y' : Y) (hy : i.base c ∈ P.chart y)
    (hy' : i.base c ∈ P.chart y') :
    IsRegularUnitAt (P.transitionPullback i c y y' hy hy') c :=
  pullbackRegularUnitAt_isRegularUnitAt i c _
    (P.transition y y' (i.base c) hy hy')

/-- On a nonempty intersection of two pulled-back charts, the generic
transition function is independent of the point used to represent it. -/
theorem CartierPresentation.transitionPullback_eq
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c d : C)
    (y y' : Y)
    (hcy : i.base c ∈ P.chart y) (hcy' : i.base c ∈ P.chart y')
    (hdy : i.base d ∈ P.chart y) (hdy' : i.base d ∈ P.chart y') :
    P.transitionPullback i c y y' hcy hcy' =
      P.transitionPullback i d y y' hdy hdy' :=
  pullbackRegularUnitAt_eq i c d _
    (P.transition y y' (i.base c) hcy hcy')
    (P.transition y y' (i.base d) hdy hdy')

/-- The pulled-back rational transition functions satisfy the Čech
cocycle identity on every triple chart overlap. -/
theorem CartierPresentation.transitionPullback_cocycle
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y₁ y₂ y₃ : Y)
    (h₁ : i.base c ∈ P.chart y₁)
    (h₂ : i.base c ∈ P.chart y₂)
    (h₃ : i.base c ∈ P.chart y₃) :
    P.transitionPullback i c y₁ y₂ h₁ h₂ *
      P.transitionPullback i c y₂ y₃ h₂ h₃ =
        P.transitionPullback i c y₁ y₃ h₁ h₃ := by
  have hratio : (P.equation y₁ / P.equation y₂) *
      (P.equation y₂ / P.equation y₃) =
        P.equation y₁ / P.equation y₃ := by
    field_simp [P.equation_ne_zero y₂, P.equation_ne_zero y₃]
  have hmul : IsRegularUnitAt
      ((P.equation y₁ / P.equation y₂) *
        (P.equation y₂ / P.equation y₃)) (i.base c) := by
    rw [hratio]
    exact P.transition y₁ y₃ (i.base c) h₁ h₃
  have h := pullbackRegularUnitAt_mul i c
    (P.equation y₁ / P.equation y₂)
    (P.equation y₂ / P.equation y₃)
    (P.transition y₁ y₂ (i.base c) h₁ h₂)
    (P.transition y₂ y₃ (i.base c) h₂ h₃) hmul
  unfold CartierPresentation.transitionPullback
  simpa only [hratio] using h.symm

end Negativity
