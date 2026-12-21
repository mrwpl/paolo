import FanoThreefolds.NativeSpecialFamilyComparisonFamily
import FanoThreefolds.NativeSpecialFamilyComparisonRank
import FanoThreefolds.NativeSpecialFamilyComparisonSmooth
import FanoThreefolds.ClaudeGenusEightExistenceUnit06

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] (A : Forms (LineRing k))

/-- Retain all parameters of independent rows whose entire fibre lies
in the relative smooth locus of the expected dimension. -/
def baseOpen : (parameter k).Opens :=
  letI := proper A
  rankOpen A ⊓ avoidOpen (project A) (goodOpen (project A) 3)

theorem family_smooth : SmoothOfRelativeDimension 3 (project A ∣_ baseOpen A) := by
  let f := project A
  let U := baseOpen A
  letI : IsProper f := proper A
  letI : LocallyOfFinitePresentation f := presentation A
  letI := smoothOfRelativeDimension_goodOpen f 3
  exact smoothOfRelativeDimension_of_isPullback_avoid f (goodOpen f 3) 3 U.ι
    (fun z => z.2.2) (f ⁻¹ᵁ U).ι (f ∣_ U) (isPullback_morphismRestrict f U).flip

variable [IsAlgClosed k]

theorem mark (h : LineRing k →+* k) (scalar : h.comp C = RingHom.id k)
    (good : Admissible (mapForms h A)) :
    Marked (lineMap k) (project A) (baseOpen A) (member (mapForms h A)) := by
  letI := proper A
  obtain ⟨g,sq,_⟩ := fibre A h scalar
  refine ⟨parameterPoint h,parameter_over h scalar,⟨(mem_rankOpen A h).mpr good.1,?_⟩,g,sq⟩
  apply (mem_avoidOpen_iff (project A) (goodOpen (project A) 3) _).mpr
  intro x hx
  obtain ⟨V,hV,sm⟩ := smooth_near A h scalar good x hx
  exact mem_goodOpen (project A) 3 sm hV

variable [CharZero k]

theorem all_fibres (p : Spec (.of k) ⟶ parameter k) (hp : p ≫ lineMap k = 𝟙 _)
    (mem : p (IsLocalRing.closedPoint k) ∈ baseOpen A) :
    ∃ W : SchemeOverField k, Presented (project A) p W ∧
      (SmoothOfRelativeDimension 3 W.map → FanoMember W) := by
  obtain ⟨h,scalar,rfl⟩ := parameter_of_rational p hp
  obtain ⟨g,sq,_⟩ := fibre A h scalar
  have ind := (mem_rankOpen A h).mp mem.1
  exact ⟨member (mapForms h A),⟨g,sq⟩,fano _ ind⟩

/-- The open in the pencil contains the two given models, with no restriction
on whether either linear space passes through the cone vertex. -/
theorem compare_members (P Q : Forms k) (hp : Admissible P) (hq : Admissible Q) :
    DeformationEquivalent (member P) (member Q) := by
  let B := pencil P Q
  have zero : mapForms (value 0) B = P := pencil_zero P Q
  have one : mapForms (value 1) B = Q := pencil_one P Q
  have left := mark B (value 0) (value_scalar _) ((congrArg Admissible zero).mpr hp)
  have right := mark B (value 1) (value_scalar _) ((congrArg Admissible one).mpr hq)
  rw [zero] at left
  rw [one] at right
  letI := proper B
  letI := line_finiteType k
  letI : QuasiCompact (lineMap k) := inferInstanceAs (QuasiCompact (Spec.map _))
  letI : IsSeparated (lineMap k) := inferInstanceAs (IsSeparated (Spec.map _))
  exact connect (family_smooth B) (all_fibres B) left right

theorem compare_six (X Z : SchemeOverField k) (hx : SuppliedSix X) (hz : SuppliedSix Z) :
    DeformationEquivalent X Z := by
  obtain ⟨P,hp,e⟩ := of_supplied X hx
  obtain ⟨Q,hq,i⟩ := of_supplied Z hz
  exact (deformation_iso_compatibility X (member P) Z (member Q) e i).2 (compare_members P Q hp hq)

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
