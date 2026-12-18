import FanoThreefolds.NativeGenusBoundConicLine
import FanoThreefolds.NativeGenusBoundScrollData
import FanoThreefolds.NativeGenusBoundScrollObstruction

/-! Existence of a line over the original field by exclusion of the
ample case of projection from a free conic. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open LowGenus

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}

set_option maxHeartbeats 550000 in
theorem hasLine_of_volume {n : ℕ}
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (vol : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) :
    letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    HasLine s (sheafDual (canonicalBundle s)) := by
  rcases exists_conic_line_alternative s dy vol large with line |
      ⟨i,hi,tri,⟨pol⟩,⟨fr⟩,h,positive⟩
  · exact line
  · letI := hi
    obtain ⟨vx,sm,dx,data⟩ := ConicProjection.ample_data s dy vol i tri fr pol h positive
    let f := blowUpToBase i.ker
    let q := f ≫ s
    let D := exceptionalIdeal i.ker
    let L := sheafDual (canonicalBundle s)
    letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass L)
    letI : IsProjectiveVariety k q := vx
    letI : Smooth q := sm
    letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
    letI : IsEffectiveCartierDivisor D :=
      Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
    obtain ⟨p,r,sq,base,rh,re⟩ := scroll_coordinates s i tri fr L pol
    have low : 18 ≤ 2*(n : ℤ)+8 := by omega
    exact False.elim (AmpleConicData.obstruction (q := q) (dx := dx) (D := D)
      (H := H) (v := 2*(n : ℤ)+8) data low p r sq base rh re)

/-- The intrinsic genus is computed from the actual anticanonical section
space. The line is an integral closed subscheme of the given threefold. -/
theorem line_of_large_genus
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) :
    let L := sheafDual (canonicalBundle s)
    letI il : Stacks.Ample.IsInvertibleModule Y L :=
      PanelG.threefoldAnticanonicalInvertible s dy
    letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
    let i := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 il
    Scheme.Modules.IsAmple Y L → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : Y.picardGroup, Y.picardClass L i = r • D} 1 →
    10 ≤ (Module.finrank k (globalSectionsOverField k s L) : ℤ) - 2 →
    ∃ (D : Y.IdealSheafData) (d : topologicalKrullDim D.subscheme = 1),
      IsIntegral D.subscheme ∧ MMP.Mori.degreeOn k s D.subschemeι d.le L = 1 := by
  intro L i amp rho prim large
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let n := Module.finrank k (globalSectionsOverField k s L) - 7
  have formula := anticanonicalVolume_eq_twice_sections_sub_six s dy L (Iso.refl L) amp
  have volume : selfIntersectionNumber k s (𝟙 Y) 3 dy.le L = 2 * (n : ℤ) + 8 := by
    unfold n
    omega
  have size : 5 ≤ n := by unfold n; omega
  exact hasLine_of_volume (n := n) s dy ⟨amp,rho,prim,volume⟩ size

#print axioms hasLine_of_volume
#print axioms line_of_large_genus

end FanoThreefolds.PanelE.GenusBound.Conic
