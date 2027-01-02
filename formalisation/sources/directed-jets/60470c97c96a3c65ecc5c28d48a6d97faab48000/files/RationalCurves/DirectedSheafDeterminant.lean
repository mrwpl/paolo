import RationalCurves.DirectedGeometry
import RationalCurves.RadialRanks
import RationalCurves.RegularRank

/-! The determinant formula on the regular locus, including the
comparison with the determinant of the distribution itself. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i)

open Jets

namespace Data
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k] {Y : Scheme.{u}} (l : Y ⟶ X)
    (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r)
variable (m : ℕ) {U : X.Opens}

def directed_open (h : U ≤ Pfaffian.splitOpen i r) :=
  d.directed n hc r k U.ι (fun x => h x.property) m

def open_det (h : U ≤ Pfaffian.splitOpen i r) :
    moduleExteriorPower U.toScheme (d.directed_open n hc r k m h) ((Weights.jet k).count (r+1) m) ≅
      moduleNegativePower
        (moduleExteriorPower U.toScheme ((Scheme.Modules.pullback U.ι).obj V) r)
        ((Weights.jet k).exponent (r+1) m) :=
  let a := Pfaffian.pulledRank (i := i) (r := r) U.ι (fun x => h x.property)
  d.directed_det n hc r k U.ι (fun x => h x.property) m ≪≫
    ((sequenceOver d.equations i a).detPower a _).iso

theorem regular_data [PreirreducibleSpace X] {x : X} (hx : x ∈ Pfaffian.regular i) :
    Pfaffian.regular i ≤ Pfaffian.splitOpen i (rankAtStalk V x) := by
  obtain ⟨r,hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [Pfaffian.stalk_on_split hr]
  exact (Pfaffian.regular_eq hr).le

def regular_directed [PreirreducibleSpace X] {x : X} (hx : x ∈ Pfaffian.regular i) :=
  d.directed_open n hc (rankAtStalk V x) k m (regular_data hx)

def regular_det [PreirreducibleSpace X] {x : X} (hx : x ∈ Pfaffian.regular i) :
    let U := Pfaffian.regular i
    let r := rankAtStalk V x
    moduleExteriorPower U.toScheme (d.regular_directed n hc k m hx) ((Weights.jet k).count (r+1) m) ≅
      moduleNegativePower (moduleExteriorPower U.toScheme ((Scheme.Modules.pullback U.ι).obj V) r)
        ((Weights.jet k).exponent (r+1) m) :=
  d.open_det n hc _ k m (regular_data hx)

end Data
end Cone
end
end RationalCurves
