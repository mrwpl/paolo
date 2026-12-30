import RationalCurves.GeometricPfaffian
import RationalCurves.RegularCharts
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackFrameRankOne
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.Frame

/-! Pull the frame from the first copy of X. Thus the whole chart test
applies with a frame constant under relative differentiation. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)} (d : Data i)

structure Data.Patch where
  first : X.Opens
  affine : IsAffineOpen first
  generator : Γ(M d.e,first)
  frame : IsFrame (M d.e) first generator
  regular : X.Opens
  r : ℕ
  split : Pfaffian.SplitFrame i regular r
  l : Fin (d.N+1)
  ambient : (ProjectiveSpace d.N K).Opens
  projective : IsAffineOpen ambient
  chart : ambient ≤ Projective.D K l
  second : d.e.emb ⁻¹ᵁ ambient ≤ regular
  domain : (punctured d.equations).Opens
  affine_domain : IsAffineOpen domain
  fst : domain ≤ parameter d.equations ⁻¹ᵁ first
  snd : domain ≤ π₂ d.equations ⁻¹ᵁ (d.e.emb ⁻¹ᵁ ambient)

theorem Data.patches (w : punctured d.equations)
    (hw : π₂ d.equations w ∈ Pfaffian.regular i) :
    ∃ P : d.Patch, w ∈ P.domain := by
  obtain ⟨r,hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
  obtain ⟨L,a,_,hw',v,hv⟩ := exists_affine_frame_le (M d.e)
    (p := parameter d.equations w) (U := ⊤) (by simp)
  obtain ⟨U,l,A,B,⟨F⟩,ha,hl,hU,hb,h,h₁,h₂⟩ :=
    Pfaffian.affine_cover d.e.emb (π₂ d.equations) w hr
      (O := parameter d.equations ⁻¹ᵁ L) hw'
  exact ⟨⟨L,a,v,hv,U,r,F,l,A,ha,hl,hU,B,hb,h₁,h₂⟩,h⟩

namespace Data.Patch
variable {d} (P : d.Patch)

abbrev generatorOn := (fibreLine d.equations).res P.fst
  (unitSec (parameter d.equations) (M d.e) P.generator)

theorem trivialize : IsFrame (fibreLine d.equations) P.domain P.generatorOn :=
  (isFrame_unitSec_pullback (parameter d.equations) (M d.e) P.frame).restrict P.fst

abbrev w := Projective.inFrame P.trivialize (tupleSection d.equations)

abbrev scalar :=
  (Projective.coordRing (π₂ d.equations ≫ d.e.emb) P.snd P.chart).comp
    (Projective.scalarOn K P.l)

theorem unit : IsUnit (P.w P.l) :=
  (scale_tuple d.equations P.trivialize P.snd P.chart).1

theorem direction [Smooth (overField K X)] [V.IsCoherent] [Mono i]
    (z : Γ(Tangent.fields (π₁ d.equations),P.domain)) :
    (∃ u, (toFields d.equations i).app P.domain u = z) ↔
      ∀ j, (d.system.polynomial j).value P.scalar P.w
        (fun b => Projective.velocity z (P.w b)) = 0 :=
  d.common_kernel P.split P.trivialize P.snd P.projective P.chart P.affine_domain P.second z

end Data.Patch
end
end RationalCurves.Cone
