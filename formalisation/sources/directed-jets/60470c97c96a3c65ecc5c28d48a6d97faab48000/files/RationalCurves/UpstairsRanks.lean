import RationalCurves.RadialRanks
import RationalCurves.RegularRank

/-! Rank of the lifted distribution over the preimage of the regular
locus, and the determinant at the section with rank taken at one point. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 3000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
  {r : ℕ}

def sectionLine {Y : Scheme.{u}} {L D H : Y.Modules} (f : L ⟶ D) (g : D ⟶ H)
    (z : f ≫ g = 0) (h : (ShortComplex.mk f g z).ShortExact)
    (a : L ≅ SheafOfModules.unit Y.ringCatSheaf) : Radial.Sequence D H := by
  have hz : (a.inv ≫ f) ≫ g = 0 := by rw [Category.assoc,z,comp_zero]
  let e : ShortComplex.mk f g z ≅ ShortComplex.mk _ _ hz :=
    ShortComplex.isoMk a (Iso.refl D) (Iso.refl H)
      (by simp) (by simp)
  exact ⟨_,_,hz,ShortComplex.shortExact_of_iso e h⟩

def onInverseImage (U : X.Opens) :
    Radial.Sequence ((Scheme.Modules.pullback (π₂ E ⁻¹ᵁ U).ι).obj (upstairs E i))
      ((Scheme.Modules.pullback (π₂ E ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback (π₂ E)).obj V)) :=
  let a := (π₂ E ⁻¹ᵁ U).ι
  let S := (ShortComplex.kernelSequence (projection E i)).map (Scheme.Modules.pullback a)
  sectionLine S.f S.g S.zero
    (shortExact_map_pullback_of_isOpenImmersion a (radial_sequence E i))
    ((Scheme.Modules.pullback a).mapIso (radialLine E i) ≪≫ pullbackUnitIso a)

theorem upstairs_rank (U : X.Opens)
    (h : BundleRank ((Scheme.Modules.pullback U.ι).obj V) r) :
    BundleRank ((Scheme.Modules.pullback (π₂ E ⁻¹ᵁ U).ι).obj (upstairs E i)) (r+1) := by
  apply (onInverseImage E i U).rank
  let a := Tangent.overOpen (π₂ E) V U
  have h' := h.pull (π₂ E ∣_ U)
  exact bundleRank_iff.mpr ⟨isLocallyFree_of_iso a h'.lf,
    isFiniteType_of_iso a h'.ft,fun x => (rankAtStalk_of_iso a x).symm.trans (h'.stalk x)⟩

theorem geometric_ranks [PreirreducibleSpace X] (x : X) (hx : x ∈ Pfaffian.regular i) :
    let U := Pfaffian.regular i
    let d := rankAtStalk V x
    BundleRank ((Scheme.Modules.pullback (π₂ E ⁻¹ᵁ U).ι).obj (upstairs E i)) (d+1) ∧
    BundleRank (extension E i U) (d+1) ∧
    Nonempty (moduleExteriorPower U.toScheme (extension E i U) (d+1) ≅
      moduleExteriorPower U.toScheme ((Scheme.Modules.pullback U.ι).obj V) d) :=
  let h := Pfaffian.regular_rank i x hx
  ⟨upstairs_rank E i _ h, extension_rank E i h, ⟨extension_det E i h⟩⟩

end
end RationalCurves.Cone
