import DelPezzo.CastelnuovoCartierPencil
import DelPezzo.CastelnuovoIncidenceGraph
import DelPezzo.CastelnuovoIncidenceRuling
import DelPezzo.CastelnuovoRationalPrime

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf canonicalSection)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo

/-- An integral open in a family is birational to the target if it meets an open over
which the projection is an isomorphism. The ambient family can have other components. -/
theorem birationalOver_of_intersects_projection_iso {X Z S : Scheme.{u}} [IsIntegral X]
    (π : Z ⟶ X) (sX : X ⟶ S) (V : Z.Opens) [IsIntegral V.toScheme] (U : X.Opens)
    [IsIso (π ∣_ U)] (h : ∃ z : Z, z ∈ V ∧ π z ∈ U) :
    Scheme.BirationalOver (V.ι ≫ π ≫ sX) sX := by
  let W := V.ι ⁻¹ᵁ π ⁻¹ᵁ U
  obtain ⟨z, hV, hU⟩ := h
  have hn : (W : Set V.toScheme).Nonempty := ⟨⟨z, hV⟩, hU⟩
  letI : Nonempty W.toScheme := ⟨⟨_, hn.choose_spec⟩⟩
  let g := (V.ι ∣_ π ⁻¹ᵁ U) ≫ (π ∣_ U) ≫ U.ι
  letI : IsOpenImmersion g := by dsimp [g]; infer_instance
  letI : IsDominant g := ⟨g.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have he : g = W.ι ≫ V.ι ≫ π := by
    dsimp only [g, W]
    rw [morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  exact ((Scheme.Opens.birationalOver_of_dense W (V.ι ≫ π ≫ sX) (W.isOpen.dense hn)).symm).trans
    (g.birationalOver _ _ (by simp only [he, Category.assoc]))

/-- A Cartier pencil with a smooth rational distinguished member and a section generating
somewhere on that member gives birationality to the plane over the original field. -/
theorem birationalOver_plane_of_cartier_rational_pencil {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) [Smooth sX] [IsProper sX]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (hR : MMP.Mori.IsSmoothRationalCurve sX D) (t : Γ(modulesInvertibleSheaf D, ⊤))
    (y : D.subscheme) (hy : D.subschemeι y ∈ nonvanishingOpen X (modulesInvertibleSheaf D) t) :
    Scheme.BirationalOver sX (projToSpecCoeff k 2) := by
  let B := AffineSpace (ULift.{u} Unit) (Spec (.of k))
  let L := modulesInvertibleSheaf D
  let s := canonicalSection D
  let Z := affinePencilIncidence L s t
  let π := Z.subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)
  let q := Z.subschemeι ≫ AffineSpace.map (ULift.{u} Unit) sX
  let z := AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : ULift.{u} Unit => 0)
  obtain ⟨e, he⟩ := polynomialProjectiveLineIso_of_isSmoothRationalCurve sX D hR
  obtain ⟨U, hu, hint, hb⟩ :=
    exists_zero_mem_open_integral_rational_affinePencil sX D t e he
  let V := q ⁻¹ᵁ U
  let W := nonvanishingOpen X L t
  letI : IsIntegral V.toScheme := hint
  letI : IsIso (π ∣_ W) := isIso_affinePencil_projection_restrict L s t
  obtain ⟨j, hj⟩ := exists_affinePencil_cartier_graph D t
  have hp : j ≫ π = D.subschemeι := by
    dsimp only [π]
    rw [← Category.assoc, hj, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
  have hq : j ≫ q = D.subschemeι ≫ sX ≫ z := by
    dsimp only [q]
    rw [← Category.assoc, hj, Category.assoc, (isPullback_affineLine_zeroSection sX).w]
  have hxy : q (j y) = z (IsLocalRing.closedPoint k) := by
    rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg z (Subsingleton.elim _ _)
  have hv : j y ∈ V := by change q (j y) ∈ U; rwa [hxy]
  have hw : π (j y) ∈ W := by
    change (j ≫ π) y ∈ W
    rw [hp]
    exact hy
  have hm := birationalOver_of_intersects_projection_iso π sX V W ⟨j y, hv, hw⟩
  have hbase : (q ∣_ U) ≫ U.ι ≫ (B ↘ Spec (.of k)) = V.ι ≫ π ≫ sX := by
    rw [morphismRestrict_ι_assoc]
    dsimp only [q, π, B]
    simp only [Category.assoc, AffineSpace.map_over]
    rfl
  rw [hbase] at hb
  exact hm.symm.trans hb

namespace CastelnuovoSurface

/-- A smooth rational prime of nonnegative square on a Castelnuovo surface suffices for
rationality. The linear system need not have been supplied with a ruling or section. -/
theorem birationalOver_plane_of_smoothRationalPrime {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] (A : CastelnuovoSurface k) (K : MMP.Mori.Divisor A.X) (hK : A.IsCanonical K)
    (C : MMP.Mori.PrimeDivisor A.X) (hC : MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf)
    (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C) :
    Scheme.BirationalOver A.s (projToSpecCoeff k 2) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : IsEffectiveCartierDivisor C.idealSheaf :=
    MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) C
  have ha := (A.prime_adjunction_projectiveLine_iff K hK C).2.mpr hC
  have hk : A.primeDegree K C < 0 := by omega
  obtain ⟨t, y, hy⟩ := A.exists_section_generating_on_prime C
    (A.two_le_finrank_divisorSections_of_primeDegree K hK C hk hs)
  exact birationalOver_plane_of_cartier_rational_pencil A.s C.idealSheaf hC t y hy

end CastelnuovoSurface

end DelPezzo
