import DelPezzo.CubicLinesEmbeddingCoordinates
import DelPezzo.CubicLinesEmbeddingDegree
import DelPezzo.Cohomology

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CubicLines

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

private theorem imageIdeal_prime_injective {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion i] :
    Function.Injective (fun P : MMP.Mori.PrimeDivisor X => (P.idealSheaf.subschemeι ≫ i).ker) := by
  intro P Q h
  let p := P.idealSheaf.subschemeι
  let q := Q.idealSheaf.subschemeι
  change (p ≫ i).ker = (q ≫ i).ker at h
  let u := IsClosedImmersion.lift (q ≫ i) (p ≫ i) h.symm.le
  letI : IsIso u := IsClosedImmersion.isIso_lift (q ≫ i) (p ≫ i) h.symm
  have fac : u ≫ q = p := (cancel_mono i).mp (by
    rw [Category.assoc]
    exact IsClosedImmersion.lift_fac _ _ _)
  have eqI : P.idealSheaf = Q.idealSheaf :=
    P.idealSheaf.ker_subschemeι.symm.trans ((congrArg Scheme.Hom.ker fac).symm.trans
      ((Scheme.Hom.ker_comp_of_isIso u q).trans Q.idealSheaf.ker_subschemeι))
  apply MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support P Q
  change Q.genericPoint ∈ P.idealSheaf.support
  rw [eqI]
  change Q.genericPoint ∈ Q.support
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

private theorem exists_prime_of_linearLine (A : CastelnuovoSurface k)
    [IsProjectiveVariety k A.s] [Smooth A.s] [IsLocallyNoetherian A.X] [IsNormal A.X]
    [CompactSpace A.X] (i : A.X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion i]
    (hi : i ≫ projToSpecCoeff k 3 = A.s)
    (pol : (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 1) ≅
      anticanonicalBundle A.s) (L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData)
    (linear : IsLinearLine k L) (lies : i.ker ≤ L) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, MMP.Mori.IsMinusOneCurve A.s P ∧
      (P.idealSheaf.subschemeι ≫ i).ker = L := by
  obtain ⟨j, jclosed, eqJ, overJ, ⟨Hj⟩⟩ := (isLinearLine_iff_polarized_projectiveLine L).1 linear
  letI : IsClosedImmersion j := jclosed
  let g := IsClosedImmersion.lift i j (lies.trans eqJ.le)
  have gi : g ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (g ≫ i) := gi ▸ jclosed
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsIntegral g.ker.subscheme := IsIntegral.of_isIso g.toImage
  let eI : AlgebraicGeometry.Proj (polyGrading k 1) ≅ g.ker.subscheme := asIso g.toImage
  have dimI : topologicalKrullDim g.ker.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ eI.inv.homeomorph.isHomeomorph).trans
      (topologicalKrullDim_projectiveLineProj k)
  obtain ⟨P, hP⟩ := exists_primeDivisor_of_integralCurve A.s A.surface.2.2
    (show MMP.Mori.IsCurveIn g.ker from ⟨inferInstance, dimI⟩)
  have presentation (J : A.X.IdealSheafData) (w : J = g.ker) :
      ∃ e : AlgebraicGeometry.Proj (polyGrading k 1) ≅ J.subscheme, e.hom ≫ J.subschemeι = g := by
    subst J
    exact ⟨eI, g.toImage_imageι⟩
  obtain ⟨e, we⟩ := presentation P.idealSheaf hP
  have w : e.hom ≫ P.idealSheaf.subschemeι ≫ i = j := by rw [← Category.assoc, we, gi]
  have eo : e.hom ≫ P.idealSheaf.subschemeι ≫ A.s = projToSpecCoeff k 1 := calc
    _ = (e.hom ≫ P.idealSheaf.subschemeι ≫ i) ≫ projToSpecCoeff k 3 := by
      simp only [Category.assoc, hi]
    _ = projToSpecCoeff k 1 := (congrArg (· ≫ projToSpecCoeff k 3) w).trans overJ
  refine ⟨P, (A.isMinusOneCurve_iff_polarized_prime i pol P).2
    ⟨e, eo, ⟨(Scheme.Modules.pullbackCongr w).app _ ≪≫ Hj⟩⟩, ?_⟩
  exact (Scheme.Hom.ker_comp_of_isIso e.hom _).symm.trans ((congrArg Scheme.Hom.ker w).trans eqJ.symm)

/-- The bijection sends a prime on the surface to the kernel ideal of its
composite closed immersion in the given projective three-space. -/
theorem exists_minusOneCurveEquivLinearLine {X : Scheme.{u}}
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion i]
    (hX : IsSmoothProjectiveIntegralSurface (i ≫ projToSpecCoeff k 3))
    (ha : IntrinsicAnticanonicalAmple (i ≫ projToSpecCoeff k 3))
    (pol : Nonempty ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 1) ≅
      anticanonicalBundle (i ≫ projToSpecCoeff k 3))) :
    let s := i ≫ projToSpecCoeff k 3
    letI : IsProjectiveVariety k s := hX.1
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    ∃ e : {P : MMP.Mori.PrimeDivisor X // MMP.Mori.IsMinusOneCurve s P} ≃
      {L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData // IsLinearLine k L ∧ i.ker ≤ L},
      ∀ P, (e P).1 = (P.1.idealSheaf.subschemeι ≫ i).ker := by
  classical
  let s := i ≫ projToSpecCoeff k 3
  letI : IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  let ample := (surface_anticanonical_iff_intrinsic s hX).2 ha
  let A : CastelnuovoSurface k := ⟨X, s, hX, (cohomologyStatement_proved k X s hX ample).1 1
    (by decide), bicanonicalVanishingStatement_proved k X s hX ample⟩
  obtain ⟨H⟩ := pol
  let F : {P : MMP.Mori.PrimeDivisor X // MMP.Mori.IsMinusOneCurve s P} →
      {L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData // IsLinearLine k L ∧ i.ker ≤ L} := fun P =>
    ⟨(P.1.idealSheaf.subschemeι ≫ i).ker, by
      obtain ⟨e, eo, ⟨He⟩⟩ := (A.isMinusOneCurve_iff_polarized_prime i H P.1).1 P.2
      have tr : (e.hom ≫ P.1.idealSheaf.subschemeι ≫ i) ≫ projToSpecCoeff k 3 =
          projToSpecCoeff k 1 := by simpa only [Category.assoc] using eo
      have line := isLinearLine_of_polarized_projectiveLine _ tr He
      exact ⟨(Scheme.Hom.ker_comp_of_isIso e.hom _ ▸ line), Scheme.Hom.le_ker_comp _ _⟩⟩
  have inj : Function.Injective F := fun _ _ h => Subtype.ext (imageIdeal_prime_injective i
    (congrArg Subtype.val h))
  have sur : Function.Surjective F := by
    intro L
    obtain ⟨P, minus, eqI⟩ := exists_prime_of_linearLine A i rfl H L.1 L.2.1 L.2.2
    exact ⟨⟨P, minus⟩, Subtype.ext eqI⟩
  exact ⟨Equiv.ofBijective F ⟨inj, sur⟩, fun _ => rfl⟩

/-- The exceptional integral primes correspond to the actual embedded lines
contained in the anticanonically polarized surface. -/
theorem minusOneCurveEquivLinearLine {X : Scheme.{u}}
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion i]
    (hX : IsSmoothProjectiveIntegralSurface (i ≫ projToSpecCoeff k 3))
    (ha : IntrinsicAnticanonicalAmple (i ≫ projToSpecCoeff k 3))
    (pol : Nonempty ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 1) ≅
      anticanonicalBundle (i ≫ projToSpecCoeff k 3))) :
    let s := i ≫ projToSpecCoeff k 3
    letI : IsProjectiveVariety k s := hX.1
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    Nonempty ({P : MMP.Mori.PrimeDivisor X // MMP.Mori.IsMinusOneCurve s P} ≃
      {L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData // IsLinearLine k L ∧ i.ker ≤ L}) := by
  obtain ⟨e, _⟩ := exists_minusOneCurveEquivLinearLine i hX ha pol
  exact ⟨e⟩

end DelPezzo.CubicLines
