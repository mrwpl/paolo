import DelPezzo.CubicLinesHypersurfacePolarization
import DelPezzo.CastelnuovoCubicDegree
import DelPezzo.Cohomology
import DelPezzo.BicanonicalVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CubicLines

private theorem bijective_on_sections_of_vanishing {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hzero : Subsingleton Γ(S.X₁, ⊤)) (hone : Subsingleton (cohomologyOverField k s S.X₁ 1)) :
    Function.Bijective (S.g.app ⊤) := by
  obtain ⟨sur, ker⟩ := exact_global_sections_of_subsingleton_h1 s hS hone
  refine ⟨?_, sur⟩
  intro a b hab
  apply sub_eq_zero.mp
  have hz : S.g.app ⊤ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ := (ker (a - b)).1 hz
  rw [← hc, hzero.elim c 0, map_zero]

private theorem bijective_pullbackSectionTop_of_iso {X Y : Scheme.{u}} (i : X ⟶ Y)
    {L M : Y.Modules} (e : L ≅ M) (h : Function.Bijective (pullbackSectionTop i L)) :
    Function.Bijective (pullbackSectionTop i M) := by
  let ep := (Scheme.Modules.pullback i).mapIso e
  constructor
  · intro a b hab
    apply Scheme.Modules.inv_app_injective e _
    apply h.1
    exact (pullbackSectionTop_naturality i e.inv a).symm.trans
      ((congrArg (fun x => ep.inv.val.app (Opposite.op ⊤) x) hab).trans
        (pullbackSectionTop_naturality i e.inv b))
  · intro b
    obtain ⟨a, ha⟩ := h.2 (ep.inv.val.app (Opposite.op ⊤) b)
    refine ⟨e.hom.val.app (Opposite.op ⊤) a, (pullbackSectionTop_naturality i e.hom a).symm.trans ?_⟩
    exact (congrArg (fun x => ep.hom.val.app (Opposite.op ⊤) x) ha).trans
      (Scheme.Modules.hom_app_inv_app ep _ _)

variable (k : Type u) [Field k] (F : polyGrading k 3 3)

/-- Linear forms restrict bijectively to all global hyperplane sections of the cubic.
The kernel is the space of sections of the twist of degree −2, whose first cohomology
also vanishes. -/
theorem cubicEquation_bijective_hyperplane_restriction (hF : (F : MvPolynomial (Fin 4) k) ≠ 0) :
    Function.Bijective (pullbackSectionTop (equationIdeal k F).subschemeι
      (twistingSheaf (polyGrading k 3) 1)) := by
  let G := polyGrading k 3
  let P := AlgebraicGeometry.Proj G
  let p := projToSpecCoeff k 3
  let L : P.Modules := twistingSheaf G 3
  let M : P.Modules := twistingSheaf G (-2)
  let N : P.Modules := twistingSheaf G 1
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cov n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  let g := degreeSection G 3 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (Opposite.op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ degreeSection_ne_zero k 3 3 F hF)
  obtain ⟨_, hse⟩ := shortExact_zeroScheme_twist_of_isRegularSection P L t reg M
  have hv (q : ℕ) (hq : q < 2) : Subsingleton (cohomologyOverField k p M q) :=
    ModuleCat.subsingleton_of_isZero ((isZero_twistCohomology k 3 (-2) q (by omega)).of_iso
      (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 M q))
  have hzero : Subsingleton Γ(M, ⊤) :=
    (cohomologyOverFieldZeroEquivSections k p M).subsingleton_congr.1 (hv 0 (by decide))
  have hb := bijective_on_sections_of_vanishing p hse hzero (hv 1 (by decide))
  let e := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso G cov (-2) 3 ≪≫
    eqToIso (congrArg (twistingSheaf G) (show (-2 : ℤ) + 3 = 1 by decide))
  change Function.Bijective (pullbackSectionTop (zeroScheme P L g).subschemeι N)
  rw [← ht]
  exact bijective_pullbackSectionTop_of_iso _ e hb

/-- The space of sections of the restricted hyperplane bundle has dimension four
over the coefficient field. -/
theorem cubicEquation_hyperplane_section_rank (hF : (F : MvPolynomial (Fin 4) k) ≠ 0) :
    let H := (Scheme.Modules.pullback (equationIdeal k F).subschemeι).obj
      (twistingSheaf (polyGrading k 3) 1)
    letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap (cubicStructure k F))
    Module.finrank k Γ(H, ⊤) = 4 := by
  let J := equationIdeal k F
  let s := cubicStructure k F
  let H := (Scheme.Modules.pullback J.subschemeι).obj (twistingSheaf (polyGrading k 3) 1)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  let f : polyGrading k 3 1 →ₗ[k] Γ(H, ⊤) := restrictProjectiveForm s J.subschemeι rfl 1
  have hf : Function.Bijective f :=
    (cubicEquation_bijective_hyperplane_restriction k F hF).comp
      (bijective_degreeSectionLinear (A := k) 3 1)
  have hpoly : Module.finrank k (polyGrading k 3 1) = 4 := by
    rw [MvPolynomial.finrank_homogeneousSubmodule]
    decide
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm.trans hpoly

variable [IsAlgClosed k] [CharZero k]

/-- The canonical square of a smooth cubic surface is three. Riemann–Roch identifies
the anticanonical section dimension with the canonical square plus one. -/
theorem cubicEquation_canonicalSquare (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) : CanonicalSquareIs (cubicStructure k F) 3 := by
  let J := equationIdeal k F
  let X := J.subscheme
  let s := cubicStructure k F
  let H := (Scheme.Modules.pullback J.subschemeι).obj (twistingSheaf (polyGrading k 3) 1)
  have hX := cubicEquation_surface k F hF hs
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hs
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have ample := (surface_anticanonical_iff_intrinsic s hX).2
    (cubicEquation_anticanonicalAmple k F hF hs)
  let A : CastelnuovoSurface k := ⟨X, s, hX,
    (cohomologyStatement_proved k X s hX ample).1 1 (by decide),
    bicanonicalVanishingStatement_proved k X s hX ample⟩
  obtain ⟨K, hK, c, amp⟩ := ample
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 hs
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm K
  obtain ⟨d⟩ := anticanonicalDivisor_global_iso s sm hK cart
  obtain ⟨h⟩ := cubicEquation_anticanonicalTwist k F hF hs
  let G := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens)) ⋙
    ModuleCat.restrictScalars (baseRingMap s)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  have rank : Module.finrank k (A.divisorSections (-K)) = Module.finrank k Γ(H, ⊤) :=
    (G.mapIso (d ≪≫ h.symm)).toLinearEquiv.finrank_eq
  have rr := A.finrank_anticanonical_sections K hK ⟨K, hK, c, amp⟩
  have num : A.divisorPair K K = 3 := by
    rw [rank, cubicEquation_hyperplane_section_rank k F hF] at rr
    omega
  have sq : CanonicalSquareIs s (A.divisorPair K K) :=
    (canonicalSquareIs_iff_divisor s sm hX.2.2 hK cart _).2 rfl
  rwa [num] at sq

/-- Geometry, polarization, and degree of the smooth cubic cut out by the given equation. -/
theorem smoothCubicEquation_geometry (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) :
    IsSmoothProjectiveIntegralSurface (cubicStructure k F) ∧
      IntrinsicAnticanonicalAmple (cubicStructure k F) ∧ CanonicalSquareIs (cubicStructure k F) 3 ∧
      Nonempty ((Scheme.Modules.pullback (equationIdeal k F).subschemeι).obj
        (twistingSheaf (polyGrading k 3) 1) ≅ anticanonicalBundle (cubicStructure k F)) :=
  ⟨cubicEquation_surface k F hF hs, cubicEquation_anticanonicalAmple k F hF hs,
    cubicEquation_canonicalSquare k F hF hs, cubicEquation_anticanonicalTwist k F hF hs⟩

end DelPezzo.CubicLines
