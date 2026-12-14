import FanoThreefolds.PanelBGrassmannianBundles
import FanoThreefolds.PanelBGrassmannianTangentCuts
import FanoThreefolds.PanelBAmbientAlgebra
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceCocycle
import FanoThreefolds.QuadricsSuppliedGeometry
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import FanoThreefolds.RecognitionSectionsCohomology
import FanoThreefolds.QuadricsSuppliedPicardComplement
import FanoThreefolds.CubicAdjunction
import FanoThreefolds.CubicPicardAlgebraization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk

section
section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Stacks.ProjectiveChart Stacks.SheafOfModules
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelB
open Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev grassmannTwist (k : Type u) [Field k] (a : ℤ) :=
  (Scheme.Modules.pullback (pluckerIdeal k).subschemeι).obj (twistingSheaf (polyGrading k 9) a)
noncomputable abbrev grassmannCanonical (k : Type u) [Field k] :=
  Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (grassmannStructure k)) 6

noncomputable def grassmannTwistFrame (k : Type u) [Field k] (a : ℤ) (j : Fin 10) :
    GeneratorSections (pluckerIdeal k).subscheme.toRingedSpace (grassmannTwist k a) (grassmannChart k j) :=
  pullbackGenerator (pluckerIdeal k).subschemeι _ (Stacks.PicardUFD.isInvertible_twistingSheaf k 9 a)
    (projectiveChart k j) (Stacks.PicardUFD.twistChartGenerator k a j)

private abbrev frameValue {G : Scheme.{u}} (M : G.Modules) (U : G.Opens)
    (v : GeneratorSections G.toRingedSpace M U) : Γ(M,U) := v.val

private theorem frameScale_bijective {G : Scheme.{u}} (M : G.Modules) (U : G.Opens)
    (v : GeneratorSections G.toRingedSpace M U) :
    Function.Bijective (fun r : Γ(G,U) => r • frameValue M U v) := by
  have eqn : (fun r : Γ(G,U) => r •
      (show Γ(M,U) from M.val.restrictₛₗ (homOfLE (le_refl U)).op v.val)) =
      (fun r : Γ(G,U) => r • frameValue M U v) := by
    funext r
    exact congrArg (fun x : Γ(M,U) => r • x) (generator_restrict_self M U v)
  exact (congrArg Function.Bijective eqn).mp (v.property U le_rfl)

private theorem twistFrame_overlap {k : Type u} [Field k] (a : ℤ) :
    let T := grassmannTwist k a
    let s := generatorRestrict T (show grassmannOverlap k ≤ grassmannChart k 0 from inf_le_left)
      (grassmannTwistFrame k a 0)
    let t := generatorRestrict T (show grassmannOverlap k ≤ grassmannChart k 1 from inf_le_right)
      (grassmannTwistFrame k a 1)
    frameValue T (grassmannOverlap k) s =
      (grassmannOverlapUnit k ^ a).val • frameValue T (grassmannOverlap k) t := by
  intro T s t
  let i := (pluckerIdeal k).subschemeι
  let A := twistingSheaf (polyGrading k 9) a
  let invA := Stacks.PicardUFD.isInvertible_twistingSheaf k 9 a
  let V := projectiveChart k (0 : Fin 10) ⊓ projectiveChart k (1 : Fin 10)
  let q := Stacks.PicardUFD.twistChartGenerator k a (0 : Fin 10)
  let r := Stacks.PicardUFD.twistChartGenerator k a (1 : Fin 10)
  let q' := generatorRestrict A (show V ≤ projectiveChart k 0 from inf_le_left) q
  let r' := generatorRestrict A (show V ≤ projectiveChart k 1 from inf_le_right) r
  let φ := Units.map (i.app V).hom.toMonoidHom
  have qs : s = pullbackGenerator i A invA V q' := pullbackGenerator_restrict i A invA
    (show V ≤ projectiveChart k 0 from inf_le_left) q
  have rt : t = pullbackGenerator i A invA V r' := pullbackGenerator_restrict i A invA
    (show V ≤ projectiveChart k 1 from inf_le_right) r
  have amb : generatorRatioUnit A V r' q' =
      Stacks.PicardUFD.overlapRatioUnit k 1 (0 : Fin 10) 1 ^ a :=
    (Stacks.PicardUFD.generatorRatioUnit_twistChartGenerator k a (0 : Fin 10) 1).trans
      ((Stacks.PicardUFD.overlapRatioUnit_eq k a (0 : Fin 10) 1).symm.trans
        (Stacks.PicardUFD.overlapRatioUnit_zpow (R := k) a (0 : Fin 10) 1))
  have ratio : generatorRatioUnit T (grassmannOverlap k) t s = (grassmannOverlapUnit k)^a :=
    (congrArg₂ (generatorRatioUnit T (grassmannOverlap k)) rt qs).trans
      ((generatorRatioUnit_pullbackGenerator i A invA V r' q').trans
        ((congrArg φ amb).trans (map_zpow φ _ a)))
  exact (generatorRatio_spec T _ t s).trans (congrArg
    (fun r : Γ((pluckerIdeal k).subscheme,grassmannOverlap k) => r • frameValue T _ t)
    ((generatorRatioUnit_val T _ t s).symm.trans (congrArg Units.val ratio)))

noncomputable def grassmannConstantMap {k : Type u} [Field k] (U : (pluckerIdeal k).subscheme.Opens) :
    k →+* Γ((pluckerIdeal k).subscheme,U) :=
  ((grassmannStructure k).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

private theorem grassmannConstant_res {k : Type u} [Field k] {U V : (pluckerIdeal k).subscheme.Opens}
    (h : V ≤ U) (a : k) : resRing h (grassmannConstantMap U a) = grassmannConstantMap V a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((grassmannStructure k).appLE_map (le_top : U ≤ _) (homOfLE h).op)) _

/-- An isomorphism sends the explicit ambient differential frame to a *constant unit* times
the twist frame. Here the units come from k on each chart, with no choice of scaling over
an extension field. -/
theorem canonicalFrame_isConstant_multiple {k : Type u} [Field k] (a : ℤ)
    (e : grassmannCanonical k ≅ grassmannTwist k a) (j : Fin 10) :
    ∃ c : kˣ, e.hom.app (grassmannChart k j) (grassmannChartCanonicalForm k j) =
      (grassmannConstantMap (grassmannChart k j) c.val) •
        frameValue (grassmannTwist k a) _ (grassmannTwistFrame k a j) := by
  let U := grassmannChart k j
  let t := grassmannTwistFrame k a j
  let x := frameValue (grassmannTwist k a) U t
  let v := grassmannChartCanonicalForm k j
  let g := ((_root_.SheafOfModules.evaluation (pluckerIdeal k).subscheme.ringCatSheaf (op U)).mapIso e).toLinearEquiv
  have bt := frameScale_bijective (grassmannTwist k a) U t
  obtain ⟨r,hr⟩ := bt.surjective (g v)
  change r • x = g v at hr
  obtain ⟨d,hd⟩ := (grassmannCanonicalForm_smul_bijective (k := k) j).surjective (g.symm x)
  have dg : d • (show Γ(grassmannTwist k a,U) from g v) = x := by
    have hh := congrArg g hd
    exact ((g.map_smul d v).symm.trans hh).trans (g.apply_symm_apply x)
  have dr : d*r=1 := bt.injective (by change (d*r) • x = 1 • x; rw [mul_smul,hr,dg,one_smul])
  obtain ⟨c,hc⟩ := grassmannChart_unit_is_constant j r (isUnit_iff_exists_inv'.mpr ⟨d,dr⟩)
  exact ⟨c,hr.symm.trans (congrArg (fun z : Γ((pluckerIdeal k).subscheme,U) => z • x)
    (hc.symm.trans (grassmannChartPolynomial_C j c.val)))⟩

private theorem frameExponentQuotient {A B : Type*} [Group A] [CommGroup B]
    (β : A →* B) (z : B) (a : ℤ) (u v : A)
    (huv : β v = z ^ (5 : ℕ) * β u * z ^ a) : z ^ (a + 5) = β (v / u) := by
  rw [map_div, eq_div_iff_mul_eq', zpow_add, huv]
  rw [show z ^ (5 : ℤ) = z ^ (5 : ℕ) from zpow_natCast z 5]
  exact (mul_assoc (z ^ a) (z ^ (5 : ℕ)) (β u)).trans
    (mul_comm (z ^ a) (z ^ (5 : ℕ) * β u))

set_option maxHeartbeats 800000 in
/-- The actual two-chart determinant determines the exponent of any global twist presentation
of the intrinsic canonical sheaf on the Grassmannian. -/
theorem grassmannCanonical_exponent {k : Type u} [Field k] [CharZero k] (a : ℤ)
    (e : grassmannCanonical k ≅ grassmannTwist k a) : a = -5 := by
  let G := (pluckerIdeal k).subscheme
  let W := grassmannOverlap k
  let T := grassmannTwist k a
  let z := grassmannOverlapUnit k
  let v := generatorRestrict T (show W ≤ grassmannChart k 1 from inf_le_right) (grassmannTwistFrame k a 1)
  let y := generatorRestrict T (show W ≤ grassmannChart k 0 from inf_le_left) (grassmannTwistFrame k a 0)
  let β := Units.map (grassmannConstantMap W).toMonoidHom
  obtain ⟨c0,h0⟩ := canonicalFrame_isConstant_multiple a e 0
  obtain ⟨c1,h1⟩ := canonicalFrame_isConstant_multiple a e 1
  have res (t : Fin 10) (inc : W ≤ grassmannChart k t) (c : kˣ)
      (hc : e.hom.app (grassmannChart k t) (grassmannChartCanonicalForm k t) =
        grassmannConstantMap (grassmannChart k t) c.val • frameValue T _ (grassmannTwistFrame k a t)) :
      e.hom.app W ((grassmannCanonical k).val.map (homOfLE inc).op (grassmannChartCanonicalForm k t)) =
        (β c).val • frameValue T W (generatorRestrict T inc (grassmannTwistFrame k a t)) := by
    let a0 := grassmannConstantMap (grassmannChart k t) c.val
    let w0 := frameValue T _ (grassmannTwistFrame k a t)
    let w := frameValue T W (generatorRestrict T inc (grassmannTwistFrame k a t))
    have nat : e.hom.app W ((grassmannCanonical k).val.map (homOfLE inc).op
        (grassmannChartCanonicalForm k t)) =
        T.presheaf.map (homOfLE inc).op (e.hom.app (grassmannChart k t) (grassmannChartCanonicalForm k t)) :=
      PresheafOfModules.naturality_apply e.hom.val (homOfLE inc).op _
    have image : T.presheaf.map (homOfLE inc).op (e.hom.app (grassmannChart k t)
        (grassmannChartCanonicalForm k t)) = T.presheaf.map (homOfLE inc).op (a0 • w0) :=
      congrArg (T.presheaf.map (homOfLE inc).op) hc
    have semilin : T.presheaf.map (homOfLE inc).op (a0 • w0) =
        (show Γ(G,W) from resRing inc a0) • w :=
      Scheme.Modules.map_smul T (homOfLE inc) a0 w0
    exact nat.trans (image.trans (semilin.trans
      (congrArg (fun r : Γ(G,W) => r • w) (grassmannConstant_res inc c.val))))
  have transFrame : frameValue T W y = (z^a).val • frameValue T W v := twistFrame_overlap a
  have scalar : (β c1).val • frameValue T W v =
      (z^(5:ℕ)).val • ((β c0).val • ((z^a).val • frameValue T W v)) := by
    calc
      _ = e.hom.app W _ := (res 1 inf_le_right c1 h1).symm
      _ = e.hom.app W ((grassmannOverlapRatio k)^5 •
          (show Γ(grassmannCanonical k,W) from (grassmannCanonical k).val.map (homOfLE
            (show W ≤ grassmannChart k 0 from inf_le_left)).op (grassmannChartCanonicalForm k 0))) :=
        congrArg (e.hom.app W) (grassmannCanonicalForms_overlap (k := k))
      _ = _ := by
        rw [Scheme.Modules.Hom.app_smul, res 0 inf_le_left c0 h0]
        change (grassmannOverlapRatio k)^5 • ((β c0).val • frameValue T W y) = _
        rw [transFrame,Units.val_pow_eq_pow_val,grassmannOverlapUnit_val]
  have inject : Function.Injective fun r : Γ(G,W) => r • frameValue T W v :=
    (frameScale_bijective T W v).injective
  have unit_eq : β c1 = z^ (5:ℕ) * β c0 * z^a := by
    apply Units.ext
    apply inject
    simpa only [Units.val_mul,mul_smul] using scalar
  have pow_eq : z^(a+5) = β (c1/c0) :=
    frameExponentQuotient β z a c0 c1 unit_eq
  let φ := grassmannOverlapOne (k := k)
  let x := grassmannCoordinates k 1 0
  have nz : ¬ IsUnit x := by
    change ¬ IsUnit (grassmannCoordinates k 1 0)
    rw [← grassmannChartPolynomial_X (k := k) 1 0]
    intro hu
    have p : IsUnit (X (0 : Fin 6) : MvPolynomial (Fin 6) k) := by
      simpa using hu.map (grassmannChartPolynomial k 1).symm.toMonoidHom
    have unit := p.map (eval (0 : Fin 6 → k))
    simpa using unit
  letI : IsIntegral G := plucker_isIntegral k
  obtain ⟨g,hg⟩ := ambient_all_pivots (k := k)
  letI : Nonempty W := ⟨⟨g,hg 0,hg 1⟩⟩
  let β₁ := Units.map (grassmannConstantMap (grassmannChart k 1)).toMonoidHom
  have eqpow : z^(a+5) = Units.map φ.toMonoidHom (β₁ (c1/c0)) := by
    rw [pow_eq]
    exact Units.ext (grassmannConstant_res inf_le_right (c1/c0).val).symm
  have zero := exponent_zero_of_power_lifts_to_unit φ
    (map_injective_of_isIntegral G (homOfLE inf_le_right)) x nz z
    (show φ x = z.val from grassmannOverlapUnit_val.symm) (a+5) _ eqpow
  omega

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.SheafOfModules
universe u
namespace FanoThreefolds.PanelB
open Plucker

theorem prefixNet_zero_ideal {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) :
    linearSectionIdeal k (coefficientLinearForms k (prefixNet c 0)) = pluckerIdeal k := by
  have eqn (i : Fin 3) : coefficientLinearForms k (prefixNet c 0) i = 0 := by
    apply Subtype.ext
    simp [coefficientLinearForms,prefixNet]
  let A := polyGrading k 9
  let P := AlgebraicGeometry.Proj A
  let M := twistingSheaf A 1
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      A (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) 1
  have fz : formIdeal k 1 0 = ⊥ := (congrArg (zeroScheme P M)
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_zero A 1)).trans
    (AlgebraicGeometry.zeroScheme_zero (X := P) M)
  simp [linearSectionIdeal,eqn,fz]

theorem prefixNet_three_ideal {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) :
    linearSectionIdeal k (coefficientLinearForms k (prefixNet c 3)) =
      linearSectionIdeal k (coefficientLinearForms k c) := by
  congr 2
  funext v
  simp [prefixNet,v.1.isLt]

theorem grassmann_smoothOfRelativeDimension (k : Type u) [Field k] [IsAlgClosed k] :
    SmoothOfRelativeDimension 6 (grassmannStructure k) := by
  have h := prefixZero_smoothOfRelativeDimension (0 : Fin 3 × Fin 10 → k)
  rw [prefixNet_zero_ideal] at h
  exact h

noncomputable def grassmannTwistHom (k : Type u) [Field k] :
    ℤ →+ (pluckerIdeal k).subscheme.picardGroup :=
  (pullbackPicardHom (pluckerIdeal k).subschemeι).comp (Stacks.PicardUFD.twistPicardHom k 9)

private def grassmannTwistInvertible (k : Type u) [Field k] (n : ℤ) :
    IsInvertible (pluckerIdeal k).subscheme.presheaf (pluckerIdeal k).subscheme.ringCatIsSheaf
      (grassmannTwist k n) := by
  letI := Stacks.PicardUFD.isInvertible_twistingSheaf k 9 n
  exact Stacks.RingedSpace.isInvertible_modulePullback (pluckerIdeal k).subschemeι.toLRSHom.toShHom _

theorem grassmannTwistHom_apply {k : Type u} [Field k] (m : ℤ) :
    grassmannTwistHom k m = (pluckerIdeal k).subscheme.picardClass (grassmannTwist k m)
      (grassmannTwistInvertible k m) :=
  pullbackPicardHom_picardClass (pluckerIdeal k).subschemeι _ (Stacks.PicardUFD.isInvertible_twistingSheaf k 9 m)

theorem grassmannTwistHom_line {k : Type u} [Field k] (m : ℤ) :
    pullbackPicardHom (pluckerLine k) (grassmannTwistHom k m) = Stacks.PicardUFD.twistPicardHom k 1 m := by
  refine (congrArg (pullbackPicardHom (pluckerLine k)) (grassmannTwistHom_apply (k := k) m)).trans ?_
  refine (pullbackPicardHom_picardClass (pluckerLine k) (grassmannTwist k m)
    (grassmannTwistInvertible k m)).trans ?_
  refine Eq.trans ?_ (Stacks.PicardUFD.twistPicardHom_apply k 1 m).symm
  exact ((AlgebraicGeometry.Proj (polyGrading k 1)).picardClass_eq_iff _ _ _ _).2 ⟨pluckerLine_twist k m⟩

/-- The integral Picard group of the actual Plücker-embedded Grassmannian is generated
by its restricted hyperplane. The inverse is measured by the actual standard line. -/
theorem grassmannTwistHom_bijective (k : Type u) [Field k] [CharZero k] :
    Function.Bijective (grassmannTwistHom k) := by
  let t := Stacks.PicardUFD.twistPicardAddEquiv k 1 (by decide)
  let deg := t.symm.toAddMonoidHom.comp (pullbackPicardHom (pluckerLine k))
  have one : deg (grassmannTwistHom k 1) = 1 := by
    change t.symm (pullbackPicardHom (pluckerLine k) (grassmannTwistHom k 1)) = 1
    rw [grassmannTwistHom_line]
    exact t.symm_apply_apply _
  obtain ⟨g,hg⟩ := plucker_picard_cyclic k
  have property := (cyclic_polarization_detected_by_one g (grassmannTwistHom k 1) hg deg one).1
  have maps : (grassmannTwistHom k) = zmultiplesHom _ (grassmannTwistHom k 1) := by
    apply AddMonoidHom.ext
    intro n
    change grassmannTwistHom k n = n • grassmannTwistHom k 1
    rw [← map_zsmul]
    simp
  exact maps.symm ▸ property

/-- Intrinsic canonical sheaf of the actual five-Pfaffian scheme: an isomorphism of sheaves,
with its exponent forced by the adjacent charts of the original Grassmannian. -/
theorem grassmannCanonical_iso_negFive (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    Nonempty (grassmannCanonical k ≅ grassmannTwist k (-5)) := by
  let G := (pluckerIdeal k).subscheme
  letI := grassmann_smoothOfRelativeDimension k
  let hw : IsInvertible G.presheaf G.ringCatIsSheaf (grassmannCanonical k) :=
    (isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms (grassmannStructure k) 6)
  obtain ⟨a,ha⟩ := (grassmannTwistHom_bijective k).surjective (G.picardClass (grassmannCanonical k) hw)
  rw [grassmannTwistHom_apply] at ha
  obtain ⟨f⟩ := (G.picardClass_eq_iff _ _ hw (grassmannTwistInvertible k a)).1 ha.symm
  have eqn := grassmannCanonical_exponent a f
  subst a
  exact ⟨f⟩

end FanoThreefolds.PanelB
end
end

section
section
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
universe u

namespace FanoThreefolds.PanelB
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev prefixIdeal {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (n : Fin 4) := linearSectionIdeal k (coefficientLinearForms k (prefixNet c n))

noncomputable abbrev prefixStructure {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (n : Fin 4) := (prefixIdeal c n).subschemeι ≫ projToSpecCoeff k 9

noncomputable abbrev prefixStepIdeal {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (n : Fin 3) :=
  (formIdeal k 1 (coefficientLinearForms k c n)).comap (prefixIdeal c n.castSucc).subschemeι

instance pNineTwistInvertible (k : Type u) [Field k] (a : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 9))
      (twistingSheaf (polyGrading k 9) a) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 9) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) a

instance sectionTwistInvertible {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (a : ℤ) :
    Stacks.Ample.IsInvertibleModule X (sectionTwist j a) :=
  isInvertible_pullbackObj j (twistingSheaf (polyGrading k 9) a)

theorem sectionTwist_ample {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j] :
    Scheme.Modules.IsAmple X (sectionTwist j 1) :=
  isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 9))

theorem prefixNet_row {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (m : Fin 4) (i : Fin 3) :
    coefficientLinearForms k (prefixNet c m) i =
      if i.val < m.val then coefficientLinearForms k c i else 0 := by
  by_cases hi : i.val < m.val <;> apply Subtype.ext <;> simp [coefficientLinearForms,prefixNet,hi]

theorem prefixIdeal_succ {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    prefixIdeal c n.succ = prefixIdeal c n.castSucc ⊔ formIdeal k 1 (coefficientLinearForms k c n) := by
  have zero : formIdeal k 1 0 = ⊥ := by
    let A := polyGrading k 9
    let P := AlgebraicGeometry.Proj A
    let T := twistingSheaf A 1
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
      pNineTwistInvertible k 1
    exact (congrArg (zeroScheme P T)
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_zero A 1)).trans
      (AlgebraicGeometry.zeroScheme_zero (X := P) T)
  fin_cases n <;>
    simp [prefixIdeal,linearSectionIdeal,prefixNet_row,zero,
      sup_assoc,sup_comm,sup_left_comm] <;> ac_rfl

theorem prefixStepIdeal_map {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    (prefixStepIdeal c n).map (prefixIdeal c n.castSucc).subschemeι = prefixIdeal c n.succ := by
  rw [prefixIdeal_succ, prefixStepIdeal, Stacks.IdealSheaf.map_comap_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_subschemeι,sup_comm]

theorem prefixStep_kernel {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    ((prefixStepIdeal c n).subschemeι ≫ (prefixIdeal c n.castSucc).subschemeι).ker =
      prefixIdeal c n.succ := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,prefixStepIdeal_map]

/-- Isomorphism of the literal embedded next prefix with the hyperplane cut on its predecessor. -/
noncomputable def prefixStepIso {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    (prefixIdeal c n.succ).subscheme ≅ (prefixStepIdeal c n).subscheme :=
  let i := (prefixStepIdeal c n).subschemeι ≫ (prefixIdeal c n.castSucc).subschemeι
  let j := (prefixIdeal c n.succ).subschemeι
  have eq : i.ker = j.ker := (prefixStep_kernel c n).trans (Scheme.IdealSheafData.ker_subschemeι _).symm
  let e := IsClosedImmersion.lift i j eq.le
  letI : IsIso e := IsClosedImmersion.isIso_lift i j eq
  asIso e

@[reassoc] theorem prefixStepIso_toPlane {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    (prefixStepIso c n).hom ≫ (prefixStepIdeal c n).subschemeι ≫
      (prefixIdeal c n.castSucc).subschemeι = (prefixIdeal c n.succ).subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

noncomputable abbrev prefixStepMap {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :=
  (prefixStepIso c n).hom ≫ (prefixStepIdeal c n).subschemeι

@[reassoc] theorem prefixStepMap_toAmbient {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    prefixStepMap c n ≫ (prefixIdeal c n.castSucc).subschemeι = (prefixIdeal c n.succ).subschemeι := by
  rw [prefixStepMap,Category.assoc,prefixStepIso_toPlane]

noncomputable def prefixStepSection {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    (sectionTwist (prefixIdeal c n.castSucc).subschemeι 1).sections :=
  Stacks.SheafOfModules.sectionsOfTop _ (pullbackGlobalSections (prefixIdeal c n.castSucc).subschemeι
    (twistingSheaf (polyGrading k 9) 1) (degreeSection (polyGrading k 9) 1 (coefficientLinearForms k c n)))

theorem prefixStepSection_zeroScheme {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 3) :
    zeroScheme _ (sectionTwist (prefixIdeal c n.castSucc).subschemeι 1) ((prefixStepSection c n).eval (op ⊤)) =
      prefixStepIdeal c n := by
  let i := (prefixIdeal c n.castSucc).subschemeι
  let T := twistingSheaf (polyGrading k 9) 1
  let t := degreeSection (polyGrading k 9) 1 (coefficientLinearForms k c n)
  let M := sectionTwist i 1
  have eval : (prefixStepSection c n).eval (op ⊤) = pullbackGlobalSections i T t :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  exact (congrArg (zeroScheme (prefixIdeal c n.castSucc).subscheme M) eval).trans
    (Stacks.Divisors.zeroScheme_pullback i T t)

theorem prefixStepSection_nonzero {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3) :
    (prefixStepSection c n).eval (op ⊤) ≠ 0 := by
  intro zero
  have J : prefixStepIdeal c n = ⊥ := by
    let P := (prefixIdeal c n.castSucc).subscheme
    let M := sectionTwist (prefixIdeal c n.castSucc).subschemeι 1
    exact (prefixStepSection_zeroScheme c n).symm.trans
      ((congrArg (zeroScheme P M) zero).trans (AlgebraicGeometry.zeroScheme_zero (X := P) M))
  have eq : prefixIdeal c n.succ = prefixIdeal c n.castSucc := (prefixStepIdeal_map c n).symm.trans (by
    rw [J,Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.ker_subschemeι])
  have dim := (prefixNet_topologicalKrullDim c h n.succ).symm.trans
    ((congrArg (fun I : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData =>
      topologicalKrullDim I.subscheme) eq).trans (prefixNet_topologicalKrullDim c h n.castSucc))
  fin_cases n <;> norm_num at dim

theorem prefixStepSection_regular {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3)
    [IsIntegral (prefixIdeal c n.castSucc).subscheme] :
    IsRegularSection _ _ (prefixStepSection c n) :=
  isRegularSection_of_eval_top_ne_zero _ _ (prefixStepSection_nonzero c h n)

theorem prefixStepIdeal_cartier {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3)
    [IsIntegral (prefixIdeal c n.castSucc).subscheme] :
    Stacks.Divisors.IsEffectiveCartierDivisor (prefixStepIdeal c n) := by
  rw [← prefixStepSection_zeroScheme]
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero _ _ (prefixStepSection_nonzero c h n)

noncomputable def prefixStep_divisorSheaf {k : Type u} [Field k] [IsAlgClosed k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3)
    [IsIntegral (prefixIdeal c n.castSucc).subscheme] :
    sectionTwist (prefixIdeal c n.castSucc).subschemeι 1 ≅ Stacks.Divisors.divisorSheaf (prefixStepIdeal c n) :=
  invertibleSheafIsoZeroSchemeOfIsRegularSection _ _ (prefixStepSection_regular c h n) ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (prefixStepSection_zeroScheme c n))

/-- The polynomial Plücker embedding witnesses projectivity over the original field. -/
theorem section_projectiveVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j] [IsIntegral X] :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 9) := by
  let p := projToSpecCoeff k 9
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 9
  letI : IsVariety k (j ≫ p) := {}
  let b := (polynomialComparison k 9).iso
  have hb : b.hom ≫ p = (projectiveSpaceOver 9 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 9).toBase
  exact (isProjectiveVariety_iff k (j ≫ p)).2 ⟨inferInstance,⟨9,j ≫ b.inv,inferInstance,by
    rw [Category.assoc,← hb,b.inv_hom_id_assoc]⟩⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped Stacks.SmallDerivedModel
universe u

namespace FanoThreefolds.PanelB

@[instance_reducible] noncomputable local instance panelBPrefixCohomMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable def sectionTwistZero {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) :
    sectionTwist j 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback j).mapIso (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit
    (polyGrading k 9)) ≪≫ pullbackObjUnitIsoUnit j

noncomputable def sectionTwistProduct {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (a b c : ℤ) (h : a+b=c) :
    sectionTwist j a ⊗ sectionTwist j b ≅ sectionTwist j c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso
      (polyGrading k 9) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) a b ≪≫
      eqToIso (congrArg (twistingSheaf (polyGrading k 9)) h))

noncomputable def sectionTwistInverse {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (a b : ℤ) (h : a+b=0) :
    sectionTwist j b ≅ sheafDual (sectionTwist j a) :=
  Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 _ _
    (sectionTwistProduct j a b 0 h ≪≫ sectionTwistZero j)

theorem sectionTwist_positiveAmple {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (a : ℤ) (ha : 0 < a) : Stacks.Ample.IsAmple X (sectionTwist j a) := by
  let A := polyGrading k 9
  let P := AlgebraicGeometry.Proj A
  let T := twistingSheaf A
  obtain ⟨mult⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    A (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) a
  letI (b : ℤ) : Stacks.Ample.IsInvertibleModule P (Stacks.Ample.tensorPowModule P (T 1) b) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) b
  have apos : 1 ≤ a.toNat := by omega
  have cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have amp : Stacks.Ample.IsAmple P (Stacks.Ample.tensorPowModule P (T 1) a) :=
    (congrArg (fun b : ℤ => Stacks.Ample.IsAmple P (Stacks.Ample.tensorPowModule P (T 1) b)) cast).mp
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
        (T 1) a.toNat apos (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 9))
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
  exact isAmple_pullback_of_isFinite j (T a) (Scheme.Modules.isAmple_of_iso mult
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 amp))

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

private noncomputable abbrev sectionDerived (L : X.Modules) (i : ℤ) :=
  Stacks.Duality.derivedCohomologyOverField s ((DerivedCategory.singleFunctor X.Modules 0).obj L) i

private noncomputable def sectionDerivedIso {F G : X.Modules} (e : F ≅ G) (q : ℤ) :
    sectionDerived s F q ≅ sectionDerived s G q :=
  (derivedGlobalSectionsOver s ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) q).mapIso
    ((DerivedCategory.singleFunctor X.Modules 0).mapIso e)

private theorem section_negative_derived [CharZero k] [IsProjectiveVariety k s] [Smooth s]
    {d : ℕ} (hd : topologicalKrullDim X = d) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (amp : Stacks.Ample.IsAmple X L) (q : ℤ) (hq : q < d) :
    Subsingleton (sectionDerived s (sheafDual L) q) := by
  have van := MMP.Mori.subsingleton_derivedCohomologyOverField_exteriorPower_tensor_dualSheaf_of_isAmple
    s ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) d hd L amp 0 q (by simpa using hq)
  let forms : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) 0 ≅
      SheafOfModules.unit X.ringCatSheaf :=
    (SheafOfModules.algebras _ (Scheme.Hom.relativeDifferentials s)).exteriorPieceZeroIsoUnit
  let e := ((Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} X.sheaf).mapIso forms).app (sheafDual L) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _
  exact (sectionDerivedIso s e q).toLinearEquiv.toEquiv.subsingleton_congr.mp van

theorem section_negative_vanishing [CharZero k] [IsProjectiveVariety k s] [Smooth s]
    {d : ℕ} (hd : topologicalKrullDim X = d)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j] {a : ℤ} (ha : a < 0)
    {q : ℕ} (hq : q < d) : IsZero (cohomologyOverField k s (sectionTwist j a) q) := by
  have van := section_negative_derived s hd (sectionTwist j (-a))
    (sectionTwist_positiveAmple j (-a) (by omega)) q (by exact_mod_cast hq)
  let e := sectionTwistInverse j (-a) a (by omega)
  letI : Subsingleton (cohomologyOverField k s (sectionTwist j a) q) :=
    (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s _ q).toEquiv.subsingleton_congr.mpr
      ((sectionDerivedIso s e q).toLinearEquiv.toEquiv.subsingleton_congr.mpr van)
  exact ModuleCat.isZero_of_subsingleton _

theorem section_nonnegative_vanishing [CharZero k] [IsProjectiveVariety k s] [Smooth s]
    {d : ℕ} (hd : topologicalKrullDim X = d)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    {b : ℤ} (hb : 0 < b)
    (can : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) d ≅ sectionTwist j (-b))
    {a : ℤ} (ha : 0 ≤ a) {q : ℕ} (hq : 0 < q) :
    IsZero (cohomologyOverField k s (sectionTwist j a) q) := by
  let L := sectionTwist j (a+b)
  have van := section_negative_derived s hd L (sectionTwist_positiveAmple j (a+b) (by omega))
    ((d : ℤ)-q) (by omega)
  have dual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor s
    ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) d hd L ((d : ℤ)-q)).mp van
  let W := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) (d : ℤ)
  have eq : (d : ℤ)-(d-q)=(q : ℤ) := by omega
  change Subsingleton (sectionDerived s (W ⊗ L) ((d : ℤ)-(d-q))) at dual
  rw [eq] at dual
  let e : W ⊗ L ≅ sectionTwist j a := whiskerRightIso can L ≪≫ sectionTwistProduct j (-b) (a+b) a (by omega)
  letI : Subsingleton (cohomologyOverField k s (sectionTwist j a) q) :=
    (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s _ q).toEquiv.subsingleton_congr.mpr
      ((sectionDerivedIso s e q).toLinearEquiv.toEquiv.subsingleton_congr.mp dual)
  exact ModuleCat.isZero_of_subsingleton _

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u

namespace FanoThreefolds.PanelB
@[instance_reducible] noncomputable local instance panelBPrefixIntegralMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- For a regular hyperplane in an integral smooth projective variety of dimension ≥2,
restriction on constants is an isomorphism and the actual divisor is connected. -/
theorem section_hyperplane_connected {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9))
    [IsClosedImmersion j] [Smooth (j ≫ projToSpecCoeff k 9)] {d : ℕ}
    (hd : topologicalKrullDim X = d) (h_two : 2 ≤ d)
    (t : (sectionTwist j 1).sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.2 t) :
    ConnectedSpace (zeroScheme X (sectionTwist j 1) (t.eval (op ⊤))).subscheme := by
  let s := j ≫ projToSpecCoeff k 9
  letI := section_projectiveVariety j
  letI : IsProper (projToSpecCoeff k 9) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 9
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 9))
  let f := (zeroScheme X (sectionTwist j 1) (t.eval (op ⊤))).subschemeι
  let L := sectionTwist j (-1) ⊗ sectionTwist j 1
  let unit : L ≅ SheafOfModules.unit X.ringCatSheaf := sectionTwistProduct j (-1) 1 0 (by decide) ≪≫ sectionTwistZero j
  let unitD := (Scheme.Modules.pullback f).mapIso unit ≪≫ pullbackObjUnitIsoUnit f
  have bij := quadrics_regularCut_restriction s (sectionTwist j 1) t reg (sectionTwist j (-1))
    (section_negative_vanishing s hd j (by norm_num) (by omega))
    (section_negative_vanishing s hd j (by norm_num) (by omega))
  have blin : Function.Bijective (recognitionRestriction s L f) := by
    change Function.Bijective (pullbackSectionTop f L)
    rw [← funext (pullbackGlobalSections_eq_pullbackSectionTop f L)]
    exact bij
  have rank := (LinearEquiv.ofBijective (recognitionRestriction s L f) blin).finrank_eq
  have h0 := (finrank_cohomologyOverField_eq_of_iso k (f ≫ s) unitD 0).symm.trans
    ((finrank_globalSectionsOverField k (f ≫ s) _).symm.trans (rank.symm.trans
      ((finrank_globalSectionsOverField k s L).trans
        ((finrank_cohomologyOverField_eq_of_iso k s unit 0).trans (recognitionConstantRank s)))))
  letI := isIso_globalSections_of_finrank_eq_one (f ≫ s)
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k (f ≫ s)).symm.trans h0)
  exact connectedSpace_of_isIso_globalSections k (f ≫ s)

theorem prefix_integral_step {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3)
    (prev : IsIntegral (prefixIdeal c n.castSucc).subscheme) : IsIntegral (prefixIdeal c n.succ).subscheme := by
  letI := prev
  letI := prefixNet_smoothOfRelativeDimension c h n.castSucc
  letI := SmoothOfRelativeDimension.smooth (6-n.castSucc.val) (prefixStructure c n.castSucc)
  letI := prefixNet_smoothOfRelativeDimension c h n.succ
  letI := SmoothOfRelativeDimension.smooth (6-n.succ.val) (prefixStructure c n.succ)
  have hc := section_hyperplane_connected (prefixIdeal c n.castSucc).subschemeι
    (prefixNet_topologicalKrullDim c h n.castSucc) (by have := n.isLt; change 2 ≤ 6-n.val; omega)
    (prefixStepSection c n) (prefixStepSection_regular c h n)
  rw [prefixStepSection_zeroScheme] at hc
  letI : ConnectedSpace (prefixIdeal c n.succ).subscheme := (Scheme.homeoOfIso (prefixStepIso c n)).connectedSpace_iff.mpr hc
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (prefixStructure c n.succ)

set_option maxHeartbeats 1000000 in
theorem prefixIntegral {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 4) :
    IsIntegral (prefixIdeal c n).subscheme := by
  have i0 : IsIntegral (prefixIdeal c 0).subscheme := by
    rw [show prefixIdeal c 0 = pluckerIdeal k from prefixNet_zero_ideal c]
    exact Plucker.plucker_isIntegral k
  have i1 := prefix_integral_step c h 0 i0
  have i2 := prefix_integral_step c h 1 i1
  have i3 := prefix_integral_step c h 2 i2
  fin_cases n
  · exact i0
  · exact i1
  · exact i2
  · exact i3

end FanoThreefolds.PanelB
end
end

section
section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelB

@[instance_reducible] noncomputable local instance panelBPrefixAdjunctionMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Determinant adjunction for an actual regular member of the hyperplane sheaf in the
given embedding. Both relative dimensions are the smooth dimensions over the original field. -/
theorem hyperplaneAdjunction {k : Type u} [Field k] {P : Scheme.{u}}
    (j : P ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (s : P ⟶ Spec (.of k))
    (t : (sectionTwist j 1).sections) (regular : IsRegularSection _ _ t)
    (D : P.IdealSheafData) (cut : zeroScheme _ (sectionTwist j 1) (t.eval (op ⊤)) = D)
    (m : ℕ) [SmoothOfRelativeDimension (m+2) s] [SmoothOfRelativeDimension (m+1) (D.subschemeι ≫ s)]
    (a : ℤ) (up : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) ((m+2 : ℕ):ℤ) ≅ sectionTwist j a) :
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (D.subschemeι ≫ s))
      ((m+1 : ℕ):ℤ) ≅ sectionTwist (D.subschemeι ≫ j) (a+1)) := by
  subst D
  let i := (zeroScheme _ (sectionTwist j 1) (t.eval (op ⊤))).subschemeι
  let W := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (i ≫ s)) ((m+1 : ℕ):ℤ)
  let V := sectionTwist (i ≫ j)
  let pb (b : ℤ) := (Scheme.Modules.pullbackComp i j).app (twistingSheaf (polyGrading k 9) b)
  let con := conormalShortComplexX₁ZeroSchemeIso P (sectionTwist j 1) t (sectionTwist j (-1))
    (sectionTwistProduct j (-1) 1 0 (by decide) ≪≫ sectionTwistZero j) regular s
  let adj : V a ≅ V (-1) ⊗ W :=
    (pb a).symm ≪≫ (Scheme.Modules.pullback i).mapIso up.symm ≪≫
      Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i s m ≪≫ whiskerRightIso (con ≪≫ pb (-1)) W
  let ev := sectionTwistProduct (i ≫ j) 1 (-1) 0 (by decide) ≪≫ sectionTwistZero (i ≫ j)
  exact ⟨(λ_ W).symm ≪≫ whiskerRightIso ev.symm W ≪≫ α_ (V 1) (V (-1)) W ≪≫
    whiskerLeftIso (V 1) adj.symm ≪≫ sectionTwistProduct (i ≫ j) 1 a (a+1) (by omega)⟩

noncomputable abbrev prefixCanonical {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (n : Fin 4) :=
  Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (prefixStructure c n)) ((6-n.val : ℕ) : ℤ)

theorem prefixCanonical_step {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3)
    (up : prefixCanonical c n.castSucc ≅ sectionTwist (prefixIdeal c n.castSucc).subschemeι ((n.val:ℤ)-5)) :
    Nonempty (prefixCanonical c n.succ ≅ sectionTwist (prefixIdeal c n.succ).subschemeι ((n.succ.val:ℤ)-5)) := by
  let m := 4-n.val
  have dP : 6-n.castSucc.val = m+2 := by dsimp [m]; have := n.isLt; omega
  have dQ : 6-n.succ.val = m+1 := by dsimp [m]; have := n.isLt; omega
  let j := (prefixIdeal c n.castSucc).subschemeι
  let l := (prefixIdeal c n.succ).subschemeι
  let p := prefixStructure c n.castSucc
  let q := prefixStructure c n.succ
  let D := prefixStepIdeal c n
  let i := D.subschemeι
  let e := prefixStepIso c n
  let a : ℤ := n.val-5
  have tr : e.hom ≫ (i ≫ j) = l := prefixStepIso_toPlane c n
  have base : e.hom ≫ (i ≫ p) = q := by
    change e.hom ≫ i ≫ j ≫ projToSpecCoeff k 9 = l ≫ projToSpecCoeff k 9
    simpa only [Category.assoc] using congrArg (· ≫ projToSpecCoeff k 9) tr
  have back : e.inv ≫ q = i ≫ p := by rw [←base,e.inv_hom_id_assoc]
  letI : SmoothOfRelativeDimension (m+2) p := dP ▸ prefixNet_smoothOfRelativeDimension c h n.castSucc
  letI : SmoothOfRelativeDimension (m+1) q := dQ ▸ prefixNet_smoothOfRelativeDimension c h n.succ
  letI : SmoothOfRelativeDimension (m+1) (i ≫ p) := by
    rw [←back]
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0+(m+1)) (e.inv ≫ q))
  letI := prefixIntegral c h n.castSucc
  have prv : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) ((m+2:ℕ):ℤ) ≅ sectionTwist j a := by
    rw [←dP]
    exact up
  obtain ⟨cut⟩ := hyperplaneAdjunction j p (prefixStepSection c n) (prefixStepSection_regular c h n)
    D (prefixStepSection_zeroScheme c n) m a prv
  have sq : e.hom ≫ (i ≫ p) = q ≫ 𝟙 _ := by rw [Category.comp_id,base]
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom (i ≫ p) q (𝟙 _) sq ((m+1:ℕ):ℤ)
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom (i ≫ p) q (𝟙 _) sq _
  have step : a+1 = (n.succ.val:ℤ)-5 := by simp [a,Fin.val_succ]; omega
  change Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials q)
    ((6-n.succ.val:ℕ):ℤ) ≅ sectionTwist l ((n.succ.val:ℤ)-5))
  rw [dQ,←step]
  exact ⟨(asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso cut ≪≫
    (Scheme.Modules.pullbackComp e.hom (i ≫ j)).app _ ≪≫ (Scheme.Modules.pullbackCongr tr).app _⟩

set_option maxHeartbeats 1000000 in
/-- The actual determinants of the relative cotangent bundles on the four smooth prefixes
are, in order, the restrictions of O(−5), O(−4), O(−3), O(−2). -/
theorem prefixCanonical_iso {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 4) :
    Nonempty (prefixCanonical c n ≅ sectionTwist (prefixIdeal c n).subschemeι ((n.val:ℤ)-5)) := by
  have h0 : Nonempty (prefixCanonical c 0 ≅ sectionTwist (prefixIdeal c 0).subschemeι (-5)) := by
    change Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials
      ((prefixIdeal c 0).subschemeι ≫ projToSpecCoeff k 9)) 6 ≅ sectionTwist (prefixIdeal c 0).subschemeι (-5))
    rw [show prefixIdeal c 0 = pluckerIdeal k from prefixNet_zero_ideal c]
    exact grassmannCanonical_iso_negFive k
  have h1 := prefixCanonical_step c h 0 h0.some
  have h2 := prefixCanonical_step c h 1 h1.some
  have h3 := prefixCanonical_step c h 2 h2.some
  fin_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)
open Stacks.Picard (schemePullbackClass)
universe u

namespace FanoThreefolds.PanelB

noncomputable def sectionTwistHom {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) : ℤ →+ X.picardGroup :=
  (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k 9)

theorem sectionTwistHom_apply {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (a : ℤ) :
    sectionTwistHom j a = X.picardClass (sectionTwist j a)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (sectionTwistInvertible j a)) :=
  Stacks.SheafOfModules.pullbackPicardHom_picardClass j _ (Stacks.PicardUFD.isInvertible_twistingSheaf k 9 a)

theorem section_picard_intermediate {k : Type u} [Field k] [CharZero k] {P : Scheme.{u}}
    (s : P ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (j : P ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    {d : ℕ} (hd : topologicalKrullDim P = d) (d4 : 4 ≤ d) {b : ℤ} (bpos : 0 < b)
    (canon : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) d ≅ sectionTwist j (-b))
    (gen : Function.Surjective (sectionTwistHom j)) : PicardIntermediateVanishing P := by
  intro A hA q q1 q3
  obtain ⟨a,ha⟩ := gen (P.picardClass A hA)
  rw [sectionTwistHom_apply] at ha
  obtain ⟨e⟩ := (P.picardClass_eq_iff _ _ _ _).1 ha
  have vanish : IsZero (cohomologyOverField k s (sectionTwist j a) q) := by
    rcases lt_or_ge a 0 with neg | pos
    · exact section_negative_vanishing s hd j neg (by omega)
    · exact section_nonnegative_vanishing s hd j bpos canon pos q1
  have sub := ModuleCat.subsingleton_of_isZero vanish
  have v : IsZero (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).obj (sectionTwist j a)) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ sub
  exact v.of_iso (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).mapIso e.symm)

/-- Effective Lefschetz for a smooth projective source with intermediate vanishing.
Formal lifting and algebraization take place over the actual original field. -/
theorem section_cartier_picard_surjective {k : Type u} [Field k] {P : Scheme.{u}}
    (s : P ⟶ Spec (.of k)) [IsProperVariety k s] [Smooth s]
    (dim : (3 : WithBot ℕ∞) ≤ topologicalKrullDim P)
    (D : P.IdealSheafData) [eff : Stacks.Divisors.IsEffectiveCartierDivisor D]
    (amp : Scheme.Modules.IsAmple P (Stacks.Divisors.divisorSheaf D))
    (van : PicardIntermediateVanishing P) :
    Function.Surjective (pullbackPicardHom D.subschemeι) := by
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace P := (quasiCompact_iff_compactSpace s).1 inferInstance
  letI : IsNoetherian P := ⟨⟩
  have reg (x : P) := isRegularLocalRing_stalk_of_smooth_over_field s x
  have cm : IsCohenMacaulay P := by
    apply ((isCohenMacaulay_tfae_stalk P).out 1 2).2
    refine ⟨inferInstance, fun x => ?_⟩
    letI := reg x
    exact ⟨inferInstance,IsRegularLocalRing.isCohenMacaulayLocalRing _⟩
  have fact (x : P) : UniqueFactorizationMonoid (P.presheaf.stalk x) := by
    letI := reg x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  have tower : Function.Surjective (schemePullbackClass (D ^ (0+1:ℕ)).subschemeι) := by
    intro c
    obtain ⟨M,hM,h0⟩ := quadrics_picard_lift_tower van D eff c
    exact exists_ambient_picardClass_of_idealPowerStageModules s D amp
      ((isCohenMacaulay_iff_forall_hasPropertySk P).1 cm 3) dim fact c M hM h0
  have surj := (congrArg (fun I : P.IdealSheafData => Function.Surjective (schemePullbackClass I.subschemeι))
    (pow_one D)).mp tower
  intro c
  obtain ⟨a,ha⟩ := surj c
  exact ⟨a,(schemePullbackClass_eq_pullbackPicardHom _ a).symm.trans ha⟩

theorem prefix_picard_step {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3)
    (prev : Function.Surjective (sectionTwistHom (prefixIdeal c n.castSucc).subschemeι)) :
    Function.Surjective (sectionTwistHom (prefixIdeal c n.succ).subschemeι) := by
  let P := (prefixIdeal c n.castSucc).subscheme
  let j := (prefixIdeal c n.castSucc).subschemeι
  let s := prefixStructure c n.castSucc
  let e := prefixStepIso c n
  let D := prefixStepIdeal c n
  letI := prefixIntegral c h n.castSucc
  letI := section_projectiveVariety j
  letI : IsProper (projToSpecCoeff k 9) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 9
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 9))
  letI : IsProperVariety k s := IsProperVariety.mk
  letI := prefixNet_smoothOfRelativeDimension c h n.castSucc
  letI := SmoothOfRelativeDimension.smooth (6-n.castSucc.val) s
  letI := prefixStepIdeal_cartier c h n
  have d := prefixNet_topologicalKrullDim c h n.castSucc
  have d4 : 4 ≤ 6-n.castSucc.val := by have := n.isLt; change 4 ≤ 6-n.val; omega
  let b : ℤ := 5-(n.val:ℤ)
  have bpos : 0 < b := by dsimp [b]; have := n.isLt; omega
  have shift : (n.castSucc.val:ℤ)-5 = -b := by dsimp [b]; omega
  have can : Nonempty (prefixCanonical c n.castSucc ≅ sectionTwist j (-b)) :=
    shift ▸ (prefixCanonical_iso c h n.castSucc)
  have inter := section_picard_intermediate s j d d4 bpos can.some prev
  have low : (3 : WithBot ℕ∞) ≤ topologicalKrullDim P := by
    rw [d]
    exact_mod_cast (show 3 ≤ 6 - n.castSucc.val by omega)
  have surjD := section_cartier_picard_surjective s low D
    (Scheme.Modules.isAmple_of_iso (prefixStep_divisorSheaf c h n) (sectionTwist_ample j)) inter
  intro z
  obtain ⟨y,hy⟩ := surjD ((pullbackPicardHom e.inv) z)
  obtain ⟨a,ha⟩ := prev y
  refine ⟨a,?_⟩
  change pullbackPicardHom (prefixIdeal c n.succ).subschemeι (Stacks.PicardUFD.twistPicardHom k 9 a) = z
  rw [←prefixStepIso_toPlane c n,pullbackPicardHom_comp_apply,pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (pullbackPicardHom D.subschemeι (sectionTwistHom j a)) = z
  rw [ha,hy,←pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

set_option maxHeartbeats 1000000 in
/-- Every invertible sheaf on the original-field smooth three-hyperplane section, including
every integral twist and every intermediate prefix, comes from a Plücker twist. -/
theorem prefixTwistHom_surjective {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 4) :
    Function.Surjective (sectionTwistHom (prefixIdeal c n).subschemeι) := by
  have h0 : Function.Surjective (sectionTwistHom (prefixIdeal c 0).subschemeι) := by
    rw [show prefixIdeal c 0 = pluckerIdeal k from prefixNet_zero_ideal c]
    exact (grassmannTwistHom_bijective k).surjective
  have h1 := prefix_picard_step c h 0 h0
  have h2 := prefix_picard_step c h 1 h1
  have h3 := prefix_picard_step c h 2 h2
  fin_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)
universe u
namespace FanoThreefolds.PanelB

/-- Literal coefficients recover every supplied linear form, including the zero form. -/
theorem coefficientLinearForms_surjective (k : Type u) [Field k] :
    Function.Surjective (coefficientLinearForms k) := by
  classical
  intro L
  let c : Fin 3 × Fin 10 → k := fun v => (L v.1).val.coeff (Finsupp.single v.2 1)
  refine ⟨c,?_⟩
  funext i
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  change (∑ j : Fin 10, C (c (i,j)) * X j).coeff m = _
  rw [coeff_sum]
  by_cases single : ∃ j : Fin 10, Finsupp.single j 1 = m
  · obtain ⟨j,rfl⟩ := single
    simp [coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff,c]
  · have mon (j : Fin 10) : Finsupp.single j 1 ≠ m := fun hj => single ⟨j,hj⟩
    have zero : (L i).val.coeff m = 0 := by
      by_contra nz
      have total := (show (L i).val.IsHomogeneous 1 from (L i).2).degree_eq_sum_deg_support (mem_support_iff.mpr nz)
      obtain ⟨j,hj⟩ := (Finsupp.sum_eq_one_iff m).mp total.symm
      exact single ⟨j,hj.symm⟩
    simp [coeff_C_mul,coeff_X,mon,zero]

/-- The given threefold presentation in P⁹ identifies its source over P⁹ with the last
actual prefix of a net satisfying the smooth expected-dimensional predicate. -/
theorem suppliedSection_prefix {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 9 1) (lin : LinearIndependent k L) (ker : j.ker = linearSectionIdeal k L)
    (sm : Smooth (j ≫ projToSpecCoeff k 9)) (hd : topologicalKrullDim X = 3) :
    ∃ c : Fin 3 × Fin 10 → k, IsSmoothExpectedSection k c ∧
      ∃ e : X ≅ (prefixIdeal c 3).subscheme, e.hom ≫ (prefixIdeal c 3).subschemeι = j := by
  obtain ⟨c,forms⟩ := coefficientLinearForms_surjective k L
  let I := prefixIdeal c 3
  have eqI : I = linearSectionIdeal k (coefficientLinearForms k c) := prefixNet_three_ideal c
  have eq : I.subschemeι.ker = j.ker := by rw [Scheme.IdealSheafData.ker_subschemeι,eqI,forms,ker]
  let f := IsClosedImmersion.lift I.subschemeι j eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift I.subschemeι j eq
  let e := asIso f
  have tr : e.hom ≫ I.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  have back : e.inv ≫ (j ≫ projToSpecCoeff k 9) = I.subschemeι ≫ projToSpecCoeff k 9 := by
    rw [←tr,Category.assoc,e.inv_hom_id_assoc]
  letI := sm
  have smoothI : Smooth (I.subschemeι ≫ projToSpecCoeff k 9) :=
    back ▸ (inferInstance : Smooth (e.inv ≫ (j ≫ projToSpecCoeff k 9)))
  have dimI : topologicalKrullDim I.subscheme = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans hd
  rw [eqI] at smoothI dimI
  exact ⟨c,⟨(by rw [forms]; exact lin),smoothI,dimI⟩,e,tr⟩

theorem suppliedSection_canonical_picard {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 9 1) (lin : LinearIndependent k L) (ker : j.ker = linearSectionIdeal k L)
    (sm : Smooth (j ≫ projToSpecCoeff k 9)) (hd : topologicalKrullDim X = 3) :
    IsProjectiveVariety k (j ≫ projToSpecCoeff k 9) ∧ IsIntegral X ∧
      Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 9) ≅ sectionTwist j (-2)) ∧
      Function.Surjective (sectionTwistHom j) := by
  obtain ⟨c,h,e,tr⟩ := suppliedSection_prefix j L lin ker sm hd
  let i := (prefixIdeal c 3).subschemeι
  let q := i ≫ projToSpecCoeff k 9
  let p := j ≫ projToSpecCoeff k 9
  letI := sm
  letI := prefixIntegral c h 3
  letI : ConnectedSpace X := (Scheme.homeoOfIso e).connectedSpace_iff.mpr (inferInstance : ConnectedSpace (prefixIdeal c 3).subscheme)
  letI := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth p
  have triangle : e.hom ≫ i = j := tr
  have sq : e.hom ≫ q = p ≫ 𝟙 _ := by rw [Category.comp_id,←Category.assoc,triangle]
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom q p (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom q p (𝟙 _) sq 3
  have can : Nonempty (canonicalBundle q ≅ sectionTwist i (-2)) := prefixCanonical_iso c h 3
  refine ⟨section_projectiveVariety j,inferInstance,⟨(asIso g).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso can.some ≪≫ (Scheme.Modules.pullbackComp e.hom i).app _ ≪≫
    (Scheme.Modules.pullbackCongr triangle).app _⟩,?_⟩
  intro z
  obtain ⟨a,ha⟩ := prefixTwistHom_surjective c h 3 (pullbackPicardHom e.inv z)
  refine ⟨a,?_⟩
  change pullbackPicardHom j (Stacks.PicardUFD.twistPicardHom k 9 a) = z
  rw [←triangle,pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (sectionTwistHom i a) = z
  rw [ha,←pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

end FanoThreefolds.PanelB
end
end

