import FanoThreefolds.APIGenusEightConstructionUnit14

/-! Compare the transition of a local volume form with that of a power of the
restricted Plücker sheaf. Both transitions are evaluated on the same overlap. -/
open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
section Volume
open Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
attribute [local instance] MvPolynomial.gradedAlgebra
section Algebra
variable {R S : Type*} [CommRing R] [CommRing S]
def rows (b : Bool) (p : Fin 15 → R) : Fin 8 → R :=
  if b then ![p 0,p 2,p 3,p 4,p 5,-p 9,-p 10,-p 11] else ![p 1,p 2,p 3,p 4,-p 5,-p 6,-p 7,-p 8]
theorem rows_spec (b : Bool) (p : Fin 15 → R) (i : Fin 8) : normalizedMatrix p (side b) (freeRow i) (freeCol b i) = rows b p i := by cases b <;> fin_cases i <;> rfl

theorem rows_map (f : R →+* S) (b : Bool) (p : Fin 15 → R) (i : Fin 8) : f (rows b p i) = rows b (fun j => f (p j)) i := by
  cases b <;> fin_cases i <;> first | rfl | exact map_neg f _

theorem rows_change (p q : Fin 15 → R) (z : R) (hp : p 0 = 1) (hz : z * p 1 = 1) (hq : ∀ i, q i = z*p i) (h : ∀ i, fifteen p i = 0) :
    rows true q = adjacent (rows false p) z := by
  have r0 := h 0; have r1 := h 1; have r2 := h 2
  change p 0 * p 9 - p 1 * p 6 + p 2 * p 5 = 0 at r0
  change p 0 * p 10 - p 1 * p 7 + p 3 * p 5 = 0 at r1
  change p 0 * p 11 - p 1 * p 8 + p 4 * p 5 = 0 at r2
  simp only [hp,one_mul] at r0 r1 r2
  funext i
  fin_cases i <;> simp [rows,adjacent,hq,hp]
  · linear_combination -z*r0 - p 6*hz
  · linear_combination -z*r1 - p 7*hz
  · linear_combination -z*r2 - p 8*hz
end Algebra

noncomputable abbrev overlap (k : Type u) [Field k] := intersectChart (emb k) 0 1
noncomputable abbrev left (k : Type u) [Field k] := leftRes (emb k) 0 1
noncomputable abbrev right (k : Type u) [Field k] := rightRes (emb k) 0 1
noncomputable abbrev zRatio (k : Type u) [Field k] := right k (coordRatio (emb k) 1 0)
noncomputable abbrev xOverlap (k : Type u) [Field k] (i : Fin 8) := left k (localCoords k false i)

theorem coord_self (k : Type u) [Field k] (t : Fin 15) : coordRatio (emb k) t t = 1 := by unfold coordRatio; rw [dehomCoeff_X_self,map_one]

theorem localCoords_rows {k : Type u} [Field k] (b : Bool) (i : Fin 8) : localCoords k b i = rows b (coordRatio (emb k) (side b)) i := (localCoords_read b i).trans (rows_spec b _ i)

theorem zRatio_inv (k : Type u) [Field k] : zRatio k * xOverlap k 0 = 1 := by
  have h := ratio_transition (emb k) 0 1 0
  rw [coord_self,map_one] at h
  unfold xOverlap; rw [localCoords_rows]; exact h

theorem actual_adjacent (k : Type u) [Field k] : (fun i => right k (localCoords k true i)) = adjacent (xOverlap k) (zRatio k) := by
  let p (i : Fin 15) := left k (coordRatio (emb k) 0 i)
  let q (i : Fin 15) := right k (coordRatio (emb k) 1 i)
  let z := zRatio k
  have hp : p 0 = 1 := by dsimp only [p]; rw [coord_self,map_one]
  have leftX (i : Fin 8) : xOverlap k i = rows false p i := by unfold xOverlap; rw [localCoords_rows]; exact rows_map _ _ _ _
  have rightX (i : Fin 8) : right k (localCoords k true i) = rows true q i := by rw [localCoords_rows]; exact rows_map _ _ _ _
  have hz : z * p 1 = 1 := by have h := zRatio_inv k; rw [leftX] at h; exact h
  have hq (i : Fin 15) : q i = z * p i := by
    have h : q i * p 1 = p i := ratio_transition (emb k) 0 1 i
    linear_combination z * h - q i * hz
  let f := (left k).comp (ambientChartEquiv k 0).toRingHom
  have entriesP : p = fun i => f (matrixMinors (universal k 0) i) := funext fun i => congrArg (left k) (cellPoly_minor 0 i).symm
  have eqs (i : Fin 15) : fifteen p i = 0 := by
    rw [entriesP]; have h := congrArg f (fifteen_on_minors (universal k 0) i)
    simpa only [fifteen,pf,map_add,map_sub,map_mul,map_entries,map_zero] using h
  rw [funext rightX,funext leftX]; exact rows_change p q z hp hz hq eqs

noncomputable abbrev topForms (k : Type u) [Field k] := Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (ambientBase k)) 8

theorem volume_overlap (k : Type u) [Field k] :
    (topForms k).val.map (homOfLE (show overlap k ≤ cell k 1 from inf_le_right)).op (volume k true) = (zRatio k)^6 •
      (show Γ(topForms k,overlap k) from (topForms k).val.map (homOfLE (show overlap k ≤ cell k 0 from inf_le_left)).op (volume k false)) := by
  let s := ambientBase k
  have aff : IsAffineOpen (overlap k) := by
    change IsAffineOpen ((emb k) ⁻¹ᵁ (Proj.basicOpen (polyGrading k 14) (X (0 : Fin 15)) ⊓ Proj.basicOpen (polyGrading k 14) (X 1)))
    rw [← Proj.basicOpen_mul]; apply IsAffineOpen.preimage
    exact Proj.isAffineOpen_basicOpen (polyGrading k 14) _ (show X (0 : Fin 15) * X 1 ∈ polyGrading k 14 (1+1) from SetLike.mul_mem_graded (X_mem_degree_one k 0) (X_mem_degree_one k 1)) (by decide)
  exact (topForm_restrict s (show overlap k ≤ cell k 1 from inf_le_right) (localCoords k true)).trans
    ((congrArg (topForm s (U := overlap k)) (actual_adjacent k)).trans ((topForm_adjacent s aff _ _ (zRatio_inv k)).trans
      (congrArg ((zRatio k)^6 • ·) (topForm_restrict s (show overlap k ≤ cell k 0 from inf_le_left) (localCoords k false)).symm)))
end Volume

open Stacks.SheafOfModules
open FanoThreefolds.PanelB (resRing)
section Twist
open Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf val_chartFraction_apply)
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

noncomputable abbrev projCell (k : Type u) [Field k] (i : Fin 15) := Proj.basicOpen (polyGrading k 14) (X i)
noncomputable abbrev projOverlap (k : Type u) [Field k] := projCell k 0 ⊓ projCell k 1
noncomputable def zUnit (k : Type u) [Field k] : Γ((grassmannIdeal k).subscheme,overlap k)ˣ := Units.map ((emb k).app (projOverlap k)).hom.toMonoidHom (Stacks.PicardUFD.overlapRatioUnit k 1 (0 : Fin 15) 1)

theorem zUnit_val (k : Type u) [Field k] : (zUnit k).val = zRatio k := by
  let G := polyGrading k 14
  let V := projOverlap k
  let i := emb k
  let r := sectionsChartEquiv k (1 : Fin 15) (dehomCoeff k 1 (X 0))
  have res : zRatio k = (i.app V).hom (resRing (show V ≤ projCell k 1 from inf_le_right) r) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE (show V ≤ projCell k 1 from inf_le_right)).op)) r).symm
  refine Eq.trans ?_ res.symm; apply congrArg (i.app V).hom
  apply Subtype.ext; funext x; apply HomogeneousLocalization.val_injective _
  let y : projCell k 1 := ⟨x.1,x.2.2⟩
  change (Stacks.PicardUFD.ratioFun k 1 (0 : Fin 15) 1 inf_le_left inf_le_right x).val = (r.1 y).val
  have hb : X (0 : Fin 15) ∈ G (1 • 1) := by simpa only [one_smul] using X_mem_degree_one k (0 : Fin 15)
  have sec := congrArg (fun t : Γ(AlgebraicGeometry.Proj G,projCell k 1) => (t.1 y).val) (sectionsChartEquiv_dehomCoeff k (1 : Fin 15) 1 (X 0) hb)
  have val := val_chartFraction_apply G (X_mem_degree_one k (1 : Fin 15)) 1 ⟨X 0,hb⟩ y
  refine Eq.trans ?_ (sec.trans val).symm
  apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq
  simp only [show (1 : ℤ).toNat = 1 from rfl, show (-1 : ℤ).toNat = 0 from rfl,pow_one,pow_zero,mul_one,one_mul]

noncomputable abbrev twistFrame (k : Type u) [Field k] (a : ℤ) (j : Fin 15) : GeneratorSections (grassmannIdeal k).subscheme.toRingedSpace (sectionTwist (emb k) a) (cell k j) :=
  pullbackGenerator (emb k) _ (Stacks.PicardUFD.isInvertible_twistingSheaf k 14 a) (projCell k j) (Stacks.PicardUFD.twistChartGenerator k a j)

abbrev frameValue {G : Scheme.{u}} (M : G.Modules) (U : G.Opens) (v : GeneratorSections G.toRingedSpace M U) : Γ(M,U) := v.val

theorem frameScale {G : Scheme.{u}} (M : G.Modules) (U : G.Opens) (v : GeneratorSections G.toRingedSpace M U) :
    Function.Bijective fun r : Γ(G,U) => r • frameValue M U v := by
  have eqn : (fun r : Γ(G,U) => r • (show Γ(M,U) from M.val.restrictₛₗ (homOfLE (le_refl U)).op v.val)) = (fun r : Γ(G,U) => r • frameValue M U v) := funext fun r => congrArg (fun x : Γ(M,U) => r • x) (generator_restrict_self M U v)
  exact (congrArg Function.Bijective eqn).mp (v.property U le_rfl)

theorem twistFrame_overlap {k : Type u} [Field k] (a : ℤ) :
    let T := sectionTwist (emb k) a
    let s := generatorRestrict T (show overlap k ≤ cell k 0 from inf_le_left) (twistFrame k a 0)
    let t := generatorRestrict T (show overlap k ≤ cell k 1 from inf_le_right) (twistFrame k a 1)
    frameValue T _ s = (zUnit k ^ a).val • frameValue T _ t := by
  intro T s t
  let i := emb k
  let A := twistingSheaf (polyGrading k 14) a
  let invA := Stacks.PicardUFD.isInvertible_twistingSheaf k 14 a
  let V := projOverlap k
  let q := Stacks.PicardUFD.twistChartGenerator k a (0 : Fin 15)
  let r := Stacks.PicardUFD.twistChartGenerator k a (1 : Fin 15)
  let q' := generatorRestrict A (show V ≤ projCell k 0 from inf_le_left) q
  let r' := generatorRestrict A (show V ≤ projCell k 1 from inf_le_right) r
  let φ := Units.map (i.app V).hom.toMonoidHom
  have qs : s = pullbackGenerator i A invA V q' := pullbackGenerator_restrict i A invA (show V ≤ projCell k 0 from inf_le_left) q
  have rt : t = pullbackGenerator i A invA V r' := pullbackGenerator_restrict i A invA (show V ≤ projCell k 1 from inf_le_right) r
  have amb : generatorRatioUnit A V r' q' = Stacks.PicardUFD.overlapRatioUnit k 1 (0 : Fin 15) 1 ^ a :=
    (Stacks.PicardUFD.generatorRatioUnit_twistChartGenerator k a (0 : Fin 15) 1).trans ((Stacks.PicardUFD.overlapRatioUnit_eq k a (0 : Fin 15) 1).symm.trans (Stacks.PicardUFD.overlapRatioUnit_zpow (R := k) a (0 : Fin 15) 1))
  have ratio : generatorRatioUnit T (overlap k) t s = (zUnit k)^a :=
    (congrArg₂ (generatorRatioUnit T (overlap k)) rt qs).trans ((generatorRatioUnit_pullbackGenerator i A invA V r' q').trans ((congrArg φ amb).trans (map_zpow φ _ a)))
  exact (generatorRatio_spec T _ t s).trans (congrArg (fun r : Γ((grassmannIdeal k).subscheme,overlap k) => r • frameValue T _ t) ((generatorRatioUnit_val T _ t s).symm.trans (congrArg Units.val ratio)))

theorem constant_res {k : Type u} [Field k] {U V : (grassmannIdeal k).subscheme.Opens} (h : V ≤ U) (a : k) : resRing h (constantMap U a) = constantMap V a := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((ambientBase k).appLE_map (le_top : U ≤ _) (homOfLE h).op)) _

theorem cell_unit {k : Type u} [Field k] (b : Bool) (r : Γ((grassmannIdeal k).subscheme,cell k (side b))) (hu : IsUnit r) : ∃ c : kˣ, constantMap (cell k (side b)) c.val = r := by
  let e := cellPoly k b
  obtain ⟨x,hx,h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hu.map e.symm.toMonoidHom)
  refine ⟨hx.unit,?_⟩; rw [hx.unit_spec,← cellPoly_C]; change e.symm r = C x at h
  exact (congrArg e h.symm).trans (e.apply_symm_apply r)

theorem volume_multiple {k : Type u} [Field k] (a : ℤ) (e : topForms k ≅ sectionTwist (emb k) a) (b : Bool) :
    ∃ c : kˣ, e.hom.app (cell k (side b)) (volume k b) = constantMap (cell k (side b)) c.val • frameValue _ _ (twistFrame k a (side b)) := by
  let U := cell k (side b)
  let x := frameValue _ U (twistFrame k a (side b))
  let v := volume k b
  let g := ((_root_.SheafOfModules.evaluation (grassmannIdeal k).subscheme.ringCatSheaf (op U)).mapIso e).toLinearEquiv
  have bt := frameScale (sectionTwist (emb k) a) U (twistFrame k a (side b))
  obtain ⟨r,hr⟩ := bt.surjective (g v)
  change r • x = g v at hr
  obtain ⟨d,hd⟩ := (volume_generator (k := k) b).surjective (g.symm x)
  have dg : d • (show Γ(sectionTwist (emb k) a,U) from g v) = x := ((g.map_smul d v).symm.trans (congrArg g hd)).trans (g.apply_symm_apply x)
  have dr : d*r=1 := bt.injective (by change (d*r) • x = 1 • x; rw [mul_smul,hr,dg,one_smul])
  obtain ⟨c,hc⟩ := cell_unit b r (isUnit_iff_exists_inv'.mpr ⟨d,dr⟩)
  exact ⟨c,hr.symm.trans (congrArg (fun z : Γ((grassmannIdeal k).subscheme,U) => z • x) hc.symm)⟩
end Twist

private theorem exponentQuotient {A B : Type*} [Group A] [CommGroup B] (β : A →* B) (z : B) (a : ℤ) (u v : A)
    (huv : β v = z ^ (6 : ℕ) * β u * z ^ a) : z ^ (a + 6) = β (v / u) := by
  rw [map_div,eq_div_iff_mul_eq',zpow_add,huv, show z ^ (6 : ℤ) = z ^ (6 : ℕ) from zpow_natCast z 6]
  ac_rfl

set_option maxHeartbeats 800000 in
theorem canonical_exponent {k : Type u} [Field k] [CharZero k] (a : ℤ) (e : topForms k ≅ sectionTwist (emb k) a) : a = -6 := by
  let G := (grassmannIdeal k).subscheme
  let W := overlap k
  let T := sectionTwist (emb k) a
  let z := zUnit k
  let v := generatorRestrict T (show W ≤ cell k 1 from inf_le_right) (twistFrame k a 1)
  let y := generatorRestrict T (show W ≤ cell k 0 from inf_le_left) (twistFrame k a 0)
  let β := Units.map (constantMap W).toMonoidHom
  obtain ⟨c0,h0⟩ := volume_multiple a e false
  obtain ⟨c1,h1⟩ := volume_multiple a e true
  have res (b : Bool) (inc : W ≤ cell k (side b)) (c : kˣ)
      (hc : e.hom.app (cell k (side b)) (volume k b) = constantMap (cell k (side b)) c.val • frameValue T _ (twistFrame k a (side b))) :
      e.hom.app W ((topForms k).val.map (homOfLE inc).op (volume k b)) =
        (β c).val • frameValue T W (generatorRestrict T inc (twistFrame k a (side b))) := by
    let U := cell k (side b)
    let r := constantMap U c.val
    let w0 := frameValue T U (twistFrame k a (side b))
    let w := frameValue T W (generatorRestrict T inc (twistFrame k a (side b)))
    have nat : e.hom.app W ((topForms k).val.map (homOfLE inc).op (volume k b)) = T.presheaf.map (homOfLE inc).op (e.hom.app U (volume k b)) := PresheafOfModules.naturality_apply e.hom.val (homOfLE inc).op _
    have image : T.presheaf.map (homOfLE inc).op (e.hom.app U (volume k b)) = T.presheaf.map (homOfLE inc).op (r • w0) := congrArg (T.presheaf.map (homOfLE inc).op) hc
    have lin : T.presheaf.map (homOfLE inc).op (r • w0) = (show Γ(G,W) from resRing inc r) • w := Scheme.Modules.map_smul T (homOfLE inc) r w0
    exact nat.trans (image.trans (lin.trans (congrArg (fun x : Γ(G,W) => x • w) (constant_res inc c.val))))
  have tr : frameValue T W y = (z^a).val • frameValue T W v := twistFrame_overlap a
  let r0 : Γ(topForms k,W) := (topForms k).val.map (homOfLE (show W ≤ cell k 0 from inf_le_left)).op (volume k false)
  have image0 : e.hom.app W r0 = (β c0).val • frameValue T W y := res false inf_le_left c0 h0
  have hz6 : (zRatio k)^6 = (z^(6:ℕ)).val := by rw [Units.val_pow_eq_pow_val]; exact congrArg (·^6) (zUnit_val k).symm
  have scalar : (β c1).val • frameValue T W v = (z^(6:ℕ)).val • ((β c0).val • ((z^a).val • frameValue T W v)) := by
    calc
      _ = e.hom.app W _ := (res true inf_le_right c1 h1).symm
      _ = e.hom.app W ((zRatio k)^6 • r0) := congrArg (e.hom.app W) (volume_overlap k)
      _ = (zRatio k)^6 • e.hom.app W r0 := Scheme.Modules.Hom.app_smul _ _ _
      _ = _ := congrArg₂ (fun (b : Γ(G,W)) (t : Γ(T,W)) => b • t) hz6 (image0.trans (congrArg (fun t : Γ(T,W) => (β c0).val • t) tr))
  have eqU : β c1 = z^ (6:ℕ) * β c0 * z^a := by
    apply Units.ext; apply (frameScale T W v).injective
    simpa only [Units.val_mul,mul_smul] using scalar
  let φ := right k
  let x := localCoords k true 0
  have nz : ¬ IsUnit x := by
    intro hu
    have p : IsUnit (X (0 : Fin 8) : MvPolynomial (Fin 8) k) := by simpa [x,localCoords] using hu.map (cellPoly k true).symm.toMonoidHom
    simpa using p.map (eval (0 : Fin 8 → k))
  letI : IsIntegral G := ambient_integral k
  obtain ⟨g,hg⟩ := ambient_all_pivots (k := k)
  letI : Nonempty W := ⟨⟨g,hg 0,hg 1⟩⟩
  let β₁ := Units.map (constantMap (cell k 1)).toMonoidHom
  have eqpow : z^(a+6) = Units.map φ.toMonoidHom (β₁ (c1/c0)) := (exponentQuotient β z a c0 c1 eqU).trans (Units.ext (constant_res inf_le_right (c1/c0).val).symm)
  have hx : φ x = z.val := (congrArg φ (localCoords_rows (k := k) true 0)).trans (zUnit_val k).symm
  have zero := FanoThreefolds.PanelB.exponent_zero_of_power_lifts_to_unit φ (map_injective_of_isIntegral G (homOfLE inf_le_right)) x nz z hx (a+6) _ eqpow
  omega

/-- Canonical eight-forms on the literal ambient Plücker scheme. -/
theorem canonical_negSix (k : Type u) [Field k] [CharZero k] : Nonempty (topForms k ≅ sectionTwist (emb k) (-6)) := by
  let G := (grassmannIdeal k).subscheme
  letI := ambient_smoothDim k
  let hw : IsInvertible G.presheaf G.ringCatIsSheaf (topForms k) := (isInvertible_iff_algebraicGeometry _ _ _).2 (Stacks.Discriminant.isInvertible_relativeDifferentialForms (ambientBase k) 8)
  obtain ⟨a,ha⟩ := (ambient_picard_generator k).surjective (G.picardClass (topForms k) hw)
  have hc := (twistHom_apply (emb k) a).symm.trans ha
  obtain ⟨f⟩ := (G.picardClass_eq_iff _ _ hw _).1 hc.symm
  obtain rfl := canonical_exponent a f
  exact ⟨f⟩

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
