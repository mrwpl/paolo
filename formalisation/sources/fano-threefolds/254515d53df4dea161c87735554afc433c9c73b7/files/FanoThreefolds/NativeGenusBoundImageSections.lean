import FanoThreefolds.NativeGenusBoundImageSystem
import FanoThreefolds.NativeGenusBoundConicSections
import FanoThreefolds.ClaudeDeformationInvariantsUnit35

/-! Sections of line bundles on the image, computed via the
codimension-two extension on the original threefold. -/

open AlgebraicGeometry CategoryTheory Module TopologicalSpace
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open LowGenus Flag Point Conic

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

/-- A section of degree at most zero against the ample square
trivializes the class. -/
theorem class_zero_of_effective (q : Z ⟶ Spec (.of k)) [IsProper q] [IsIntegral Z]
    (dz : topologicalKrullDim Z = 3) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (amp : Scheme.Modules.IsAmple Z L) (a : Z.picardGroup) (pos : 0 < sections q a)
    (small : picardIntersection k q (𝟙 Z) 3 dz.le ![a,pointLineClass L,pointLineClass L] ≤ 0) :
    a = 0 := by
  let M := picardRep a
  letI hm : Stacks.Ample.IsInvertibleModule Z M := isInvertible_picardRep a
  have cls : pointLineClass M = a := picardClass_picardRep a
  have eq : sections q a = (finrank k (globalSectionsOverField k q M) : ℤ) :=
    (congrArg (sections q) cls.symm).trans (sections_global q M hm)
  rw [eq] at pos
  letI : Nontrivial (globalSectionsOverField k q M) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨u,ne⟩ := exists_ne (0 : globalSectionsOverField k q M)
  have h : pointLineClass M = 0 ∨
      0 < picardIntersection k q (𝟙 Z) 3 dz.le ![pointLineClass M,pointLineClass L,pointLineClass L] :=
    PanelF.Claude20261208.eq_zero_or_pos₃₅ q dz (A := L) (L := M) amp u ne
  rw [cls] at h
  exact h.resolve_right (not_lt.mpr small)

private theorem nonpositive_rank [IsAlgClosed k] (q : Z ⟶ Spec (.of k))
    [IsProper q] [IsIntegral Z] (dz : topologicalKrullDim Z = 3)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] (amp : Scheme.Modules.IsAmple Z L)
    (a : ℤ) (nonpos : a ≤ 0) : sections q (a • pointLineClass L) ≤ 1 := by
  let P := picardIntersection k q (𝟙 Z) 3 dz.le
  let b := pointLineClass L
  have eq (x : Z.picardGroup) : Function.update (fun _ : Fin 3 => b) 0 x = ![x,b,b] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have diag : (![b,b,b] : Fin 3 → Z.picardGroup) = fun _ => b := by
    funext j
    fin_cases j <;> rfl
  have mul : P ![a • b,b,b] = a * P (fun _ => b) := by
    simpa only [eq,diag,smul_eq_mul] using P.map_update_smul (fun _ => b) 0 a b
  have vol : P (fun _ => b) = selfIntersectionNumber k q (𝟙 Z) 3 dz.le L :=
    picardIntersection_picardClass k q (𝟙 Z) 3 dz.le (fun _ => L)
  have positive : 0 < P (fun _ => b) := by
    rw [vol]
    exact intersectionNumber_pos k q (𝟙 Z) 3 dz (fun _ => L) (fun _ => amp)
  have neg : P ![a • b,b,b] ≤ 0 :=
    mul.trans_le (mul_nonpos_of_nonpos_of_nonneg nonpos positive.le)
  change sections q (a • b) ≤ 1
  by_contra! high
  have pos : 0 < sections q (a • b) := lt_trans (zero_lt_one : (0 : ℤ) < 1) high
  rw [class_zero_of_effective q dz L amp (a • b) pos neg,constant_sections] at high
  exact lt_irrefl _ high

private theorem section_injection [IsIntegral Z] (q : Z ⟶ Spec (.of k))
    (g : X ⟶ Z) [IsDominant g] (t : X ⟶ Spec (.of k)) (face : g ≫ q = t)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] :
    ∃ r : globalSectionsOverField k q L →ₗ[k]
      globalSectionsOverField k t ((Scheme.Modules.pullback g).obj L), Function.Injective r := by
  subst t
  exact ⟨recognitionRestriction q L g,dominant_restriction q g L⟩

set_option maxHeartbeats 500000 in
theorem image_sections_le (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (U : Y.Opens) (big : ∀ y : Y, y ∉ U →
      (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y))
    (q : Z ⟶ Spec (.of k)) [IsIntegral Z] (g : U.toScheme ⟶ Z) [IsDominant g]
    (face : g ≫ q = U.ι ≫ s) (a : Z.picardGroup) (b : Y.picardGroup)
    (eq : schemePullbackClassHom g a = schemePullbackClassHom U.ι b) :
    sections q a ≤ sections s b := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  let M := picardRep a
  let N := picardRep b
  letI hm : Stacks.Ample.IsInvertibleModule Z M := isInvertible_picardRep a
  letI hn : Stacks.Ample.IsInvertibleModule Y N := isInvertible_picardRep b
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s N
  letI := finiteDimensional_globalSectionsOverField k s N
  let P := (Scheme.Modules.pullback g).obj M
  let H := (Scheme.Modules.pullback U.ι).obj N
  letI : Stacks.Ample.IsInvertibleModule U.toScheme P := isInvertible_pullbackObj g M
  letI : Stacks.Ample.IsInvertibleModule U.toScheme H := isInvertible_pullbackObj U.ι N
  have ca : pointLineClass M = a := picardClass_picardRep a
  have cb : pointLineClass N = b := picardClass_picardRep b
  have l : schemePullbackClassHom g (pointLineClass M) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso g M P _ _ (Iso.refl _)
  have r : schemePullbackClassHom U.ι (pointLineClass N) = pointLineClass H :=
    DelPezzo.CubicPicard.pullbackClass_of_iso U.ι N H _ _ (Iso.refl _)
  rw [← ca,← cb,l,r] at eq
  obtain ⟨e⟩ := (U.toScheme.picardClass_eq_iff P H _ _).mp eq
  let t := U.ι ≫ s
  obtain ⟨F,hF⟩ := section_injection q g t face M
  let B := (globalSectionsOverFieldMap k t e.hom).hom
  have hB : Function.Injective B := fun _ _ h => Scheme.Modules.hom_app_injective e (Opposite.op ⊤) h
  let E := LinearEquiv.ofBijective (recognitionRestriction s N U.ι) (domain_restriction s U big N)
  let T := E.symm.toLinearMap.comp (B.comp F)
  have inj : Function.Injective T := E.symm.injective.comp (hB.comp hF)
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  have ea : sections q a = (finrank k (globalSectionsOverField k q M) : ℤ) :=
    (congrArg (sections q) ca.symm).trans (sections_global q M hm)
  have eb : sections s b = (finrank k (globalSectionsOverField k s N) : ℤ) :=
    (congrArg (sections s) cb.symm).trans (sections_global s N hn)
  rw [ea,eb]
  exact_mod_cast rank

/-- A nonpositive coefficient under the integral functional gives
at most one section on the image, without a Picard rank assumption. -/
theorem image_rank_one [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (U : Y.Opens) (big : ∀ y : Y, y ∉ U →
      (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y))
    (q : Z ⟶ Spec (.of k)) [IsIntegral Z] (g : U.toScheme ⟶ Z) [IsDominant g]
    (face : g ≫ q = U.ι ≫ s) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (p : (Scheme.Modules.pullback g).obj L ≅
      (Scheme.Modules.pullback U.ι).obj (sheafDual (canonicalBundle s)))
    (l : Z.picardGroup →+ ℤ)
    (acts : ∀ a, schemePullbackClassHom g a = l a • schemePullbackClassHom g (pointLineClass L))
    (a : Z.picardGroup) (nonpos : l a ≤ 0) : sections q a ≤ 1 := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj U.ι H
  have onImage : schemePullbackClassHom g (pointLineClass L) = pointLineClass G :=
    DelPezzo.CubicPicard.pullbackClass_of_iso g L G _ _ p
  have onDomain : schemePullbackClassHom U.ι (pointLineClass H) = pointLineClass G :=
    DelPezzo.CubicPicard.pullbackClass_of_iso U.ι H G _ _ (Iso.refl _)
  have same := onImage.trans onDomain.symm
  refine (image_sections_le s U big q g face a (l a • pointLineClass H) ?_).trans
    (nonpositive_rank s dy H v.1 _ nonpos)
  rw [acts a,same,map_zsmul]

end FanoThreefolds.PanelE.GenusBound.Ratio
