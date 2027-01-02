import RationalCurves.JetAlgebra.ConeNegativeSources

/-! Actual product-word maps into the coherent mixed-power factors.
The map is constructed by successive multiplication, then lifted through
the actual image. It does not assume generation over the radial quotient. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

def MixedLandsIn {A : Y.Modules} {m : ℕ} (f : A ⟶ S.part m) (p i : ℕ) : Prop :=
  f ≫ cokernel.π (F.mixedPower G p i m).2 = 0

theorem mixedLandsIn_comp {A B : Y.Modules} {m p i : ℕ} (a : A ⟶ B)
    {f : B ⟶ S.part m} (hf : F.MixedLandsIn G f p i) : F.MixedLandsIn G (a ≫ f) p i := by
  dsimp only [MixedLandsIn] at *
  rw [Category.assoc, hf, comp_zero]

theorem mixedLandsIn_eqToHom {A : Y.Modules} {m n p i : ℕ} {f : A ⟶ S.part m}
    (h : m = n) (hf : F.MixedLandsIn G f p i) :
    F.MixedLandsIn G (f ≫ eqToHom (congrArg S.part h)) p i := by
  subst h
  simpa only [eqToHom_refl, Category.comp_id] using hf

theorem mixedLandsIn_iff_exists {A : Y.Modules} {m : ℕ} (f : A ⟶ S.part m) (p i : ℕ) :
    F.MixedLandsIn G f p i ↔
      ∃ g : A ⟶ (F.mixedPower G p i m).1, f = g ≫ (F.mixedPower G p i m).2 := by
  have := F.mixedPower_mono G p i m
  constructor
  · intro h
    exact ⟨Abelian.monoLift _ f h, (Abelian.monoLift_comp _ f h).symm⟩
  · rintro ⟨g, rfl⟩
    exact F.mixedLandsIn_comp G g (cokernel.condition _)

theorem mixedLandsIn_gen_component (p i m : ℕ) (j : G.active m) :
    F.MixedLandsIn G (biproduct.ι _ j ≫ F.mixedGen G p i m) p (i+1) := by
  change (biproduct.ι _ j ≫ F.mixedGen G p i m) ≫
    cokernel.π (image.ι (F.mixedGen G p i m)) = 0
  have hg : F.mixedGen G p i m ≫ cokernel.π (image.ι (F.mixedGen G p i m)) = 0 := by
    calc
      _ = (factorThruImage (F.mixedGen G p i m) ≫ image.ι (F.mixedGen G p i m)) ≫
          cokernel.π (image.ι (F.mixedGen G p i m)) := by rw [image.fac]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  rw [Category.assoc, hg, comp_zero]

theorem mixedLandsIn_generator_mul_transport {A : Y.Modules} {n m p i : ℕ}
    {f : A ⟶ S.part n} (hf : F.MixedLandsIn G f p i) (j : κ) (hm : G.weight j+n=m) :
    F.MixedLandsIn G ((G.arrow j ⊗ₘ f) ≫ S.mul (G.weight j) n ≫
      eqToHom (congrArg S.part hm)) p (i+1) := by
  have hn : m-G.weight j=n := by omega
  subst n
  obtain ⟨g, rfl⟩ := (F.mixedLandsIn_iff_exists G f p i).1 hf
  rw [← whiskerLeft_comp_tensorHom, Category.assoc]
  apply F.mixedLandsIn_comp
  have h := F.mixedLandsIn_gen_component G p i m ⟨j, by omega⟩
  change (biproduct.ι _ ⟨j, by omega⟩ ≫ F.mixedGen G p i m) ≫ _ = 0 at h
  dsimp only [mixedGen] at h
  rw [biproduct.ι_desc] at h
  exact h

def mixedWordMap (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)
    (p : ℕ) (a : Fin p → ι) : ∀ (i : ℕ) (c : Fin i → κ),
      G.wordSource i c ⊗ F.wordSource p a ⟶ S.part (G.wordWeight i c+F.wordWeight p a)
  | 0, c => (λ_ (F.wordSource p a)).hom ≫ F.wordMap p a ≫
      eqToHom (congrArg S.part (by simp [wordWeight]))
  | i+1, c =>
    (α_ (G.source (c 0)) (G.wordSource i (fun j => c j.succ)) (F.wordSource p a)).hom ≫
      (G.arrow (c 0) ⊗ₘ mixedWordMap F G p a i (fun j => c j.succ)) ≫
      S.mul (G.weight (c 0)) (G.wordWeight i (fun j => c j.succ)+F.wordWeight p a) ≫
      eqToHom (congrArg S.part (by rw [G.wordWeight_succ]; omega))

theorem mixedWordMap_landsIn (p : ℕ) (a : Fin p → ι) (i : ℕ) (c : Fin i → κ) :
    F.MixedLandsIn G (F.mixedWordMap G p a i c) p i := by
  induction i with
  | zero =>
    dsimp only [mixedWordMap]
    apply F.mixedLandsIn_comp G
    apply F.mixedLandsIn_eqToHom G (by simp [wordWeight])
    change F.LandsIn (F.wordMap p a) p
    exact F.wordMap_landsIn_power p a
  | succ i ih =>
    dsimp only [mixedWordMap]
    apply F.mixedLandsIn_comp
    exact F.mixedLandsIn_generator_mul_transport G (ih (fun j => c j.succ)) (c 0)
      (by rw [G.wordWeight_succ]; omega)

def mixedWordLift (p : ℕ) (a : Fin p → ι) (i : ℕ) (c : Fin i → κ) :
    G.wordSource i c ⊗ F.wordSource p a ⟶
      (F.mixedPower G p i (G.wordWeight i c+F.wordWeight p a)).1 := by
  have := F.mixedPower_mono G p i (G.wordWeight i c+F.wordWeight p a)
  exact Abelian.monoLift _ _ (F.mixedWordMap_landsIn G p a i c)

@[reassoc (attr := simp)]
theorem mixedWordLift_comp (p : ℕ) (a : Fin p → ι) (i : ℕ) (c : Fin i → κ) :
    F.mixedWordLift G p a i c ≫ (F.mixedPower G p i (G.wordWeight i c+F.wordWeight p a)).2 =
      F.mixedWordMap G p a i c := by
  have := F.mixedPower_mono G p i (G.wordWeight i c+F.wordWeight p a)
  exact Abelian.monoLift_comp _ _ _

end HomogeneousFamily

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullMixedNegativeWordFactorMap (k b p i : ℕ)
    (a : Fin p → highLabels X k b) (c : Fin i → radialLabels X k b) :
    moduleNegativePower (fullCurveLine X C f) (p+2*i) ⟶
      fullCoherentDoubleFactor X C f k b p i
        ((fullRadialFamily X C f k b).wordWeight i c+(fullHighFamily X C f k b).wordWeight p a) :=
  (fullMixedWordNegativeIso X C f k b p i a c).inv ≫
    (fullHighFamily X C f k b).mixedWordLift (fullRadialFamily X C f k b) p a i c ≫
      (fullHighFamily X C f k b).mixedToDoubleFactor (fullRadialFamily X C f k b) p i _

end
end RationalCurves.JetAlgebra
