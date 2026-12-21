import FanoThreefolds.APILowGenusRingsUnit01
import FanoThreefolds.PanelBDegreeFiveArtinianReduction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.PanelB (regularParameterArrow regularParameterSections)
universe u
namespace FanoThreefolds.PanelE.API20261207

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  cutBaseInvertible cutTwistInvertible Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
@[instance_reducible] private noncomputable local instance parameterTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules := Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

private noncomputable abbrev mix {Y : Scheme.{u}} (F G : Y.Modules)
    (x : Γ(F,⊤)) (y : Γ(G,⊤)) : Γ(F ⊗ G,⊤) :=
  Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) F G x y

/-- The Cartier multiplication arrow acts on global sections by the actual
mixed pure tensor, followed by the specified multiplication isomorphism. -/
private theorem mixed_arrow {Y : Scheme.{u}} (A L B : Y.Modules) (e : A ⊗ L ≅ B)
    (t : L.sections) (x : Γ(A,⊤)) :
    (regularParameterArrow t e).app ⊤ x = e.hom.app ⊤ (mix A L x (t.eval (op ⊤))) := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let one : Γ(O,⊤) := (1 : Γ(Y,⊤))
  let q := mix A O x one
  let c := L.unitHomEquiv.symm t
  have h : (ρ_ A).hom.val.app (op ⊤) q = x :=
    Stacks.SheafOfModules.tensorSections_rightUnitorAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) A x
  have inv : (ρ_ A).inv.val.app (op ⊤) x = q :=
    (congrArg (fun z : Γ(A,⊤) => (ρ_ A).inv.val.app (op ⊤) z) h.symm).trans
      (congrArg (fun m : A ⊗ O ⟶ A ⊗ O => m.val.app (op ⊤) q) (ρ_ A).hom_inv_id)
  have ht : c.val.app (op ⊤) one = t.eval (op ⊤) := by
    rw [show c.val.app (op ⊤) one = (1 : Γ(Y, ⊤)) •
      L.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op (t.eval (op ⊤))
      from Scheme.Modules.unitHomEquiv_symm_app_apply L t ⊤ 1,one_smul]
    exact L.presheaf.map_id_apply _ _
  change e.hom.app ⊤ ((A ◁ c).val.app (op ⊤) ((ρ_ A).inv.val.app (op ⊤) x)) = _
  apply congrArg (e.hom.app ⊤)
  rw [inv]
  refine (congrArg (fun f : A ⊗ O ⟶ A ⊗ L => f.val.app (op ⊤) q)
    (MonoidalCategory.id_tensorHom A c).symm).trans ?_
  exact (Stacks.SheafOfModules.tensorSections_tensorMapAt Y.sheaf.obj Y.ringCatSheaf.property
    (op ⊤) A A O L (𝟙 A) c x one).trans (congrArg (mix A L x) ht)

noncomputable def formProductIso {N : ℕ} {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (n m : ℕ) :
    cutTwist j n ⊗ cutTwist j m ≅ cutTwist j (n+m : ℕ) :=
  let A := polyGrading k N
  let T := twistingSheaf A
  (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j (T n) (T m)).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (twistTensorIsoTwist A
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k) n m (n+m : ℕ)
      (Nat.cast_add n m).symm)

private theorem regularCuts_pull_tensor {X Y : Scheme.{u}} (j : X ⟶ Y) (L M : Y.Modules)
    (a : Γ(L, ⊤)) (b : Γ(M, ⊤)) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M).hom.app ⊤
      (pullbackSectionTop j (L ⊗ M) (mix L M a b)) =
    mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionTop j L a) (pullbackSectionTop j M b) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M
  let A := (Scheme.Modules.pullback j).obj L
  let B := (Scheme.Modules.pullback j).obj M
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj (L ⊗ M), ⊤) => c.hom.app ⊤ z)
      (pullbackGlobalSections_eq_pullbackSectionTop j (L ⊗ M) (mix L M a b)).symm).trans
    ((Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt j L M a b).trans
      (congrArg₂ (mix A B) (pullbackGlobalSections_eq_pullbackSectionTop j L a)
        (pullbackGlobalSections_eq_pullbackSectionTop j M b)))

private theorem regularCuts_pull_product_iso {X Y : Scheme.{u}} (j : X ⟶ Y)
    (L M N : Y.Modules) (e : L ⊗ M ≅ N) (a : Γ(L, ⊤)) (b : Γ(M, ⊤)) :
    ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e).hom.app ⊤
      (mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
        (pullbackSectionTop j L a) (pullbackSectionTop j M b)) =
      pullbackSectionTop j N (e.hom.app ⊤ (mix L M a b)) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M
  let v := mix L M a b
  let w := pullbackSectionTop j (L ⊗ M) v
  have inv : c.inv.app ⊤ (mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionTop j L a) (pullbackSectionTop j M b)) = w :=
    (congrArg (fun z => c.inv.app ⊤ z) (regularCuts_pull_tensor j L M a b).symm).trans
      (Scheme.Modules.app_inv_app c ⊤ w)
  exact (congrArg (fun z => ((Scheme.Modules.pullback j).map e.hom).app ⊤ z) inv).trans
    (pullbackSectionTop_naturality j e.hom v)

set_option maxHeartbeats 600000 in
private theorem regularCuts_ambient_product {N : ℕ} (k : Type u) [Field k] (n m : ℕ)
    (a : polyGrading k N n) (b : polyGrading k N m) :
    let A := polyGrading k N
    let P := AlgebraicGeometry.Proj A
    let T : ℤ → P.Modules := twistingSheaf A
    let e := twistTensorIsoTwist A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k)
      n m (n+m : ℕ) (Nat.cast_add n m).symm
    e.hom.app ⊤ (mix (Y := P) (T n) (T m) (degreeSection A n a) (degreeSection A m b)) =
      degreeSection A (n+m) ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩ := by
  intro A P T e
  let ab : A (n + m) := ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩
  let w := Stacks.AlgebraicGeometry.TwistTensor.mulSection A (n : ℤ) (m : ℤ)
    (op (⊤ : P.Opens)) (degreeSection A n a) (degreeSection A m b)
  let τ := eqToHom (congrArg (Stacks.AlgebraicGeometry.TwistTensor.twist A) (Nat.cast_add n m).symm)
  have key : e.hom.app ⊤ (mix (Y := P) (T n) (T m) (degreeSection A n a) (degreeSection A m b))
      = τ.val.app (op (⊤ : P.Opens)) w := rfl
  exact key.trans (Stacks.AlgebraicGeometry.TwistTensor.mulSection_degreeSection A n m a b ab rfl)

set_option maxHeartbeats 600000 in
/-- Equation 01MO for the restricted *polynomial* sections in their actual
ambient twists. The multiplication is the same as in the Cartier sequence. -/
theorem restricted_form_product {N : ℕ} {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (n m : ℕ)
    (a : polyGrading k N n) (b : polyGrading k N m) :
    (formProductIso j n m).hom.app ⊤ (mix _ _ (LowGenus.restrictForms j n a)
      (LowGenus.restrictForms j m b)) =
      LowGenus.restrictForms j (n+m) ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩ := by
  let A := polyGrading k N
  let P := AlgebraicGeometry.Proj A
  let T : ℤ → P.Modules := twistingSheaf A
  let e := twistTensorIsoTwist A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k)
    n m (n+m : ℕ) (Nat.cast_add n m).symm
  let x := degreeSection A n a
  let y := degreeSection A m b
  exact (regularCuts_pull_product_iso j (T n) (T m) (T (n+m : ℕ)) e x y).trans
    (congrArg (pullbackSectionTop j (T (n+m : ℕ))) (regularCuts_ambient_product k n m a b))

theorem cutSection_eval {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (f : Form k N) :
    (cutSection j f).eval (op ⊤) = LowGenus.restrictForms j f.1 f.2 :=
  (Stacks.SheafOfModules.sectionsOfTop_eval_top _ _).trans (pullbackGlobalSections_eq_pullbackSectionTop j _ _)

theorem form_action {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (f : Form k N) (n : ℕ) (a : polyGrading k N n) :
    (regularParameterArrow (cutSection j f) (formProductIso j n f.1)).app ⊤ (LowGenus.restrictForms j n a) =
      LowGenus.restrictForms j (n+f.1) ⟨a.val*f.2.val,SetLike.mul_mem_graded a.2 f.2.2⟩ := by
  let e := formProductIso j n f.1
  let x : Γ(cutTwist j n, ⊤) := LowGenus.restrictForms j n a
  exact (mixed_arrow _ _ _ e (cutSection j f) x).trans
    ((congrArg (fun y => e.hom.app ⊤ (mix _ _ x y)) (cutSection_eval j f)).trans
      (restricted_form_product j n f.1 a f.2))

theorem forms_comp_zero {k : Type u} [Field k] {N : ℕ} {X Y : Scheme.{u}}
    (i : Y ⟶ X) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (n : ℕ) (a : polyGrading k N n) :
    LowGenus.restrictForms (i ≫ j) n a = 0 ↔ pullbackSectionTop i _ (LowGenus.restrictForms j n a) = 0 := by
  let T := twistingSheaf (polyGrading k N) (n : ℤ)
  let c := (Scheme.Modules.pullbackComp i j).app T
  have h := pullbackSectionTop_comp i j T (degreeSection (polyGrading k N) n a)
  change c.inv.app ⊤ (LowGenus.restrictForms (i ≫ j) n a) = _ at h
  exact ⟨fun z => h.symm.trans ((congrArg (c.inv.app ⊤) z).trans (map_zero _)),
    fun z => Scheme.Modules.inv_app_injective c _ (h.trans (z.trans (map_zero _).symm))⟩

/-- Every homogeneous relation on the final scheme belongs to the polynomial ideal
spanned by its regular sequence, including in degrees below a defining equation. -/
theorem cutTower_form_mem_span {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
    (t : CutTower k N j ls) (room : ls.length < N) (n : ℕ) (a : polyGrading k N n)
    (van : LowGenus.restrictForms j n a = 0) :
    a.val ∈ Ideal.span {x | x ∈ ls.map (fun f => f.2.val)} := by
  induction t generalizing n with
  | nil =>
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    let T : P.Modules := twistingSheaf (polyGrading k N) (n : ℤ)
    letI := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app (𝟙 P) T
    have inj := (Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit (𝟙 P) T).1
    have hz : degreeSection (polyGrading k N) n a = 0 := by
      apply inj
      exact (pullbackGlobalSections_eq_pullbackSectionTop (𝟙 P) T _).trans
        (van.trans (map_zero (pullbackGlobalSections (𝟙 P) T).hom).symm)
    have ha := (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k N n).1
      (hz.trans (LowGenus.formSection k N n).map_zero.symm)
    rw [ha]; exact Ideal.zero_mem _
  | @overIso X Y j b xs prev e tri ih =>
    subst b
    let T := cutTwist j (n : ℤ)
    letI := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app e.hom T
    apply ih room n a
    apply (Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit e.hom T).1
    exact (pullbackGlobalSections_eq_pullbackSectionTop e.hom T _).trans
      (((forms_comp_zero e.hom j n a).1 van).trans (map_zero (pullbackGlobalSections e.hom T).hom).symm)
  | @snoc X j xs prev f reg ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at room
    let i := (cutIdeal j f).subschemeι
    let p := j ≫ projToSpecCoeff k N
    let L := cutTwist j (f.1 : ℤ)
    letI : IsClosedImmersion j := prev.closedImmersion
    have rz := (forms_comp_zero i j n a).1 van
    have old : Ideal.span {x | x ∈ xs.map fun g => g.2.val} ≤
        Ideal.span {x | x ∈ (xs ++ [f]).map fun g => g.2.val} := by
      apply Ideal.span_mono
      intro x hx
      change x ∈ (xs ++ [f]).map _
      rw [List.map_append]
      exact List.mem_append_left _ hx
    by_cases lt : n < f.1
    · let B := cutTwist j ((n:ℤ) - (f.1:ℤ))
      let e := cutTwistProduct j ((n:ℤ) - (f.1:ℤ)) f.1 n (by omega)
      obtain ⟨v,hv⟩ := ((regularParameterSections p L B _ (cutSection j f) reg e).2.1 _).mp rz
      have vanB := GenusFive.towerVanish prev ((n:ℤ) - (f.1:ℤ)) 0 (by omega) (by omega)
      have zero : IsZero (cohomologyOverField k p B 0) :=
        (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map_isZero vanB
      have hz := ModuleCat.subsingleton_of_isZero (zero.of_iso (cohomologyOverFieldZeroIso k p B).symm)
      exact old (ih (by omega) n a (hv.symm.trans ((congrArg _ (hz.elim v 0)).trans (map_zero _))))
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + f.1 := ⟨n-f.1,by omega⟩
      let e := formProductIso j m f.1
      obtain ⟨v,hv⟩ := ((regularParameterSections p L _ _ (cutSection j f) reg e).2.1 _).mp rz
      obtain ⟨b,rfl⟩ := cutTower_forms_onto prev (by omega) m v
      let bf : polyGrading k N (m+f.1) := ⟨b.val*f.2.val,SetLike.mul_mem_graded b.2 f.2.2⟩
      have hbf : LowGenus.restrictForms j (m+f.1) bf = LowGenus.restrictForms j (m+f.1) a :=
        (form_action j f m b).symm.trans hv
      have small := old (ih (by omega) _ (a-bf) (by rw [map_sub, hbf, sub_self]))
      have hf : f.2.val ∈ Ideal.span {x | x ∈ (xs ++ [f]).map fun g => g.2.val} :=
        Ideal.subset_span (show f.2.val ∈ (xs ++ [f]).map _ by simp)
      exact (sub_add_cancel a.val bf.val) ▸ Ideal.add_mem _ small (Ideal.mul_mem_left _ _ hf)

end FanoThreefolds.PanelE.API20261207
