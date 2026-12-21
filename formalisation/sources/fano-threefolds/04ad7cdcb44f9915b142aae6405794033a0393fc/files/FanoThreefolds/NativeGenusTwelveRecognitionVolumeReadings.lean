import FanoThreefolds.NativeGenusTwelveRecognitionAugmented
import FanoThreefolds.NativeGenusTwelveConstructionReferenceVolumeTest
import FanoThreefolds.APIGenusEightConstructionUnit17

/-! Scalar readings of top differentials in a local generator. These readings
commute with restriction, and span the unit ideal when the entries generate
the affine coordinate ring. -/

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Stacks.SheafOfModules
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame
  (frameScale frameValue topForm topForm_wedge topForm_restrict)
open FanoThreefolds.PanelB (resRing)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Volume
noncomputable section

section Scalar
variable {Y : Scheme.{u}} {U V : Y.Opens} {M T : Y.Modules}

def scalar (e : M ≅ T) (P : GeneratorSections Y.toRingedSpace T U) :
    Γ(M,U) ≃ₗ[Γ(Y,U)] Γ(Y,U) := by
  let φ : Γ(M,U) ≃ₗ[Γ(Y,U)] Γ(T,U) :=
    ((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op U)).mapIso e).toLinearEquiv
  let f : Γ(Y,U) ≃ₗ[Γ(Y,U)] Γ(T,U) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(Y,U) Γ(T,U)
      (frameValue T U P)) (frameScale T U P)
  exact φ.trans f.symm

variable (e : M ≅ T)

theorem scalar_spec (P : GeneratorSections Y.toRingedSpace T U) (x : Γ(M,U)) :
    e.hom.app U x = scalar e P x • frameValue T U P := by
  let f := LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(Y,U) Γ(T,U)
    (frameValue T U P)) (frameScale T U P)
  exact (f.apply_symm_apply (e.hom.app U x)).symm

theorem scalar_res (h : V ≤ U) (P : GeneratorSections Y.toRingedSpace T U)
    (x : Γ(M,U)) :
    resRing h (scalar e P x) =
      scalar e (generatorRestrict T h P) (M.val.map (homOfLE h).op x) := by
  have nat : e.hom.app V (M.val.map (homOfLE h).op x) =
      T.presheaf.map (homOfLE h).op (e.hom.app U x) :=
    PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op _
  have act : e.hom.app V (M.val.map (homOfLE h).op x) =
      (show Γ(Y,V) from resRing h (scalar e P x)) • frameValue T V (generatorRestrict T h P) :=
    nat.trans ((congrArg (T.presheaf.map (homOfLE h).op) (scalar_spec e P x)).trans
    (Scheme.Modules.map_smul T (homOfLE h) (scalar e P x) (frameValue T U P)))
  apply (frameScale T V (generatorRestrict T h P)).injective
  exact act.symm.trans (scalar_spec e _ _)

theorem scalar_change (P Q : GeneratorSections Y.toRingedSpace T U) (t : Γ(Y,U)ˣ)
    (rel : frameValue T U P = (t^(-1 : ℤ)).val • frameValue T U Q) (x : Γ(M,U)) :
    scalar e P x = t.val * scalar e Q x := by
  have he : scalar e P x * (t⁻¹).val = scalar e Q x := by
    apply (frameScale T U Q).injective
    change (scalar e P x * (t⁻¹).val) • frameValue T U Q = scalar e Q x • frameValue T U Q
    rw [mul_smul,← zpow_neg_one t,← rel,← scalar_spec e P x,← scalar_spec e Q x]
  rw [← he,mul_left_comm,t.mul_inv,mul_one]

end Scalar

section Exterior
variable {Y S : Scheme.{u}} (s : Y ⟶ S) {U V : Y.Opens}

abbrev cotangent := Scheme.Hom.relativeDifferentials s
abbrev omega := Scheme.Modules.exteriorPower (cotangent s) 3

def d (x : Γ(Y,U)) : Γ(cotangent s,U) :=
  (Scheme.Hom.universalRelativeDerivation s).d x

def reading (hU : IsAffineOpen U) (w : Γ(omega s,U) ≃ₗ[Γ(Y,U)] Γ(Y,U)) :
    (⋀[Γ(Y,U)]^3 Γ(cotangent s,U)) ≃ₗ[Γ(Y,U)] Γ(Y,U) := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let E := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (cotangent s)
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 3
  exact E.toLinearEquiv.symm.trans w

def alt (hU : IsAffineOpen U) (w : Γ(omega s,U) ≃ₗ[Γ(Y,U)] Γ(Y,U)) :
    Γ(cotangent s,U) [⋀^Fin 3]→ₗ[Γ(Y,U)] Γ(Y,U) :=
  (reading s hU w).toLinearMap.compAlternatingMap (exteriorPower.ιMulti Γ(Y,U) 3)

theorem alt_d (hU : IsAffineOpen U) (w : Γ(omega s,U) ≃ₗ[Γ(Y,U)] Γ(Y,U))
    (x : Fin 3 → Γ(Y,U)) :
    alt s hU w (d s ∘ x) = w (topForm s x) := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let E := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (cotangent s)
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 3
  have eq : E.toLinearEquiv (topForm s x) = exteriorPower.ιMulti Γ(Y,U) 3 (d s ∘ x) :=
    topForm_wedge s hU x
  exact congrArg w (E.toLinearEquiv.symm_apply_eq.mpr eq.symm)

theorem alt_res {T : Y.Modules} (e : omega s ≅ T)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (P : GeneratorSections Y.toRingedSpace T U) (x : Fin 3 → Γ(Y,U)) :
    resRing h (alt s hU (scalar e P) (d s ∘ x)) =
      alt s hV (scalar e (generatorRestrict T h P)) (d s ∘ (resRing h ∘ x)) := by
  rw [alt_d,alt_d]
  exact (scalar_res e h P (topForm s x)).trans
    (congrArg (scalar e (generatorRestrict T h P)) (topForm_restrict s h x))

theorem alt_change {T : Y.Modules} (e : omega s ≅ T)
    (hU : IsAffineOpen U) (P Q : GeneratorSections Y.toRingedSpace T U) (t : Γ(Y,U)ˣ)
    (rel : frameValue T U P = (t^(-1 : ℤ)).val • frameValue T U Q)
    (x : Fin 3 → Γ(cotangent s,U)) :
    alt s hU (scalar e P) x = t.val * alt s hU (scalar e Q) x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let E := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (cotangent s)
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 3
  exact scalar_change e P Q t rel (E.toLinearEquiv.symm (exteriorPower.ιMulti Γ(Y,U) 3 x))

private theorem readings_span {I R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : I → M) (hx : Submodule.span R (Set.range x) = ⊤)
    (w : (⋀[R]^3 M) →ₗ[R] R) (onto : Function.Surjective w) :
    Submodule.span R (Set.range fun v : Fin 3 → I =>
      w (exteriorPower.ιMulti R 3 (x ∘ v))) = ⊤ := by
  have s := exteriorPower.ιMulti_span_of_span R 3 M hx
  have m := congrArg (Submodule.map w) s
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr onto,Submodule.map_span] at m
  refine top_unique (m.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  change Set.range a ⊆ Set.range x at ha
  choose v hv using fun i => (show ∃ j, x j = a i from ha (Set.mem_range_self i))
  exact ⟨v,congrArg (fun a => w (exteriorPower.ιMulti R 3 a)) (funext hv)⟩

theorem alt_span {I : Type v} (hU : IsAffineOpen U) (w : Γ(omega s,U) ≃ₗ[Γ(Y,U)] Γ(Y,U))
    (x : I → Γ(cotangent s,U))
    (sp : Submodule.span Γ(Y,U) (Set.range x) = ⊤) :
    Submodule.span Γ(Y,U) (Set.range fun v : Fin 3 → I => alt s hU w (x ∘ v)) = ⊤ :=
  readings_span x sp (reading s hU w).toLinearMap (reading s hU w).surjective

theorem d_span (hU : IsAffineOpen U) {W : S.Opens} (hW : IsAffineOpen W) (h : U ≤ s ⁻¹ᵁ W) :
    Submodule.span Γ(Y,U) (Set.range (d s (U := U))) = ⊤ := by
  letI := (s.appLE W U h).hom.toAlgebra
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  letI := Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections s hU h hW
  letI : Module Γ(Y,U) ((Scheme.Hom.relativeDifferentials s).val.obj (op U)) :=
    ((Scheme.Hom.relativeDifferentials s).val.obj (op U)).isModule
  let E := asIso (Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections s W U h)
  let L : Ω[Γ(Y,U)⁄Γ(S,W)] ≃ₗ[Γ(Y,U)] Γ(cotangent s,U) := E.toLinearEquiv
  have cmp : L ∘ KaehlerDifferential.D Γ(S,W) Γ(Y,U) = d s (U := U) :=
    funext fun a => Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections_d s W U h a
  have m := congrArg (Submodule.map L.toLinearMap)
    (KaehlerDifferential.span_range_derivation Γ(S,W) Γ(Y,U))
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr L.surjective,Submodule.map_span,
    ← Set.range_comp] at m
  rw [← cmp]
  exact m

end Exterior

section Generation
variable {A R k M : Type*} [CommRing A] [CommRing R] [CommRing k] [Algebra A R]
    [AddCommGroup M] [Module A M] [Module R M]

theorem span_of_variables {σ I : Type*} (δ : Derivation A R M)
    (gen : Submodule.span R (Set.range δ) = ⊤)
    (φ : MvPolynomial σ k →+* R) (sur : Function.Surjective φ)
    (const : ∀ a : k, δ (φ (C a)) = 0)
    (x : I → R) (coords : ∀ i : σ, ∃ j, φ (X i) = x j) :
    Submodule.span R (Set.range (δ ∘ x)) = ⊤ := by
  let P := Submodule.span R (Set.range (δ ∘ x))
  apply top_unique
  rw [← gen]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r,rfl⟩
  obtain ⟨p,rfl⟩ := sur r
  induction p using MvPolynomial.induction_on with
  | C a => rw [const]; exact P.zero_mem
  | add p q hp hq => rw [map_add φ,map_add δ]; exact P.add_mem hp hq
  | mul_X p i hp =>
      obtain ⟨j,hj⟩ := coords i
      rw [map_mul φ,hj,δ.leibniz]
      exact P.add_mem (P.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)) (P.smul_mem _ hp)

theorem span_map {S I : Type*} [CommRing S] (f : R →+* S) (x : I → R)
    (sp : Submodule.span R (Set.range x) = ⊤) :
    Submodule.span S (Set.range (f ∘ x)) = ⊤ := by
  let P := Submodule.span S (Set.range (f ∘ x))
  have one : (1 : R) ∈ Submodule.span R (Set.range x) := by rw [sp]; trivial
  have lift : ∀ a ∈ Submodule.span R (Set.range x), f a ∈ P := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact P.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact P.add_mem ha hb
    | smul a b _ hb => rw [smul_eq_mul,map_mul]; exact P.smul_mem _ hb
  have h := lift 1 one
  rw [map_one] at h
  apply top_unique
  intro a _
  simpa only [smul_eq_mul,mul_one] using P.smul_mem a h

end Generation

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Volume
