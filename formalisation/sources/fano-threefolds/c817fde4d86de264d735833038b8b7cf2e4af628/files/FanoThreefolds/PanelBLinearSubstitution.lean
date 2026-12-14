import FanoThreefolds.PanelBProposal
import StacksFrontier.AlgebraicGeometry.RelativeProjChain.PolynomialSurjection
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import FanoThreefolds.QuadricsEquations
import StacksFrontier.AlgebraicGeometry.ProjMapTwistDegreeSection.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import StacksFrontier.AlgebraicGeometry.ProjQuotientChartIdeal.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

section
open AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev One (k : Type u) [Field k] (n : ℕ) := polyGrading k n 1

noncomputable def variableForm (k : Type u) [Field k] (n : ℕ) (i : Fin (n+1)) : One k n :=
  ⟨X i, isHomogeneous_X k i⟩

noncomputable def variableBasis (k : Type u) [Field k] (n : ℕ) :
    Module.Basis (Fin (n+1)) k (One k n) :=
  (Module.Basis.span (MvPolynomial.linearIndependent_X (Fin (n+1)) k)).map
    (LinearEquiv.ofEq _ _ MvPolynomial.homogeneousSubmodule_one_eq_span_X.symm)

theorem variableBasis_apply (k : Type u) [Field k] (n : ℕ) (i : Fin (n+1)) :
    variableBasis k n i = variableForm k n i := by
  apply Subtype.ext
  simp only [variableBasis, variableForm, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

noncomputable def substitution {k : Type u} [Field k] {m n : ℕ}
    (b : Fin (m+1) → One k n) : polyGrading k m →+*ᵍ polyGrading k n :=
  Stacks.AlgebraicGeometry.RelativeProjChain.polyGradedHom (polyGrading k n)
    (fun r => isHomogeneous_C (Fin (n+1)) r) (fun i => (b i).val) (fun i => (b i).property)

@[simp] theorem substitution_X {k : Type u} [Field k] {m n : ℕ} (b : Fin (m+1) → One k n)
    (i : Fin (m+1)) : substitution b (X i) = (b i).val := MvPolynomial.aeval_X _ _

@[simp] theorem substitution_C {k : Type u} [Field k] {m n : ℕ} (b : Fin (m+1) → One k n)
    (a : k) : substitution b (C a) = C a := MvPolynomial.aeval_C _ _

noncomputable def linearPart {k : Type u} [Field k] {m n : ℕ} (b : Fin (m+1) → One k n) :
    One k m →ₗ[k] One k n where
  toFun v := ⟨substitution b v.val, (substitution b).map_mem v.property⟩
  map_add' v w := Subtype.ext (map_add (substitution b) v.val w.val)
  map_smul' a v := Subtype.ext ((MvPolynomial.aeval (fun i => (b i).val)).toLinearMap.map_smul a v.val)

@[simp] theorem linearPart_variable {k : Type u} [Field k] {m n : ℕ}
    (b : Fin (m+1) → One k n) (i : Fin (m+1)) : linearPart b (variableForm k m i) = b i :=
  Subtype.ext (substitution_X b i)

theorem linearPart_surjective {k : Type u} [Field k] {m n : ℕ} (b : Fin (m+1) → One k n)
    (hb : Submodule.span k (Set.range b) = ⊤) : Function.Surjective (linearPart b) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hb]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨variableForm k m i, linearPart_variable b i⟩)

/-- A spanning family of linear forms admits a degree-preserving polynomial section. -/
theorem exists_splitting {k : Type u} [Field k] {m n : ℕ} (b : Fin (m+1) → One k n)
    (hb : Function.Surjective (linearPart b)) :
    ∃ s : Fin (n+1) → One k m, (substitution b).toRingHom.comp (substitution s).toRingHom =
      RingHom.id (MvPolynomial (Fin (n+1)) k) := by
  choose s hs using fun i => hb (variableForm k n i)
  refine ⟨s, MvPolynomial.ringHom_ext ?_ ?_⟩
  · intro a; simp
  · intro i
    change substitution b (substitution s (X i)) = X i
    exact (congrArg (substitution b) (substitution_X s i)).trans
      (congrArg Subtype.val (hs i))

theorem substitution_surjective {k : Type u} [Field k] {m n : ℕ} (b : Fin (m+1) → One k n)
    (hb : Submodule.span k (Set.range b) = ⊤) : Function.Surjective (substitution b) := by
  obtain ⟨s,hs⟩ := exists_splitting b (linearPart_surjective b hb)
  exact fun v => ⟨substitution s v, RingHom.congr_fun hs v⟩

/-- A basis of the degree-one kernel generates the full polynomial kernel. -/
theorem polynomial_kernel {k : Type u} [Field k] {ι : Type*} {m n : ℕ}
    (b : Fin (m+1) → One k n) (hb : Function.Surjective (linearPart b))
    (L : ι → One k m) (hL : Submodule.span k (Set.range L) = LinearMap.ker (linearPart b)) :
    RingHom.ker (substitution b).toRingHom = Ideal.span (Set.range fun i => (L i).val) := by
  let I := Ideal.span (Set.range fun i => (L i).val)
  let q := Ideal.Quotient.mk I
  let f := substitution b
  obtain ⟨s,hs⟩ := exists_splitting b hb
  let g := substitution s
  have split (p : MvPolynomial (Fin (n+1)) k) : f (g p) = p := RingHom.congr_fun hs p
  have kills : LinearMap.ker (linearPart b) ≤ (I.restrictScalars k).comap (polyGrading k m 1).subtype := by
    rw [← hL, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨i,rfl⟩
  have hv (i : Fin (m+1)) : q (g (f (X i))) = q (X i) := by
    let v := linearPart s (linearPart b (variableForm k m i)) - variableForm k m i
    have h : v ∈ LinearMap.ker (linearPart b) := by
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change f (g (f (X i)) - X i) = 0
      rw [map_sub, split, sub_self]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show v.val ∈ I from kills h)
  have commute : q.comp (g.toRingHom.comp f.toRingHom) = q := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f, g]
    · exact hv
  apply le_antisymm
  · intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q z = 0
    calc
      q z = q (g (f z)) := (RingHom.congr_fun commute z).symm
      _ = 0 := by rw [show f z = 0 from RingHom.mem_ker.mp hz, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : L i ∈ LinearMap.ker (linearPart b) := hL ▸ Submodule.subset_span (Set.mem_range_self i)
    exact RingHom.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp h))

private theorem kernel_basis_ten_seven {k U V : Type u} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (A : Module.Basis (Fin 10) k U) (C : Module.Basis (Fin 7) k V)
    (f : U →ₗ[k] V) (hf : Function.Surjective f) :
    ∃ L : Fin 3 → U, LinearIndependent k L ∧ Submodule.span k (Set.range L) = LinearMap.ker f := by
  letI : Module.Finite k U := Module.Finite.of_basis A
  letI : Module.Finite k V := Module.Finite.of_basis C
  have r9 : Module.finrank k U = 10 := (Module.finrank_eq_card_basis A).trans (Fintype.card_fin 10)
  have r6 : Module.finrank k V = 7 := (Module.finrank_eq_card_basis C).trans (Fintype.card_fin 7)
  have rank : Module.finrank k (LinearMap.ker f) = 3 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, r6, r9] at h
    omega
  letI : Module.Free k (LinearMap.ker f) := Module.Free.of_divisionRing k (LinearMap.ker f)
  letI : Module.Finite k (LinearMap.ker f) := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank k (LinearMap.ker f))
  let B := Module.finBasisOfFinrankEq k (LinearMap.ker f) rank
  let L := fun i => ((B i).val : U)
  have span : Submodule.span k (Set.range L) = LinearMap.ker f := by
    change Submodule.span k (Set.range ((LinearMap.ker f).subtype ∘ B)) = LinearMap.ker f
    rw [Set.range_comp, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]
  exact ⟨L, B.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _), span⟩

/-- Rank-nullity produces precisely three independent equations in the ten coordinates. -/
theorem exists_three_equations {k : Type u} [Field k] (b : Fin 10 → One k 6)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    ∃ L : Fin 3 → One k 9, LinearIndependent k L ∧
      RingHom.ker (substitution (m := 9) (n := 6) b).toRingHom = Ideal.span (Set.range fun i => (L i).val) := by
  have hf := linearPart_surjective (m := 9) (n := 6) b hb
  obtain ⟨L,ind,span⟩ := kernel_basis_ten_seven (variableBasis k 9) (variableBasis k 6)
    (linearPart (m := 9) (n := 6) b) hf
  exact ⟨L,ind,polynomial_kernel (m := 9) (n := 6) b hf L span⟩

end FanoThreefolds.PanelB.LinearSection
end

section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

variable {k : Type u} [Field k] {m n : ℕ}

noncomputable def equationIdeal (n : ℕ) (d : ℕ) (F : polyGrading k n d) :
    (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k n) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k n) (d : ℤ)) (degreeSection (polyGrading k n) d F)

noncomputable def restrictForm (b : Fin (m+1) → One k n) {d : ℕ} (F : polyGrading k m d) :
    polyGrading k n d :=
  ⟨substitution b F.val, (substitution b).map_mem F.2⟩

noncomputable def presentationIdeal (b : Fin 10 → One k 6) :
    (AlgebraicGeometry.Proj (polyGrading k 6)).IdealSheafData :=
  ⨆ i : Fin 5, equationIdeal 6 2 (restrictForm b (pluckerQuadrics k i))

noncomputable def embedding (b : Fin (m+1) → One k n) (hb : Submodule.span k (Set.range b) = ⊤) :
    AlgebraicGeometry.Proj (polyGrading k n) ⟶ AlgebraicGeometry.Proj (polyGrading k m) :=
  Proj.map (substitution b) (Proj.irrelevant_le_map_of_surjective _ (substitution_surjective b hb))

instance (b : Fin (m+1) → One k n) (hb : Submodule.span k (Set.range b) = ⊤) :
    IsClosedImmersion (embedding b hb) :=
  Proj.isClosedImmersion_map_of_surjective' _ (substitution_surjective b hb)

theorem embedding_over (b : Fin (m+1) → One k n) (hb : Submodule.span k (Set.range b) = ⊤) :
    embedding b hb ≫ projToSpecCoeff k m = projToSpecCoeff k n := by
  have e : (substitution b).gradedZeroRingHom.comp (algebraMap k (polyGrading k m 0)) =
      algebraMap k (polyGrading k n 0) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact substitution_C b a
  simp only [embedding, projToSpecCoeff, Proj.map_toSpecZero_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap, e]

noncomputable def twistIso (b : Fin (m+1) → One k n) (hb : Submodule.span k (Set.range b) = ⊤)
    (d : ℤ) : (Scheme.Modules.pullback (embedding b hb)).obj (twistingSheaf (polyGrading k m) d) ≅
      twistingSheaf (polyGrading k n) d :=
  Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso (substitution b) _
    (substitution_surjective b hb) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ k) d

/-- Naturality of the zero ideal for an arbitrary invertible sheaf, expressed
in the same module-valued pullback/evaluation convention as the graded twist map. -/
private theorem equation_comap_pinned_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] [Stacks.Ample.IsInvertibleModule X N]
    (e : (Scheme.Modules.pullback f).obj M ≅ N) (s : Γ(M, ⊤)) (t : Γ(N, ⊤))
    (pin : e.hom.val.app (op ⊤) (Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection f M s) = t) :
    (zeroScheme Y M s).comap f = zeroScheme X N t := by
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback f).obj M) :=
    isInvertible_pullbackObj f M
  have image : e.hom.app ⊤ (pullbackGlobalSections f M s) = t :=
    (congrArg (fun z : Γ((Scheme.Modules.pullback f).obj M, ⊤) => e.hom.app ⊤ z)
      (pullbackGlobalSections_eq_pullbackSectionTop f M s)).trans pin
  exact (Stacks.Divisors.zeroScheme_pullback f M s).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f M s)).symm.trans
      (congrArg (fun w : Γ(N, ⊤) => zeroScheme X N w) image))

/-- Form the prescribed zero ideals before specializing either graded ring to
a polynomial ring. The pin is the public Stacks degree-section comparison. -/
private theorem equation_comap_graded {S B σ τ : Type u}
    [CommRing S] [CommRing B] [SetLike σ S] [AddSubgroupClass σ S]
    [SetLike τ B] [AddSubgroupClass τ B]
    (𝒮 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒮] [GradedRing ℬ]
    (ψ : 𝒮 →+*ᵍ ℬ) (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒮).map ψ)
    (onto : Function.Surjective (ψ : S → B)) (one : Algebra.adjoin (𝒮 0) (𝒮 1 : Set S) = ⊤)
    (d : ℕ) (F : 𝒮 d)
    [sourceInv : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒮) (twistingSheaf 𝒮 (d : ℤ))]
    [targetInv : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj ℬ) (twistingSheaf ℬ (d : ℤ))] :
    (@AlgebraicGeometry.zeroScheme (AlgebraicGeometry.Proj 𝒮) (twistingSheaf 𝒮 (d : ℤ))
        (@FanoThreefolds.recognitionDivisorInvertible _ _ sourceInv) (degreeSection 𝒮 d F)).comap
      (Proj.map ψ hψ) =
      @AlgebraicGeometry.zeroScheme (AlgebraicGeometry.Proj ℬ) (twistingSheaf ℬ (d : ℤ))
        (@FanoThreefolds.recognitionDivisorInvertible _ _ targetInv)
        (degreeSection ℬ d ⟨ψ F, ψ.map_mem F.2⟩) :=
  @equation_comap_pinned_section (AlgebraicGeometry.Proj ℬ) (AlgebraicGeometry.Proj 𝒮)
    (Proj.map ψ hψ) (twistingSheaf 𝒮 (d : ℤ)) (twistingSheaf ℬ (d : ℤ)) sourceInv targetInv
    (Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso ψ hψ onto one (d : ℤ))
    (degreeSection 𝒮 d F) (degreeSection ℬ d ⟨ψ F, ψ.map_mem F.2⟩)
    (Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso_degreeSection ψ hψ onto one d F)

theorem equation_comap (b : Fin (m+1) → One k n) (hb : Submodule.span k (Set.range b) = ⊤)
    {d : ℕ} (F : polyGrading k m d) :
    (equationIdeal m d F).comap (embedding b hb) = equationIdeal n d (restrictForm b F) := by
  letI sourceInv := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k m) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k m) (d : ℤ)
  letI targetInv := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k n) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) (d : ℤ)
  unfold equationIdeal embedding restrictForm
  exact equation_comap_graded (polyGrading k m) (polyGrading k n) (substitution b)
    (Proj.irrelevant_le_map_of_surjective _ (substitution_surjective b hb)) (substitution_surjective b hb)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ k) d F (sourceInv := sourceInv) (targetInv := targetInv)

theorem pfaffianIdeal_comap (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤) :
    (pluckerIdeal k).comap (embedding b hb) = presentationIdeal b := by
  unfold pluckerIdeal presentationIdeal
  rw [(Scheme.IdealSheafData.map_gc (embedding b hb)).l_iSup]
  exact iSup_congr fun i => equation_comap b hb (pluckerQuadrics k i)

/-- The composed image is the sum of the actual Plücker ideal and the image ideal of the
linear embedding, without any saturation or projective-normality assumption on the source. -/
theorem composed_kernel {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (h : j.ker = presentationIdeal b) :
    (j ≫ embedding b hb).ker = pluckerIdeal k ⊔ (embedding b hb).ker := by
  rw [Scheme.Hom.ker_comp, h, ← pfaffianIdeal_comap b hb,
    Stacks.IdealSheaf.map_comap_of_isClosedImmersion]

end FanoThreefolds.PanelB.LinearSection
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] {m n : ℕ}

/-- On a standard affine chart, an actual homogeneous equation cuts out the
principal ideal of its dehomogenization. -/
theorem equationIdeal_chart (t : Fin (m+1)) {d : ℕ} (F : polyGrading k m d) :
    let U : (AlgebraicGeometry.Proj (polyGrading k m)).affineOpens :=
      ⟨Proj.basicOpen (polyGrading k m) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
    (equationIdeal m d F).ideal U = Ideal.span {sectionsChartEquiv k t (dehomCoeff k t F.val)} := by
  intro U
  rw [← Scheme.IdealSheafData.ker_subschemeι (equationIdeal m d F), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) t

/-- Sheafification of the full polynomial kernel of a linear substitution. On the pivot
`X_t`, membership in the localized kernel means that a power of `X_t` times the numerator
lies in the polynomial kernel. Dehomogenization sends `X_t` to one. This argument also works
on charts where the preimage of the pivot is empty. -/
theorem embedding_kernel {ι : Type*} (b : Fin (m+1) → One k n)
    (hb : Submodule.span k (Set.range b) = ⊤) (L : ι → One k m)
    (hL : RingHom.ker (substitution b).toRingHom = Ideal.span (Set.range fun i => (L i).val)) :
    (embedding b hb).ker = ⨆ i, equationIdeal m 1 (L i) := by
  classical
  let U (t : Fin (m+1)) : (AlgebraicGeometry.Proj (polyGrading k m)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k m) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U (Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top k m)
  intro t
  let ψ := substitution b
  let irr := Proj.irrelevant_le_map_of_surjective ψ (substitution_surjective b hb)
  let φ := (sectionsChartEquiv k t).toRingHom.comp (dehomCoeff k t)
  let J : Ideal Γ(AlgebraicGeometry.Proj (polyGrading k m), (U t).1) :=
    ⨆ i, Ideal.span {φ (L i).val}
  have rhs : (⨆ i, equationIdeal m 1 (L i)).ideal (U t) = J := by
    rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
    exact iSup_congr fun i => equationIdeal_chart t (L i)
  have hf := X_mem_degree_one k t
  let a := Proj.awayToSection (polyGrading k m) (X t)
  haveI : IsIso a := Stacks.ProjQuotientChartIdeal.isIso_awayToSection hf Nat.one_pos
  have eval (d : ℕ) (P : MvPolynomial (Fin (m+1)) k) (hP : P ∈ polyGrading k m (d • 1)) :
      φ P = a.hom (Away.mk (polyGrading k m) hf d P hP) :=
    sectionsChartEquiv_dehomCoeff k t d P hP
  have unitPivot : φ (X t) = 1 := by
    change sectionsChartEquiv k t (dehomCoeff k t (X t)) = 1
    rw [dehomCoeff_X_self, map_one]
  have contains : RingHom.ker ψ.toRingHom ≤ Ideal.comap φ J := by
    rw [hL, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact (le_iSup (fun i => Ideal.span {φ (L i).val}) i) (Ideal.subset_span (Set.mem_singleton _))
  rw [Scheme.Hom.ker_apply, rhs]
  change RingHom.ker ((Proj.map ψ irr).app (Proj.basicOpen _ (X t))).hom = J
  apply le_antisymm
  · intro x hx
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso a).2 x
    obtain ⟨d,P,hP,rfl⟩ := Away.mk_surjective (polyGrading k m) hf z
    have h := (Stacks.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff
      ψ irr hf Nat.one_pos _).mp hx
    obtain ⟨c,hc⟩ := (Stacks.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff
      ψ hf d P hP).mp h
    have hc' : φ ((X t)^c * P) ∈ J := contains hc
    rw [map_mul, map_pow, unitPivot, one_pow, one_mul] at hc'
    exact (eval d P hP) ▸ hc'
  · apply iSup_le
    intro i
    apply Ideal.span_le.mpr
    rintro _ rfl
    have hi : (L i).val ∈ polyGrading k m (1 • 1) := by simpa using (L i).property
    change φ (L i).val ∈ _
    rw [eval 1 _ hi]
    apply (Stacks.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff
      ψ irr hf Nat.one_pos _).mpr
    apply (Stacks.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff ψ hf 1 _ hi).mpr
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    change (L i).val ∈ RingHom.ker (substitution b).toRingHom
    rw [hL]
    exact Ideal.subset_span ⟨i,rfl⟩

/-- A supplied Pfaffian presentation by spanning entries is a genuine polarized codimension-three
linear section in the fixed Plücker `P⁹` over the original field. -/
theorem hasDegreeFivePresentation_of_spanningPfaffians {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (H : X.Modules) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (sj : j ≫ projToSpecCoeff k 6 = s)
    (hj : Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 6) 1) ≅ H))
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (hker : j.ker = presentationIdeal b) : HasDegreeFivePresentation s H := by
  obtain ⟨L,ind,hL⟩ := exists_three_equations b hb
  obtain ⟨pj⟩ := hj
  refine ⟨j ≫ embedding b hb, inferInstance, ?_, ?_, L, ind, ?_⟩
  · rw [Category.assoc, embedding_over, sj]
  · exact ⟨((Scheme.Modules.pullbackComp j (embedding b hb)).app
        (twistingSheaf (polyGrading k 9) 1)).symm ≪≫
      (Scheme.Modules.pullback j).mapIso (twistIso b hb 1) ≪≫ pj⟩
  · rw [composed_kernel j b hb hker, embedding_kernel b hb L hL]
    rfl

end FanoThreefolds.PanelB.LinearSection
end
