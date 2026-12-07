import FanoThreefolds.PanelBSectionNormality
import FanoThreefolds.PanelEConicSubsystem
import StacksFrontier.AlgebraicGeometry.InvertiblePushforwardPullback
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwistDivisor
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistSectionsAreForms
import StacksFrontier.AlgebraicGeometry.RelativeProjTwists.DegreeSection
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance conicPencilMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private noncomputable def binomialQuadrics (k : Type u) [Field k] : Fin 3 → polyGrading k 1 2 :=
  ![⟨MvPolynomial.X 0 ^ 2, MvPolynomial.isHomogeneous_X_pow 0 2⟩,
    ⟨MvPolynomial.X 0 * MvPolynomial.X 1, (MvPolynomial.isHomogeneous_X k 0).mul
      (MvPolynomial.isHomogeneous_X k 1)⟩,
    ⟨MvPolynomial.X 1 ^ 2, MvPolynomial.isHomogeneous_X_pow 1 2⟩]

private noncomputable def binarySectionMap (k : Type u) [Field k] :
    polyGrading k 1 2 →ₗ[k]
      globalSectionsOverField k (projToSpecCoeff k 1) (twistingSheaf (polyGrading k 1) 2) where
  toFun := degreeSection (polyGrading k 1) 2
  map_add' := degreeSection_add k 1 2
  map_smul' c Q := by
    let P := AlgebraicGeometry.Proj (polyGrading k 1)
    let T : P.Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
    let act (a : Γ(P, ⊤)) (v : Γ(T, ⊤)) : Γ(T, ⊤) := a • v
    change degreeSection (polyGrading k 1) 2 (c • Q) =
      act (((Scheme.ΓSpecIso (.of k)).inv ≫ (projToSpecCoeff k 1).appLE ⊤ ⊤ (by simp)).hom c)
        (degreeSection (polyGrading k 1) 2 Q)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k 1 2 c Q).symm

private theorem binarySections_span_image {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ι : Type*} (f : V →ₗ[k] W) (a : ι → V) (ha : Submodule.span k (Set.range a) = ⊤) :
    Submodule.span k (Set.range (f ∘ a)) = LinearMap.range f := by
  have himage : Set.range (f ∘ a) = f '' Set.range a := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [himage,←Submodule.map_span,ha,Submodule.map_top]

private theorem independent_binomialQuadrics (k : Type u) [Field k] :
    LinearIndependent k (binomialQuadrics k) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  have test (x y : k) : c 0 * x^2 + c 1 * (x*y) + c 2 * y^2 = 0 := by
    let ev : polyGrading k 1 2 →ₗ[k] k :=
      ((MvPolynomial.aeval (![x,y] : Fin 2 → k)).toLinearMap).comp (polyGrading k 1 2).subtype
    have e0 : ev (binomialQuadrics k 0) = x^2 := by
      change MvPolynomial.aeval (![x,y] : Fin 2 → k) (MvPolynomial.X (R := k) (0 : Fin 2)^2) = _
      simp
    have e1 : ev (binomialQuadrics k 1) = x*y := by
      change MvPolynomial.aeval (![x,y] : Fin 2 → k)
        (MvPolynomial.X (R := k) (0 : Fin 2) * MvPolynomial.X 1) = _
      simp
    have e2 : ev (binomialQuadrics k 2) = y^2 := by
      change MvPolynomial.aeval (![x,y] : Fin 2 → k) (MvPolynomial.X (R := k) (1 : Fin 2)^2) = _
      simp
    have sm (j : Fin 3) : ev (c j • binomialQuadrics k j) =
        c j * ev (binomialQuadrics k j) := ev.map_smul _ _
    have z := congrArg ev zero
    change ev (∑ j, c j • binomialQuadrics k j) = ev 0 at z
    simpa only [map_sum,map_zero,Fin.sum_univ_three,map_add,sm,e0,e1,e2] using z
  have h0 : c 0 = 0 := by simpa using test 1 0
  have h2 : c 2 = 0 := by simpa using test 0 1
  have h1 : c 1 = 0 := by simpa [h0,h2] using test 1 1
  fin_cases i <;> assumption

set_option maxHeartbeats 650000 in
/-- The sections defined by X₀², X₀X₁ and X₁² form a basis of H⁰(P¹,O(2)).
Their products agree as elements of the actual tensor-square sheaf. -/
theorem binaryQuadrics_tensor_basis (k : Type u) [Field k] :
    let T : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
    let b := binarySectionMap k ∘ binomialQuadrics k
    LinearIndependent k b ∧ Submodule.span k (Set.range b) = ⊤ ∧
      PanelB.polarizationProduct T (b 0) (b 2) = PanelB.polarizationProduct T (b 1) (b 1) := by
  classical
  let D := polyGrading k 1
  let Q := binomialQuadrics k
  let A := binarySectionMap k
  let T : (AlgebraicGeometry.Proj D).Modules := twistingSheaf D (2 : ℤ)
  have ind : LinearIndependent k Q := independent_binomialQuadrics k
  have dim : Module.finrank k (polyGrading k 1 2) = 3 := by
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have span : Submodule.span k (Set.range Q) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card ind,Fintype.card_fin,dim])
  have bij : Function.Bijective A := bijective_degreeSectionLinear (A := k) 1 2
  refine ⟨ind.map' A (LinearMap.ker_eq_bot.mpr bij.1),
    (binarySections_span_image A Q span).trans (LinearMap.range_eq_top.mpr bij.2),?_⟩
  let e := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso D
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) (2 : ℤ) 2
  apply Scheme.Modules.hom_app_injective e (op ⊤)
  refine Subtype.ext (funext fun x => ?_)
  have val (p q : Fin 3) :
      (e.hom.val.app (op ⊤) (PanelB.polarizationProduct T (A (Q p)) (A (Q q)))).1 x =
        LocalizedModule.mk ((Q p).val * (Q q).val) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [show (e.hom.val.app (op ⊤) (PanelB.polarizationProduct T (A (Q p)) (A (Q q)))).1 x =
      (degreeSection D 2 (Q p)).1 x * (degreeSection D 2 (Q q)).1 x from
        Stacks.AlgebraicGeometry.TwistTensor.twistMultiplicationMap_tmul D 2 2 ⊤ _ _ x,
      Stacks.AlgebraicGeometry.ProjTwistSections.degreeSection_apply,
      Stacks.AlgebraicGeometry.ProjTwistSections.degreeSection_apply,
      LocalizedModule.mk_mul_mk,one_mul]
  change (e.hom.val.app (op ⊤) (PanelB.polarizationProduct T (A (Q 0)) (A (Q 2)))).1 x =
    (e.hom.val.app (op ⊤) (PanelB.polarizationProduct T (A (Q 1)) (A (Q 1)))).1 x
  rw [val,val]
  congr 1
  change MvPolynomial.X (R := k) (0 : Fin 2)^2 * MvPolynomial.X 1^2 =
    (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1)
  ring

private theorem binary_tensor_hom_preserves {S : Scheme.{u}} {M N : S.Modules}
    (φ : M ⟶ N) (a : Fin 3 → Γ(M,⊤))
    (rel : PanelB.polarizationProduct M (a 0) (a 2) = PanelB.polarizationProduct M (a 1) (a 1)) :
    PanelB.polarizationProduct N (φ.app ⊤ (a 0)) (φ.app ⊤ (a 2)) =
      PanelB.polarizationProduct N (φ.app ⊤ (a 1)) (φ.app ⊤ (a 1)) := by
  have law (x y : Γ(M,⊤)) :=
    Stacks.SheafOfModules.tensorSections_tensorMapAt S.sheaf.obj S.ringCatSheaf.property
      (op ⊤) M N M N φ φ x y
  exact (law _ _).symm.trans ((congrArg ((φ ⊗ₘ φ).val.app (op ⊤)) rel).trans (law _ _))

set_option maxHeartbeats 700000 in
/-- A map with h_*O_S=O_P¹ pulls the binary quadrics back to a basis of
H⁰(S,h*O(2)) with the same tensor relation. -/
theorem binaryQuadrics_of_connected_pencil {k : Type u} [Field k] {S : Scheme.{u}}
    (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) [IsIso h.c] :
    let T : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
    let M := (Scheme.Modules.pullback h).obj T
    ∃ b : Fin 3 → globalSectionsOverField k (h ≫ projToSpecCoeff k 1) M,
      LinearIndependent k b ∧ Submodule.span k (Set.range b) = ⊤ ∧
      PanelB.polarizationProduct M (b 0) (b 2) = PanelB.polarizationProduct M (b 1) (b 1) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let T : P.Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
  let M := (Scheme.Modules.pullback h).obj T
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 2
  let f := recognitionRestriction (projToSpecCoeff k 1) T h
  have bij : Function.Bijective f := Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c h T
  let b := binarySectionMap k ∘ binomialQuadrics k
  obtain ⟨ind,span,rel⟩ := binaryQuadrics_tensor_basis k
  refine ⟨f ∘ b,ind.map' f (LinearMap.ker_eq_bot.mpr bij.1),
    (binarySections_span_image f b span).trans (LinearMap.range_eq_top.mpr bij.2),?_⟩
  let tr := (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso h T T).hom.val.app (op ⊤)
  exact (PanelB.polarizationProduct_pullbackSectionTop h T (b 0) (b 2)).symm.trans
    ((congrArg (fun z => tr (pullbackSectionTop h (T ⊗ T) z)) rel).trans
      (PanelB.polarizationProduct_pullbackSectionTop h T (b 1) (b 1)))

set_option maxHeartbeats 900000 in
/-- Let B be an effective Cartier divisor. If G = h*O(2) ⊗ O(B) for a pencil
with h_*O_S=O_P¹, multiplication by its Cartier section identifies H⁰(h*O(2))
with the exact kernel of restriction of G to B. The resulting independent
triple satisfies the conic equation on S. -/
theorem cartier_connected_binary_pencil {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (triangle : h ≫ projToSpecCoeff k 1 = s) [IsIso h.c]
    (B : S.IdealSheafData) [IsEffectiveCartierDivisor B] (G : S.Modules)
    (twist : ((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 2) ⊗
      modulesInvertibleSheaf B : S.Modules) ≅ G) :
    ∃ b : Fin 3 → globalSectionsOverField k s G, LinearIndependent k b ∧
      Submodule.span k (Set.range b) = LinearMap.ker (recognitionRestriction s G B.subschemeι) ∧
      PanelB.polarizationProduct G (b 0) (b 2) = PanelB.polarizationProduct G (b 1) (b 1) := by
  subst s
  let p := h ≫ projToSpecCoeff k 1
  let T : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
  let M := (Scheme.Modules.pullback h).obj T
  let N := (M ⊗ modulesInvertibleSheaf B : S.Modules)
  let i := B.subschemeι
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 1)) T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 2
  letI : Stacks.Ample.IsInvertibleModule S M := isInvertible_pullbackObj h T
  let inc : M ⟶ N := (ρ_ M).inv ≫ M ◁ (modulesInvertibleSheaf B).unitHomEquiv.symm
      (Stacks.Divisors.canonicalSections B)
  let res : N ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj N) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app N
  obtain ⟨zero,seq⟩ : ∃ hz : inc ≫ res = 0, (ShortComplex.mk inc res hz).ShortExact :=
    Stacks.Divisors.isShortExactTwistSequence_canonicalSections B M
  let φ := inc ≫ twist.hom
  letI : Mono inc := seq.mono_f
  letI : Mono φ := inferInstanceAs (Mono (inc ≫ twist.hom))
  let Φ := (globalSectionsOverFieldMap k p φ).hom
  have inj : Function.Injective Φ := Stacks.SheafOfModules.injective_app_of_mono φ (op ⊤)
  have image : LinearMap.range Φ = LinearMap.ker (recognitionRestriction p G i) := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      have raw : pullbackSectionTop i N (inc.app ⊤ v) = 0 :=
        congrArg (fun u : M ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj N) =>
          u.val.app (op ⊤) v) zero
      change pullbackSectionTop i G (twist.hom.app ⊤ (inc.app ⊤ v)) = 0
      let m := ((Scheme.Modules.pullback i).map twist.hom).val.app (op ⊤)
      exact (pullbackSectionTop_naturality i twist.hom (inc.app ⊤ v)).symm.trans
        ((congrArg (fun x => m x) raw).trans m.hom.map_zero)
    · intro hy
      change pullbackSectionTop i G y = 0 at hy
      have pre : pullbackSectionTop i N (twist.inv.app ⊤ y) = 0 := by
        let m := ((Scheme.Modules.pullback i).map twist.inv).val.app (op ⊤)
        exact (pullbackSectionTop_naturality i twist.inv y).symm.trans
          ((congrArg (fun x => m x) hy).trans m.hom.map_zero)
      obtain ⟨v,hv⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ (twist.inv.app ⊤ y) pre
      exact ⟨v,(congrArg (twist.hom.app ⊤) hv).trans (Scheme.Modules.app_inv_app twist.symm ⊤ y)⟩
  obtain ⟨b,ind,span,rel⟩ := binaryQuadrics_of_connected_pencil h
  exact ⟨Φ ∘ b,ind.map' Φ (LinearMap.ker_eq_bot.mpr inj),
    (binarySections_span_image Φ b span).trans image, binary_tensor_hom_preserves φ b rel⟩

/-- The pencil criterion with the literal negative twist G(-B) = G ⊗ I_B
of the supplied polarization by the ideal sheaf of the Cartier divisor. -/
theorem cartier_negativeTwist_binary_pencil {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (triangle : h ≫ projToSpecCoeff k 1 = s) [IsIso h.c]
    (B : S.IdealSheafData) [IsEffectiveCartierDivisor B] (G : S.Modules)
    (minus : (G ⊗ Stacks.Divisors.negativeTwist B : S.Modules) ≅
      (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 2)) :
    ∃ b : Fin 3 → globalSectionsOverField k s G, LinearIndependent k b ∧
      Submodule.span k (Set.range b) = LinearMap.ker (recognitionRestriction s G B.subschemeι) ∧
      PanelB.polarizationProduct G (b 0) (b 2) = PanelB.polarizationProduct G (b 1) (b 1) := by
  let I : S.Modules := Stacks.Divisors.negativeTwist B
  let L : S.Modules := modulesInvertibleSheaf B
  let pair : (I ⊗ L : S.Modules) ≅ 𝟙_ S.Modules :=
    Stacks.SheafOfModules.tensorSheafBraiding S.sheaf.obj S.ringCatSheaf.property I L ≪≫
      Stacks.Divisors.invertibleSheafPairing B
  exact cartier_connected_binary_pencil s h triangle B G
    (whiskerRightIso minus.symm L ≪≫ α_ G I L ≪≫ whiskerLeftIso G pair ≪≫ ρ_ G)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra

@[instance_reducible] noncomputable local instance pencilExclusionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A connected pencil on an anticanonical member cannot realize its
polarization as the tensor product of the pulled-back binary quadratic
line and an effective Cartier divisor. The first member may be singular. -/
theorem anticanonicalMember_excludes_binaryPencil {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
    let D := zeroScheme X A (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj A
    ∀ (B : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor B]
      (h : D.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)),
      h ≫ projToSpecCoeff k 1 = D.subschemeι ≫ s → IsIso h.c →
      ¬ Nonempty (((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 2) ⊗
        modulesInvertibleSheaf B : D.subscheme.Modules) ≅ G) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp rho ind t nz => ?_
  let D := zeroScheme X A (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj A
  refine fun B cart h overK connected ⟨iso⟩ => ?_
  letI : IsEffectiveCartierDivisor B := cart
  letI : IsIso h.c := connected
  obtain ⟨b,indep,span,rel⟩ := cartier_connected_binary_pencil (D.subschemeι ≫ s)
    h overK B G iso
  exact anticanonicalMember_threeSectionKernel_no_conic s dim amp rho ind t nz B cart b indep span rel

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection twistTensorIsoTwist)
open Stacks.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pencilPowersMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

private theorem pencilTwistInv (k : Type u) [Field k] (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 1))
      (twistingSheaf (polyGrading k 1) n) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 1)
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) n

private noncomputable def pencilCoordinateForm (k : Type u) [Field k] (n : ℕ) :
    polyGrading k 1 n :=
  ⟨MvPolynomial.X 0 ^ n, MvPolynomial.isHomogeneous_X_pow 0 n⟩

/-- The zero scheme on S of the pullback of X₀ⁿ on the polynomial projective line.
This definition includes n=0, when the equation on the line is the unit section. -/
noncomputable def pencilCoordinateDivisor {k : Type u} [Field k] {S : Scheme.{u}}
    (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) (n : ℕ) : S.IdealSheafData := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let T : P.Modules := twistingSheaf (polyGrading k 1) (n : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P T := pencilTwistInv k n
  let M := (Scheme.Modules.pullback h).obj T
  letI : Stacks.Ample.IsInvertibleModule S M := isInvertible_pullbackObj h T
  exact zeroScheme S M (pullbackSectionTop h T (degreeSection (polyGrading k 1) n (pencilCoordinateForm k n)))

/-- If O on the projective line maps isomorphically to h_*O, then the pulled-back
coordinate power is nonzero over k. Its literal zero divisor on the integral source
is effective Cartier and represents the actual pullback of O(n). -/
theorem pencilCoordinateDivisor_cartier_and_line {k : Type u} [Field k] {S : Scheme.{u}}
    [IsIntegral S] (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) [IsIso h.c] (n : ℕ) :
    IsEffectiveCartierDivisor (pencilCoordinateDivisor h n) ∧
      Nonempty (modulesInvertibleSheaf (pencilCoordinateDivisor h n) ≅
        (Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (n : ℤ))) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let T : P.Modules := twistingSheaf (polyGrading k 1) (n : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P T := pencilTwistInv k n
  let M := (Scheme.Modules.pullback h).obj T
  letI : Stacks.Ample.IsInvertibleModule S M := isInvertible_pullbackObj h T
  let R := recognitionRestriction (projToSpecCoeff k 1) T h
  have bij : Function.Bijective R := Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c h T
  let e := degreeSection (polyGrading k 1) n (pencilCoordinateForm k n)
  have nz : e ≠ 0 := Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 1 n
    (pencilCoordinateForm k n) (pow_ne_zero n (MvPolynomial.X_ne_zero (R := k) (0 : Fin 2)))
  have pulled : R e ≠ 0 := fun z => nz (bij.1 (z.trans (map_zero R).symm))
  let t := Stacks.SheafOfModules.sectionsOfTop M (R e)
  have ev : t.eval (op ⊤) = R e := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have reg := isRegularSection_of_eval_top_ne_zero M t (ev.trans_ne pulled)
  let D := zeroScheme S M (t.eval (op ⊤))
  have actual : D = pencilCoordinateDivisor h n := congrArg (zeroScheme S M) ev
  have c : IsEffectiveCartierDivisor D := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S M t).2 reg
  have line : M ≅ modulesInvertibleSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection M t reg
  exact ⟨actual ▸ c, ⟨eqToIso (congrArg modulesInvertibleSheaf actual.symm) ≪≫ line.symm⟩⟩

/-- For g≥2 take the sum of the supplied Cartier divisor E and the original-field
coordinate divisor of h*X₀^(g−2). Its ideal is the displayed product, and tensoring
its associated invertible sheaf by h*O(2) gives the supplied polarization. -/
theorem pencilPower_binary_cartier {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S]
    (h : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) [IsIso h.c]
    (E : S.IdealSheafData) [IsEffectiveCartierDivisor E] (g : ℕ) (hg : 2 ≤ g)
    (G : S.Modules)
    (e : ((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (g : ℤ)) ⊗
      modulesInvertibleSheaf E : S.Modules) ≅ G) :
    let B := pencilCoordinateDivisor h (g-2) * E
    IsEffectiveCartierDivisor B ∧ Nonempty
      (((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) 2) ⊗
        modulesInvertibleSheaf B : S.Modules) ≅ G) := by
  intro B
  let n := g - 2
  let D := pencilCoordinateDivisor h n
  let T (z : ℤ) : (AlgebraicGeometry.Proj (polyGrading k 1)).Modules :=
    twistingSheaf (polyGrading k 1) z
  let M (z : ℤ) := (Scheme.Modules.pullback h).obj (T z)
  let Eline : S.Modules := modulesInvertibleSheaf E
  obtain ⟨cart, ⟨coord⟩⟩ := pencilCoordinateDivisor_cartier_and_line h n
  letI : IsEffectiveCartierDivisor D := cart
  have cB : IsEffectiveCartierDivisor B :=
    AlgebraicGeometry.isEffectiveCartierDivisor_mul D E cart inferInstance
  let added : modulesInvertibleSheaf B ≅ M n ⊗ Eline :=
    (Stacks.Divisors.invertibleSheafSumIso D E).symm ≪≫ whiskerRightIso coord Eline
  have degrees : (2 : ℤ) + (n : ℤ) = (g : ℤ) := by dsimp [n]; omega
  let compose : M 2 ⊗ M n ≅ M g :=
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso h (T 2) (T n)).symm ≪≫
      (Scheme.Modules.pullback h).mapIso (twistTensorIsoTwist (polyGrading k 1)
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 2) k) 2 (n : ℤ) (g : ℤ) degrees)
  exact ⟨cB, ⟨whiskerLeftIso (M 2) added ≪≫ (α_ (M 2) (M n) Eline).symm ≪≫
    whiskerRightIso compose Eline ≪≫ e⟩⟩

/-- No member of the primitive threefold anticanonical system has polarization
h*O(g) ⊗ O(E) for such an original-field pencil, effective Cartier E and g≥2.
The required integrality of the member follows from the threefold hypotheses. -/
theorem anticanonicalMember_excludes_pencilPower {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
    let D := zeroScheme X A (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj A
    ∀ (E : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor E]
      (h : D.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)),
      h ≫ projToSpecCoeff k 1 = D.subschemeι ≫ s → IsIso h.c →
      ∀ g : ℕ, 2 ≤ g →
      ¬ Nonempty (((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (g : ℤ)) ⊗
        modulesInvertibleSheaf E : D.subscheme.Modules) ≅ G) := by
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index t nz => ?_
  let D := zeroScheme X A (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj A
  refine fun E cart h triangle connected g hg ⟨e⟩ => ?_
  letI : IsEffectiveCartierDivisor E := cart
  letI : IsIso h.c := connected
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim A ample
    (indexOneAnticanonicalGenerator s dim ample rho index) t nz
  let B := pencilCoordinateDivisor h (g-2) * E
  obtain ⟨cartB, binary⟩ := pencilPower_binary_cartier h E g hg G e
  letI : IsEffectiveCartierDivisor B := cartB
  exact anticanonicalMember_excludes_binaryPencil s dim ample rho index t nz B h triangle connected binary

end FanoThreefolds.PanelE
end
