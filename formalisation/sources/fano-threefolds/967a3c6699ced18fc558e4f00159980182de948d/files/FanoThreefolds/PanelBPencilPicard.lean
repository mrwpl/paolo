import FanoThreefolds.PanelBRestartBoundSmoothSection
import FanoThreefolds.QuadricsRegularCurve
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import FanoThreefolds.PanelBSingleBoundaryPicard
import FanoThreefolds.CubicPicardAmbient
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.AffineReconstruction
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import FanoThreefolds.GenerationMembers
import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
import FanoThreefolds.PanelBPencilChart
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Intersection
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  FanoThreefolds.PanelB.recognitionFixedMonoidal

/-- Compare the sum of the defining ideals on the original scheme to the
second cut on the first, with the closed immersions into the original scheme. -/
theorem pencilBase_nestedIso {X : Scheme.{u}} (I J : X.IdealSheafData)
    (C : I.subscheme.IdealSheafData) (cut : C = J.comap I.subschemeι) :
    ∃ e : (I ⊔ J).subscheme ≅ C.subscheme,
      e.hom ≫ C.subschemeι ≫ I.subschemeι = (I ⊔ J).subschemeι := by
  let f := C.subschemeι ≫ I.subschemeι
  let j := (I ⊔ J).subschemeι
  have image : f.ker = I ⊔ J := by
    change (C.subschemeι ≫ I.subschemeι).ker = I ⊔ J
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,cut,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion,Scheme.IdealSheafData.ker_subschemeι,sup_comm J I]
  have eq : f.ker = j.ker := image.trans (Scheme.IdealSheafData.ker_subschemeι _).symm
  let e := IsClosedImmersion.lift f j eq.le
  letI : IsIso e := IsClosedImmersion.isIso_lift f j eq
  exact ⟨asIso e, IsClosedImmersion.lift_fac f j eq.le⟩

private theorem pencilBase_connected {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p]
    (rank : Module.finrank k (cohomologyOverField k p (SheafOfModules.unit Y.ringCatSheaf) 0) = 1) :
    ConnectedSpace Y := by
  letI : Algebra k Γ(Y,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  have hG : Module.finrank k Γ(Y,⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k p).symm.trans rank
  letI := isIso_globalSections_of_finrank_eq_one p hG
  exact connectedSpace_of_isIso_globalSections k p

private theorem pencilBase_point {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] [Nonempty Y] :
    ∃ σ : Spec (.of k) ⟶ Y, σ ≫ p = 𝟙 _ := by
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨y, -, hy⟩ := (isClosed_univ (X := Y)).exists_closed_singleton Set.univ_nonempty
  exact ⟨pointOfClosedPoint p y hy, pointOfClosedPoint_comp p y hy⟩

/-- A smooth reference member and a second member of the same original linear
system have a single smooth integral base curve with an original-field point.
The base is the scheme defined by the sum of the actual two zero-scheme ideals. -/
theorem primitive_smooth_reference_pencil_base {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (large : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H) :
    ∃ a b : Γ(H,⊤), a ≠ 0 ∧ b ≠ 0 ∧
      let D := zeroScheme X H a
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj H
      let B := D ⊔ zeroScheme X H b
      Smooth (i ≫ s) ∧ IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 ∧
      pullbackGlobalSections i H a = 0 ∧ pullbackGlobalSections i H b ≠ 0 ∧
      IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property
        (Stacks.Divisors.sectionsOfTop G (pullbackGlobalSections i H b)) ∧
      Smooth (B.subschemeι ≫ s) ∧ IsIntegral B.subscheme ∧ topologicalKrullDim B.subscheme = 1 ∧
      pullbackGlobalSections B.subschemeι H a = 0 ∧ pullbackGlobalSections B.subschemeι H b = 0 ∧
      ∃ σ : Spec (.of k) ⟶ B.subscheme, σ ≫ (B.subschemeι ≫ s) = 𝟙 _ := by
  classical
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  obtain ⟨t,nt,rt,sd,idim,dd⟩ := primitive_smooth_hyperplane s hd H ample sq gen large
  let a := t.eval (op ⊤)
  let D := zeroScheme X H a
  let i := D.subschemeι
  let p := i ≫ s
  let G := (Scheme.Modules.pullback i).obj H
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : Smooth p := sd
  letI : IsIntegral D.subscheme := idim
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let n := (selfIntersectionNumber k s (𝟙 X) 3 hd.le H).toNat + 1
  let T := twistingSheaf (polyGrading k n) 1
  obtain ⟨j,hj,hjs,⟨e⟩,_⟩ := primitive_completeEmbedding_of_three_le s hd H ample sq gen large
  letI : IsClosedImmersion j := hj
  letI : IsClosedImmersion (i ≫ j) := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ j))
  let pol : (Scheme.Modules.pullback (i ≫ j)).obj T ≅ G :=
    (Scheme.Modules.pullbackComp i j).symm.app T ≪≫ (Scheme.Modules.pullback i).mapIso e
  obtain ⟨w,nw,sw⟩ := smooth_section_of_polarized_closedImmersion p G (i ≫ j)
    (by rw [Category.assoc,hjs]) pol
  obtain ⟨b,hb⟩ := (restriction_to_regular_member s H t rt (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H ample sq 1 (by decide))).1 w
  have nb : b ≠ 0 := fun h =>
    nw (hb.symm.trans ((congrArg (pullbackGlobalSections i H) h).trans (map_zero _)))
  let z := Stacks.Divisors.sectionsOfTop G (pullbackGlobalSections i H b)
  have ev : z.eval (op ⊤) = pullbackGlobalSections i H b := Stacks.Divisors.sectionsOfTop_eval_top G _
  have nz : pullbackGlobalSections i H b ≠ 0 := hb.trans_ne nw
  have rz := isRegularSection_of_eval_top_ne_zero G z (ev.trans_ne nz)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let q := C.subschemeι ≫ p
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  letI : Smooth q := by
    change Smooth ((zeroScheme D.subscheme G (z.eval (op ⊤))).subschemeι ≫ p)
    rw [ev,hb]
    exact sw
  obtain ⟨dimC,hunit,_,_⟩ := quadricsRegularSectionCurve s hd H ample sq t rt z rz
  letI : ConnectedSpace C.subscheme := pencilBase_connected q hunit
  letI : IsIntegral C.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth q
  let J := zeroScheme X H b
  let B := D ⊔ J
  have cut : C = J.comap D.subschemeι :=
    (congrArg (zeroScheme D.subscheme G) ev).trans (Stacks.Divisors.zeroScheme_pullback i H b)
  obtain ⟨iso,triangle⟩ := pencilBase_nestedIso D J C cut
  let pB := B.subschemeι ≫ s
  have structureTriangle : iso.hom ≫ q = pB := by
    simpa only [q,p,i,pB,Category.assoc] using
      congrArg (fun f : B.subscheme ⟶ X => f ≫ s) triangle
  letI : IsProper pB := inferInstanceAs (IsProper (B.subschemeι ≫ s))
  letI : IsIntegral B.subscheme := IsIntegral.of_isIso iso.inv
  have smB : Smooth pB := by rw [← structureTriangle]; infer_instance
  have dimB : topologicalKrullDim B.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ iso.hom.homeomorph.isHomeomorph).trans dimC
  have vanish (v : Γ(H,⊤)) (I : X.IdealSheafData) (h : zeroScheme X H v ≤ I) :
      pullbackGlobalSections I.subschemeι H v = 0 :=
    (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H v I.subschemeι).2
      ⟨Scheme.IdealSheafData.inclusion h,Scheme.IdealSheafData.inclusion_subschemeι h⟩
  exact ⟨a,b,nt,nb,sd,idim,dd,vanish a D le_rfl,nz,rz,smB,inferInstance,dimB,
    vanish a B le_sup_left,vanish b B le_sup_right,pencilBase_point pB⟩

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry TopologicalSpace

universe u
namespace FanoThreefolds.PanelB

private theorem weil_supported_on_pair {X : Scheme.{u}} (P Q : PrimeDivisor X)
    (D : WeilDivisor X) (outside : ∀ W, W ≠ P → W ≠ Q → D.val W = 0) :
    ∃ n m : ℤ, D = n • P.toWeilDivisor + m • Q.toWeilDivisor := by
  by_cases same : P = Q
  · subst Q
    refine ⟨D.val P,0,?_⟩
    simpa using eq_zsmul_toWeilDivisor_of_forall_eq_zero D (fun W h => outside W h h)
  · refine ⟨D.val P,D.val Q,Subtype.ext (funext fun W => ?_)⟩
    change D.val W = D.val P * P.toWeilDivisor.val W + D.val Q * Q.toWeilDivisor.val W
    by_cases p : W = P
    · subst W
      simp [PrimeDivisor.toWeilDivisor_val_of_ne same]
    · by_cases q : W = Q
      · subst W
        simp [PrimeDivisor.toWeilDivisor_val_of_ne p]
      · simp [outside W p q,PrimeDivisor.toWeilDivisor_val_of_ne p,PrimeDivisor.toWeilDivisor_val_of_ne q]

/-- Two integral Cartier boundary components generate Picard when the Picard group
of their common open complement is trivial. The coefficients are integers. -/
theorem picard_generated_by_two_boundaries {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (E F : X.IdealSheafData) [IsIntegral E.subscheme] [IsIntegral F.subscheme]
    [e : Stacks.Divisors.IsEffectiveCartierDivisor E] [f : Stacks.Divisors.IsEffectiveCartierDivisor F]
    (hU : Subsingleton (Scheme.Opens.toScheme (E.support.compl ⊓ F.support.compl)).picardGroup)
    (c : X.picardGroup) :
    ∃ n m : ℤ, c = n • Stacks.Divisors.picardClass E + m • Stacks.Divisors.picardClass F := by
  classical
  let U : X.Opens := E.support.compl ⊓ F.support.compl
  obtain ⟨L,hL,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    hL.toAlgebraicGeometry _ _ _
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  obtain ⟨t,ht⟩ := exists_isStalkBasis_of_subsingleton_picardGroup L U hU
  have η : genericPoint X ∈ U := ⟨genericPoint_mem_compl_support E e, genericPoint_mem_compl_support F f⟩
  have reg := isRegularMeromorphicSection_of_isStalkBasis_genericPoint L t η (ht _ η)
  let D := weilDivisorOfMeromorphicSection X L _ reg
  let P := PrimeDivisor.ofEffectiveCartier E e
  let Q := PrimeDivisor.ofEffectiveCartier F f
  obtain ⟨n,m,h⟩ := weil_supported_on_pair P Q D (fun W p q =>
    @orderOfVanishingMeromorphic_eq_zero_of_isStalkBasis X _ _ L _
      (isQuasicoherent_of_isInvertible (show X.Modules from L)) U t ht η reg W
      (show W.genericPoint ∈ U from
        ⟨genericPoint_mem_compl_support_of_ne e W p,genericPoint_mem_compl_support_of_ne f W q⟩))
  let C := picardToWeilDivisorClassGroup X
  let π := QuotientAddGroup.mk' (principalWeilDivisors X)
  have ch (B : X.IdealSheafData) [IsIntegral B.subscheme] [b : Stacks.Divisors.IsEffectiveCartierDivisor B] :
      C (Stacks.Divisors.picardClass B) = π (PrimeDivisor.ofEffectiveCartier B b).toWeilDivisor := by
    letI : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
        (Stacks.Divisors.modulesInvertibleSheaf B) := Stacks.Divisors.isTensorInvertible_invertibleSheaf B
    exact (weilDivisorClassOfPicardClass_picardClass X (Stacks.Divisors.modulesInvertibleSheaf B)).trans
      (weilDivisorClassOfInvertibleSheaf_eq_toWeilDivisor B)
  have val : C (X.picardClass L hL) = π D :=
    (weilDivisorClassOfPicardClass_picardClass X L).trans (weilDivisorClassOfInvertibleSheaf_eq X L _ reg)
  refine ⟨n,m,picardToWeilDivisorClassGroup_injective X ?_⟩
  change C (X.picardClass L hL) = C (n • _ + m • _)
  rw [val,h]
  calc
    π (n • P.toWeilDivisor + m • Q.toWeilDivisor) =
        n • π P.toWeilDivisor + m • π Q.toWeilDivisor := by simp only [map_add,map_zsmul]
    _ = n • C (Stacks.Divisors.picardClass E) + m • C (Stacks.Divisors.picardClass F) := by
      rw [ch E,ch F]
    _ = C (n • Stacks.Divisors.picardClass E + m • Stacks.Divisors.picardClass F) :=
      (congrArg₂ (· + ·) (map_zsmul C n (Stacks.Divisors.picardClass E)).symm
        (map_zsmul C m (Stacks.Divisors.picardClass F)).symm).trans
        (map_add C (n • Stacks.Divisors.picardClass E) (m • Stacks.Divisors.picardClass F)).symm

/-- If the entire boundary has class H=L+R, Picard is generated by H and L.
This form retains the marked component on the generic surface of a pencil. -/
theorem picard_generated_by_member_and_component {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (E F : X.IdealSheafData) [IsIntegral E.subscheme] [IsIntegral F.subscheme]
    [Stacks.Divisors.IsEffectiveCartierDivisor E] [Stacks.Divisors.IsEffectiveCartierDivisor F]
    (uPic : Subsingleton (Scheme.Opens.toScheme (E.support.compl ⊓ F.support.compl)).picardGroup)
    (H : X.picardGroup) (member : H = Stacks.Divisors.picardClass E + Stacks.Divisors.picardClass F)
    (c : X.picardGroup) : ∃ a b : ℤ, c = a • H + b • Stacks.Divisors.picardClass E := by
  obtain ⟨n,m,h⟩ := picard_generated_by_two_boundaries E F uPic c
  refine ⟨m,n-m,?_⟩
  let x : X.picardGroup := n • Stacks.Divisors.picardClass E
  let y : X.picardGroup := m • Stacks.Divisors.picardClass E
  let z : X.picardGroup := m • Stacks.Divisors.picardClass F
  rw [h,member,zsmul_add,sub_zsmul]
  change x + z = (y + z) + (x - y)
  calc
    x + z = ((x - y) + y) + z :=
      congrArg (fun w : X.picardGroup => w + z) (sub_add_cancel x y).symm
    _ = (x - y) + (y + z) := add_assoc _ _ _
    _ = (y + z) + (x - y) := add_comm _ _

end FanoThreefolds.PanelB
end

section
open CategoryTheory AlgebraicGeometry
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClassHom)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

/-- If the smooth ambient Picard group is generated by the class of the
hyperplane divisor, its actual open complement has trivial Picard group. -/
theorem picard_subsingleton_generator_complement
    {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    [IsNoetherian X] (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (Stacks.Divisors.picardClass D))) :
    Subsingleton (ofScheme (Scheme.Opens.toScheme (X := X) D.support.compl)) := by
  let U : X.Opens := D.support.compl
  let f := schemePullbackClassHom U.ι
  have unitIdeal : D.comap U.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    ext x
    exact iff_false_intro x.2
  letI : Stacks.Divisors.IsPullbackDefined U.ι D :=
    (congrArg Stacks.Divisors.IsEffectiveCartierDivisor unitIdeal).mpr inferInstance
  have zero : f (Stacks.Divisors.picardClass D) = 0 :=
    (Stacks.Divisors.schemePullbackClass_picardClass U.ι D).trans
      ((Stacks.Divisors.picardClass_congr unitIdeal).trans Stacks.Divisors.picardClass_top)
  have surj := surjective_open_picard_of_factorial_complement U (fun x _ => by
    letI := isRegularLocalRing_stalk_of_smooth_over_field s x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _)
  have allzero (b : ofScheme U.toScheme) : b = 0 := by
    obtain ⟨a,ha⟩ := surj b
    obtain ⟨n,hn⟩ := gen a
    change n • Stacks.Divisors.picardClass D = a at hn
    exact ha.symm.trans ((congrArg f hn.symm).trans
      ((map_zsmul f n _).trans (by rw [zero,smul_zero])))
  exact ⟨fun a b => (allzero a).trans (allzero b).symm⟩

/-- Affine reconstruction transfers a geometrically trivial Picard group to
the ordinary algebraic Picard group of invertible modules. -/
theorem ringPic_subsingleton_of_spec (R : CommRingCat.{u})
    [Subsingleton (Spec R).picardGroup] : Subsingleton (CommRing.Pic R) := by
  apply CommRing.Pic.subsingleton_iff.mpr
  intro M _ _ inv
  let N := ModuleCat.of R M
  have hL := isInvertible_tilde R N
  obtain ⟨e⟩ := ((Spec R).picardClass_eq_zero_iff (tilde N) hL).1 (Subsingleton.elim _ _)
  let a : N ≅ ModuleCat.of R R := (tilde.functor R).preimageIso (e ≪≫ tildeSelf.symm)
  exact Module.Free.of_equiv a.symm.toLinearEquiv

/-- The coordinate ring of every affine presentation of this hyperplane
complement is factorial. The proof applies to any such smooth ambient scheme. -/
theorem factorial_generator_complement {k : Type u} [Field k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s] [IsNoetherian X]
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (Stacks.Divisors.picardClass D)))
    (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R] (e : Spec R ≅ (Scheme.Opens.toScheme (X := X) D.support.compl)) :
    UniqueFactorizationMonoid R := by
  let U : X.Opens := D.support.compl
  haveI := picard_subsingleton_generator_complement s D gen
  let p := schemePullbackClassHom e.inv
  have inj : Function.Injective p := by
    intro a b eqn
    have h := congrArg (schemePullbackClass e.hom) eqn
    change schemePullbackClass e.hom (schemePullbackClass e.inv a) =
      schemePullbackClass e.hom (schemePullbackClass e.inv b) at h
    simpa only [Stacks.Picard.schemePullbackClass_comp, e.hom_inv_id, Stacks.Picard.schemePullbackClass_id] using h
  letI : Subsingleton (Spec R).picardGroup := inj.subsingleton
  letI := ringPic_subsingleton_of_spec R
  apply UniqueFactorizationMonoid.of_localization_maximal_of_pic_subsingleton
  intro P hm
  let x : PrimeSpectrum R := ⟨P,hm.isPrime⟩
  let q := e.hom ≫ U.ι ≫ s
  letI : Smooth q := by dsimp [q]; infer_instance
  letI := isRegularLocalRing_stalk_of_smooth_over_field q x
  exact (StructureSheaf.stalkIso R x).toRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid
    (IsRegularLocalRing.uniqueFactorizationMonoid ((Spec R).presheaf.stalk x))

end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Stacks.Divisors
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

attribute [local instance] recognitionDivisorInvertible

set_option maxHeartbeats 800000

/-- Every nonzero section of the actual ample Picard generator gives the
factorial affine complement required by the marked pencil. -/
theorem markedPencil_generator_complement {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] [IsNoetherian X] [IsIntegral X]
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H] (t : Γ(H,⊤)) (nt : t ≠ 0)
    (amp : Scheme.Modules.IsAmple X H)
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH))) :
    let D := AlgebraicGeometry.zeroScheme X H t
    ∃ d : IsEffectiveCartierDivisor D, @picardClass X D d = X.picardClass H invH ∧
      IsAffine (nonvanishingOpen X H t).toScheme ∧
      UniqueFactorizationMonoid Γ((nonvanishingOpen X H t).toScheme,⊤) := by
  let D := AlgebraicGeometry.zeroScheme X H t
  let U : X.Opens := D.support.compl
  let w := sectionsOfTop H t
  have ev : w.eval (op ⊤) = t := sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H w (ev.trans_ne nt)
  letI d : IsEffectiveCartierDivisor D := by
    change IsEffectiveCartierDivisor (AlgebraicGeometry.zeroScheme X H t)
    rw [← ev]
    exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H w).2 reg
  have cl : picardClass D = X.picardClass H invH := (X.picardClass_eq_iff _ _ _ _).2
    ⟨((invertibleSheafIsoZeroSchemeOfIsRegularSection H w reg) ≪≫
      eqToIso (congrArg (fun z => modulesInvertibleSheaf (AlgebraicGeometry.zeroScheme X H z)) ev)).symm⟩
  have eqU : U = nonvanishingOpen X H t := by
    ext x
    change x ∉ (AlgebraicGeometry.zeroScheme X H t).supportSet ↔ x ∈ Stacks.Ample.nonvanishingLocus H t
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H t x).symm
  have aff : IsAffine (nonvanishingOpen X H t).toScheme :=
    Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple H
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 amp)
      (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) t
  letI : IsAffine U.toScheme := eqU.symm ▸ aff
  letI : Nonempty U.toScheme := ⟨⟨genericPoint X,fun mem =>
    notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor D d
      (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
      (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mpr mem)⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsNoetherianRing Γ(U.toScheme,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top U.toScheme⟩
  have genD : Function.Surjective (zmultiplesHom X.picardGroup (picardClass D)) := by
    rw [cl]; exact gen
  letI : IsDomain (Scheme.Γ.obj (op U.toScheme)) := inferInstanceAs (IsDomain Γ(U.toScheme,⊤))
  letI : IsNoetherianRing (Scheme.Γ.obj (op U.toScheme)) :=
    inferInstanceAs (IsNoetherianRing Γ(U.toScheme,⊤))
  have fac := factorial_generator_complement f D genD (Scheme.Γ.obj (op U.toScheme)) U.toScheme.isoSpec.symm
  exact ⟨d,cl,aff,eqU ▸ fac⟩

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Stacks.Divisors
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelB.DegreeBound
noncomputable section

attribute [local instance] recognitionDivisorInvertible

set_option maxHeartbeats 800000

theorem distinct_cartier_curves_union {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (E F : Y.IdealSheafData) [IsIntegral E.subscheme] [IsIntegral F.subscheme]
    [e : IsEffectiveCartierDivisor E] [f : IsEffectiveCartierDivisor F] (ne : E ≠ F) :
    E * F = E ⊓ F := by
  apply mul_eq_inf_of_comap_isEffectiveCartierDivisor E F e f
  apply isPullbackDefined_of_isReduced F.subschemeι E e
  intro ξ hξ
  rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hξ
  subst ξ
  have d : PrimeDivisor.ofEffectiveCartier F f ≠ PrimeDivisor.ofEffectiveCartier E e :=
    fun h => ne (congrArg AlgebraicGeometry.PrimeDivisor.idealSheaf h).symm
  exact fun mem => genericPoint_mem_compl_support_of_ne e (PrimeDivisor.ofEffectiveCartier F f) d
    (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp mem)

/-- For an actual pencil whose base is the reduced pair of integral curves A and B, the
generic member has Picard group generated by the original hyperplane and the marked A.
The full boundary ideal is their Cartier product, including at intersections. -/
theorem markedPencil_generic_picard {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [IsNoetherian X] [IsIntegral X]
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (s t : Γ(H,⊤)) (nt : t ≠ 0) (amp : Scheme.Modules.IsAmple X H)
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (A B : X.IdealSheafData) [IsIntegral A.subscheme] [IsIntegral B.subscheme]
    (dA : topologicalKrullDim A.subscheme = 1) (dB : topologicalKrullDim B.subscheme = 1) (ne : A ≠ B)
    (base : AlgebraicGeometry.zeroScheme X H s ⊔ AlgebraicGeometry.zeroScheme X H t = Scheme.IdealSheafData.vanishingIdeal (A.support ⊔ B.support))
    {Y : Scheme.{u}} (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme)
    (q : Y ⟶ Spec (AffineSpace (ULift.{u} Unit) (Spec (.of k))).functionField)
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f)
      ((AffineSpace (ULift.{u} Unit) (Spec (.of k))).fromSpecStalk (genericPoint _)))
    [Smooth q] [IsIntegral Y] (dimY : topologicalKrullDim Y = 2) :
    let r := markedPencilToOriginal H s t g
    let E := A.comap r
    let F := B.comap r
    ∃ (e : IsEffectiveCartierDivisor E) (v : IsEffectiveCartierDivisor F),
      IsIntegral E.subscheme ∧ IsIntegral F.subscheme ∧ E ≠ F ∧
      (AlgebraicGeometry.zeroScheme X H t).comap r = E * F ∧
      ∀ x : Y.picardGroup, ∃ n m : ℤ,
        x = n • Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH) + m • @picardClass Y E e := by
  let P := AffineSpace (ULift.{u} Unit) (Spec (.of k))
  let h := P.fromSpecStalk (genericPoint P)
  let r := markedPencilToOriginal H s t g
  let E := A.comap r
  let F := B.comap r
  let C := Scheme.IdealSheafData.vanishingIdeal (A.support ⊔ B.support)
  let D := AlgebraicGeometry.zeroScheme X H t
  let M := D.comap r
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  have Aeq := A.eq_vanishingIdeal_of_isReduced_subscheme A.support rfl
  have Beq := B.eq_vanishingIdeal_of_isReduced_subscheme B.support rfl
  have ab : AlgebraicGeometry.zeroScheme X H s ⊔ D = A ⊓ B := by
    rw [base,Scheme.IdealSheafData.vanishingIdeal_sup,← Aeq,← Beq]
  have a : AlgebraicGeometry.zeroScheme X H s ⊔ D ≤ A := ab.le.trans inf_le_left
  have b : AlgebraicGeometry.zeroScheme X H s ⊔ D ≤ B := ab.le.trans inf_le_right
  obtain ⟨ie,_,e⟩ := markedPencil_integral_component f H s t h g q sq dimY A dA a
  obtain ⟨iv,_,v⟩ := markedPencil_integral_component f H s t h g q sq dimY B dB b
  letI : IsIntegral E.subscheme := ie
  letI : IsIntegral F.subscheme := iv
  letI : IsEffectiveCartierDivisor E := e
  letI : IsEffectiveCartierDivisor F := v
  have backE := (markedPencil_reduced_base f H s t h g q sq A a).2
  have backF := (markedPencil_reduced_base f H s t h g q sq B b).2
  have neq : E ≠ F := fun eqn => ne (backE.symm.trans ((congrArg (fun V : Y.IdealSheafData => V.map r) eqn).trans backF))
  have member : M = C.comap r := (markedPencil_boundary_ideal H s t g).trans
    (congrArg (fun J : X.IdealSheafData => J.comap r) base)
  letI : IsReduced C.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  letI : IsReduced M.subscheme := member.symm ▸ (markedPencil_reduced_base f H s t h g q sq C base.le).1
  have supportC : C.support = A.support ⊔ B.support :=
    Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have supports : M.support = E.support ⊔ F.support := by
    change M.support = (A.comap r).support ⊔ (B.comap r).support
    rw [member,Scheme.IdealSheafData.support_comap, supportC,
      Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap]
    rfl
  have mprod : M = E * F := by
    rw [distinct_cartier_curves_union E F neq,M.eq_vanishingIdeal_of_isReduced_subscheme _ supports,
      Scheme.IdealSheafData.vanishingIdeal_sup,
      ← E.eq_vanishingIdeal_of_isReduced_subscheme E.support rfl,
      ← F.eq_vanishingIdeal_of_isReduced_subscheme F.support rfl]
  obtain ⟨cart,cls,aff,uf⟩ := markedPencil_generator_complement f H t nt amp gen
  letI : IsEffectiveCartierDivisor D := cart
  letI : IsPullbackDefined r D := by
    change IsEffectiveCartierDivisor M
    rw [mprod]
    infer_instance
  have memberClass : Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH) = picardClass E + picardClass F := by
    rw [← cls]
    exact (schemePullbackClass_picardClass r D).trans ((picardClass_congr mprod).trans (picardClass_mul E F))
  let G : Y.Opens := E.support.compl ⊓ F.support.compl
  have openD : nonvanishingOpen X H t = D.support.compl := by
    ext x
    change x ∈ Stacks.Ample.nonvanishingLocus H t ↔ x ∉ (AlgebraicGeometry.zeroScheme X H t).supportSet
    exact mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H t x
  have openG : r ⁻¹ᵁ nonvanishingOpen X H t = G := by
    have compl : (E.support ⊔ F.support).compl = G := by
      ext y
      change (¬ (y ∈ E.support ∨ y ∈ F.support)) ↔ (y ∉ E.support ∧ y ∉ F.support)
      exact not_or
    rw [openD,← compl,← supports]
    change r ⁻¹ᵁ D.support.compl = (D.comap r).support.compl
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  obtain ⟨ag,fg⟩ := markedPencil_factorial_chart f H s t aff uf g q sq
  letI : IsAffine G.toScheme := openG ▸ ag
  letI : UniqueFactorizationMonoid Γ(G.toScheme,⊤) := openG ▸ fg
  letI : Nonempty G.toScheme := ⟨⟨genericPoint Y,genericPoint_mem_compl_support E e,genericPoint_mem_compl_support F v⟩⟩
  letI : IsIntegral G.toScheme := isIntegral_of_isOpenImmersion G.ι
  letI : GCDMonoid Γ(G.toScheme,⊤) := UniqueFactorizationMonoid.toGCDMonoid _
  have trivialPic : Subsingleton G.toScheme.picardGroup := by
    apply Scheme.subsingleton_picardGroup
    intro L line
    letI := line
    exact Stacks.PicardUFD.isTrivial_of_isInvertible_of_isAffine G.toScheme L
  exact ⟨e,v,ie,iv,neq,mprod,picard_generated_by_member_and_component E F trivialPic _ memberClass⟩

end
end FanoThreefolds.PanelB.DegreeBound
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Divisors
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelB.DegreeBound

attribute [local instance] recognitionDivisorInvertible

set_option maxHeartbeats 800000

/-- An original-field point of the common zero curve gives a rational point point_over the
parameter field on the generic pencil surface. The constant section uses both equations. -/
theorem pencil_point_from_base {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (s t : Γ(H,⊤)) (C : X.IdealSheafData) (base : AlgebraicGeometry.zeroScheme X H s ⊔ AlgebraicGeometry.zeroScheme X H t ≤ C)
    (σ : Spec (.of k) ⟶ C.subscheme) (point_over : σ ≫ (C.subschemeι ≫ f) = 𝟙 _)
    (h : Spec (.of K) ⟶ AffineSpace (ULift.{u} Unit) (Spec (.of k)))
    (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme) (q : Y ⟶ Spec (.of K))
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      AffineSpace.map (ULift.{u} Unit) f) h) :
    ∃ y : Spec (.of K) ⟶ Y, y ≫ q = 𝟙 _ := by
  let z := h ≫ (AffineSpace (ULift.{u} Unit) (Spec (.of k)) ↘ Spec (.of k))
  obtain ⟨_, _, pb⟩ := markedPencil_constant_member f H s t C base h g q sq
  have triangle : (z ≫ σ) ≫ (C.subschemeι ≫ f) = (𝟙 _) ≫ z := by
    rw [Category.assoc, point_over, Category.comp_id, Category.id_comp]
  obtain ⟨v, _, hv⟩ := pb.exists_lift (z ≫ σ) (𝟙 _) triangle
  exact ⟨v ≫ _, (Category.assoc _ _ _).trans hv⟩

/-- A single integral base curve generates the Picard group of the generic pencil
surface by the restriction of the supplied polarization. -/
theorem integral_base_pencil_picard {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [IsNoetherian X] [IsIntegral X]
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (s t : Γ(H,⊤)) (nt : t ≠ 0) (amp : Scheme.Modules.IsAmple X H)
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (C : X.IdealSheafData) (base : AlgebraicGeometry.zeroScheme X H s ⊔ AlgebraicGeometry.zeroScheme X H t = C)
    [IsIntegral C.subscheme] (dimC : topologicalKrullDim C.subscheme = 1)
    {Y : Scheme.{u}} (g : Y ⟶ (DelPezzo.affinePencilIncidence H s t).subscheme)
    (q : Y ⟶ Spec (AffineSpace (ULift.{u} Unit) (Spec (.of k))).functionField)
    (sq : IsPullback g q ((DelPezzo.affinePencilIncidence H s t).subschemeι ≫
      AffineSpace.map (ULift.{u} Unit) f)
      ((AffineSpace (ULift.{u} Unit) (Spec (.of k))).fromSpecStalk (genericPoint _)))
    [Smooth q] [IsIntegral Y] (dimY : topologicalKrullDim Y = 2) :
    Function.Surjective (zmultiplesHom Y.picardGroup
      (Stacks.Picard.schemePullbackClassHom (markedPencilToOriginal H s t g) (X.picardClass H invH))) := by
  let P := AffineSpace (ULift.{u} Unit) (Spec (.of k))
  let h := P.fromSpecStalk (genericPoint P)
  let r := markedPencilToOriginal H s t g
  let D := AlgebraicGeometry.zeroScheme X H t
  let E := C.comap r
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  obtain ⟨ie,_,cart⟩ := markedPencil_integral_component f H s t h g q sq dimY C dimC base.le
  letI : IsIntegral E.subscheme := ie
  letI : IsEffectiveCartierDivisor E := cart
  have member : D.comap r = E :=
    (markedPencil_boundary_ideal H s t g).trans (congrArg (fun V : X.IdealSheafData => V.comap r) base)
  obtain ⟨d,cls,aff,uf⟩ := markedPencil_generator_complement f H t nt amp gen
  letI : IsEffectiveCartierDivisor D := d
  letI : IsPullbackDefined r D := by
    change IsEffectiveCartierDivisor (D.comap r)
    rw [member]
    exact cart
  have eqClass : Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH) = picardClass E := by
    rw [← cls]
    exact (schemePullbackClass_picardClass r D).trans (picardClass_congr member)
  have openD : nonvanishingOpen X H t = D.support.compl := by
    ext x
    change x ∈ Stacks.Ample.nonvanishingLocus H t ↔ x ∉ (AlgebraicGeometry.zeroScheme X H t).supportSet
    exact mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H t x
  have overE : r ⁻¹ᵁ nonvanishingOpen X H t = E.support.compl := by
    rw [openD, ← member, Scheme.IdealSheafData.support_comap]
    rfl
  obtain ⟨affineOpen,factorial⟩ := markedPencil_factorial_chart f H s t aff uf g q sq
  letI : Nonempty (Scheme.Opens.toScheme E.support.compl) := ⟨⟨genericPoint Y,genericPoint_mem_compl_support E cart⟩⟩
  letI : IsIntegral (Scheme.Opens.toScheme E.support.compl) := isIntegral_of_isOpenImmersion (Scheme.Opens.ι E.support.compl)
  change Function.Surjective (zmultiplesHom _ (Stacks.Picard.schemePullbackClassHom r (X.picardClass H invH)))
  rw [eqClass]
  exact picard_generated_of_affine_factorial_complement E (overE ▸ affineOpen) inferInstance (overE ▸ factorial)

end FanoThreefolds.PanelB.DegreeBound
end

