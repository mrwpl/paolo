import FanoThreefolds.NativeGenusBoundRatioDimension
import FanoThreefolds.NativeGenusBoundSubsystemMap
import FanoThreefolds.NativeGenusBoundEmbedding
import Mathlib.RingTheory.Nullstellensatz

/-! The selected conic factors through the full domain of the rational
map. The pencil test is carried out in the homogeneous prime of every
scheme point of the standard conic. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Module
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open GenericLine GenericConic Conic LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}} {m n : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V]

private theorem sum_eval {A : Type u} [CommRing A] (e : A →+* k) (a b : A) :
    e (a + b) = e a + e b ∧ e (-b) = -e b := ⟨e.map_add _ _,e.map_neg _⟩

private theorem plane_zero (t : Fin 3 → k)
    (hA : aeval t (planeA k).val = 0) (hB : aeval t (planeB k).val = 0)
    (hC : aeval t (planeC k).val = 0) : t = 0 := by
  have h := sum_eval (aeval t : MvPolynomial (Fin 3) k →ₐ[k] k).toRingHom (X 0) (X 1)
  have a : aeval t (X 0) + aeval t (X 1) = (0 : k) := h.1.symm.trans hA
  have b : -(aeval t (X 1)) = (0 : k) := h.2.symm.trans hC
  have c : aeval t (X 2) = (0 : k) := hB
  rw [aeval_X,aeval_X] at a
  rw [aeval_X,neg_eq_zero] at b
  rw [aeval_X] at c
  rw [b,add_zero] at a
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

private theorem plane_relation {A : Type u} [CommRing A] (e : A →+* k) (x y z : A)
    (h : e (y^2-x*z) = 0) : e y ^ 2 = e x * e z := by
  rwa [map_sub,map_pow,map_mul,sub_eq_zero] at h

private theorem row_eval {A : Type u} [CommRing A] (e : A →+* k) (a b c x y z : A) :
    e (a*x+(b*y+c*z)) = e a * e x + (e b * e y + e c * e z) := by
  rw [map_add,map_mul,map_add,map_mul,map_mul]

set_option maxHeartbeats 450000 in
private theorem no_common_root (x y z : Fin (m+1) → k) (L M : One k m)
    (good : Misses L M x y z) (t : Fin 3 → k)
    (onC : aeval t (markingConic k).val = 0)
    (left : aeval t (restrictForm (planeRows x y z) L).val = 0)
    (right : aeval t (restrictForm (planeRows x y z) M).val = 0) : t = 0 := by
  let e : MvPolynomial (Fin 3) k →ₐ[k] k := aeval t
  let a := e (planeA k).val
  let b := e (planeB k).val
  let c := e (planeC k).val
  have eq : b^2 = a*c :=
    plane_relation e.toRingHom (planeA k).val (planeB k).val (planeC k).val
      ((congrArg e (standard_eq k)).trans onC)
  let r (i : Fin (m+1)) := a*x i + (b*y i + c*z i)
  have coords (i) : e (planeRows x y z i).val = r i := by
    rw [planeRows_val]
    exact row_eval e.toRingHom (planeA k).val (planeB k).val (planeC k).val
      (C (x i)) (C (y i)) (C (z i)) |>.trans (by
        change a*aeval t (C (x i)) + (b*aeval t (C (y i)) + c*aeval t (C (z i))) = _
        simp only [aeval_C,Algebra.algebraMap_self_apply,r])
  have van (P : One k m) (hit : e (restrictForm (planeRows x y z) P).val = 0)
      (w : Fin (m+1) → k) (u : k) (nz : u ≠ 0) (val : ∀ i, r i = u * w i) :
      aeval w P.val = 0 := by
    change e (aeval (fun i => (planeRows x y z i).val) P.val) = 0 at hit
    rw [comp_aeval_apply,funext coords,funext val] at hit
    have zero : u ^ (1 : ℕ) * aeval w P.val = 0 :=
      (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
        (algebraMap k k) w u P.property).symm.trans hit
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ nz)
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [ha,zero_mul] at eq
      exact eq_zero_of_pow_eq_zero eq
    by_cases hc : c = 0
    · exact plane_zero t ha hb hc
    have val (i) : r i = c * z i := by simp [r,ha,hb]
    exact (good.1 (van L left z c hc val) (van M right z c hc val)).elim
  let u := b / a
  have e₁ : a*u = b := mul_div_cancel₀ b ha
  have e₂ : a*u^2 = c := by
    apply mul_left_cancel₀ ha
    calc
      a*(a*u^2) = (a*u)^2 := by ring
      _ = a*c := by rw [e₁,eq]
  have val (i) : r i = a * atPoint x y z u i := by
    unfold r atPoint
    rw [mul_add,mul_add,← mul_assoc a u,← mul_assoc a (u^2),e₁,e₂,add_assoc]
  exact (good.2 u (van L left _ a ha val) (van M right _ a ha val)).elim

variable [IsAlgClosed k] [CharZero k]

private theorem pencil_prime (x y z : Fin (m+1) → k) (L M : One k m)
    (good : Misses L M x y z) (p : (standard k).subscheme)
    (left : (restrictForm (planeRows x y z) L).val ∈ ((standard k).subschemeι p).asHomogeneousIdeal)
    (right : (restrictForm (planeRows x y z) M).val ∈ ((standard k).subschemeι p).asHomogeneousIdeal) :
    False := by
  let a := (standard k).subschemeι p
  let Q := a.asHomogeneousIdeal.toIdeal
  letI : Q.IsPrime := a.isPrime
  have onC : (markingConic k).val ∈ Q := mem_imagePrime_of_equation (standard k).subschemeι
    2 (markingConic k) (standard k).ker_subschemeι.ge p
  apply a.not_irrelevant_le
  apply (Stacks.AlgebraicGeometry.ProjPolyChart.irrelevant_le_span_X k 2).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change X i ∈ Q
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) Q]
  intro t ht
  have zero : t = 0 := no_common_root x y z L M good t (ht _ onC) (ht _ left) (ht _ right)
  exact (aeval_X t i).trans (congrFun zero i)

set_option maxHeartbeats 500000 in
private theorem in_domain
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (e : cutTwist j 1 ≅ H)
    (w : Fin (m+1) → Γ(H,⊤)) (i l : Fin (m+1)) (L M : One k n)
    (first : e.hom.app ⊤ (restrictForms j 1 L) = w i)
    (second : e.hom.app ⊤ (restrictForms j 1 M) = w l)
    (x y z : Fin (n+1) → k) (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (f : (standard k).subscheme ⟶ Y)
    (fac : f ≫ j = (standard k).subschemeι ≫ embedding (planeRows x y z) span)
    (good : Misses L M x y z) :
    Set.range f ⊆ Set.range (systemDomain H w).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨p,rfl⟩
  by_contra bad
  have vanish (a : Fin (m+1)) (P : One k n)
      (value : e.hom.app ⊤ (restrictForms j 1 P) = w a) :
      (restrictForm (planeRows x y z) P).val ∈ ((standard k).subschemeι p).asHomogeneousIdeal := by
    have hp : P.val ∈ (j (f p)).asHomogeneousIdeal := by
      by_contra out
      have hit := (nonvanishing_restrictForms_iff j 1 P (f p)).mpr out
      have live : f p ∈ nonvanishingOpen Y H (w a) := by
        rw [← value]
        exact (Stacks.Ample.nonvanishingLocus_congr e (restrictForms j 1 P)).symm.subset hit
      exact bad (Opens.mem_iSup.mpr ⟨a,live⟩)
    rw [← Scheme.Hom.comp_apply,fac] at hp
    exact hp
  exact pencil_prime x y z L M good p (vanish i L first) (vanish l M second)

set_option maxHeartbeats 650000 in
/-- A conic with its actual hyperplane bundle in the domain of an
arbitrary primitive subsystem of dimension at least two. -/
theorem conic_in_domain (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (R : V →ₗ[k] globalSectionsOverField k s (sheafDual (canonicalBundle s)))
    (inj : Function.Injective R) (b : Basis (Fin (m+1)) k V) (rank : 2 ≤ finrank k V) :
    let H := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let U := systemDomain H (fun i => R (b i))
    ∃ f : (standard k).subscheme ⟶ U.toScheme,
      f ≫ U.ι ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2 ∧
      Nonempty ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback U.ι).obj H) ≅
        cutTwist (standard k).subschemeι 1) := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  let w : Fin (m+1) → Γ(H,⊤) := fun i => R (b i)
  let U := systemDomain H w
  obtain ⟨j,hj,comp⟩ := embedded_at_volume s dy n v
  letI := hj
  obtain ⟨e⟩ := comp.2.1
  obtain ⟨F,mono,lin⟩ := lift_subsystem j s comp e R inj
  rw [finrank_eq_card_basis b,Fintype.card_fin] at rank
  let i : Fin (m+1) := 0
  let l : Fin (m+1) := ⟨1,rank⟩
  have il : i ≠ l := by simp [i,l]
  have nz : F (b i) ≠ 0 := (map_ne_zero_iff F mono).mpr (b.ne_zero i)
  have off : F (b l) ∉ Submodule.span k {F (b i)} := by
    intro mem
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
    have eq : a • b i = b l := mono ((map_smul F a (b i)).trans ha)
    apply b.linearIndependent.notMem_span l
    rw [← eq]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i,il,rfl⟩)
  let a : Fin (n+7) := 0
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  obtain ⟨_,x,y,z,span,c,_,_,_,_,_,_,good,_,fac,_⟩ :=
    avoiding_conic s dy v large j comp a (F (b i)) (F (b l)) nz off 1 one_ne_zero
  have inside : Set.range c ⊆ Set.range U.ι :=
    in_domain j H e w i l (F (b i)) (F (b l)) (lin _) (lin _) x y z span c fac good
  let f := IsOpenImmersion.lift U.ι c inside
  have eq : f ≫ U.ι = c := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨overk,⟨pol⟩⟩ := plane_polarization j s comp.1 (planeRows x y z) span c fac
  exact ⟨f,by rw [← Category.assoc,eq,overk],
    ⟨(Scheme.Modules.pullbackComp f U.ι).app H ≪≫ (Scheme.Modules.pullbackCongr eq).app H ≪≫
      (Scheme.Modules.pullback c).mapIso e.symm ≪≫ pol⟩⟩

end FanoThreefolds.PanelE.GenusBound.Ratio
