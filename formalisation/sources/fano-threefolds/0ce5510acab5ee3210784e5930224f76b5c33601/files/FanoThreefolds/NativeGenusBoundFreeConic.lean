import FanoThreefolds.NativeGenusBoundConicBundle
import FanoThreefolds.NativeGenusBoundConicJets
import FanoThreefolds.NativeGenusBoundNormalGerm
import FanoThreefolds.NativeGenusBoundVariationChart

/-! Selection of a smooth plane conic with trivial conormal bundle in
the actual complete anticanonical embedding. The proof uses two
independent motions at an original-field mark. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_integral markingConic_smooth)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine GenericNormal Projection LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n m : ℕ} {Y T : Scheme.{u}}

private theorem mark_open [IsIntegral T] (U : T.Opens) (σ : Γ(T,U) →+* k) :
    genericPoint T ∈ U := by
  by_contra miss
  have eq : U = ⊥ := le_bot_iff.mp fun x hx =>
    (miss ((genericPoint_specializes x).mem_open U.isOpen hx)).elim
  letI : Subsingleton Γ(T,U) :=
    CommRingCat.subsingleton_of_isTerminal (T.sheaf.isTerminalOfEqEmpty eq)
  exact zero_ne_one ((map_zero σ).symm.trans
    ((congrArg σ (Subsingleton.elim 0 1)).trans (map_one σ)))

set_option maxHeartbeats 600000 in
private theorem regular_motion [IsIntegral Y] [IsIntegral T]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (a : Fin (n+1)) (f : T ⟶ Y) [IsClosedImmersion f]
    (L : Fin m → One k n) (ker : f.ker = hyperplaneSystem j L)
    (h : f (genericPoint T) ∈ subschemeChart j a)
    (σ : chart (f ≫ j) a →+* k) (x : Fin (n+1) → k) (M : Fin (n+1) → One k n) :
    letI := chartAlgebra j a
    ∀ (ρ : chart j a →ₐ[k] k) (α : chart j a →ₐ[k] Inf k),
    (∀ t, σ ((f.app (subschemeChart j a)).hom t) = ρ t) →
    (∀ i, ρ (coordRatio j a i) = x i) → (∀ t, (α t).fst = ρ t) →
    (∀ i, aeval x (M i).val = (α (coordRatio j a i)).snd) →
    (∀ G ∈ equations j, normalized (f ≫ j) a (variation M G) = 0) →
    ∃ (D : GenericNormal f) (v : chart j a → chart (f ≫ j) a), D.Regular ∧
      (∀ t, σ (v t) = (α t).snd) ∧ ∀ t,
      D.δ (Y.presheaf.germ (subschemeChart j a) (f (genericPoint T)) h t) =
        T.presheaf.germ (f ⁻¹ᵁ subschemeChart j a) (genericPoint T) h (v t) := by
  letI := chartAlgebra j a
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,h⟩⟩
  intro ρ α square acts res motion along
  obtain ⟨φ,base,read,linear⟩ :=
    lifted_chart j a f M x σ ρ α square acts res motion along
  obtain ⟨D,vals⟩ := germ_motion f (subschemeChart j a) h (isAffineOpen_subschemeChart j a) φ base
  refine ⟨D,(fun t => (φ t).snd),?_,read,vals⟩
  let V (i : Fin m) : One k n := ⟨variation M (L i).val,variation_homogeneous M (L i).property⟩
  apply normal_regular j a f L V ker D h
  intro i
  have zero : normalized (f ≫ j) a (L i).val = 0 := generator_zero j a f L ker i
  exact (vals (normalized j a (L i).val)).trans
    (congrArg (T.presheaf.germ (f ⁻¹ᵁ subschemeChart j a) (genericPoint T) h).hom
      (linear (L i) zero))

section FixedConic
variable [CharZero k] [IsIntegral Y]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (a : Fin (n+1)) (x y z : Fin (n+1) → k)
    (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (f : (standard k).subscheme ⟶ Y) [IsClosedImmersion f]
    (fac : f ≫ j = (standard k).subschemeι ≫ embedding (planeRows x y z) span)

include fac

private theorem along_conic [IsIntegral (standard k).subscheme]
    (h : f (genericPoint (standard k).subscheme) ∈ subschemeChart j a)
    (M : Fin (n+1) → One k n)
    (kill : ∀ G ∈ equations j, aeval (binary x y z) (variation M G) = 0) :
    ∀ G ∈ equations j, normalized (f ≫ j) a (variation M G) = 0 := by
  letI : Nonempty (subschemeChart (f ≫ j) a) := ⟨⟨_,h⟩⟩
  rintro _ ⟨d,H,rfl,le⟩
  let F : polyGrading k n d := ⟨variation M H.val,variation_homogeneous M H.property⟩
  have eq := standard_image_vanishing x y z span F (kill H.val (equation_mem j H le))
  rw [← fac] at eq
  exact (QuadricNet.equationIdeal_le_iff_chart (f ≫ j) a F).mp eq

set_option maxHeartbeats 700000 in
theorem independent_normals (s : Y ⟶ Spec (.of k)) [Smooth s] (dy : topologicalKrullDim Y = 3)
    (L : Fin m → One k n) (ker : f.ker = hyperplaneSystem j L) :
    letI := chartAlgebra j a
    letI : IsIntegral (standard k).subscheme := markingConic_integral k
    ∀ ρ : chart j a →ₐ[k] k, (∀ i, ρ (coordRatio j a i) = x i) →
      Moves (equations j) (coordRatio j a) ρ y z →
      ∃ A B : bundle f ⟶ functions (standard k).subscheme, IndependentPair (bundle f) A B := by
  letI := chartAlgebra j a
  let T := (standard k).subscheme
  letI : IsIntegral T := markingConic_integral k
  let q := (standard k).subschemeι ≫ projToSpecCoeff k 2
  letI : Smooth q := markingConic_smooth k
  intro ρ acts move
  have onC := mark_on_conic j a x y z span f fac L ker ρ acts
  obtain ⟨σ,w,α,square,van,res,read⟩ := local_directions s dy q (standard_dim k) f
    (subschemeChart j a) (isAffineOpen_subschemeChart j a) ρ onC
  have h : f (genericPoint T) ∈ subschemeChart j a :=
    mark_open (f ⁻¹ᵁ subschemeChart j a) σ
  choose M motion kill using fun i => moving_substitution (equations j) (coordRatio j a)
    x y z span ρ acts move (α i) (res i)
  choose D v reg spec vals using fun i => regular_motion j a f L ker h σ x (M i)
    ρ (α i) square acts (res i) (motion i) (along_conic j a x y z span f fac h (M i) (kill i))
  refine ⟨_,_,independent_at_mark f (subschemeChart j a) h σ w van D reg
    (fun i l => v i (w l)) (fun i l => vals i (w l)) ?_⟩
  exact fun i l => (spec i (w l)).trans (read i l)

end FixedConic

/-- A fixed smooth rational conic in the original threefold. The plane
embedding and the actual linear generators of its ideal are retained
for the projection from the conic. -/
def FreePlaneConic (s : Y ⟶ Spec (.of k))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) : Prop :=
  ∃ (f : (standard k).subscheme ⟶ Y) (hf : IsClosedImmersion f),
    letI : IsClosedImmersion f := hf
    f ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2 ∧
    Nonempty ((Scheme.Modules.pullback f).obj (PanelG.RegularCut.cutTwist j 1) ≅
      PanelG.RegularCut.cutTwist (standard k).subschemeι 1) ∧
    Nonempty (bundle f ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme) ∧
    (∃ (b : Fin (n+1) → One k 2) (span : Submodule.span k (Set.range b) = ⊤),
      f ≫ j = (standard k).subschemeι ≫ embedding b span) ∧
    ∃ (r : ℕ) (L : Fin r → One k n), LinearIndependent k L ∧ f.ker = hyperplaneSystem j L

set_option maxHeartbeats 700000 in
theorem free_plane_conic [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) : FreePlaneConic s j := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  let a : Fin (n+7) := 0
  letI := chartAlgebra j a
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  obtain ⟨ρ,x,y,z,span,f,_,acts,_,move,hf,fac,r,L,ind,ker⟩ :=
    moving_plane s dim v large j comp a
  letI : IsClosedImmersion f := hf
  obtain ⟨A,B,independent⟩ := independent_normals j a x y z span f fac s dim L ker ρ acts move
  obtain ⟨overk,pol⟩ := plane_polarization j s comp.1 _ span f fac
  exact ⟨f,hf,overk,pol,trivial_conormal s dim j comp _ span f fac A B independent,
    ⟨_,span,fac⟩,r,L,ind,ker⟩

theorem exists_free_conic [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n) :
    ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6)),
      IsClosedImmersion j ∧ CompletePolarization s j ∧ FreePlaneConic s j := by
  obtain ⟨j,hj,comp⟩ := embedded_at_volume s dim n v
  exact ⟨j,hj,comp,free_plane_conic s dim v large j comp⟩

end FanoThreefolds.PanelE.GenusBound.Conic
