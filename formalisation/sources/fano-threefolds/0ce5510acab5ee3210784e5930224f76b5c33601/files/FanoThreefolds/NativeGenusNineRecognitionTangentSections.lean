import FanoThreefolds.NativeGenusNineRecognitionTangentBlocks
import FanoThreefolds.NativeGenusNineRecognitionJetData
import FanoThreefolds.NativeGenusNineRecognitionSystemMaps
import FanoThreefolds.NativeGenusNineRecognitionOffPlane

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance tangentReadingTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

open Leading

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff


abbrev PForms (k : Type u) [Field k] := One k 10

def Coordinates (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsIntegral Y] : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
    (φ : MvPolynomial (Fin 11) k →ₐ[k] R)
    (z : PForms k) (b l : Six (PForms k)) (w : PForms k),
    (∀ d (F : polyGrading k 10 d), φ F.val = 0 ↔
      F.val ∈ (i (genericPoint Y)).asHomogeneousIdeal) ∧
    Witnesses k z b l w ∧
    φ z.val ≠ 0 ∧ Graph (φ z.val) (fun t => φ (b t).val) (fun t => φ (l t).val) (φ w.val)

set_option maxHeartbeats 490000 in
theorem coordinates_from_sections [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) (pol : cutTwist i 1 ≅ H)
    (step : ∀ (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
      (C : globalSectionsOverField k s H →ₗ[k] R)
      (E : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R),
      Function.Injective C → (∀ x y, E (productMap s H x y) = C x * C y) →
      ∃ (z : globalSectionsOverField k s H) (b l : Six (globalSectionsOverField k s H))
        (w : globalSectionsOverField k s H),
        Witnesses k z b l w ∧ Graph (C z) (C ∘ b) (C ∘ l) (C w)) :
    Coordinates i := by
  obtain ⟨G,applyG⟩ := forms_equiv s i ci H pol
  have inj : Function.Injective (pol.hom.app ⊤) :=
    fun _ _ e => Scheme.Modules.hom_app_injective pol (op ⊤) e
  obtain ⟨R,rc,rd,ra,φ,C,E,ic,_,prod,forms,ker⟩ := system_values s i ci.1 H pol.hom inj
  have read (x) : φ (G x).val = C x :=
    (forms (G x)).symm.trans (congrArg C (applyG x))
  obtain ⟨z,b,l,w,h,graph⟩ := step R C E ic prod
  refine ⟨R,rc,rd,ra,φ,G z,G ∘ b,G ∘ l,G w,ker,h.map G,?_,?_⟩
  · exact fun hzero => (map_ne_zero_iff C ic).mpr h.nz ((read z).symm.trans hzero)
  · rw [read,read,show (fun t => φ ((G ∘ b) t).val) = C ∘ b from funext fun t => read (b t),
      show (fun t => φ ((G ∘ l) t).val) = C ∘ l from funext fun t => read (l t)]
    exact graph

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
/-- Recover all fourteen forms in the original embedding, using the two
successive fixed factors and the actual three equations of the tangent image. -/
theorem tangent_coordinates [IsAlgClosed k] [CharZero k]
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [inv : Stacks.Ample.IsInvertibleModule Y H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple Y H)
    (gen : Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H inv)))
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) (ipol : cutTwist i 1 ≅ H)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsProper j]
    (cj : CompletePolarization (f ≫ s) j)
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (e : M ⊗ divisorSheaf E ≅ N)
    (n : N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H)
    (pol : cutTwist j 1 ≅ M)
    (ι : Plane k ⟶ X) [IsClosedImmersion ι]
    (tri : ι ≫ f ≫ s = projToSpecCoeff k 2) (jd : ι.ker = E)
    (ep : (Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback f).obj H) ≅ twist k 0)
    {em : (Scheme.Modules.pullback ι).obj M ≅ twist k 2}
    {en : (Scheme.Modules.pullback ι).obj N ≅ twist k 1}
    {rm : globalSectionsOverField k (f ≫ s) M →ₗ[k] PlaneForms k 2}
    {rn : globalSectionsOverField k (f ≫ s) N →ₗ[k] PlaneForms k 1}
    (hm : Reads (f ≫ s) ι M 2 em rm) (hn : Reads (f ≫ s) ι N 1 en rn)
    (onto : Function.Surjective rm)
    (kn : ∀ x, rn x = 0 ↔ recognitionRestriction (f ≫ s) N ι x = 0)
    (Q : Vec (Quad k)) (ind : LinearIndependent k Q) (avoid : Slice.AvoidsPlanes Q)
    (ker : (⨆ t, equationIdeal (Q t)) = j.ker) :
    Coordinates i := by
  let q := f ≫ s
  let I : globalSectionsOverField k q M →ₗ[k] globalSectionsOverField k q N :=
    (globalSectionsOverFieldMap k q (fixedResidualMultiply M E ≫ e.hom)).hom
  have app (x) : I x = (fixedResidualMultiply M E ≫ e.hom).app ⊤ x := rfl
  have ii : Function.Injective I := (divide_cartier M N E e).1
  obtain ⟨R,rc,rd,ra,φ,A,B,J,K,T,F,ia,ib,ij,_,_,prod,_,_,read,ej,ev,prime⟩ :=
    ProjectionData.system_maps s f H j cj E M N e n pol I app
  let r := rm.comp F.symm.toLinearMap
  let U := J.comp (I.comp F.symm.toLinearMap)
  have sur : Function.Surjective r := onto.comp F.symm.surjective
  have iu : Function.Injective U := ij.comp (ii.comp F.symm.injective)
  have val (x : Seven k) : A (U x) = φ x.val :=
    (read (F.symm x)).trans (congrArg (fun a : Seven k => φ a.val) (F.apply_symm_apply x))
  have van (t) : φ (Q t).val = 0 := by
    have inc : equationIdeal (Q t) ≤ j.ker := (le_iSup (fun a => equationIdeal (Q a)) t).trans_eq ker
    exact (prime 2 (Q t)).mpr (mem_imagePrime_of_equation j 2 (Q t) inc (genericPoint X))
  obtain ⟨jets⟩ := jet_data s f H E M N e n ι tri jd ep hm hn kn A B ib prod I J app ej F
  apply coordinates_from_sections s H i ci ipol
  intro D dc dd da C G ic mul
  suffices blocks : ∃ (z : globalSectionsOverField k s H) (b l : Six (globalSectionsOverField k s H))
      (w : globalSectionsOverField k s H),
      Witnesses k z b l w ∧ Graph (A z) (A ∘ b) (A ∘ l) (A w) by
    obtain ⟨z,b,l,w,h,graph⟩ := blocks
    exact ⟨z,b,l,w,h,Sym.Graph.transfer (productMap s H) A B ib prod C G mul
      ((map_ne_zero_iff C ic).mpr h.nz) graph⟩
  refine tangent_blocks (productMap s H) A B ia ib prod U iu r sur (I.comp F.symm.toLinearMap) J ij jets φ val Q ind avoid van ?_
  intro a π hz nz cut
  obtain ⟨y,live⟩ := subsystem_point s f H j M N pol E e n I J app ej F ev ι jd em rm hm a π nz Q ker cut
  exact divisor_reading s dim H anti ample gen i ci ipol a U iu π hz nz y live

end FanoThreefolds.PanelE.GenusNineRecognition
