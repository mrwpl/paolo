import FanoThreefolds.NativeGenusBoundLocalSeparation
import FanoThreefolds.NativeGenusBoundSmallProjection
import FanoThreefolds.NativeGenusBoundBirationalCube
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.Topology.Dimension.DimensionLEOne

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

/-- A proper birational model with smooth source over the ground field
has regular target stalks over its finite fibres if the target is normal. -/
theorem regular_of_finite_fibre [IsIntegral X] [IsIntegral Z] [IsNormal Z]
    (q : X ⟶ Spec (.of k)) [Smooth q] (r : Z ⟶ Spec (.of k))
    (g : X ⟶ Z) [IsProper g] (bir : IsBirational g) (tr : g ≫ r = q)
    (z : Z) (fin : (g ⁻¹' {z}).Finite) :
    IsRegularLocalRing (Z.presheaf.stalk z) := by
  obtain ⟨U,hz,hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton g z fin
  let V := g ⁻¹ᵁ U
  let h := g ∣_ U
  letI : Nonempty U.toScheme := ⟨⟨z,hz⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have bh : IsBirational h := birational_morphismRestrict g bir U
  letI : IsFinite h := hfin
  letI : IsIntegral V.toScheme := integral_of_reduced_birational_to_integral h bh
  letI : IsIso h := isIso_of_isIntegralHom_of_isBirational_of_isNormal h bh
  have eq : h ≫ U.ι ≫ r = V.ι ≫ q := by
    rw [← Category.assoc,show h ≫ U.ι = V.ι ≫ g from morphismRestrict_ι g U,Category.assoc,tr]
  letI : Smooth (h ≫ U.ι ≫ r) := eq.symm ▸ inferInstanceAs (Smooth (V.ι ≫ q))
  letI : Smooth (U.ι ≫ r) :=
    (MorphismProperty.cancel_left_of_respectsIso @Smooth h (U.ι ≫ r)).mp inferInstance
  let w : U.toScheme := ⟨z,hz⟩
  letI : IsRegularLocalRing (U.toScheme.presheaf.stalk w) :=
    (((isRegular_tfae U.toScheme).out 1 2 rfl rfl).mp (isRegular_of_smooth_over_field (U.ι ≫ r))).2 w
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso w).commRingCatIsoToRingEquiv

private theorem closed_in_finite_set [JacobsonSpace X] {Z : Set X}
    (closed : IsClosed Z) (fin : Z.Finite) (x : X) (hx : x ∈ Z) : IsClosed ({x} : Set X) := by
  classical
  letI : Fintype Z := fin.fintype
  letI : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  letI : DiscreteTopology Z := JacobsonSpace.discreteTopology (Set.toFinite _)
  let z : Z := ⟨x,hx⟩
  simpa only [Set.image_singleton] using
    closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete ({z} : Set Z))

private theorem dense_iso [IsIntegral X] [IsIntegral Z] (f : X ⟶ Z) [IsProper f]
    (bir : IsBirational f) : ∃ o : Z.Opens, Dense (o : Set Z) ∧ IsIso (f ∣_ o) := by
  letI : Finite (irreducibleComponents X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  letI : Finite (irreducibleComponents Z) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  exact exists_dense_open_isIso_morphismRestrict_of_isBirational f bir
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)

set_option maxHeartbeats 800000 in
/-- The actual anticanonical map separates every original length-two test
whose support contains a point in a finite set-theoretic fibre. -/
theorem separates_finite_fibre [IsAlgClosed k] [CharZero k]
    (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q] [Smooth q]
    (d : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle q)) {n m : ℕ}
    (vol : selfIntersectionNumber k q (𝟙 X) 3 d.le A = 2 * (n : ℤ))
    (rank : n + 3 ≤ Module.finrank k (globalSectionsOverField k q A))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1))) [IsProper j] (more : 3 < m+1)
    (tr : j ≫ projToSpecCoeff k (m+1) = q) (pol : PanelG.RegularCut.cutTwist j 1 ≅ A)
    (complete : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+1)) 1)))
    (bir : IsBirational j.toImage) (small : SmallFactorization q j)
    {T : Scheme.{u}} (a : T ⟶ X) [IsClosedImmersion a]
    (length : IsZeroDimensionalOfDegree (a ≫ q) 2) (t : T) (fin : (j ⁻¹' {j (a t)}).Finite) :
    Function.Surjective (pullbackSectionTop a A) := by
  obtain ⟨Z,ν,g,vz,norm,dz,finite,bν,prop,bg,fac,comp,overk,_⟩ := small
  let r := ν ≫ j.imageι ≫ projToSpecCoeff k (m+1)
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  letI : LocallyOfFiniteType r := vz.toIsVariety.toLocallyOfFiniteType
  letI := norm
  letI := finite
  letI := prop
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI : IsDominant ν := bν.isDominant
  letI : IsDominant j.toImage := bir.isDominant
  letI : IsProper j.toImage := Stacks.Chow.isProper_toImage j
  letI : X.Over (Spec (.of k)) := ⟨q⟩
  letI : IsProjectiveVariety k (X ↘ Spec (.of k)) := vx
  letI : Smooth (X ↘ Spec (.of k)) := inferInstanceAs (Smooth q)
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨o,dense,iso⟩ := dense_iso j.toImage bir
  have tri : (j.toImage ≫ j.imageι) ≫ projToSpecCoeff k (m+1) = q := by rwa [j.toImage_imageι]
  have inj : Function.Injective (pullbackSectionTop (j.toImage ≫ j.imageι)
      (twistingSheaf (polyGrading k (m+1)) 1)) := by rwa [j.toImage_imageι]
  have pol' : PanelG.RegularCut.cutTwist (j.toImage ≫ j.imageι) 1 ≅ A :=
    (Scheme.Modules.pullbackCongr j.toImage_imageι).app _ ≪≫ pol
  have cl : IsClosed ({j (a t)} : Set (AlgebraicGeometry.Proj (polyGrading k (m+1)))) := by
    have ht := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero length.1 t
    simpa only [Set.image_singleton] using j.isClosedMap _ (a.isClosedMap _ ht)
  have image_eq (x : X) : j.imageι (j.toImage x) = j x := by
    have eq := congrArg (fun h : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1)) => h x)
      j.toImage_imageι
    exact eq
  have points (x : X) (hx : j.toImage x = j.toImage (a t)) : IsClosed ({x} : Set X) := by
    apply closed_in_finite_set (cl.preimage j.continuous) fin x
    exact (image_eq x).symm.trans ((congrArg (fun y => j.imageι y) hx).trans (image_eq (a t)))
  have reg (z : Z) (hz : ν z = j.toImage (a t)) : IsRegularLocalRing (Z.presheaf.stalk z) := by
    apply regular_of_finite_fibre q r g bg overk z
    apply fin.subset
    intro x hx
    have val : j.toImage x = j.toImage (a t) :=
      (congrArg (fun h : X ⟶ j.image => h x) fac).symm.trans
        ((congrArg (fun w => ν w) (show g x = z from hx)).trans hz)
    exact (image_eq x).symm.trans ((congrArg (fun y => j.imageι y) val).trans (image_eq (a t)))
  exact local_separation (k := k) (X := X) (Y := j.image) (Z := Z) (l := n) (m := m)
    d A anti vol rank j.toImage j.imageι inj ν
    ((degree_one_iff_isBirational ν).mpr bν) dz more o dense iso tri pol' a length t points reg

end FanoThreefolds.PanelE.GenusBound.Point
