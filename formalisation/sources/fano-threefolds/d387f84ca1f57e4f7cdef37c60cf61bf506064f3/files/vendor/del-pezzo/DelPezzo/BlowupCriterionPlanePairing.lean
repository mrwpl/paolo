import DelPezzo.MinimalDelPezzoPicardPlane
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

universe u
namespace DelPezzo

/-- The Picard intersection of the degree-m and degree-n twists on the
polynomial projective plane equals m n. Saturation makes the generator's
square a unit, and ampleness selects its positive sign. -/
theorem planeTwistPicardForm (k : Type u) [Field k]
    (hd : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 2)) ≤ 2) (m n : ℤ) :
    surfacePicardForm (projToSpecCoeff k 2) hd (Stacks.PicardUFD.twistPicardHom k 2 m)
      (Stacks.PicardUFD.twistPicardHom k 2 n) = m * n := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let s := projToSpecCoeff k 2
  let T := Stacks.PicardUFD.twistPicardHom k 2
  let e := Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)
  let B := surfacePicardForm s hd
  let H := T 1
  let t := B H H
  have scale (j : ℤ) : T j = j • H := by
    simpa only [H, smul_eq_mul, mul_one] using map_zsmul T j (1 : ℤ)
  have form (i j : ℤ) : B (T i) (T j) = i*j*t := by
    rw [scale i, scale j, map_zsmul B, AddMonoidHom.zsmul_apply, map_zsmul (B H)]
    change i * (j * t) = i * j * t
    ring
  have divisible (M : Stacks.Picard.ofScheme P) : t ∣ B H M := by
    obtain ⟨j, hj⟩ := e.surjective M
    change T j = M at hj
    refine ⟨j, ?_⟩
    rw [← hj]
    calc
      B H (T j) = j * t := by simpa only [one_mul] using form 1 j
      _ = t * j := mul_comm j t
  obtain ⟨N, hN⟩ := hasSaturatedPicardIntersection_projectivePlane k hd t H divisible
  obtain ⟨j, hj⟩ := e.surjective N
  change T j = N at hj
  have eq : T 1 = T (t * j) := calc
    T 1 = t • N := hN
    _ = t • T j := congrArg (fun L => t • L) hj.symm
    _ = T (t * j) := (map_zsmul T t j).symm
  have dividesOne : t ∣ 1 := ⟨j, e.injective eq⟩
  let L : P.Modules := twistingSheaf (polyGrading k 2) (1 : ℤ)
  letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 2 1
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule k 2 1
  have ample : Scheme.Modules.IsAmple P L := Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple P L
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 2)
  have dimP : topologicalKrullDim P = 2 := by
    simpa [P] using Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 3) (by decide)
  letI := invertible_pair (X := P) L L
  have pos := AlgebraicGeometry.intersectionNumber_pos k s (𝟙 P) 2 dimP ![L,L]
    (fun i => by fin_cases i <;> exact ample)
  have positive : 0 < t := by
    rw [show t = surfacePair s hd L L from surfacePicardForm_picardClass s hd L L]
    exact pos
  have le := Int.le_of_dvd (by decide : (0 : ℤ) < 1) dividesOne
  have one : t = 1 := by omega
  simpa only [one, mul_one] using form m n

/-- The formula for the actual invertible sheaves O(m) and O(n), in the
project's integer-valued geometric pairing. -/
theorem planeTwistPair (k : Type u) [Field k]
    (hd : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 2)) ≤ 2) (m n : ℤ) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2
        (twistingSheaf (polyGrading k 2) m) := Stacks.PicardUFD.isInvertible_twistingSheaf k 2 m
    letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2
        (twistingSheaf (polyGrading k 2) n) := Stacks.PicardUFD.isInvertible_twistingSheaf k 2 n
    surfacePair (projToSpecCoeff k 2) hd (twistingSheaf (polyGrading k 2) m)
      (twistingSheaf (polyGrading k 2) n) = m*n := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let L := twistingSheaf (polyGrading k 2) m
  let M := twistingSheaf (polyGrading k 2) n
  letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 L :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 2 m
  letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 M :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 2 n
  exact (surfacePicardForm_picardClass (projToSpecCoeff k 2) hd L M).symm.trans
    (planeTwistPicardForm k hd m n)

end DelPezzo
