import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.PanelETarget
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.UniversalForms
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusFour

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

def RegularPair {k : Type u} [Field k] (Q : polyGrading k 5 2) (F : polyGrading k 5 3) : Prop :=
  RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k) [Q.val, F.val]

/-- The ideal of the scheme-theoretic intersection in the supplied polynomial P⁵. -/
noncomputable def pairIdeal {k : Type u} [Field k] (Q : polyGrading k 5 2) (F : polyGrading k 5 3) :
    (AlgebraicGeometry.Proj (polyGrading k 5)).IdealSheafData :=
  PanelG.RegularCut.equationIdeal Q ⊔ PanelG.RegularCut.equationIdeal F

/-- Invariants on the supplied threefold, including completeness of the restricted linear forms. -/
def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) : Prop :=
  let s := j ≫ projToSpecCoeff k 5
  let H := PanelG.RegularCut.cutTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H) (_ : Stacks.Ample.IsInvertibleModule X w)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ PanelG.RegularCut.cutTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 6 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 6 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 2*g-2 ↔ g = 4) ∧
      Module.finrank k (globalSectionsOverField k s H) = 6 ∧
      Function.Bijective (pullbackGlobalSections j (twistingSheaf (polyGrading k 5) 1)) ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup, X.picardClass A
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) = n • c} 1

/-- The complete intersection itself is smooth. The quadric may be singular. -/
def ModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (Q : polyGrading k 5 2) (F : polyGrading k 5 3), RegularPair Q F → j.ker = pairIdeal Q F →
    Smooth (j ≫ projToSpecCoeff k 5) → ModelConclusion j

def ExpandedModelConclusion {K : Type u} [Field K] {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 6) K)) : Prop :=
  let p := i ≫ projToSpecCoeff K 5
  let L := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 5) 1)
  let W := Scheme.Hom.relativeDifferentialForms p 3
  let B := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatIsSheaf W
  IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
    ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p) (_ : Stacks.Ample.IsInvertibleModule Y L)
      (_ : Stacks.Ample.IsInvertibleModule Y W) (line : Stacks.Ample.IsInvertibleModule Y B),
      Nonempty (W ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 5) (-1))) ∧
      Nonempty (B ≅ L) ∧ Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y B ∧
      intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 6 ∧
      intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => B) = 6 ∧
      (∀ z : ℤ, intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => B) = 2*z-2 ↔ z = 4) ∧
      Module.finrank K ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).obj
        ((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens))).obj L)) = 6 ∧
      Function.Bijective (pullbackGlobalSections i (twistingSheaf (polyGrading K 5) 1)) ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L,
        Function.Bijective (fun n : ℤ => n • Y.picardClass L h) ∧
        (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ T : Y.picardGroup, Y.picardClass B
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).2 line) = r • T} 1

def ExpandedModelStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 6) K)) [IsClosedImmersion i]
    (q : MvPolynomial.homogeneousSubmodule (Fin 6) K 2) (c : MvPolynomial.homogeneousSubmodule (Fin 6) K 3),
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) K) [q.val,c.val] →
    i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 5)) (twistingSheaf (polyGrading K 5) 2) (degreeSection (polyGrading K 5) 2 q) ⊔
            zeroScheme (AlgebraicGeometry.Proj (polyGrading K 5)) (twistingSheaf (polyGrading K 5) 3) (degreeSection (polyGrading K 5) 3 c) →
    Smooth (i ≫ projToSpecCoeff K 5) → ExpandedModelConclusion i

set_option maxHeartbeats 1300000 in
example : @ModelConclusion.{u} = @ExpandedModelConclusion.{u} := rfl

set_option maxHeartbeats 1300000 in
example : ModelStatement.{u} = ExpandedModelStatement.{u} := rfl

end FanoThreefolds.PanelE.GenusFour
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff coeffGradedHom irrelevant_le_map_coeffGradedHom)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusFour.Family
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev Exponents (d : ℕ) := ↥(Stacks.UniversalForms.Exponents 5 d)
abbrev Index := Exponents 2 ⊕ Exponents 3
abbrev Coeff (k : Type u) [CommRing k] := MvPolynomial Index k
abbrev Space (k : Type u) [CommRing k] : Scheme.{u} := Spec (.of (Coeff k))

def universalForm (k : Type u) [CommRing k] (d : ℕ) (ι : Exponents d → Index) :
    polyGrading (Coeff k) 5 d :=
  ⟨∑ e : Exponents d, MvPolynomial.monomial e.val (MvPolynomial.X (ι e) : Coeff k),
    MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ =>
      MvPolynomial.isHomogeneous_monomial _ (Stacks.UniversalForms.degree_of_mem_exponents 5 d e.2)⟩

def ringEquationIdeal {R : Type u} [CommRing R] {d : ℕ} (f : polyGrading R 5 d) :
    (AlgebraicGeometry.Proj (polyGrading R 5)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 5) (d : ℤ)
  zeroScheme (AlgebraicGeometry.Proj (polyGrading R 5)) (twistingSheaf (polyGrading R 5) (d : ℤ)) (degreeSection (polyGrading R 5) d f)

def universalIdeal (k : Type u) [CommRing k] :
    (AlgebraicGeometry.Proj (polyGrading (Coeff k) 5)).IdealSheafData :=
  ringEquationIdeal (universalForm k 2 Sum.inl) ⊔ ringEquationIdeal (universalForm k 3 Sum.inr)

abbrev structureMap (k : Type u) [CommRing k] : Space k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Coeff k)))

abbrev familyMap (k : Type u) [CommRing k] :=
  (universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 5

def specialize (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q : polyGrading K 5 2) (c : polyGrading K 5 3) : Coeff k →+* K :=
  MvPolynomial.eval₂Hom (algebraMap k K)
    (Sum.elim (fun e : Exponents 2 => q.val.coeff e.val) (fun e : Exponents 3 => c.val.coeff e.val))

abbrev point (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q : polyGrading K 5 2) (c : polyGrading K 5 3) : Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (specialize k q c))

def ambientMap (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q : polyGrading K 5 2) (c : polyGrading K 5 3) :
    AlgebraicGeometry.Proj (polyGrading K 5) ⟶ AlgebraicGeometry.Proj (polyGrading (Coeff k) 5) :=
  Proj.map (coeffGradedHom (Coeff k) 5 (specialize k q c)) (irrelevant_le_map_coeffGradedHom (Coeff k) 5 _)

def FiberComparison (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q : polyGrading K 5 2) (c : polyGrading K 5 3) : Prop :=
  let D := pairIdeal q c
  let v := D.subschemeι ≫ projToSpecCoeff K 5
  point k q c ≫ structureMap k = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
    ∃ r : D.subscheme ⟶ (universalIdeal k).subscheme,
      IsPullback r v (familyMap k) (point k q c) ∧
      r ≫ (universalIdeal k).subschemeι = D.subschemeι ≫ ambientMap k q c ∧
      Nonempty ((Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (universalIdeal k).subschemeι).obj
        (twistingSheaf (polyGrading (Coeff k) 5) 1)) ≅ PanelG.RegularCut.cutTwist D.subschemeι 1)

/-- Ordered affine equations, with their actual family and an explicit ordinary coefficient point.
Different pairs of equations may present the same embedded threefold. -/
def LocusStatement : Prop :=
  Fintype.card (Exponents 2) = 21 ∧ Fintype.card (Exponents 3) = 56 ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ U : (Space k).Opens,
        (∃ (q : polyGrading k 5 2) (c : polyGrading k 5 3),
          q.val = ∑ i : Fin 6, (MvPolynomial.X i : MvPolynomial (Fin 6) k)^2 ∧
          c.val = ∑ i : Fin 5, (MvPolynomial.X i.succ : MvPolynomial (Fin 6) k)^3 ∧
          (point k q c) (IsLocalRing.closedPoint k) ∈ U) ∧
        IsProper (familyMap k ∣_ U) ∧ SmoothOfRelativeDimension 3 (familyMap k ∣_ U) ∧
        ∀ (K : Type u) [Field K] [Algebra k K] (q : polyGrading K 5 2) (c : polyGrading K 5 3),
          FiberComparison k q c ∧
          (point k q c (IsLocalRing.closedPoint K) ∈ U →
            RegularPair q c ∧ Nonempty (pairIdeal q c).subscheme ∧
            SmoothOfRelativeDimension 3 ((pairIdeal q c).subschemeι ≫ projToSpecCoeff K 5) ∧
            ∀ [IsAlgClosed K], ModelConclusion (pairIdeal q c).subschemeι)

def ExpandedLocusStatement : Prop :=
  Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 6)) 2) = 21 ∧
  Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 6)) 3) = 56 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Spec (.of (MvPolynomial (Exponents 2 ⊕ Exponents 3) k))).Opens,
      (∃ (a : MvPolynomial.homogeneousSubmodule (Fin 6) k 2) (b : MvPolynomial.homogeneousSubmodule (Fin 6) k 3),
        a.val = ∑ i : Fin 6, (MvPolynomial.X i : MvPolynomial (Fin 6) k)^2 ∧
        b.val = ∑ i : Fin 5, (MvPolynomial.X i.succ : MvPolynomial (Fin 6) k)^3 ∧
        (Spec.map (CommRingCat.ofHom (specialize k a b))) (IsLocalRing.closedPoint k) ∈ U) ∧
      IsProper (((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 5) ∣_ U) ∧
      SmoothOfRelativeDimension 3 (((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 5) ∣_ U) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (a : MvPolynomial.homogeneousSubmodule (Fin 6) E 2)
        (b : MvPolynomial.homogeneousSubmodule (Fin 6) E 3),
        let J := PanelG.RegularCut.equationIdeal a ⊔ PanelG.RegularCut.equationIdeal b
        let q := Spec.map (CommRingCat.ofHom (specialize k a b))
        (q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Coeff k))) = Spec.map (CommRingCat.ofHom (algebraMap k E)) ∧
          ∃ f : J.subscheme ⟶ (universalIdeal k).subscheme,
            IsPullback f (J.subschemeι ≫ projToSpecCoeff E 5)
              ((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 5) q ∧
            f ≫ (universalIdeal k).subschemeι = J.subschemeι ≫ ambientMap k a b ∧
            Nonempty ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (universalIdeal k).subschemeι).obj
              (twistingSheaf (polyGrading (Coeff k) 5) 1)) ≅
              (Scheme.Modules.pullback J.subschemeι).obj (twistingSheaf (polyGrading E 5) 1))) ∧
        (q (IsLocalRing.closedPoint E) ∈ U →
          RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) E) [a.val,b.val] ∧ Nonempty J.subscheme ∧
          SmoothOfRelativeDimension 3 (J.subschemeι ≫ projToSpecCoeff E 5) ∧
          ∀ [IsAlgClosed E], ExpandedModelConclusion J.subschemeι)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 6000 in
example : LocusStatement.{u} = ExpandedLocusStatement.{u} := rfl

end
end FanoThreefolds.PanelE.GenusFour.Family
end
