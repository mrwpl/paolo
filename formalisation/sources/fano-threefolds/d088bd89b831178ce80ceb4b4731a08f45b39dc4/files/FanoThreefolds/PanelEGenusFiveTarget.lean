import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.PanelETarget
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.UniversalForms
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusFive

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

def RegularTriple {k : Type u} [Field k] (Q R S : polyGrading k 6 2) : Prop :=
  RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) k) [Q.val, R.val, S.val]

/-- The ideal of the scheme-theoretic intersection in the supplied polynomial P⁶. -/
noncomputable def tripleIdeal {k : Type u} [Field k] (Q R S : polyGrading k 6 2) :
    (AlgebraicGeometry.Proj (polyGrading k 6)).IdealSheafData :=
  PanelG.RegularCut.equationIdeal Q ⊔ PanelG.RegularCut.equationIdeal R ⊔ PanelG.RegularCut.equationIdeal S

/-- Invariants on the supplied threefold, including completeness of the restricted linear forms. -/
def ModelConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) : Prop :=
  let s := j ≫ projToSpecCoeff k 6
  let H := PanelG.RegularCut.cutTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_ : IsProper s)
      (_ : Stacks.Ample.IsInvertibleModule X H) (_ : Stacks.Ample.IsInvertibleModule X w)
      (invA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ PanelG.RegularCut.cutTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 8 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 8 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 2*g-2 ↔ g = 5) ∧
      Module.finrank k (globalSectionsOverField k s H) = 7 ∧
      Function.Bijective (pullbackGlobalSections j (twistingSheaf (polyGrading k 6) 1)) ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup, X.picardClass A
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA) = n • c} 1

/-- The complete intersection itself is smooth. The intermediate cuts may be singular. -/
def ModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (Q R S : polyGrading k 6 2), RegularTriple Q R S → j.ker = tripleIdeal Q R S →
    Smooth (j ≫ projToSpecCoeff k 6) → ModelConclusion j

def ExpandedModelConclusion {K : Type u} [Field K] {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 7) K)) : Prop :=
  let p := i ≫ projToSpecCoeff K 6
  let L := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 6) 1)
  let W := Scheme.Hom.relativeDifferentialForms p 3
  let B := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatIsSheaf W
  IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
    ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p) (_ : Stacks.Ample.IsInvertibleModule Y L)
      (_ : Stacks.Ample.IsInvertibleModule Y W) (line : Stacks.Ample.IsInvertibleModule Y B),
      Nonempty (W ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 6) (-1))) ∧
      Nonempty (B ≅ L) ∧ Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y B ∧
      intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 8 ∧
      intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => B) = 8 ∧
      (∀ z : ℤ, intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => B) = 2*z-2 ↔ z = 5) ∧
      Module.finrank K ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).obj
        ((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens))).obj L)) = 7 ∧
      Function.Bijective (pullbackGlobalSections i (twistingSheaf (polyGrading K 6) 1)) ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L,
        Function.Bijective (fun n : ℤ => n • Y.picardClass L h) ∧
        (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ T : Y.picardGroup, Y.picardClass B
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).2 line) = r • T} 1

def ExpandedModelStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 7) K)) [IsClosedImmersion i]
    (q r t : MvPolynomial.homogeneousSubmodule (Fin 7) K 2),
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) [q.val,r.val,t.val] →
    i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 q) ⊔
            zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 r) ⊔
            zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 t) →
    Smooth (i ≫ projToSpecCoeff K 6) → ExpandedModelConclusion i

set_option maxHeartbeats 1300000 in
example : @ModelConclusion.{u} = @ExpandedModelConclusion.{u} := rfl

set_option maxHeartbeats 1300000 in
example : ModelStatement.{u} = ExpandedModelStatement.{u} := rfl

end FanoThreefolds.PanelE.GenusFive
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff coeffGradedHom irrelevant_le_map_coeffGradedHom)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusFive.Family
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev Exponents (d : ℕ) := ↥(Stacks.UniversalForms.Exponents 6 d)
abbrev Index := Fin 3 × Exponents 2
abbrev Coeff (k : Type u) [CommRing k] := MvPolynomial Index k
abbrev Space (k : Type u) [CommRing k] : Scheme.{u} := Spec (.of (Coeff k))

def universalForm (k : Type u) [CommRing k] (j : Fin 3) :
    polyGrading (Coeff k) 6 2 :=
  ⟨∑ e : Exponents 2, MvPolynomial.monomial e.val (MvPolynomial.X (j,e) : Coeff k),
    MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ =>
      MvPolynomial.isHomogeneous_monomial _ (Stacks.UniversalForms.degree_of_mem_exponents 6 2 e.2)⟩

def ringEquationIdeal {R : Type u} [CommRing R] {d : ℕ} (f : polyGrading R 6 d) :
    (AlgebraicGeometry.Proj (polyGrading R 6)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 6) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 6) (d : ℤ)
  zeroScheme (AlgebraicGeometry.Proj (polyGrading R 6)) (twistingSheaf (polyGrading R 6) (d : ℤ)) (degreeSection (polyGrading R 6) d f)

def universalIdeal (k : Type u) [CommRing k] :
    (AlgebraicGeometry.Proj (polyGrading (Coeff k) 6)).IdealSheafData :=
  ringEquationIdeal (universalForm k 0) ⊔ ringEquationIdeal (universalForm k 1) ⊔ ringEquationIdeal (universalForm k 2)

abbrev structureMap (k : Type u) [CommRing k] : Space k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Coeff k)))

abbrev familyMap (k : Type u) [CommRing k] :=
  (universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6

def equationAt {K : Type u} [Field K] (q r t : polyGrading K 6 2) : Fin 3 → polyGrading K 6 2 :=
  ![q,r,t]

def specialize (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) : Coeff k →+* K :=
  MvPolynomial.eval₂Hom (algebraMap k K)
    (fun e : Index => (equationAt q r t e.1).val.coeff e.2.val)

abbrev point (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) : Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (specialize k q r t))

def ambientMap (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) :
    AlgebraicGeometry.Proj (polyGrading K 6) ⟶ AlgebraicGeometry.Proj (polyGrading (Coeff k) 6) :=
  Proj.map (coeffGradedHom (Coeff k) 6 (specialize k q r t)) (irrelevant_le_map_coeffGradedHom (Coeff k) 6 _)

def FiberComparison (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) : Prop :=
  let D := tripleIdeal q r t
  let v := D.subschemeι ≫ projToSpecCoeff K 6
  point k q r t ≫ structureMap k = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
    ∃ b : D.subscheme ⟶ (universalIdeal k).subscheme,
      IsPullback b v (familyMap k) (point k q r t) ∧
      b ≫ (universalIdeal k).subschemeι = D.subschemeι ≫ ambientMap k q r t ∧
      Nonempty ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (universalIdeal k).subschemeι).obj
        (twistingSheaf (polyGrading (Coeff k) 6) 1)) ≅ PanelG.RegularCut.cutTwist D.subschemeι 1)

/-- Ordered triples of equations can present the same embedded threefold. -/
def LocusStatement : Prop :=
  Fintype.card (Exponents 2) = 28 ∧ Fintype.card Index = 84 ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ U : (Space k).Opens,
        (∃ q r t : polyGrading k 6 2,
          (∀ j : Fin 3, (equationAt q r t j).val = ∑ i : Fin 7,
            MvPolynomial.C ((i.val : k)^j.val) * (MvPolynomial.X i)^2) ∧
          (point k q r t) (IsLocalRing.closedPoint k) ∈ U) ∧
        IsProper (familyMap k ∣_ U) ∧ SmoothOfRelativeDimension 3 (familyMap k ∣_ U) ∧
        ∀ (K : Type u) [Field K] [Algebra k K] (q r t : polyGrading K 6 2),
          FiberComparison k q r t ∧
          (point k q r t (IsLocalRing.closedPoint K) ∈ U →
            RegularTriple q r t ∧ Nonempty (tripleIdeal q r t).subscheme ∧
            SmoothOfRelativeDimension 3 ((tripleIdeal q r t).subschemeι ≫ projToSpecCoeff K 6) ∧
            ∀ [IsAlgClosed K], ModelConclusion (tripleIdeal q r t).subschemeι)

def ExpandedLocusStatement : Prop :=
  Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 7)) 2) = 28 ∧
  Fintype.card (Fin 3 × ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 7)) 2)) = 84 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Spec (.of (MvPolynomial (Fin 3 × Exponents 2) k))).Opens,
      (∃ a b c : MvPolynomial.homogeneousSubmodule (Fin 7) k 2,
        (∀ j : Fin 3, (![a,b,c] j).val = ∑ i : Fin 7,
          MvPolynomial.C ((i.val : k)^j.val) * (MvPolynomial.X i)^2) ∧
        (Spec.map (CommRingCat.ofHom (specialize k a b c))) (IsLocalRing.closedPoint k) ∈ U) ∧
      IsProper (((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6) ∣_ U) ∧
      SmoothOfRelativeDimension 3 (((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6) ∣_ U) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (a b c : MvPolynomial.homogeneousSubmodule (Fin 7) E 2),
        let J := PanelG.RegularCut.equationIdeal a ⊔ PanelG.RegularCut.equationIdeal b ⊔ PanelG.RegularCut.equationIdeal c
        let p := Spec.map (CommRingCat.ofHom (specialize k a b c))
        (p ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Coeff k))) = Spec.map (CommRingCat.ofHom (algebraMap k E)) ∧
          ∃ f : J.subscheme ⟶ (universalIdeal k).subscheme,
            IsPullback f (J.subschemeι ≫ projToSpecCoeff E 6)
              ((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6) p ∧
            f ≫ (universalIdeal k).subschemeι = J.subschemeι ≫ ambientMap k a b c ∧
            Nonempty ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (universalIdeal k).subschemeι).obj
              (twistingSheaf (polyGrading (Coeff k) 6) 1)) ≅
              (Scheme.Modules.pullback J.subschemeι).obj (twistingSheaf (polyGrading E 6) 1))) ∧
        (p (IsLocalRing.closedPoint E) ∈ U →
          RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) E) [a.val,b.val,c.val] ∧ Nonempty J.subscheme ∧
          SmoothOfRelativeDimension 3 (J.subschemeι ≫ projToSpecCoeff E 6) ∧
          ∀ [IsAlgClosed E], ExpandedModelConclusion J.subschemeι)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 6000 in
example : LocusStatement.{u} = ExpandedLocusStatement.{u} := rfl

end
end FanoThreefolds.PanelE.GenusFive.Family
end
