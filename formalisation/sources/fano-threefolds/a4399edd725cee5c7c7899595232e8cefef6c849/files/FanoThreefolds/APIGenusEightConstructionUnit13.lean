import FanoThreefolds.APIGenusEightConstructionUnit12

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
universe u

section Jacobian
variable {R : Type*} [CommRing R]
/-- Ordered free entries of the normalized matrix: the four second-row entries,
then the four first-row entries. On changing 01 to 02 one exchanges columns 1 and 2. -/
def adjacent (x : Fin 8 → R) (z : R) : Fin 8 → R :=
  ![z,z*x 1,z*x 2,z*x 3,-z*x 4,x 5-z*x 1*x 4,x 6-z*x 2*x 4,x 7-z*x 3*x 4]

def jacobian (x : Fin 8 → R) (z : R) : Matrix (Fin 8) (Fin 8) R :=
  ![![-z^2,0,0,0,0,0,0,0], ![-x 1*z^2,z,0,0,0,0,0,0], ![-x 2*z^2,0,z,0,0,0,0,0],
    ![-x 3*z^2,0,0,z,0,0,0,0], ![x 4*z^2,0,0,0,-z,0,0,0],
    ![x 1*x 4*z^2,-z*x 4,0,0,-z*x 1,1,0,0], ![x 2*x 4*z^2,0,-z*x 4,0,-z*x 2,0,1,0],
    ![x 3*x 4*z^2,0,0,-z*x 4,-z*x 3,0,0,1]]

theorem deriv_adjacent {k M : Type*} [CommRing k] [Algebra k R] [AddCommGroup M] [Module k M] [Module R M]
    (D : Derivation k R M) (x : Fin 8 → R) (z : R) (inv : z*x 0 = 1) (i : Fin 8) :
    D (adjacent x z i) = ∑ b, jacobian x z i b • D (x b) := by
  have dz : D z = -z^2 • D (x 0) := D.leibniz_of_mul_eq_one inv
  fin_cases i <;> simp [adjacent,jacobian,Fin.sum_univ_succ,D.leibniz,dz,smul_add,smul_neg,smul_smul] <;> module

theorem det_jacobian (x : Fin 8 → R) (z : R) : (jacobian x z).det = z^6 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_succ,jacobian]; ring
  · intro i j hij; change i.val < j.val at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
end Jacobian

/-- Actual exterior product of the differentials of n functions. -/
noncomputable def topForm {X S : Scheme.{u}} (s : X ⟶ S) {U : X.Opens} {n : ℕ} (x : Fin n → Γ(X,U)) :
    Γ(Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) n,U) :=
  (Scheme.Modules.exteriorAlgebra (Scheme.Hom.relativeDifferentials s)).toPresheafGradedAlgebra.homogeneousProd
    (op U) n fun i => (Scheme.Modules.exteriorGenerator _).val.app (op U) ((Scheme.Hom.universalRelativeDerivation s).d (x i))

theorem topForm_wedge {X S : Scheme.{u}} (s : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (x : Fin n → Γ(X,U)) :
    letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
    (Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
      hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n).hom.hom (topForm s x) =
      exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) n (fun i => (Scheme.Hom.universalRelativeDerivation s).d (x i)) := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  exact Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso_hom_homogeneousProd _ hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n _

theorem topForm_restrict {X S : Scheme.{u}} (s : X ⟶ S) {U V : X.Opens} (h : V ≤ U) {n : ℕ} (x : Fin n → Γ(X,U)) :
    (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) n).val.map (homOfLE h).op
      (topForm s x) = topForm s (fun j => FanoThreefolds.PanelB.resRing h (x j)) := by
  let D := Scheme.Hom.relativeDifferentials s
  let ν := (Scheme.Modules.exteriorGenerator D).val
  let B := (Scheme.Modules.exteriorAlgebra D).toPresheafGradedAlgebra
  let f := (homOfLE h).op
  let δ := Scheme.Hom.universalRelativeDerivation s
  exact (B.homogeneousProd_naturality f n (fun i => ν.app (op U) (δ.d (x i)))).trans
    (congrArg (B.homogeneousProd (op V) n) (funext fun i => ((PresheafOfModules.naturality_apply ν f (δ.d (x i))).symm).trans
      (congrArg (ν.app (op V)) (δ.d_map f (x i)).symm)))

theorem topForm_adjacent {X S : Scheme.{u}} (s : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) (x : Fin 8 → Γ(X,U)) (z : Γ(X,U)) (hz : z*x 0 = 1) :
    topForm s (adjacent x z) = z^6 • topForm s x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let e := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s) hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 8
  apply e.toLinearEquiv.injective
  rw [map_smul]; change e.hom.hom _ = _ • e.hom.hom _; rw [topForm_wedge,topForm_wedge]
  let V := (⊤ : S.Opens)
  let f := s.appLE V U le_top
  letI := f.hom.toAlgebra
  letI := Module.compHom (Γ(Scheme.Hom.relativeDifferentials s,U)) f.hom
  let D : Derivation Γ(S,V) Γ(X,U) (Γ(Scheme.Hom.relativeDifferentials s,U)) := Stacks.AlgebraicGeometry.AffineDifferentials.sectionsDerivation s V U le_top
  let A := exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 8
  change A (fun i => D (adjacent x z i)) = z^6 • A (fun i => D (x i))
  simp_rw [deriv_adjacent D x z hz]; rw [FanoThreefolds.PanelB.alternating_matrix_rows,det_jacobian]

theorem topWedge_generates {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Function.Bijective fun a : R => a • exteriorPower.ιMulti R n b := by
  classical
  let B := b.exteriorPower n
  let ident : Fin n ↪o Fin n := (OrderIso.refl (Fin n)).toOrderEmbedding
  let t : Set.powersetCard (Fin n) n := Set.powersetCard.ofFinEmbEquiv ident
  have allFin (s : Set.powersetCard (Fin n) n) : s.val = Finset.univ := Finset.eq_univ_of_card _ (by simp [Set.powersetCard.mem_iff.1 s.prop])
  have uniq (s : Set.powersetCard (Fin n) n) : s = t := Subtype.ext ((allFin s).trans (allFin t).symm)
  have gen : B t = exteriorPower.ιMulti R n b := by
    rw [exteriorPower.basis_apply,exteriorPower.ιMulti_family]
    change exteriorPower.ιMulti R n (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv ident))) = _
    rw [Equiv.symm_apply_apply] <;> rfl
  rw [← gen]; constructor
  · intro a v eqn; have h := congrArg (fun e => B.repr e t) eqn; simpa using h
  · intro v; refine ⟨B.repr v t,?_⟩; have split := B.sum_repr v
    rwa [Fintype.sum_eq_single t (fun i hi => (hi (uniq i)).elim)] at split

theorem topForm_generates {X S : Scheme.{u}} (s : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (h : U ≤ s ⁻¹ᵁ V) {n : ℕ} (e : letI := (s.appLE V U h).hom.toAlgebra; Γ(X,U) ≃ₐ[Γ(S,V)] MvPolynomial (Fin n) Γ(S,V)) :
    letI := (s.appLE V U h).hom.toAlgebra
    Function.Bijective fun a : Γ(X,U) => a • topForm s (fun i => e.symm (MvPolynomial.X i)) := by
  letI := (s.appLE V U h).hom.toAlgebra
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  letI := Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections s hU h hV
  letI : Module Γ(X,U) ((Scheme.Hom.relativeDifferentials s).val.obj (op U)) := ((Scheme.Hom.relativeDifferentials s).val.obj (op U)).isModule
  let g := asIso (Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections s V U h)
  let b : Module.Basis (Fin n) Γ(X,U) Γ(Scheme.Hom.relativeDifferentials s,U) := (KaehlerDifferential.basisOfMvPolynomialAlgEquiv e).map g.toLinearEquiv
  have entry (i : Fin n) : b i = (Scheme.Hom.universalRelativeDerivation s).d (e.symm (MvPolynomial.X i)) := by
    change g.toLinearEquiv ((KaehlerDifferential.basisOfMvPolynomialAlgEquiv e) i) = _
    rw [KaehlerDifferential.basisOfMvPolynomialAlgEquiv_apply]; exact Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections_d s V U h _
  let E := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s) hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n
  have compare : E.hom.hom (topForm s (fun i => e.symm (MvPolynomial.X i))) = exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) n b :=
    (topForm_wedge s hU _).trans (congrArg (exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) n) (funext fun i => (entry i).symm))
  have eqn : (fun a : Γ(X,U) => a • topForm s (fun i => e.symm (MvPolynomial.X i))) = E.toLinearEquiv.symm ∘ (fun a : Γ(X,U) => a • exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) n b) := by
    funext a; apply E.toLinearEquiv.injective; rw [Function.comp_apply,LinearEquiv.apply_symm_apply,map_smul]; exact congrArg (a • ·) compare
  rw [eqn]; exact E.toLinearEquiv.symm.bijective.comp (topWedge_generates (M := Γ(Scheme.Hom.relativeDifferentials s,U)) b)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame