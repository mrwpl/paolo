module
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Algebra
import all MMP.AlgebraicGeometry.Singularities.CyclicCover.Algebra

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds

/-- Over an affine open, the square of any frame of the first symmetric
piece is a frame of the second. The grading and multiplication here are
the same ones used by the cyclic-cover algebra. -/
theorem doubleSolid_symmetricSquare_frame {X : Scheme.{u}} (N : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.2 N]
    [N.IsQuasicoherent] (U : X.affineOpens)
    (z : ((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece 1).val.obj (op U.1))
    (hz : Function.Bijective (fun r : X.ringCatSheaf.obj.obj (op U.1) => r • z)) :
    Function.Bijective (fun r : X.ringCatSheaf.obj.obj (op U.1) => r •
      (((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.mul 1 1).app (op U.1) z z :
        ((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece 2).val.obj (op U.1))) := by
  let D := MMP.Mori.cyclicCoverSituation N
  let e := ((_root_.SheafOfModules.evaluation X.ringCatSheaf (op U.1)).mapIso D.symmetricAlgebraGenIso).toLinearEquiv
  let v : N.val.obj (op U.1) := e.symm z
  have hv : Function.Bijective (fun r : X.ringCatSheaf.obj.obj (op U.1) => r • v) := by
    have comp : e.symm ∘ (fun r : X.ringCatSheaf.obj.obj (op U.1) => r • z) =
        (fun r : X.ringCatSheaf.obj.obj (op U.1) => r • v) :=
      funext fun r => e.symm.map_smul r z
    exact comp ▸ e.symm.bijective.comp hz
  let b := MMP.Mori.basisOfBijective N v hv
  have gen : D.symmetricAlgebraGen.val.app (op U.1) (b PUnit.unit) = z := by
    exact (congrArg (fun a : N.val.obj (op U.1) => D.symmetricAlgebraGen.val.app (op U.1) a)
      (MMP.Mori.basisOfBijective_apply N v hv)).trans
      ((congrArg (fun f : D.L ⟶ D.symmetricAlgebra.piece 1 => f.val.app (op U.1) v)
        D.symmetricAlgebraGen_eq).trans (e.apply_symm_apply z))
  have pow := MMP.Mori.smul_symPow_bijective_of_basis N U b 2
  have product : MMP.Mori.symPow N z 2 = (D.symmetricAlgebra.mul 1 1).app (op U.1) z z := by
    apply MMP.Mori.totalFunction_injective D U 2
    exact (MMP.Mori.symSpecFunction_symPow N z 2).trans
      ((pow_two _).trans (D.totalFunction_mul 1 1 U.1 z z))
  have eq := (congrArg (fun a => MMP.Mori.symPow N a 2) gen).trans product
  exact (congrArg (fun a : ((MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece 2).val.obj (op U.1) =>
    Function.Bijective (fun r : X.ringCatSheaf.obj.obj (op U.1) => r • a)) eq).mp pow

/-- Two quadratic free algebras with compatible roots have the monic
fourth-root presentation. The relation and its full kernel are both retained. -/
theorem doubleSolid_fourthRootPresentation {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    (π : R →+* B) (q : B →+* A) (w : B) (t : A) (a : R)
    (hπ : Function.Bijective (fun x : R × R => π x.1 + π x.2 * w))
    (hq : Function.Bijective (fun x : B × B => q x.1 + q x.2 * t))
    (ht : t * t = q w) (hw : w * w = π a) :
    Function.Surjective (Polynomial.eval₂RingHom (q.comp π) t) ∧
      RingHom.ker (Polynomial.eval₂RingHom (q.comp π) t) =
        Ideal.span {Polynomial.X ^ 4 - Polynomial.C a} := by
  let p := q.comp π
  let split : (Fin 4 → R) ≃ (R × R) × (R × R) :=
    { toFun := fun x => ((x 0,x 2), (x 1,x 3))
      invFun := fun z => ![z.1.1, z.2.1, z.1.2, z.2.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun z => by rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl }
  let e₁ := Equiv.ofBijective _ hπ
  let e₂ := Equiv.ofBijective _ hq
  let E := (split.trans (e₁.prodCongr e₁)).trans e₂
  have basis : Function.Bijective (fun x : Fin 4 → R => ∑ i, p (x i) * t ^ (i : ℕ)) := by
    have con (x : Fin 4 → R) : E x = ∑ i, p (x i) * t ^ (i : ℕ) := by
      change q (π (x 0) + π (x 2) * w) + q (π (x 1) + π (x 3) * w) * t = _
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
        pow_zero, pow_one, mul_one, p, RingHom.comp_apply, map_add, map_mul, ← ht]
      ring
    exact (funext con) ▸ E.bijective
  refine MMP.Mori.ker_eval₂RingHom_of_basis p t a (by decide : 0 < 4) ?_ basis
  calc
    t ^ 4 = (t * t) * (t * t) := by ring
    _ = q w * q w := congrArg (fun v => v * v) ht
    _ = p a := (map_mul q w w).symm.trans (congrArg q hw)

end FanoThreefolds
end
