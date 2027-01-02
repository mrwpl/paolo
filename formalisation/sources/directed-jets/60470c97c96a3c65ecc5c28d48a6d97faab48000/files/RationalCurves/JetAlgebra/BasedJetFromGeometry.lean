import RationalCurves.JetAlgebra.GlobalJetAlgebra
import RationalCurves.ThickenedPoints

/-! Reading an actual based scheme jet as a point of the actual based-jet
algebra. The scalar and augmentation conditions follow from its projection
and its actual closed centre, without a polynomial presentation. -/

open CategoryTheory AlgebraicGeometry RationalCurves.AffinePoint RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Scheme.{u}} (Z : Over C) [IsAffineHom Z.hom]
  (s : C ⟶ Z.left) (hs : s ≫ Z.hom = 𝟙 C)
  (V : C.affineOpens) {S : Type u} [CommRing S] [Algebra Γ(C,V.1) S]
  (k : ℕ) (g : space (Trunc S (k+1)) ⟶ Z.left)
  (hg : g ≫ Z.hom = point V.2 ((constants k).comp (algebraMap Γ(C,V.1) S)))
  (h0 : Jets.closed k ≫ g = point V.2 (algebraMap Γ(C,V.1) S) ≫ s)

include hg in
theorem basedJetGeometry_lands : ⊤ ≤ g ⁻¹ᵁ (Z.hom ⁻¹ᵁ V.1) := by
  rw [← Scheme.Hom.comp_preimage, hg]
  exact lands V.2 _

def basedJetGeometryRead : Γ(Z.left,Z.hom ⁻¹ᵁ V.1) →+* Trunc S (k+1) :=
  read g (basedJetGeometry_lands Z V k g hg)

theorem basedJetGeometryRead_scalar :
    (basedJetGeometryRead Z V k g hg).comp (Z.hom.app V.1).hom =
      (constants k).comp (algebraMap Γ(C,V.1) S) := by
  have e := congrArg (fun j => j ≫ Z.hom)
    (point_read (V.2.preimage Z.hom) g (basedJetGeometry_lands Z V k g hg))
  rw [along (V.2.preimage Z.hom) Z.hom V.2 le_rfl] at e
  have h := point_inj V.2 (e.trans hg)
  simpa only [basedJetGeometryRead, Scheme.Hom.appLE_eq_app] using h

include h0 in
theorem basedJetGeometryRead_center :
    letI := relativeJetScheme.sectionsAlgebra Z V.1
    (atZero (R := S) k).comp (basedJetGeometryRead Z V k g hg) =
      (algebraMap Γ(C,V.1) S).comp
        (relativeJetScheme.augmentation Z s hs V.1).toRingHom := by
  letI := relativeJetScheme.sectionsAlgebra Z V.1
  dsimp only [basedJetGeometryRead]
  apply point_inj (V.2.preimage Z.hom)
  erw [← change_ring, point_read, h0,
    along V.2 s (V.2.preimage Z.hom) (relativeJetScheme.section_preimage_le Z s hs V.1)]
  rfl

theorem basedAugmentation_eq_atZero :
    (MiyaokaMori.BasedAffineJet.augmentation S k).toRingHom = (atZero (R := S) k) := by
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Polynomial.eval 0 p = p.coeff 0
  exact (Polynomial.coeff_zero_eq_eval_zero p).symm

def basedJetFromGeometry :
    letI := relativeJetScheme.sectionsAlgebra Z V.1
    MiyaokaMori.BasedAffineJet.Point (relativeJetScheme.augmentation Z s hs V.1) S k := by
  letI := relativeJetScheme.sectionsAlgebra Z V.1
  refine ⟨{ toRingHom := basedJetGeometryRead Z V k g hg, commutes' := ?_ }, ?_⟩
  · intro a
    exact DFunLike.congr_fun (basedJetGeometryRead_scalar Z V k g hg) a
  · intro a
    change MiyaokaMori.BasedAffineJet.augmentation S k (basedJetGeometryRead Z V k g hg a) = _
    change (MiyaokaMori.BasedAffineJet.augmentation S k).toRingHom _ = _
    rw [basedAugmentation_eq_atZero]
    exact DFunLike.congr_fun (basedJetGeometryRead_center Z s hs V k g hg h0) a

end
end RationalCurves.JetAlgebra
