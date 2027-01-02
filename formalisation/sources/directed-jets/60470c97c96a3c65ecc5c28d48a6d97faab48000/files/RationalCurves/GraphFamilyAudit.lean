import RationalCurves.ConeJetFamily

/-! Expanded finite jet test on the actual relative affine charts. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.EtaleChart RationalCurves.Jets
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type v} [CommRing R] (α : Γ(S,c.base) →+* R)

theorem arc_checked [Smooth p] (e : s ≫ p = 𝟙 S)
    (t : Based (0 : Fin r → R) k)
    (h : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : R)) :
    ∃! P : Γ(X,c.domain) →+* Trunc R (k+1),
      (((∀ x, P ((p.appLE _ _ c.overBase).hom x) = reduce (k+1) (Polynomial.C (α x))) ∧
        ∀ x, atZero k (P x) = α ((s.appLE _ _ c.section_mem).hom x)) ∧
      ∃ z : Γ(Omega p,c.domain) →ₛₗ[(cut (Nat.le_succ k)).comp P] Trunc R k,
        (∀ x, z (Tangent.d p x) = speed (P x)) ∧
        ∃ v : Fin r → Trunc R k, ∀ ω, z ω = ∑ j, lower P (dualPair
          (i.app c.domain (c.vectors.fields.basis c.domain le_rfl j)) le_rfl ω) * v j) ∧
      ∀ j, P (c.center (c.selected j)) = reduce (k+1) (t.poly j) :=
  c.unique_arc α e t h

#check @Cone.directed_family
#check @EtaleChart.Coordinates.affineBlocks
#print axioms arc_checked
#print axioms Jets.rep
#print axioms Jets.rep_bound
#print axioms Jets.rep_reduce
#print axioms Jets.speed
#print axioms Jets.speed_reduce
#print axioms Jets.speed_add
#print axioms Jets.speed_mul
#print axioms Jets.lower
#print axioms Jets.speed_exists
#print axioms EtaleChart.Coordinates.OverBase
#print axioms EtaleChart.Coordinates.velocity
#print axioms EtaleChart.Coordinates.BasedArc
#print axioms EtaleChart.Coordinates.DirectedArc
#print axioms EtaleChart.Coordinates.u
#print axioms EtaleChart.Coordinates.w
#print axioms EtaleChart.Coordinates.directed_iff
#print axioms EtaleChart.Coordinates.FreeValues
#print axioms EtaleChart.Coordinates.transverse
#print axioms EtaleChart.Coordinates.ChartGraph
#print axioms EtaleChart.Coordinates.equation
#print axioms EtaleChart.Coordinates.from_graph
#print axioms EtaleChart.Coordinates.to_graph
#print axioms EtaleChart.Coordinates.origin_eq
#print axioms EtaleChart.Coordinates.unique_arc
#print axioms EtaleChart.Coordinates.blocks
#print axioms EtaleChart.Coordinates.blocks_spec
#print axioms EtaleChart.Coordinates.blocks_eq
#print axioms EtaleChart.Coordinates.freeCoordinates
#print axioms EtaleChart.Coordinates.affineBlocks
#print axioms EtaleChart.Coordinates.transverse_auto
#print axioms EtaleChart.Coordinates.base_change
#print axioms EtaleChart.Coordinates.universal
#print axioms BundleFrame.covector_independent
#print axioms BundleFrame.covector_span
#print axioms BundleFrame.dualBasis
#print axioms BundleFrame.dualBasis_apply
#print axioms BundleFrame.dual
#print axioms full_split
#print axioms EtaleChart.Coordinates.Represents
#print axioms Cone.fieldOn
#print axioms Cone.units_of_characteristic_zero
#print axioms Cone.same_rank
#print axioms Cone.directed_family

end
end RationalCurves
