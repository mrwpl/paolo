module

public import MMP.AlgebraicGeometry.Singularities.DiscrepancyBoundaryChange
import all MMP.AlgebraicGeometry.Singularities.DiscrepancyBoundaryChange
public import MMP.AlgebraicGeometry.Divisor.Pullback

open AlgebraicGeometry CategoryTheory MMP.Mori
public noncomputable section
universe u
namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k] [PerfectField k]
  {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {sX : X ⟶ Spec (.of k)} {n : ℕ} {K : Divisor X} {B : QDivisor X}
  {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
  {f : Y ⟶ X} [IsDominant f] {hY : IsNormalVariety k (f ≫ sX)}
  {hf : IsBirationalMorphism f} {BY : QDivisor Y}

/-- An actual integral Cartier pullback shifts the crepant boundary by exactly
its indicated rational multiple. The same divisor K gives the new pair. -/
theorem threshold_shift_crepant (original : IsPairWith sX n K B)
    (base : IsCrepantBoundary sX n K B f hY hf BY)
    {G : Divisor X} (cart : G.IsCartier) {G' : Divisor Y}
    {bs : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ G.supp}
    (pb : G.IsPullback f bs G') (t : ℚ) (w : MMP.Mori.PrimeDivisor Y) :
    IsPairWith sX n K (B + t • Divisor.toQDivisor G) ∧
    IsCrepantBoundary sX n K (B + t • Divisor.toQDivisor G) f hY hf
      (BY + t • Divisor.toQDivisor G') := by
  have qcart := QDivisor.isQCartier_toQDivisor cart
  constructor
  · exact (original.isDiscrepancy_add_smul_iff (MMP.Mori.isQCartier_smul qcart t)
      (⟨Y, f, hY, hf, w⟩ : DivisorOver k sX)).1
  · intro E
    let v : DivisorOver k sX := ⟨Y, f, hY, hf, E⟩
    obtain ⟨safe, shift⟩ := (original.isDiscrepancy_add_smul_iff qcart v).2
    have qpb := QDivisor.isPullback_toQDivisor cart safe pb
    have changed := ((shift (Divisor.toQDivisor G') qpb).2 t (-BY.coeff E)).mpr (base E)
    have eqn : -(BY + t • Divisor.toQDivisor G').coeff E =
        -BY.coeff E - t * (Divisor.toQDivisor G').coeff E := by
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
      ring
    rw [eqn]
    exact changed

end FanoThreefolds.PanelE
