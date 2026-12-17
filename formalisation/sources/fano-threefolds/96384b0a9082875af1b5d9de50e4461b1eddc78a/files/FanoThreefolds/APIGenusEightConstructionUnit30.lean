import FanoThreefolds.APIGenusEightConstructionUnit29
import FanoThreefolds.APIGenusEightConstructionUnit34
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
variable {k : Type u} [Field k]
noncomputable abbrev sumCut (G : (Plane k).IdealSheafData) (J : Lin k → (Plane k).IdealSheafData) {n : ℕ} (L : Fin n → Lin k) := G ⊔ ⨆ i, J (L i)

/-- Construct a flag backwards, replacing the equations by row operations at every shortening. -/
theorem flag_of_chart_tests (G : (Plane k).IdealSheafData) (J : Lin k → (Plane k).IdealSheafData)
    (onCell : ∀ t l, (J l).ideal (affineCell k t) = Ideal.span {Stacks.ProjectiveChart.sectionsChartEquiv k t (dehomLin t l)})
    (good : ∀ {n : ℕ}, (Fin n → Lin k) → Prop)
    (choose : ∀ {n} (L : Fin (n+1) → Lin k), good L → ∃ s : Fin n → k, good (Jets.shorter L s))
    (test : ∀ {n} (L : Fin n → Lin k), good L → ∀ {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j], j.ker = sumCut G J L → SmoothOfRelativeDimension (8-n) (j ≫ projToSpecCoeff k 14))
    {n : ℕ} (L : Fin n → Lin k) (h : good L) : ∃ (Y : Scheme.{u}) (j : Y ⟶ Plane k), LinearFlag G J j n ∧ j.ker = sumCut G J L := by
  induction n with
  | zero => exact ⟨_,_,.base,by simp only [sumCut,iSup_of_empty,sup_bot_eq,Scheme.IdealSheafData.ker_subschemeι]⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := choose L h
    obtain ⟨P,j,flag,ker⟩ := ih (Jets.shorter L s) hs
    let D := (J (L 0)).comap j
    let i := D.subschemeι ≫ j
    letI := flag.closed
    letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ j))
    have image : i.ker = sumCut G J L := by
      rw [sumCut,sumIdeal_shorten J onCell L s,←sup_assoc]
      change (D.subschemeι ≫ j).ker = sumCut G J (Jets.shorter L s) ⊔ J (L 0)
      rw [←ker, Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι]
      dsimp only [D]
      rw [Stacks.IdealSheaf.map_comap_of_isClosedImmersion,sup_comm]
    have sm : SmoothOfRelativeDimension (8-(n+1)) (D.subschemeι ≫ j ≫ projToSpecCoeff k 14) := by rw [← Category.assoc]; exact test L h i image
    exact ⟨_,i,.step flag (L 0) sm,image⟩

noncomputable def sameImageIso {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) [IsClosedImmersion a] [IsClosedImmersion b] (h : b.ker = a.ker) : X ≅ Y :=
  let f := IsClosedImmersion.lift b a h.le
  letI : IsIso f := IsClosedImmersion.isIso_lift b a h
  asIso f

theorem sameImageIso_fac {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) [IsClosedImmersion a] [IsClosedImmersion b] (h : b.ker = a.ker) : (sameImageIso a b h).hom ≫ b = a := IsClosedImmersion.lift_fac _ _ _

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
