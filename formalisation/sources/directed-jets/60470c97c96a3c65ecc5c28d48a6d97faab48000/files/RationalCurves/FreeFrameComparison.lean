import RationalCurves.SeedChartTest
import RationalCurves.CoordinatePullback

/-! The seed and all jet blocks are expressed in the same line frame.
The change of frame is pulled back from X, hence constant in the
relative tangent directions. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)

variable (Q : d.Chart n r) {B : X.Opens}
  (a : B ≤ P.c.base) (b : B ≤ Q.c.base)

def ratio := Q.frame.coord b ((M d.e).res a P.generator)

theorem ratio_eq :
    P.ratio Q a b • (M d.e).res b Q.generator = (M d.e).res a P.generator :=
  Q.frame.coord_smul_frame _ _

theorem ratio_self : P.ratio P a a = 1 := P.frame.coord_frame a

theorem ratio_mul (T : d.Chart n r) (h : B ≤ T.c.base) :
    P.ratio Q a b * Q.ratio T b h = P.ratio T a h := by
  symm
  apply T.frame.coord_unique
  rw [mul_smul,Q.ratio_eq,P.ratio_eq]

theorem ratio_unit : IsUnit (P.ratio Q a b) :=
  ⟨⟨_, Q.ratio P b a, (P.ratio_mul Q a b P a).trans (P.ratio_self a),
    (Q.ratio_mul P b a Q b).trans (Q.ratio_self b)⟩,rfl⟩

theorem ratio_res {C : X.Opens} (h : C ≤ B) :
    restriction h (P.ratio Q a b) = P.ratio Q (h.trans a) (h.trans b) := by
  exact (Q.frame.coord_map h b _).symm.trans (by rw [res_res]; rfl)

variable {W : (punctured d.equations).Opens} (u : W ≤ P.c.domain) (v : W ≤ Q.c.domain)

theorem generator_pull (h : W ≤ parameter d.equations ⁻¹ᵁ B) :
    (fibreLine d.equations).res u P.generatorOn =
      pullbackSectionsOn (parameter d.equations) (M d.e) B W h ((M d.e).res a P.generator) := by
  change (fibreLine d.equations).res u (pullbackSectionsOn _ _ _ _ P.fst P.generator) = _
  exact pullbackSectionsOn_restrict _ _ P.fst h a u P.generator

theorem w_coordinates (j : Fin (d.N+1)) :
    restriction u (P.w j) • (fibreLine d.equations).res u P.generatorOn =
      (fibreLine d.equations).res (show W ≤ ⊤ from le_top) (tupleSection d.equations j) := by
  have h := P.trivialize.coord_smul_frame le_rfl
    ((fibreLine d.equations).res le_top (tupleSection d.equations j))
  rw [res_self] at h
  have h' := congrArg ((fibreLine d.equations).res u) h
  rw [res_smul] at h'
  exact h'.trans ((fibreLine d.equations).res_res u le_top _)

theorem w_change (h : W ≤ parameter d.equations ⁻¹ᵁ B) (j : Fin (d.N+1)) :
    restriction v (Q.w j) = ((parameter d.equations).appLE _ _ h).hom (P.ratio Q a b) *
      restriction u (P.w j) := by
  have e : (fibreLine d.equations).res u P.generatorOn =
      ((parameter d.equations).appLE _ _ h).hom (P.ratio Q a b) •
        (fibreLine d.equations).res v Q.generatorOn := by
    rw [P.generator_pull a u h,Q.generator_pull b v h,← pullbackSectionsOn_smul_native,
      P.ratio_eq Q a b]
  apply (Q.trivialize W v).1
  change _ • (fibreLine d.equations).res v Q.generatorOn =
    (_ * _) • (fibreLine d.equations).res v Q.generatorOn
  rw [Q.w_coordinates,mul_comm,mul_smul,← e,P.w_coordinates]

end Data.Chart
end Cone
end
end RationalCurves
