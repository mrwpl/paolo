import RationalCurves.CoordinateDualSections

/-! An intrinsic splitting of vector fields on an affine trivializing
open gives the cotangent sections used for the Pfaffian calculation. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Module
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Scheme.{u}} {T V : X.Modules} {U A : X.Opens} {r n : ℕ}
  {i : V ⟶ dualSheaf T}

def SplitsOn (i : V ⟶ dualSheaf T) (A : X.Opens) : Prop :=
  ∃ ρ : Γ(dualSheaf T,A) →ₗ[Γ(X,A)] Γ(V,A), ∀ v, ρ (i.app A v) = v

theorem of_split (G : BundleFrame T U (Fin n)) (F : BundleFrame V U (Fin r))
    (h : SplitsOn i U) : Nonempty (SplitFrame i U r) := by
  obtain ⟨ρ,hρ⟩ := h
  choose v hv using fun a => G.represent (((F.basis U le_rfl).coord a).comp ρ)
  refine ⟨F,v, fun a b => ?_⟩
  change dualPair (i.app U (F.basis U le_rfl b)) le_rfl (v a) = _
  rw [hv, LinearMap.comp_apply, hρ, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

def SplitFrame.project (F : SplitFrame i U r) (a : A ≤ U) :
    Γ(dualSheaf T,A) →ₗ[Γ(X,A)] Γ(V,A) :=
  ∑ j, (BundleFrame.pairing (T := T) (U := A) (T.res a (F.coframe j))).smulRight
    (F.fields.basis A a j)

theorem SplitFrame.split (F : SplitFrame i U r) (a : A ≤ U) : SplitsOn i A := by
  refine ⟨F.project a,?_⟩
  let f : Γ(V,A) →ₗ[Γ(X,A)] Γ(dualSheaf T,A) := (i.val.app (Opposite.op A)).hom
  suffices (F.project a).comp f = LinearMap.id from fun v => DFunLike.congr_fun this v
  apply (F.fields.basis A a).ext
  intro j
  simp only [LinearMap.comp_apply, project, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  change (∑ b, dualPair (i.app A (F.fields.basis A a j)) le_rfl (T.res a (F.coframe b)) •
    F.fields.basis A a b) = _
  simp [F.duality]

theorem splitFrame_iff (G : BundleFrame T U (Fin n)) :
    Nonempty (SplitFrame i U r) ↔ RankOn V U r ∧ SplitsOn i U :=
  ⟨fun ⟨F⟩ => ⟨⟨F.fields⟩,F.split le_rfl⟩,
    fun ⟨⟨F⟩,h⟩ => of_split G F h⟩

end
end RationalCurves.Pfaffian
