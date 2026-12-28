import RationalCurves.SheafFrames

/-! Glue a restriction-compatible comparison on a basis into an isomorphism
of module sheaves, using the given sheaf axioms on arbitrary opens. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {A B : X.Opens} {L N : X.Modules}

structure BasisComparison (L N : X.Modules) where
  good : X.Opens → Prop
  down : ∀ {A B : X.Opens}, good A → B ≤ A → good B
  cover : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ good V
  linear : ∀ A, good A → Γ(L,A) ≃ₗ[Γ(X,A)] Γ(N,A)
  comm : ∀ {A B} (a : good A) (h : B ≤ A) (v : Γ(L,A)),
    linear B (down a h) (L.res h v) = N.res h (linear A a v)

namespace BasisComparison
variable (e : BasisComparison L N)

def symm : BasisComparison N L where
  good := e.good
  down := e.down
  cover := e.cover
  linear A a := (e.linear A a).symm
  comm a h v := by
    apply (e.linear _ (e.down a h)).injective
    rw [LinearEquiv.apply_symm_apply, e.comm a h, LinearEquiv.apply_symm_apply]

abbrev pieces (A : X.Opens) := {V : X.Opens // V ≤ A ∧ e.good V}

theorem covers (A : X.Opens) : A ≤ iSup (fun i : e.pieces A => i.val) := by
  intro x hx
  obtain ⟨V, hv, g⟩ := e.cover x
  exact Opens.mem_iSup.mpr ⟨⟨A ⊓ V, inf_le_left, e.down g inf_le_right⟩, hx, hv⟩

theorem extOn {F : X.Modules} {s t : Γ(F,A)}
    (h : ∀ (B : X.Opens) (i : B ≤ A), e.good B → F.res i s = F.res i t) : s = t := by
  let Q : TopCat.Sheaf Ab X := ⟨_, F.isSheaf⟩
  exact Q.eq_of_locally_eq' (fun i : e.pieces A => i.val) A
    (fun i => homOfLE i.property.1) (e.covers A) s t (fun i => h i.val i.property.1 i.property.2)

theorem exists_image (s : Γ(L,A)) : ∃ t : Γ(N,A),
    ∀ (B : X.Opens) (i : B ≤ A) (b : e.good B), N.res i t = e.linear _ b (L.res i s) := by
  let S : ∀ i : e.pieces A, Γ(N,i.val) := fun i => e.linear _ i.property.2 (L.res i.property.1 s)
  have hc : TopCat.Presheaf.IsCompatible N.presheaf (fun i : e.pieces A => i.val) S := by
    intro i j
    exact (e.comm i.property.2 (inf_le_left : i.val ⊓ j.val ≤ i.val) _).symm.trans
      (by rw [L.res_res, ← L.res_res (inf_le_right : i.val ⊓ j.val ≤ j.val) j.property.1]
          exact e.comm j.property.2 inf_le_right _)
  let Q : TopCat.Sheaf Ab X := ⟨_, N.isSheaf⟩
  obtain ⟨t, ht, -⟩ := Q.existsUnique_gluing' _ A (fun i => homOfLE i.property.1) (e.covers A) _ hc
  exact ⟨t, fun B i b => ht ⟨B,i,b⟩⟩

def value (s : Γ(L,A)) : Γ(N,A) := (e.exists_image s).choose

theorem value_res (s : Γ(L,A)) (i : B ≤ A) (b : e.good B) :
    N.res i (e.value s) = e.linear B b (L.res i s) :=
  (e.exists_image s).choose_spec B i b

def lin (A : X.Opens) : Γ(L,A) →ₗ[Γ(X,A)] Γ(N,A) where
  toFun := e.value
  map_add' s t := by
    apply e.extOn
    intro B i b
    have hl : L.res i (s+t) = L.res i s + L.res i t := (sectionRes L i).map_add _ _
    have hn : N.res i (e.value s + e.value t) = N.res i (e.value s) + N.res i (e.value t) :=
      (sectionRes N i).map_add _ _
    rw [e.value_res _ i b, hl, hn, map_add, e.value_res _ i b, e.value_res _ i b]
  map_smul' r s := by
    apply e.extOn
    intro B i b
    rw [e.value_res _ i b, L.res_smul, N.res_smul, map_smul, e.value_res _ i b]
    rfl

theorem natural (h : B ≤ A) (s : Γ(L,A)) : e.value (L.res h s) = N.res h (e.value s) := by
  apply e.extOn
  intro C i c
  rw [e.value_res _ i c, L.res_res, N.res_res, e.value_res _ _ c]

def hom : L ⟶ N where
  val := {
    app := fun A => ModuleCat.ofHom (e.lin A.unop)
    naturality := by
      intro A B f
      ext s
      exact e.natural f.unop.le s }

theorem symm_comp (s : Γ(L,A)) : e.symm.value (e.value s) = s := by
  apply e.extOn
  intro B i b
  rw [e.symm.value_res _ i b, e.value_res _ i b]
  exact (e.linear _ b).symm_apply_apply _

def iso : L ≅ N where
  hom := e.hom
  inv := e.symm.hom
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro A
    ext s
    exact e.symm_comp s
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro A
    ext s
    exact e.symm.symm_comp s

theorem iso_on (a : e.good A) (s : Γ(L,A)) :
    e.iso.hom.app A s = e.linear A a s := by
  have h := e.value_res s (le_refl A) a
  rw [N.res_self, L.res_self] at h
  exact h

end BasisComparison
end
end RationalCurves
