import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FreeTower.Hyperplane
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DelPezzo

noncomputable section

/-- The affine pencil of closed subschemes with equation s + z t = 0, over the original X. -/
def affinePencilIncidence {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s t : Γ(L, ⊤)) : (AffineSpace (ULift.{u} Unit) X).IdealSheafData :=
  let p := AffineSpace (ULift.{u} Unit) X ↘ X
  zeroScheme _ ((Scheme.Modules.pullback p).obj L)
    (∑ i : Fin 2, (![1, AffineSpace.coord X (ULift.up ())] i : Γ(AffineSpace (ULift.{u} Unit) X, ⊤)) •
      pullbackGlobalSections p L (![s,t] i))

/-- Evaluating the affine pencil at a function gives its scheme-theoretic zero scheme. -/
theorem affinePencilIncidence_comap {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s t : Γ(L, ⊤)) (r : Γ(X, ⊤)) :
    (affinePencilIncidence L s t).comap
      (AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => r)) =
        zeroScheme X L (s + r • t) := by
  let p := AffineSpace (ULift.{u} Unit) X ↘ X
  let j := AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => r)
  let c : Fin 2 → Γ(AffineSpace (ULift.{u} Unit) X, ⊤) :=
    ![1, AffineSpace.coord X (ULift.up ())]
  let a : Fin 2 → Γ(X, ⊤) := ![1, r]
  have hc (i : Fin 2) : j.appTop (c i) = a i := by
    fin_cases i <;> simp [a, c, j]
  exact (Stacks.Bertini.zeroScheme_sum_smul_comap L p j (𝟙 X)
    (AffineSpace.homOfVector_over _ _) c a hc ![s,t]).symm.trans
    (zeroScheme_eq_of_iso (L := (Scheme.Modules.pullback (𝟙 X)).obj L) (M := L)
      ((Scheme.Modules.pullbackId X).app L) (by
        simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, one_smul, map_add, Scheme.Modules.Hom.app_smul]
        exact congrArg₂ (· + ·) (Stacks.Chow.FreeTower.pullbackGlobalSections_id L s)
          (congrArg (r • ·) (Stacks.Chow.FreeTower.pullbackGlobalSections_id L t))))

/-- Evaluation at zero commutes with arbitrary change of the base scheme in the affine line. -/
theorem isPullback_affineLine_zeroSection {X S : Scheme.{u}} (f : X ⟶ S) :
    IsPullback (AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => 0))
      f (AffineSpace.map (ULift.{u} Unit) f)
      (AffineSpace.homOfVector (𝟙 S) (fun _ : ULift.{u} Unit => 0)) := by
  refine IsPullback.of_right (h₁₂ := AffineSpace (ULift.{u} Unit) X ↘ X) ?_ ?_
    (AffineSpace.isPullback_map f).flip
  · simp only [AffineSpace.homOfVector_over]
    exact IsPullback.of_id_fst
  · apply AffineSpace.hom_ext
    · simp
    · intro i
      change (AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => (0 : Γ(X, ⊤)))).appTop
            ((AffineSpace.map (ULift.{u} Unit) f).appTop (AffineSpace.coord S i)) =
          f.appTop ((AffineSpace.homOfVector (𝟙 S) (fun _ : ULift.{u} Unit => (0 : Γ(S, ⊤)))).appTop
            (AffineSpace.coord S i))
      rw [AffineSpace.map_appTop_coord, AffineSpace.homOfVector_appTop_coord,
        AffineSpace.homOfVector_appTop_coord, map_zero]

/-- The member over zero is the actual zero subscheme of s, also over the original base. -/
theorem exists_isPullback_affinePencil_zero {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s t : Γ(L, ⊤)) :
    let Z := affinePencilIncidence L s t
    ∃ j : (zeroScheme X L s).subscheme ⟶ Z.subscheme,
      IsPullback j ((zeroScheme X L s).subschemeι ≫ f)
        (Z.subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f)
        (AffineSpace.homOfVector (𝟙 S) (fun _ : ULift.{u} Unit => 0)) := by
  let e := AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => 0)
  let Z := affinePencilIncidence L s t
  have hZ : Z.comap e = zeroScheme X L s := by
    simpa using affinePencilIncidence_comap L s t (0 : Γ(X, ⊤))
  have h : ∃ j : (zeroScheme X L s).subscheme ⟶ Z.subscheme,
      IsPullback j (zeroScheme X L s).subschemeι Z.subschemeι e := by
    rw [← hZ]
    exact ⟨_, (Stacks.Bertini.isPullback_subschemeι_comap Z e).flip⟩
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.paste_vert (isPullback_affineLine_zeroSection f)⟩

/-- The distinguished Cartier member maps to the incidence by its actual zero-coordinate
graph in the ambient affine line over X. -/
theorem exists_affinePencil_cartier_graph {X : Scheme.{u}} (D : X.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (t : Γ(Stacks.Divisors.modulesInvertibleSheaf D, ⊤)) :
    let Z := affinePencilIncidence (Stacks.Divisors.modulesInvertibleSheaf D)
      (Stacks.Divisors.canonicalSection D) t
    ∃ j : D.subscheme ⟶ Z.subscheme, j ≫ Z.subschemeι = D.subschemeι ≫
      AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => 0) := by
  let e := AffineSpace.homOfVector (𝟙 X) (fun _ : ULift.{u} Unit => 0)
  let Z := affinePencilIncidence (Stacks.Divisors.modulesInvertibleSheaf D)
    (Stacks.Divisors.canonicalSection D) t
  have he : Z.comap e = D := by
    refine (affinePencilIncidence_comap (Stacks.Divisors.modulesInvertibleSheaf D)
      (Stacks.Divisors.canonicalSection D) t (0 : Γ(X, ⊤))).trans ?_
    refine (congrArg (zeroScheme X (Stacks.Divisors.modulesInvertibleSheaf D)) ?_).trans
      (Stacks.Divisors.zeroScheme_canonicalSection' D)
    exact (congrArg (Stacks.Divisors.canonicalSection D + ·) (zero_smul (Γ(X, ⊤)) t)).trans
      (add_zero _)
  suffices ∀ J : X.IdealSheafData, J = Z.comap e → ∃ j : J.subscheme ⟶ Z.subscheme,
      j ≫ Z.subschemeι = J.subschemeι ≫ e from this D he.symm
  rintro _ rfl
  exact ⟨_, (Stacks.Bertini.isPullback_subschemeι_comap Z e).w.symm⟩

/-- Starting with the canonical section of a Cartier divisor preserves the complete defining
ideal in the distinguished fibre, with its scheme structure. -/
theorem exists_isPullback_affinePencil_cartier {X S : Scheme.{u}} (f : X ⟶ S)
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (t : Γ(Stacks.Divisors.modulesInvertibleSheaf D, ⊤)) :
    let Z := affinePencilIncidence (Stacks.Divisors.modulesInvertibleSheaf D)
      (Stacks.Divisors.canonicalSection D) t
    ∃ j : D.subscheme ⟶ Z.subscheme, IsPullback j (D.subschemeι ≫ f)
      (Z.subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f)
      (AffineSpace.homOfVector (𝟙 S) (fun _ : ULift.{u} Unit => 0)) := by
  let Z := affinePencilIncidence (Stacks.Divisors.modulesInvertibleSheaf D)
    (Stacks.Divisors.canonicalSection D) t
  let P (I : X.IdealSheafData) := ∃ j : I.subscheme ⟶ Z.subscheme, IsPullback j (I.subschemeι ≫ f)
    (Z.subschemeι ≫ AffineSpace.map (ULift.{u} Unit) f)
    (AffineSpace.homOfVector (𝟙 S) (fun _ : ULift.{u} Unit => 0))
  exact Eq.mp (congrArg P (Stacks.Divisors.zeroScheme_canonicalSection' D))
    (exists_isPullback_affinePencil_zero f (Stacks.Divisors.modulesInvertibleSheaf D)
      (Stacks.Divisors.canonicalSection D) t)

end

end DelPezzo
