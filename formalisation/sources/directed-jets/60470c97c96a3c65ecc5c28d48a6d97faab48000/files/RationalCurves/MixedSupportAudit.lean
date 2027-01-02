import RationalCurves.VanishingOnSupport

/-! Check mixed vanishing transfer without the local vanishing predicate. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem vanishing_transfer_expanded {X : Scheme.{u}} [IsNoetherian X]
    (A B : X.Modules) [A.IsLineBundle] [B.IsLineBundle]
    {F G : X.Modules} [F.IsCoherent] [G.IsCoherent] (x : X)
    (φ : F ⟶ G) (hφ : Function.Bijective ((stalkFunctor x).map φ).hom)
    (h : ∀ y : X, x ∉ closure {y} → ∀ M : (X.pointClosure y).Modules, M.IsCoherent →
      ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b → ∀ q : ℕ, 0 < q →
        Subsingleton (Sheaf.H (Scheme.Modules.tensor M (Scheme.Modules.tensor
          (tensorPow ((Scheme.Modules.pullback (X.pointClosureι y)).obj A) a)
          (tensorPow ((Scheme.Modules.pullback (X.pointClosureι y)).obj B) b))).toAddCommGrpSheaf q)) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a+b →
      (∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H (Scheme.Modules.tensor F
        (Scheme.Modules.tensor (tensorPow A a) (tensorPow B b))).toAddCommGrpSheaf q)) →
      ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H (Scheme.Modules.tensor G
        (Scheme.Modules.tensor (tensorPow A a) (tensorPow B b))).toAddCommGrpSheaf q) :=
  Positivity.off_point A B x φ hφ h

#check Positivity.off_point
#check Positivity.induction_integral
#check vanishing_transfer_expanded
#print axioms vanishing_transfer_expanded
#print axioms Positivity.Acyclic
#print axioms Positivity.Acyclic.iso
#print axioms Positivity.Acyclic.zero
#print axioms Positivity.Acyclic.exact
#print axioms Positivity.coherent_twist
#print axioms Positivity.exact_twist
#print axioms Positivity.acyclic_zero_twist
#print axioms Positivity.blend
#print axioms Positivity.Mixed
#print axioms Positivity.mixed_exact
#print axioms Positivity.mixed_zero
#print axioms Positivity.Mixed.iso
#print axioms Positivity.commute
#print axioms Positivity.Mixed.symm
#print axioms Positivity.Acyclic.push
#print axioms Positivity.pull_blend
#print axioms Positivity.mixed_push
#print axioms Positivity.mixed_support
#print axioms Positivity.transfer
#print axioms Positivity.eventual_transfer
#print axioms Positivity.off_point
#print axioms Positivity.range_closure
#print axioms Positivity.induction_integral

end
end RationalCurves
