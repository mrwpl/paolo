import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic

open CategoryTheory Module
universe u v
namespace FanoThreefolds.PanelB

/-- The homogeneous components before and after reducing by a regular linear
parameter. Degree zero injects into the quotient since negative degrees vanish. -/
structure GradedLinearReduction (k : Type u) [Field k] where
  up : ℕ → ModuleCat.{v} k
  down : ℕ → ModuleCat.{v} k
  shift : ∀ n, up n ⟶ up (n+1)
  reduce : ∀ n, up n ⟶ down n
  onto : ∀ n, Function.Surjective (reduce n)
  zero_injective : Function.Injective (reduce 0)
  exact : ∀ n, Function.Exact (shift n) (reduce (n+1))
  regular : ∀ n, Function.Injective (shift n)

namespace GradedLinearReduction
variable {k : Type u} [Field k] {A B : GradedLinearReduction.{u,v} k}

/-- A homogeneous map between two modules with their linear-parameter
reductions. The equalities use the actual degree shifts and reductions. -/
structure Map (A B : GradedLinearReduction.{u,v} k) where
  up : ∀ n, A.up n ⟶ B.up n
  down : ∀ n, A.down n ⟶ B.down n
  shift_comm : ∀ n x, up (n+1) (A.shift n x) = B.shift n (up n x)
  reduce_comm : ∀ n x, down n (A.reduce n x) = B.reduce n (up n x)

/-- Homogeneous Nakayama by induction: generators of the parameter
quotient of the target lift to generators of the original graded target. -/
theorem surjective_of_reduction (f : Map A B) (onto : ∀ n, Function.Surjective (f.down n)) :
    ∀ n, Function.Surjective (f.up n) := by
  intro n
  induction n with
  | zero =>
    intro y
    obtain ⟨x,hx⟩ := onto 0 (B.reduce 0 y)
    obtain ⟨z,rfl⟩ := A.onto 0 x
    exact ⟨z,B.zero_injective ((f.reduce_comm 0 z).symm.trans hx)⟩
  | succ n ih =>
    intro y
    obtain ⟨x,hx⟩ := onto _ (B.reduce _ y)
    obtain ⟨z,rfl⟩ := A.onto _ x
    have zero : B.reduce _ (y - f.up _ z)=0 := by
      rw [map_sub,← f.reduce_comm, hx,sub_self]
    obtain ⟨v,hv⟩ := ((B.exact n) _).1 zero
    obtain ⟨w,rfl⟩ := ih v
    refine ⟨z + A.shift n w,?_⟩
    rw [map_add,f.shift_comm,hv]
    abel

private def kernelMap {V W V' W' : ModuleCat.{v} k} (f : V ⟶ W) (g : V' ⟶ W')
    (l : V ⟶ V') (r : W ⟶ W') (comm : ∀ x, g (l x) = r (f x)) :
    ModuleCat.of k (LinearMap.ker f.hom) ⟶ ModuleCat.of k (LinearMap.ker g.hom) :=
  ModuleCat.ofHom ((l.hom.comp (LinearMap.ker f.hom).subtype).codRestrict _ fun x => by
    change g (l x.val) = 0
    rw [comm,show f x.val=0 from x.property,map_zero])

/-- Every homogeneous relation modulo the parameter is the reduction of a
genuine homogeneous relation. The relations themselves have injective
parameter multiplication and the expected quotient in every degree.
This permits another application to the next syzygy module. -/
def kernelReduction (f : Map A B) (onto : ∀ n, Function.Surjective (f.down n)) :
    GradedLinearReduction.{u,v} k where
  up n := ModuleCat.of k (LinearMap.ker (f.up n).hom)
  down n := ModuleCat.of k (LinearMap.ker (f.down n).hom)
  shift n := kernelMap (f.up n) (f.up (n+1)) (A.shift n) (B.shift n) (f.shift_comm n)
  reduce n := kernelMap (f.up n) (f.down n) (A.reduce n) (B.reduce n) (f.reduce_comm n)
  onto n := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := A.onto n y
    have killed : B.reduce n (f.up n x)=0 := (f.reduce_comm n x).symm.trans hy
    cases n with
    | zero =>
      have zero : f.up 0 x = 0 := B.zero_injective (killed.trans (map_zero _).symm)
      exact ⟨⟨x,zero⟩,Subtype.ext rfl⟩
    | succ n =>
      obtain ⟨v,hv⟩ := (B.exact n _).1 killed
      obtain ⟨w,rfl⟩ := surjective_of_reduction f onto n v
      have zero : f.up (n+1) (x-A.shift n w)=0 := by rw [map_sub, f.shift_comm,hv,sub_self]
      refine ⟨⟨_,zero⟩,Subtype.ext ?_⟩
      change A.reduce (n+1) (x - A.shift n w) = A.reduce (n+1) x
      rw [map_sub,(A.exact n _).2 ⟨w,rfl⟩,sub_zero]
  zero_injective := by
    intro x y eq
    apply Subtype.ext
    exact A.zero_injective (congrArg Subtype.val eq)
  exact n := by
    intro y
    constructor
    · intro eq
      have zero : A.reduce (n+1) y.val = 0 := congrArg Subtype.val eq
      obtain ⟨x,hx⟩ := (A.exact n y.val).1 zero
      have killed : B.shift n (f.up n x)=0 := by
        rw [← f.shift_comm,hx]
        exact y.property
      have member : f.up n x=0 := B.regular n (killed.trans (map_zero _).symm)
      exact ⟨⟨x,member⟩,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      apply Subtype.ext
      exact (A.exact n _).2 ⟨x.val,rfl⟩
  regular n := by
    intro x y eq
    apply Subtype.ext
    exact A.regular n (congrArg Subtype.val eq)

/-- If a map between two modules reduced by a regular linear parameter is
injective in every residual degree, it is injective before reduction.
This closes the left end of a freely lifted graded resolution. -/
theorem injective_of_reduction (f : Map A B) (inj : ∀ n, Function.Injective (f.down n)) :
    ∀ n, Function.Injective (f.up n) := by
  suffices zero : ∀ n (x : A.up n), f.up n x=0 → x=0 by
    intro n x y e
    apply sub_eq_zero.mp
    apply zero n
    rw [map_sub,e,sub_self]
  intro n
  induction n with
  | zero =>
    intro x hx
    apply A.zero_injective
    rw [map_zero]
    apply inj 0
    rw [f.reduce_comm,hx,map_zero,map_zero]
  | succ n ih =>
    intro x hx
    have eq : A.reduce (n+1) x = 0 := by
      apply inj (n+1)
      rw [f.reduce_comm,hx,map_zero,map_zero]
    obtain ⟨w,rfl⟩ := (A.exact n x).1 eq
    have h : B.shift n (f.up n w)=0 := (f.shift_comm n w).symm.trans hx
    rw [ih w (B.regular n (h.trans (map_zero _).symm)),map_zero]

end GradedLinearReduction
end FanoThreefolds.PanelB
