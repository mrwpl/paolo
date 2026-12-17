import FanoThreefolds.NativeGenusBoundProductSyzygy
import FanoThreefolds.NativeGenusBoundScrollPowers

/-! Polynomial evaluation of sections on a common open. Trivializing by
tensor products of frames makes the evaluations multiplicative. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.ProjectiveFromSections (resM resO resT nvOpen eq_div div_smul resM_smul)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Point Products

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance scrollEvalTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {q : X ⟶ Spec (.of k)}
  {U : X.Opens}

structure ChartRead (q : X ⟶ Spec (.of k)) (U : X.Opens) where
  ev : Γ(X, U) →+* Polynomial k
  base : ∀ c : k, ev (((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ U le_top) c) =
    algebraMap k (Polynomial k) c

structure ScrollFrame (U : X.Opens) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] where
  sec : Γ(M, ⊤)
  valid : U ≤ nvOpen M sec

namespace ScrollFrame

variable {M N : X.Modules} [Stacks.Ample.IsInvertibleModule X M]
  [Stacks.Ample.IsInvertibleModule X N]

private theorem coeff (a : ChartRead q U) (c : k) :
    a.ev (resO (le_top : U ≤ ⊤)
      (((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ le_top) c)) =
      algebraMap k (Polynomial k) c := by
  let base := (Scheme.ΓSpecIso (.of k)).inv
  have tri : q.appLE ⊤ ⊤ le_top ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
      q.appLE ⊤ U le_top := q.appLE_map le_top (homOfLE (le_top : U ≤ ⊤)).op
  have eq : (base ≫ q.appLE ⊤ ⊤ le_top) ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
      base ≫ q.appLE ⊤ U le_top :=
    (Category.assoc _ _ _).trans
      (congrArg (fun f : Γ(Spec (.of k), ⊤) ⟶ Γ(X, U) => base ≫ f) tri)
  exact (congrArg a.ev (ConcreteCategory.congr_hom eq c)).trans (a.base c)

noncomputable def read (s : ScrollFrame U M) (a : ChartRead q U) :
    globalSectionsOverField k q M →ₗ[k] Polynomial k where
  toFun x := a.ev (Stacks.ProjectiveFromSections.div s.sec s.valid (resT U x))
  map_add' x y := by
    symm
    refine (map_add a.ev _ _).symm.trans (congrArg a.ev ?_)
    apply eq_div
    rw [add_smul,div_smul,div_smul]
    exact (map_add (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x y).symm
  map_smul' c x := by
    let r : Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ le_top) c
    let t := Stacks.ProjectiveFromSections.div s.sec s.valid (resT U x)
    change a.ev (Stacks.ProjectiveFromSections.div s.sec s.valid
      (resT U (r • (show Γ(M, ⊤) from x)))) = c • a.ev t
    have eq : resO (le_top : U ≤ ⊤) r * t =
        Stacks.ProjectiveFromSections.div s.sec s.valid
          (resT U (r • (show Γ(M, ⊤) from x))) := by
      apply eq_div
      rw [mul_smul,show t • resT U s.sec = resT U x from div_smul _ _ _]
      exact (resM_smul (le_top : U ≤ ⊤) r (show Γ(M, ⊤) from x)).symm
    exact (congrArg a.ev eq.symm).trans ((map_mul a.ev _ _).trans
      ((congrArg (· * a.ev t) (coeff a c)).trans (Algebra.smul_def c (a.ev t)).symm))

theorem read_eq (s : ScrollFrame U M) (a : ChartRead q U)
    (x : globalSectionsOverField k q M) {r : Γ(X, U)}
    (h : r • resT U s.sec = resT U x) : s.read a x = a.ev r :=
  congrArg a.ev (eq_div s.sec s.valid h).symm

theorem one_mem (s : ScrollFrame U M) (a : ChartRead q U) :
    1 ∈ LinearMap.range (s.read a) := by
  exact ⟨s.sec,(s.read_eq a s.sec (one_smul _ _)).trans (map_one a.ev)⟩

noncomputable def pair (s : ScrollFrame U M) (t : ScrollFrame U N) :
    ScrollFrame U (Scheme.Modules.tensorObj M N) where
  sec := Stacks.SheafOfModules.tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤)
    M N s.sec t.sec
  valid := (le_inf s.valid t.valid).trans
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt M N s.sec t.sec).ge

theorem read_pair (s : ScrollFrame U M) (t : ScrollFrame U N) (a : ChartRead q U)
    (x : globalSectionsOverField k q M) (y : globalSectionsOverField k q N) :
    (s.pair t).read a (Stacks.SheafOfModules.tensorSectionsAt X.sheaf.obj
      X.ringCatSheaf.property (op ⊤) M N x y) = s.read a x * t.read a y := by
  have eq := Stacks.SectionProduct.map_tensorSectionsAt M N
    (homOfLE (le_top : U ≤ ⊤)) (show Γ(M, ⊤) from x) (show Γ(N, ⊤) from y)
  have ratios := (congrArg (Stacks.ProjectiveFromSections.div
    (L := Scheme.Modules.tensorObj M N) (s.pair t).sec (s.pair t).valid) eq).trans
    (Stacks.SectionProduct.div_tensorSectionsAt M N s.sec t.sec s.valid t.valid
      (resT U x) (resT U y))
  exact (congrArg a.ev ratios).trans (map_mul a.ev _ _)

theorem read_square (s : ScrollFrame U M) (a : ChartRead q U)
    (x y : globalSectionsOverField k q M) :
    (s.pair s).read a (productMap q M x y) = s.read a x * s.read a y := by
  rw [productMap_apply]
  exact s.read_pair s a x y

theorem mul_mem (s : ScrollFrame U M) (t : ScrollFrame U N) (a : ChartRead q U)
    {x y : Polynomial k} (hx : x ∈ LinearMap.range (s.read a))
    (hy : y ∈ LinearMap.range (t.read a)) :
    x * y ∈ LinearMap.range ((s.pair t).read a) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨_,s.read_pair t a u v⟩

theorem grid (s : ScrollFrame U M) (t : ScrollFrame U N) (a : ChartRead q U)
    (x : Polynomial.X ∈ LinearMap.range (s.read a))
    (xx : Polynomial.X ^ 2 ∈ LinearMap.range (s.read a))
    (z : Polynomial.X ^ 5 ∈ LinearMap.range (t.read a)) :
    scrollSpace k 3 3 ≤ LinearMap.range ((s.pair (t.pair t)).read a) := by
  have left (i : ℕ) (hi : i < 3) : Polynomial.X ^ i ∈ LinearMap.range (s.read a) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [pow_zero]; exact s.one_mem a
    · rw [pow_one]; exact x
    · exact xx
  have right (j : ℕ) (hj : j < 3) : Polynomial.X ^ (5*j) ∈
      LinearMap.range ((t.pair t).read a) := by
    rw [pow_mul]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · rw [pow_zero]; exact (t.pair t).one_mem a
    · rw [pow_one]; simpa only [mul_one] using t.mul_mem t a z (t.one_mem a)
    · rw [pow_two]; exact t.mul_mem t a z z
  apply scrollSpace_le
  intro i j hi hj
  rw [pow_add]
  exact s.mul_mem (t.pair t) a (left i hi) (right j hj)

end ScrollFrame
end FanoThreefolds.PanelE.GenusBound.Conic
