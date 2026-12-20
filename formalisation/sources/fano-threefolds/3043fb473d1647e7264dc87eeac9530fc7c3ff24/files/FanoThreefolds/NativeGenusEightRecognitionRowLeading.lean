import FanoThreefolds.NativeGenusEightRecognitionRowLift
import FanoThreefolds.NativeGenusEightRecognitionIndependentValues

open Matrix

universe u v w z w' v'
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Type w} [AddCommGroup V] [Module k V]
    {U : Type w'} [AddCommGroup U] [Module k U]
    {W : Type z} [AddCommGroup W] [Module k W]
    {B : Type v'} [AddCommGroup B] [Module k B]

def leadingMinors {A : Type*} [CommRing A] (x : Fin 3 → A) : Fin 6 → A :=
  ![x 0*x 0,x 0*x 1,x 0*x 2,x 1*x 1 - x 0*x 2,x 1*x 2,x 2*x 2]

theorem leading_rows {A : Type*} [CommRing A] (x : Fin 3 → A) :
    front (leadingMinors x) (first x) = 0 ∧ front (leadingMinors x) (second x) = 0 := by
  constructor <;> funext i <;> fin_cases i <;> simp [front,leadingMinors,first,second] <;> ring

def mixed (m : V → U → B) (y : Fin 6 → V) (t : Fin 4 → U) : Fin 4 → B :=
  ![m (y 3) (t 0) - m (y 1) (t 1) + m (y 0) (t 2),
    m (y 4) (t 0) - m (y 2) (t 1) + m (y 0) (t 3),
    m (y 5) (t 0) - m (y 2) (t 2) + m (y 1) (t 3),
    m (y 5) (t 1) - m (y 4) (t 2) + m (y 3) (t 3)]

theorem mixed_map (m : V → U → B) (y : Fin 6 → V) (t : Fin 4 → U)
    (D : B →ₗ[k] R) (E : V → R) (F : U → R) (prod : ∀ x u, D (m x u) = E x * F u) :
    D ∘ mixed m y t = front (E ∘ y) (F ∘ t) := by
  funext i
  fin_cases i <;> simp [front,mixed,prod,mul_comm]

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Vanishing on the exceptional plane allows the cubic row products
to be divided once more by its canonical section. -/
theorem lift_leading_rows (m : V → U → B) (y : Fin 6 → V) (t : Fin 3 → U)
    (J : V →ₗ[k] U) (F : U →ₗ[k] R) (T : W →ₗ[k] R)
    (D : B →ₗ[k] R) (prod : ∀ x u, D (m x u) = F (J x) * F u)
    (E : V → A) (L : U →ₗ[k] A) (M : B →ₗ[k] A)
    (lead : ∀ x u, M (m x u) = E x * L u)
    (divide : ∀ b, M b = 0 → ∃ w, T w = D b)
    (eq : E ∘ y = leadingMinors (L ∘ t))
    (correct : ∀ a : Fin 4 → R, (∀ i, ∃ w, T w = front ((F ∘ J) ∘ y) a i) →
      ∃ l : Fin 4 → V, front ((F ∘ J) ∘ y) (a - (F ∘ J) ∘ l) = 0) :
    ∃ l n : Fin 4 → V,
      front ((F ∘ J) ∘ y) (F ∘ (first t - J ∘ l)) = 0 ∧
      front ((F ∘ J) ∘ y) (F ∘ (second t - J ∘ n)) = 0 := by
  have step (a : Fin 4 → U) (ha : front (E ∘ y) (L ∘ a) = 0) :
      ∃ l : Fin 4 → V, front ((F ∘ J) ∘ y) (F ∘ (a - J ∘ l)) = 0 := by
    have h := (mixed_map m y a M E L lead).trans ha
    have g := mixed_map m y a D (F ∘ J) F prod
    have lift (i) : ∃ w, T w = front ((F ∘ J) ∘ y) (F ∘ a) i := by
      obtain ⟨w,hw⟩ := divide (mixed m y a i) (congrFun h i)
      exact ⟨w,hw.trans (congrFun g i)⟩
    obtain ⟨l,hl⟩ := correct (F ∘ a) lift
    have sub : F ∘ (a - J ∘ l) = F ∘ a - (F ∘ J) ∘ l := by
      funext i
      exact map_sub F _ _
    exact ⟨l,by rw [sub]; exact hl⟩
  have lf : L ∘ first t = first (L ∘ t) := by
    funext i; fin_cases i <;> simp [first]
  have ls : L ∘ second t = second (L ∘ t) := by
    funext i; fin_cases i <;> simp [second]
  obtain ⟨l,hl⟩ := step (first t) (by rw [eq,lf]; exact (leading_rows _).1)
  obtain ⟨n,hn⟩ := step (second t) (by rw [eq,ls]; exact (leading_rows _).2)
  exact ⟨l,n,hl,hn⟩

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
