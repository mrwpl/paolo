import FanoThreefolds.APIGenusEightConstructionUnit47

universe u v w z
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open API20261208.GenusEight

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]
    {R : Type z} [CommRing R] [Algebra k R]

/-- Vanishing of the fifteen quadrics is independent of the domain
chosen to read the sections, provided products are detected. -/
theorem transfer (μ : V →ₗ[k] V →ₗ[k] W) (a : Fin 15 → V)
    (f : V → R) (g : W →ₗ[k] R) (inj : Function.Injective g)
    (mul : ∀ x y, g (μ x y) = f x * f y)
    (van : ∀ i, TestSlice.quadValues (f ∘ a) i = 0)
    {A : Type*} [CommRing A] [Algebra k A] (h : V → A) (e : W →ₗ[k] A)
    (read : ∀ x y, e (μ x y) = h x * h y) :
    ∀ i, TestSlice.quadValues (h ∘ a) i = 0 := by
  have eq (i j l m r s : Fin 15)
      (z : f (a i) * f (a j) - f (a l) * f (a m) + f (a r) * f (a s) = 0) :
      h (a i) * h (a j) - h (a l) * h (a m) + h (a r) * h (a s) = 0 := by
    have raw : μ (a i) (a j) - μ (a l) (a m) + μ (a r) (a s) = 0 := by
      apply inj
      rw [map_add, map_sub, mul, mul, mul, map_zero]
      exact z
    have out := congrArg e raw
    rwa [map_add, map_sub, read, read, read, map_zero] at out
  intro i
  fin_cases i
  · exact eq 0 9 1 6 2 5 (van 0)
  · exact eq 0 10 1 7 3 5 (van 1)
  · exact eq 0 11 1 8 4 5 (van 2)
  · exact eq 0 12 2 7 3 6 (van 3)
  · exact eq 0 13 2 8 4 6 (van 4)
  · exact eq 0 14 3 8 4 7 (van 5)
  · exact eq 1 12 2 10 3 9 (van 6)
  · exact eq 1 13 2 11 4 9 (van 7)
  · exact eq 1 14 3 11 4 10 (van 8)
  · exact eq 2 14 3 13 4 12 (van 9)
  · exact eq 5 12 6 10 7 9 (van 10)
  · exact eq 5 13 6 11 8 9 (van 11)
  · exact eq 5 14 7 11 8 10 (van 12)
  · exact eq 6 14 7 13 8 12 (van 13)
  · exact eq 9 14 10 13 11 12 (van 14)

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
