import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.F6Rank89.StalkDimension

open AlgebraicGeometry CategoryTheory

universe u v

namespace FanoThreefolds.PanelE

/-- For a regular pair of equations, division of an element of the square of the
pair ideal by its first equation leaves an element of the pair ideal. The second
regularity hypothesis is measured after restriction to the first equation. -/
theorem regularPair_square_colon {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (q : R →+* S) (t f : R) (ker : RingHom.ker q = Ideal.span {t})
    (rt : IsRegular t) (rf : IsRegular (q f)) :
    ((Ideal.span ({t,f} : Set R)) ^ 2).colon (Ideal.span {t}) = Ideal.span {t,f} := by
  ext x
  rw [Ideal.mem_colon_span_singleton]
  constructor
  · intro hx
    rw [pow_two, Ideal.span_pair_mul_span_pair] at hx
    obtain ⟨a, u₁, hu₁, e₁⟩ := Ideal.mem_span_insert.mp hx
    obtain ⟨b, u₂, hu₂, e₂⟩ := Ideal.mem_span_insert.mp hu₁
    obtain ⟨c, e, e₃⟩ := Ideal.mem_span_pair.mp hu₂
    have eqn : x * t = a * (t*t) + b * (t*f) + c * (f*t) + e * (f*f) := by
      rw [e₁, e₂, ← e₃]
      ring
    have qt : q t = 0 := RingHom.mem_ker.mp (show t ∈ RingHom.ker q by
      rw [ker]
      exact Ideal.mem_span_singleton_self t)
    have qe : q e * (q f * q f) = 0 := by
      simpa only [map_mul, map_add, qt, mul_zero, zero_mul, add_zero, zero_add]
        using (congrArg q eqn).symm
    have ec : q e = 0 := (rf.mul rf).right
      (show q e * (q f * q f) = (0 : S) * (q f * q f) by simpa only [zero_mul] using qe)
    have eMem : e ∈ Ideal.span ({t} : Set R) := by
      rw [← ker]
      exact RingHom.mem_ker.mpr ec
    obtain ⟨b',hb'⟩ := Ideal.mem_span_singleton'.mp eMem
    apply Ideal.mem_span_pair.mpr
    refine ⟨a,b+c+b'*f,rt.right ?_⟩
    change (a*t + (b+c+b'*f)*f)*t = x*t
    rw [eqn, ← hb']
    ring
  · intro hx
    rw [pow_two]
    exact Ideal.mul_mem_mul hx (Ideal.subset_span (Set.mem_insert t {f}))

private theorem pairIdeal_preimage {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (q : R →+* S) (sur : Function.Surjective q) (t f : R)
    (ker : RingHom.ker q = Ideal.span {t}) :
    (Ideal.span {q f}).comap q = Ideal.span {t,f} := by
  have im : (Ideal.span {f}).map q = Ideal.span {q f} := by rw [Ideal.map_span, Set.image_singleton]
  calc
    (Ideal.span {q f}).comap q = ((Ideal.span {f}).map q).comap q := congrArg (Ideal.comap q) im.symm
    _ = Ideal.span {f} ⊔ RingHom.ker q := Ideal.comap_map_of_surjective q sur _
    _ = Ideal.span {t,f} := by rw [ker, Ideal.span_insert t {f}, sup_comm]

/-- For two successive effective Cartier cuts, let I be the ideal of the second
one in the original local ring. Then I² colon the first Cartier ideal equals I.
The regular pair is obtained from the actual stalk ideals of the two divisors. -/
theorem nestedCartier_square_colon_at_surface {X : Scheme.{u}} (D : X.IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D) (B : D.subscheme.IdealSheafData)
    (hB : Stacks.Divisors.IsEffectiveCartierDivisor B) (y : D.subscheme) :
    let q := (D.subschemeι.stalkMap y).hom
    let I := (AlgebraicGeometry.IdealSheafData.stalk B y).comap q
    (I^2).colon (AlgebraicGeometry.IdealSheafData.stalk D (D.subschemeι y)) = I := by
  intro q I
  obtain ⟨t,rt,ht⟩ :=
    Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor D hD (D.subschemeι y)
  obtain ⟨g,rg,hg⟩ :=
    Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor B hB y
  have ker : RingHom.ker q = Ideal.span {t} := by
    rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion D.subschemeι y,
      D.ker_subschemeι]
    exact ht
  obtain ⟨f,hf⟩ := D.subschemeι.stalkMap_surjective y g
  have lift : q f = g := hf
  have hI : I = Ideal.span {t,f} := by
    change (AlgebraicGeometry.IdealSheafData.stalk B y).comap q = _
    rw [hg, ← lift]
    exact pairIdeal_preimage q (D.subschemeι.stalkMap_surjective y) t f ker
  rw [hI,ht]
  exact regularPair_square_colon q t f ker rt (lift.symm ▸ rg)

/-- The same identity for the actual kernel ideal of the composite closed
immersion, at the image of every point of the nested Cartier divisor. -/
theorem nestedCartier_square_colon_at_point {X : Scheme.{u}} (D : X.IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D) (B : D.subscheme.IdealSheafData)
    (hB : Stacks.Divisors.IsEffectiveCartierDivisor B) (b : B.subscheme) :
    let m := B.subschemeι ≫ D.subschemeι
    let I := AlgebraicGeometry.IdealSheafData.stalk m.ker (m b)
    (I^2).colon (AlgebraicGeometry.IdealSheafData.stalk D (m b)) = I := by
  intro m I
  let q := (D.subschemeι.stalkMap (B.subschemeι b)).hom
  have second : RingHom.ker (B.subschemeι.stalkMap b).hom =
      AlgebraicGeometry.IdealSheafData.stalk B (B.subschemeι b) := by
    rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion B.subschemeι b,
      B.ker_subschemeι]
  have compose : I = (AlgebraicGeometry.IdealSheafData.stalk B (B.subschemeι b)).comap q := by
    change AlgebraicGeometry.IdealSheafData.stalk (B.subschemeι ≫ D.subschemeι).ker
      ((B.subschemeι ≫ D.subschemeι) b) = _
    rw [AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion, Scheme.Hom.stalkMap_comp]
    change RingHom.ker ((B.subschemeι.stalkMap b).hom.comp q) =
      (AlgebraicGeometry.IdealSheafData.stalk B (B.subschemeι b)).comap q
    exact (RingHom.comap_ker (B.subschemeι.stalkMap b).hom q).symm.trans
      (congrArg (Ideal.comap q) second)
  rw [compose]
  exact nestedCartier_square_colon_at_surface D hD B hB (B.subschemeι b)

end FanoThreefolds.PanelE
