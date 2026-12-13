import FanoThreefolds.PanelBPluckerMap

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.RelativeProjChain (polyGradedHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)

universe u
namespace FanoThreefolds.PanelE.GenusNine

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

/-- Ordered basis e₀,e₁,e₂,f₀,f₁,f₂, with ⟨eᵢ,fⱼ⟩ = δᵢⱼ.
The primitive coordinates are x, six symmetric A entries, six symmetric B entries,
and y in the row-major upper-triangular orders 00,01,02,11,12,22.
On [I | A] these have values 1, A, adj(A), det(A). True denotes a minus sign. -/
def increasingSlot (i j l : Fin 6) : Bool × Fin 14 :=
  match i.val, j.val, l.val with
  | 0, 1, 2 => (false, 0)
  | 0, 1, 3 => (false, 3)
  | 0, 1, 4 => (false, 5)
  | 0, 1, 5 => (false, 6)
  | 0, 2, 3 => (true, 2)
  | 0, 2, 4 => (true, 4)
  | 0, 2, 5 => (true, 5)
  | 0, 3, 4 => (false, 9)
  | 0, 3, 5 => (true, 8)
  | 0, 4, 5 => (false, 7)
  | 1, 2, 3 => (false, 1)
  | 1, 2, 4 => (false, 2)
  | 1, 2, 5 => (false, 3)
  | 1, 3, 4 => (false, 11)
  | 1, 3, 5 => (true, 10)
  | 1, 4, 5 => (false, 8)
  | 2, 3, 4 => (false, 12)
  | 2, 3, 5 => (true, 11)
  | 2, 4, 5 => (false, 9)
  | 3, 4, 5 => (false, 13)
  | _, _, _ => (false, 0)

def flipSlot (p : Bool × Fin 14) : Bool × Fin 14 := (!p.1, p.2)

/-- Lookup for an ordered triple of distinct columns. -/
def orderedSlot (a b c : Fin 6) : Bool × Fin 14 :=
  if a < b then
    if b < c then increasingSlot a b c
    else if a < c then flipSlot (increasingSlot a c b)
    else increasingSlot c a b
  else
    if a < c then flipSlot (increasingSlot b a c)
    else if b < c then increasingSlot b c a
    else flipSlot (increasingSlot c b a)

abbrev Column := Fin 3 ↪ Fin 6

def triple (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Column where
  toFun := ![a, b, c]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab, Ne.symm hac, Ne.symm hbc]

/-- Positive representatives give a coordinate retraction over every coefficient ring. -/
def positive : Fin 14 → Column :=
  ![triple 0 1 2 (by decide) (by decide) (by decide),
    triple 1 2 3 (by decide) (by decide) (by decide),
    triple 2 0 3 (by decide) (by decide) (by decide),
    triple 0 1 3 (by decide) (by decide) (by decide),
    triple 2 0 4 (by decide) (by decide) (by decide),
    triple 0 1 4 (by decide) (by decide) (by decide),
    triple 0 1 5 (by decide) (by decide) (by decide),
    triple 0 4 5 (by decide) (by decide) (by decide),
    triple 3 0 5 (by decide) (by decide) (by decide),
    triple 0 3 4 (by decide) (by decide) (by decide),
    triple 3 1 5 (by decide) (by decide) (by decide),
    triple 1 3 4 (by decide) (by decide) (by decide),
    triple 2 3 4 (by decide) (by decide) (by decide),
    triple 3 4 5 (by decide) (by decide) (by decide)]

theorem positive_slot (j : Fin 14) :
    orderedSlot (positive j 0) (positive j 1) (positive j 2) = (false, j) := by
  fin_cases j <;> rfl

noncomputable abbrev orderedDimension := Grassmannian.pluckerDim 3 6

noncomputable def positiveIndex (j : Fin 14) : Fin (orderedDimension + 1) :=
  Grassmannian.pluckerIndexEquiv 3 6 (positive j)

noncomputable def orderedVariable (R : Type u) [CommRing R] (t : Fin (orderedDimension + 1)) :
    MvPolynomial (Fin 14) R :=
  let c : Column := (Grassmannian.pluckerIndexEquiv 3 6).symm t
  let q := orderedSlot (c 0) (c 1) (c 2)
  if q.1 then -X q.2 else X q.2

theorem orderedVariable_positive (R : Type u) [CommRing R] (i : Fin 14) :
    orderedVariable R (positiveIndex i) = X i := by
  simp [orderedVariable, positiveIndex, positive_slot]

theorem orderedVariable_mem (R : Type u) [CommRing R] (t : Fin (orderedDimension + 1)) :
    orderedVariable R t ∈ polyGrading R 13 1 := by
  let c : Column := (Grassmannian.pluckerIndexEquiv 3 6).symm t
  let q := orderedSlot (c 0) (c 1) (c 2)
  change (if q.1 then -(X q.2 : MvPolynomial (Fin 14) R) else X q.2) ∈ polyGrading R 13 1
  split
  · exact (isHomogeneous_X R q.2).neg
  · exact isHomogeneous_X R q.2

noncomputable def primitiveProjection (R : Type u) [CommRing R] :
    polyGrading R orderedDimension →+*ᵍ polyGrading R 13 :=
  polyGradedHom (polyGrading R 13) (fun a => isHomogeneous_C (Fin 14) a)
    (orderedVariable R) (orderedVariable_mem R)

theorem primitiveProjection_surjective (R : Type u) [CommRing R] :
    Function.Surjective (primitiveProjection R) := by
  let lift : MvPolynomial (Fin 14) R →ₐ[R] MvPolynomial (Fin (orderedDimension + 1)) R :=
    aeval (fun i => X (positiveIndex i))
  have retract : (aeval (orderedVariable R)).comp lift = AlgHom.id R _ := by
    ext i
    simp [lift, orderedVariable_positive]
  exact fun p => ⟨lift p, AlgHom.congr_fun retract p⟩

noncomputable def primitiveEmbedding (R : Type u) [CommRing R] :
    AlgebraicGeometry.Proj (polyGrading R 13) ⟶ AlgebraicGeometry.Proj (polyGrading R orderedDimension) :=
  Proj.map (primitiveProjection R)
    (Proj.irrelevant_le_map_of_surjective _ (primitiveProjection_surjective R))

instance (R : Type u) [CommRing R] : IsClosedImmersion (primitiveEmbedding R) :=
  Proj.isClosedImmersion_map_of_surjective' _ (primitiveProjection_surjective R)

/-- Map from the original-field primitive projective space to the pinned integral
Grassmannian ambient space indexed by all ordered triples. -/
noncomputable def toOrderedPlucker (k : Type u) [Field k] :
    AlgebraicGeometry.Proj (polyGrading k 13) ⟶ projectiveSpaceAtUniverse.{u} orderedDimension :=
  (polynomialComparison k 13).iso.inv ≫
    projectiveSpaceOver.toIntegralAtUniverse 13 (Spec (.of k)) ≫
    primitiveEmbedding (ULift.{u} ℤ)

/-- The scheme-theoretic intersection of the Plücker Grassmannian with the
projectivized primitive three-vectors, after base change to the supplied field. -/
noncomputable def lagrangianIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData :=
  (Grassmannian.pluckerMap.{u} 3 6).ker.comap (toOrderedPlucker k)

end FanoThreefolds.PanelE.GenusNine
