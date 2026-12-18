import FanoThreefolds.NativeGenusNineRecognitionNetKernel

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym

variable {k : Type u} [Field k] {D : Type v} [CommRing D] [Algebra k D]

def quadraticRow (a b : Vec k) : Six k :=
  ![a 0*b 0,a 0*b 1+a 1*b 0,a 0*b 2+a 2*b 0,a 1*b 1,a 1*b 2+a 2*b 1,a 2*b 2]

theorem quadraticRow_apply (a b : Vec k) (v : Vec D) :
    (∑ i, quadraticRow a b i • sq v i) = (∑ i, a i • v i) * (∑ i, b i • v i) := by
  simp [quadraticRow,sq,Fin.sum_univ_succ,Algebra.smul_def]
  ring

def positions (i : Fin 6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(3,5,4,4),(2,4,1,5),(1,4,2,3),(0,5,2,2),(1,2,0,4),(0,3,1,1)] i

def diffProd {R : Type*} [CommRing R] (u : Fin 6 × Fin 6 × Fin 6 × Fin 6) (y : Six R) :=
  y u.1 * y u.2.1 - y u.2.2.1 * y u.2.2.2

theorem cof_positions {R : Type*} [CommRing R] (y : Six R) (i : Fin 6) :
    cof y i = diffProd (positions i) y := by
  fin_cases i <;> rfl

noncomputable def row {m n : ℕ} (T : (Fin n → k) →ₗ[k] (Fin m → k)) (i : Fin m)
    (j : Fin n) : k := T (Pi.single j 1) i

noncomputable def cofactorRows (T : Vec k →ₗ[k] Six k) (i : Fin 6) : Six k :=
  let u := positions i
  quadraticRow (row T u.1) (row T u.2.1) - quadraticRow (row T u.2.2.1) (row T u.2.2.2)

noncomputable def cofactorAction (T : Vec k →ₗ[k] Six k) : Six k →ₗ[k] Six k :=
  (Matrix.of (cofactorRows T)).mulVecLin

theorem row_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) k) (i : Fin m) (j : Fin n) :
    M.mulVecLin (Pi.single j 1) i = M i j := by
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply]

theorem act_cofactor (T : Vec k →ₗ[k] Six k) (v : Vec D) :
    act (cofactorAction T) (sq v) = cof (act T v) := by
  funext i
  rw [cof_positions]
  change (∑ j, (Matrix.of (cofactorRows T)).mulVecLin (Pi.single j 1) i • sq v j) = _
  simp only [row_mulVec,Matrix.of_apply,cofactorRows,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,
    quadraticRow_apply] <;> rfl

theorem cofactor_scalar (T : Vec k →ₗ[k] Six k) (v : Vec k) :
    cofactorAction T (sq v) = cof (T v) := by
  simpa only [act_scalar] using act_cofactor T v

variable {a : Vec (Six k)} [IsDomain D]

theorem Net.recover (n : Net a) (y : Six D)
    (orth : Orthogonal a (cof y)) (ind : LinearIndependent k y) (nz : cubic y ≠ 0) :
    ∃ e : Six k ≃ₗ[k] Six k, e.toLinearMap = cofactorAction n.T ∧
      cof (act e.symm.toLinearMap y) = 0 := by
  obtain ⟨v,hv⟩ := n.expand _ orth
  have eq : act (cofactorAction n.T) (sq v) = cubic y • y := by
    rw [act_cofactor,hv,cof_cof]
  let l := LinearMap.mulLeft k (cubic y)
  have inj : Function.Injective l := fun _ _ h => mul_left_cancel₀ nz h
  have li : LinearIndependent k (act (cofactorAction n.T) (sq v)) := by
    rw [eq]
    exact ind.map' l (LinearMap.ker_eq_bot.mpr inj)
  have sur := act_surjective _ _ li
  let e := LinearEquiv.ofBijective (cofactorAction n.T)
    ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  refine ⟨e,rfl,?_⟩
  have left : cubic y • act e.symm.toLinearMap y = sq v := by
    rw [← act_mul,← eq]
    exact act_inverse e (sq v)
  have van := congrArg cof left
  rw [cof_smul,cof_sq] at van
  exact (smul_eq_zero.mp van).resolve_left (pow_ne_zero 2 nz)

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
