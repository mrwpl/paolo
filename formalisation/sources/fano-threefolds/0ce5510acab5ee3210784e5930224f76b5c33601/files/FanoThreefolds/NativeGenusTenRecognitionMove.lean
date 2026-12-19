import FanoThreefolds.NativeGenusTenRecognitionBasis
import FanoThreefolds.NativeGenusTenRecognitionTraceCoefficients

/-! Put the common cubic direction on the last coordinate axis. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym GenusBound.Products

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J}

namespace Sym

theorem last_row {j : Fin 3} {v : Vec k} (h : v j = 1) :
    ∃ A : Three k, A.det = 1 ∧ A 2 = v := by
  fin_cases j
  · refine ⟨Matrix.of ![![0,1,0],![0,0,1],v],?_,rfl⟩
    simpa [det_fin_three] using h
  · refine ⟨Matrix.of ![![0,0,1],![1,0,0],v],?_,rfl⟩
    simpa [det_fin_three] using h
  refine ⟨Matrix.of ![![1,0,0],![0,1,0],v],?_,rfl⟩
  simpa [det_fin_three] using h

theorem prod_adjugate {A : Three k} (ha : A.det = 1) : A * A.adjugate = 1 := by
  rw [mul_adjugate,ha,one_smul]

theorem adjugate_prod {A : Three k} (ha : A.det = 1) : A.adjugate * A = 1 := by
  rw [adjugate_mul,ha,one_smul]

theorem planeMap_zero {A : Three k} (ha : A.det = 1) (x : PlaneRing k) :
    planeMap A.adjugate x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← planeMap_inv (adjugate_prod ha) x, h, map_zero]
  intro e
  rw [e,map_zero]

theorem vector_change (B : Three k) (L : Six (PlaneRing k)) :
    cubicVector (changeFrame Bᵀ (planeMap B ∘ L)) =
      action Bᵀ (planeMap B ∘ cubicVector L) := by
  have tr : (algebraMap k (PlaneRing k)).mapMatrix Bᵀ =
      ((algebraMap k (PlaneRing k)).mapMatrix B)ᵀ := rfl
  have mixed : mat (planeMap B ∘ L) *ᵥ action B (MvPolynomial.X : Vec (PlaneRing k)) =
      planeMap B ∘ cubicVector L := by
    rw [← planeMap_var]
    funext i
    simp only [cubicVector,mulVec,dotProduct,Function.comp_apply,map_sum,map_mul,mat_apply]
  rw [cubicVector,mat_changeFrame,tr,transpose_transpose,← mulVec_mulVec,← mulVec_mulVec]
  exact congrArg (action Bᵀ) mixed

theorem axis {A : Three k} (ha : A.det = 1) (c : PlaneRing k)
    {L : Six (PlaneRing k)} (h : cubicVector L = fun i => A 2 i • c)
    (i : Fin 3) (hi : i ≠ 2) :
    cubicVector (changeFrame A.adjugateᵀ (planeMap A.adjugate ∘ L)) i = 0 := by
  rw [vector_change,action_apply,h]
  simp only [Function.comp_apply,map_smul,Matrix.transpose_apply,smul_smul]
  have z : (∑ j, A.adjugate j i * A 2 j) = 0 := by
    simp_rw [mul_comm (A.adjugate _ i)]
    rw [← Matrix.mul_apply,prod_adjugate ha,Matrix.one_apply,if_neg (Ne.symm hi)]
  rw [← Finset.sum_smul,z,zero_smul]

end Sym

noncomputable def Jets.changed (J : Jets V) {A : Three k} (ha : A.det = 1) : Jets V where
  T := J.T
  U := J.U
  UT := J.UT
  TV := J.TV
  rankV := J.rankV
  rankU := J.rankU
  square := J.square
  r0 := (planeMap A.adjugate).toLinearMap.comp J.r0
  r1 := (planeMap A.adjugate).toLinearMap.comp J.r1
  r2 := (planeMap A.adjugate).toLinearMap.comp J.r2
  ker0 hx := (planeMap_zero ha _).trans (J.ker0 hx)
  ker1 hx := (planeMap_zero ha _).trans (J.ker1 hx)
  lin hx := planeMap_homogeneous _ (J.lin hx)
  quad hx := planeMap_homogeneous _ (J.quad hx)
  onto y hy := by
    obtain ⟨a,hm,eq⟩ := J.onto _ (planeMap_homogeneous A hy)
    exact ⟨a,hm,(congrArg (planeMap A.adjugate) eq).trans (planeMap_inv (prod_adjugate ha) y)⟩
  read0 := (planeMap A.adjugate).toLinearMap.comp J.read0
  read1 := (planeMap A.adjugate).toLinearMap.comp J.read1
  read2 := (planeMap A.adjugate).toLinearMap.comp J.read2
  mul0 hx hy := (congrArg (planeMap A.adjugate) (J.mul0 hx hy)).trans (map_mul _ _ _)
  mul1 hx hy := (congrArg (planeMap A.adjugate) (J.mul1 hx hy)).trans (map_mul _ _ _)
  mul2 hx hy := (congrArg (planeMap A.adjugate) (J.mul2 hx hy)).trans (map_mul _ _ _)
  readVV := (planeMap A.adjugate).toLinearMap.comp J.readVV
  readTT := (planeMap A.adjugate).toLinearMap.comp J.readTT
  mulVV hx hy := (congrArg (planeMap A.adjugate) (J.mulVV hx hy)).trans (map_mul _ _ _)
  mulTT hx hy := (congrArg (planeMap A.adjugate) (J.mulTT hx hy)).trans (map_mul _ _ _)

noncomputable def Pencil.changed (P : Pencil J) {A : Three k} (ha : A.det = 1) :
    Pencil (J.changed ha) where
  s := P.s
  t := P.t
  sm := P.sm
  tm := P.tm
  sz := (planeMap_zero ha _).mpr P.sz
  tz := (planeMap_zero ha _).mpr P.tz
  ns := P.ns
  apart := P.apart

namespace Frame

variable (F : Frame P)

private theorem moved_square {A : Three k} (ha : A.det = 1) :
    (J.changed ha).r2 ∘ changeFrame A F.y =
    Sym.sq (MvPolynomial.X : Vec (PlaneRing k)) := by
  rw [changeFrame_map]
  change changeFrame A (planeMap A.adjugate ∘ (J.r2 ∘ F.y)) = _
  rw [show J.r2 ∘ F.y = Sym.sq (MvPolynomial.X : Vec (PlaneRing k)) from
      funext F.read_y]
  have h : planeMap A.adjugate ∘ Sym.sq (MvPolynomial.X : Vec (PlaneRing k)) =
      Sym.sq (planeMap A.adjugate ∘ (MvPolynomial.X : Vec (PlaneRing k))) :=
    sq_map (planeMap A.adjugate).toRingHom _
  rw [h,planeMap_var,changeFrame_sq,action_inv (prod_adjugate ha)]

noncomputable def moved {A : Three k} (ha : A.det = 1) : Frame (P.changed ha) where
  y := changeFrame A F.y
  L := changeFrame A.adjugateᵀ F.L
  N := changeFrame A.adjugateᵀ F.N
  ym := changeFrame_mem A F.y F.ym
  lm := changeFrame_mem _ F.L F.lm
  nm := changeFrame_mem _ F.N F.nm
  read_y i := congrFun (F.moved_square ha) i
  lifted i := by
    have eq : cof F.y = P.s • F.L + P.t • F.N := funext F.lifted
    have e := changeFrame_cof A F.y
    rw [eq,changeFrame_lift] at e
    exact congrFun e i

end Frame

/-- Two leading syzygies for each matrix after a common determinant-one change of basis. -/
theorem aligned [Infinite k] [IsDomain R] (J : Jets V) (pr : Primitive V) :
    ∃ (K : Jets V) (Q : Pencil K) (F : Frame Q),
      (∀ i : Fin 3, i ≠ 2 → cubicVector (K.r2 ∘ F.L) i = 0) ∧
       ∀ i : Fin 3, i ≠ 2 → cubicVector (K.r2 ∘ F.N) i = 0 := by
  obtain ⟨P⟩ := pencil_exists J
  obtain ⟨F⟩ := frame_exists P pr
  obtain ⟨j,v,vj,hL,hN⟩ := F.direction pr
  obtain ⟨A,ha,rfl⟩ := last_row vj
  refine ⟨J.changed ha,P.changed ha,F.moved ha,?_,?_⟩
  · intro i hi
    change cubicVector ((J.changed ha).r2 ∘ changeFrame A.adjugateᵀ F.L) i = 0
    rw [changeFrame_map]
    exact axis ha _ hL i hi
  intro i hi
  change cubicVector ((J.changed ha).r2 ∘ changeFrame A.adjugateᵀ F.N) i = 0
  rw [changeFrame_map]
  exact axis ha _ hN i hi

end FanoThreefolds.PanelE.GenusTenRecognition
