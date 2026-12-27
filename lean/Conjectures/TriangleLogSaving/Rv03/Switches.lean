import Conjectures.TriangleLogSaving.Rv03.Package

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Function

structure Bridge (K p : ℕ) (d : ℕ → ℝ) : Prop where
  switch : Switch K p
  first : Valid d (usual (K := K) p d)
  second : Valid d (mid (K := K) p d)
  sides : ∀ i j, Valid d (corner (K := K) p d i j)
  affine : ∀ (x : X K) (ψ z : ℂ),
    let f := fun i j => sig K (corner p d i j x) ψ z
    f false false + f true true = f true false + f false true
  transfer : ∀ (O : (ℕ → ℝ) → ℝ),
    (∀ a b, (∀ n ∈ Finset.Icc 1 K, ∃ m : ℤ, a n = b n + 2*Real.pi*m) → O a = O b) →
    (∀ a : Ph K, Valid d a → Integrable (fun x => O (a x)) (μ K)) → ∀ (i j : Bool),
      (∫ x, O (corner p d i j x) ∂μ K) =
        if i = j then (∫ x, O (usual p d x) ∂μ K) else (∫ x, O (mid p d x) ∂μ K)

variable {K p j : ℕ} {t E L A B C J : ℝ} {θ R : ℂ → ℂ} {d : ℕ → ℝ}

lemma response_period (K : ℕ) (t E L : ℝ) (j : ℕ) (θ R : ℂ → ℂ) (a b : ℕ → ℝ)
    (h : ∀ n ∈ Finset.Icc 1 K, ∃ m : ℤ, a n = b n + 2*Real.pi*m) :
    response K t E L j θ R a = response K t E L j θ R b := by
  have he : sample K θ R a = sample K θ R b := by
    funext z
    unfold sample
    apply congrArg (R z + ·)
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨m,hm⟩ := h n hn
    rw [hm, show θ z + ((b n + 2*Real.pi*m : ℝ):ℂ) - z * (Real.log n : ℂ) =
      θ z + (b n:ℂ) - z * (Real.log n : ℂ) + m * (2 * (Real.pi:ℂ)) by push_cast; ring,
      Complex.cos_add_int_mul_two_pi]
  rw [response,response,he]

def both (K : ℕ) (θ R : ℂ → ℂ) (p : ℕ) (d : ℕ → ℝ) (i j : Bool) :=
  draw (K := K) θ R (corner p d i j)

def twoCost (K : ℕ) (L A B C : ℝ) :=
  101 * (B*L^2)^2 * (costRate K A C * 10000)

def mixCost (K p : ℕ) (L A B C J : ℝ) :=
  2401 * (B*L^2)^2 * (p:ℝ)^(-(9/8):ℝ) *
    (101*(J*Real.log K)*(4*(costRate K A C * 10000)))

def cellMean (K : ℕ) (t E L : ℝ) (j : ℕ) (θ R : ℂ → ℂ) (a : Ph K) :=
  ∫ x, response K t E L j θ R (a x) ∂μ K

def modelMean (K : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (a : Ph K) :=
  ∫ x, observation K t E L θ R (a x) ∂μ K

namespace Package
variable (q : Package K t E L θ R A B C J)
include q

lemma daily (h : Bridge K p d) (hj : j < K) :
    let F := both K θ R p d
    Fixed (μ K) (disk K t E L j) replace
      (fun x => ticket p (F false false x) (F true false x) (F false true x)) (J*Real.log K) := by
  let F := both K θ R p d
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr h.switch.prime.pos
  have hc := q.cont j hj
  have hm (i k : Bool) : AEMeasurable (uncurry (F i k)) ((μ K).prod (disk K t E L j)) :=
    (disk_meas q.lp ((h.sides i k).joint hc.1 hc.2)).aemeasurable
  refine ⟨fun x z => budget_nn hp _ _ _, ?_, ?_, ?_⟩
  · exact ((aemeasurable_const.add (aemeasurable_const.mul
      (((hm true false).sub (hm false false)).norm.pow_const 2))).add
        (aemeasurable_const.mul (((hm false true).sub (hm false false)).norm.pow_const 2)))
      |>.aestronglyMeasurable
  · intro x y z
    unfold ticket budget both
    rw [(h.sides true false).replace_draw, (h.sides false false).replace_draw,
      (h.sides false true).replace_draw]
    simp only [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  filter_upwards [ae_restrict_mem (sheet_compact q.lp).measurableSet] with z hz
  constructor
  · have hf (i k : Bool) : Continuous (fun x => F i k x z) :=
      (h.sides i k).draw_cont θ R z
    exact (continuous_const.add (continuous_const.mul
      (((hf true false).sub (hf false false)).norm.pow 2)) |>.add
      (continuous_const.mul (((hf false true).sub (hf false false)).norm.pow 2))).integrableOn_Icc
  · unfold ticket budget both
    simp only [sample_draw,add_sub_add_left_eq_sub]
    exact q.energy h.switch d (θ z) z (q.amp j hj z hz)

lemma corner_responses (h : Bridge K p d) (hj : j < K) (hl : 1 ≤ j) (hr : j+1 < K) :
    let I := fun i k => cellMean K t E L j θ R (corner p d i k)
    |rect (I false false) (I true false) (I false true) (I true true)| ≤
      mixCost K p L A B C J := by
  let _ := probability K
  let _ := sheet_finite K t E q.lp j
  let F := both K θ R p d
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr h.switch.prime.pos
  have hD : 0 ≤ J*Real.log K := mul_nonneg (zero_le_one.trans q.charge) (zero_le_one.trans q.hp)
  have hw := q.screen j hj
  have hg (i k : Bool) (x : X K) : good (sheet K t E L j) (F i k x) := q.good_on j hj _
  have hf (i k : Bool) (x : X K) : (strip t E L (F i k x)).Finite := (q.regular _).1
  refine read_four (q.room hj) hp hD (q.read hj (h.sides false false))
    (q.read hj (h.sides true false)) (q.read hj (h.sides false true))
    (q.read hj (h.sides true true)) (q.daily h hj) ?_ ?_ ?_ ?_
  · intro x z
    simp only [sample_draw]
    have he := h.affine x (θ z) z
    dsimp only at he
    linear_combination he
  · exact fun x => hw.edge hl hr _ _ (hg true false x) (hg false false x)
      (hf true false x) (hf false false x)
  · exact fun x => hw.edge hl hr _ _ (hg false true x) (hg false false x)
      (hf false true x) (hf false false x)
  · exact fun x => hw.mixed hl hr _ _ _ _ (hg false false x) (hg true false x)
      (hg false true x) (hg true true x) (hf false false x) (hf true false x)
      (hf false true x) (hf true true x)

lemma interior (h : Bridge K p d) (hj : j < K) (hl : 1 ≤ j) (hr : j+1 < K) :
    |cellMean K t E L j θ R (usual p d) - cellMean K t E L j θ R (mid p d)| ≤
      mixCost K p L A B C J := by
  let O := response K t E L j θ R
  have he (i k : Bool) : cellMean K t E L j θ R (corner p d i k) =
      if i = k then cellMean K t E L j θ R (usual p d) else cellMean K t E L j θ R (mid p d) :=
    h.transfer O (response_period K t E L j θ R) (fun _ ha => (q.single hj ha).1) i k
  have h₀ := q.corner_responses h hj hl hr
  dsimp only at h₀
  rw [he,he,he,he,ite_eq_left rfl,ite_eq_right (by decide : true ≠ false),
    ite_eq_right (by decide : false ≠ true),ite_eq_left rfl] at h₀
  have h₂ (u v : ℝ) : |u-v| ≤ |rect u v v u| := by
    rw [show rect u v v u = 2*(u-v) by unfold rect; ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (u-v)]
  exact (h₂ _ _).trans h₀

lemma mean_eq {a : Ph K} (ha : Valid d a) :
    modelMean K t E L θ R a = ∑ j ∈ Finset.range K, cellMean K t E L j θ R a := by
  unfold modelMean observation cellMean
  exact integral_finsetSum _ fun j hj => (q.single (Finset.mem_range.mp hj) ha).1

lemma all_cells (h : Bridge K p d) :
    |modelMean K t E L θ R (usual p d) - modelMean K t E L θ R (mid p d)| ≤
      (K:ℝ) * mixCost K p L A B C J + 4 * twoCost K L A B C := by
  let a := usual (K := K) p d
  let b := mid (K := K) p d
  let M := mixCost K p L A B C J
  let U := twoCost K L A B C
  have hu : 0 ≤ U := mul_nonneg (by positivity) (mul_nonneg q.cp (by norm_num))
  have hm : 0 ≤ M := by
    have hj := zero_le_one.trans q.charge
    have hc := q.cp
    have hl := zero_le_one.trans q.hp
    unfold M mixCost
    positivity
  have hk : 0 < K := by have := q.large;omega
  have he (j : ℕ) (hj : j ∈ Finset.range K) :
      |cellMean K t E L j θ R a - cellMean K t E L j θ R b| ≤
        M + (if j = 0 then 2*U else 0) + (if j = K-1 then 2*U else 0) := by
    have hj' := Finset.mem_range.mp hj
    have h₂ : |cellMean K t E L j θ R a - cellMean K t E L j θ R b| ≤ 2 * U :=
      (abs_sub _ _).trans ((add_le_add (q.single hj' h.first).2
        (q.single hj' h.second).2).trans_eq (two_mul U).symm)
    by_cases h₀ : j = 0
    · rw [ite_eq_left h₀]
      split <;> linarith
    by_cases h₁ : j = K-1
    · rw [ite_eq_left h₁,ite_eq_right h₀]
      linarith
    rw [ite_eq_right h₁,ite_eq_right h₀,add_zero,add_zero]
    exact q.interior h hj' (by omega) (by omega)
  rw [q.mean_eq h.first,q.mean_eq h.second,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hk),ite_eq_left (Finset.mem_range.mpr (by omega : K-1<K))]
  change (K:ℝ) * M + 2*U + 2*U ≤ (K:ℝ) * M + 4*U
  exact le_of_eq (by ring)

end Package
end TriangleRv03
