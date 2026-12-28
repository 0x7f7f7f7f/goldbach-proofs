import Mathlib

section
section
open scoped Classical
namespace TK
set_option maxHeartbeats 1200000 in
theorem pCoercive : ∀ (d : ℕ) (K : Matrix (Fin d) (Fin d) ℝ) (q : ℝ)
    (T : Finset (Fin d)),
    (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ j, ∑ i, K i j = 1) → 0 < q → q < 1 → T.Nonempty →
    let V := Fin d → ℝ
    let U := (1-q) • K
    let ip := fun v w : V => ∑ i, v i*w i
    let η : V := fun i => if i ∈ T then 1 else 0
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j => if i ∈ T then 0 else U j i
    let D := fun v : V => ip v (v - ((1/2:ℝ) • (U.mulVec v + U.transpose.mulVec v)))
    (∀ v : V, q*ip v v ≤ D v) := by
  classical
  intro d K q T hn hr hc _ hq' _ V U ip η A D v
  have hmat (M : Matrix (Fin d) (Fin d) ℝ)
      (hM : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j = 1-q)
      (hcol : ∀ j, ∑ i, M i j = 1-q) :
      ip v (M.mulVec v) ≤ (1-q)*ip v v := by
    have h1 : (∑ i, ∑ j, (M i j * (v i * v i))) = (1-q)*ip v v := by
      unfold ip;rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul,hrow]
    have h2 : (∑ i, ∑ j, (M i j * (v j * v j))) = (1-q)*ip v v := by
      rw [Finset.sum_comm]
      unfold ip;rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul,hcol]
    have h3 : 2*ip v (M.mulVec v) ≤
        (∑ i, ∑ j, (M i j * (v i * v i))) + (∑ i, ∑ j, (M i j * (v j * v j))) := by
      unfold ip
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      linarith only [mul_nonneg (hM i j) (sq_nonneg (v i - v j))]
    linarith only [h1,h2,h3]
  have hU (i j) : 0 ≤ U i j := by
    exact mul_nonneg (sub_nonneg.mpr hq'.le) (hn i j)
  have hR (i) : ∑ j, U i j = 1-q := by
    simp only [U, Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,hr,mul_one]
  have hC (j) : ∑ i, U i j = 1-q := by
    simp only [U, Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,hc,mul_one]
  have hd : D v = ip v v - (1/2:ℝ)*(ip v (U.mulVec v) + ip v (U.transpose.mulVec v)) := by
    unfold D ip
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change v i * (v i - (1/2:ℝ)*(U.mulVec v i + U.transpose.mulVec v i)) = _
    ring
  linarith only [hd,hmat U hU hR hC,hmat U.transpose (fun i j => hU j i) hC hR]
end TK
end

section
open scoped Classical
namespace TK
open Filter
open scoped Topology
set_option maxHeartbeats 1200000 in
theorem pKernel : ∀ (d : ℕ) (K : Matrix (Fin d) (Fin d) ℝ) (q : ℝ)
    (T : Finset (Fin d)),
    (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ j, ∑ i, K i j = 1) → 0 < q → q < 1 → T.Nonempty →
    let V := Fin d → ℝ
    let U := (1-q) • K
    let ip := fun v w : V => ∑ i, v i*w i
    let η : V := fun i => if i ∈ T then 1 else 0
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j => if i ∈ T then 0 else U j i
    let D := fun v : V => ip v (v - ((1/2:ℝ) • (U.mulVec v + U.transpose.mulVec v)))
    ∃ f : V,
      HasSum (fun k : ℕ => (A^k).mulVec η) f ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ (∀ i ∈ T, f i = 1) ∧
      (∀ i, i ∉ T → f i = U.transpose.mulVec f i) ∧
      (∀ h : V, (∀ i ∈ T, h i = 1) →
        (∀ i, i ∉ T → h i = U.transpose.mulVec h i) → h = f) := by
  classical
  intro d K q T hK _ hcol hq hq' _ V U ip η A D
  have hr : 0 < 1-q := by linarith
  have hlt : 1-q < 1 := by linarith
  have ha (i j) : 0 ≤ A i j := by
    by_cases hi : i ∈ T
    · simp [A,hi]
    simp only [A,ite_eq_right hi,U,Matrix.smul_apply,smul_eq_mul]
    exact mul_nonneg hr.le (hK j i)
  have hrow (i) : (∑ j, A i j) = if i ∈ T then 0 else 1-q := by
    by_cases hi : i ∈ T
    · simp [A,hi]
    simp [A,hi,U,← Finset.mul_sum,hcol]
  have hnorm (x : V) : ‖A.mulVec x‖ ≤ (1-q)*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Matrix.mulVec_apply_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, A i j * ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,Real.norm_of_nonneg (ha i j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (ha i j)
      _ ≤ _ := by
        rw [← Finset.sum_mul,hrow]
        split
        · rw [zero_mul]; positivity
        exact le_rfl
  let b := fun n : ℕ => (A^n).mulVec η
  have hs (n : ℕ) : b (n+1) = A.mulVec (b n) := by
    unfold b
    rw [Matrix.mulVec_mulVec,pow_succ']
  have hsum : Summable b := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.le hlt).mul_right ‖η‖)
    intro n
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [hs,pow_succ',mul_assoc]
      exact (hnorm _).trans (mul_le_mul_of_nonneg_left ih hr.le)
  let f := ∑' n, b n
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, b j
  have hP (n : ℕ) : P (n+1) = A.mulVec (P n) + η := by
    have hm : A.mulVec (P n) = ∑ j ∈ Finset.range n, b (j+1) := by
      change A.mulVecLin (∑ j ∈ Finset.range n, b j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (hs j).symm
    rw [hm]
    unfold P
    rw [Finset.sum_range_succ']
    simp [b]
  have ht : Tendsto P atTop (𝓝 f) := hsum.hasSum.tendsto_sum_nat
  have hfix : f = A.mulVec f + η := by
    have hm : Continuous (fun x : V => A.mulVec x) := A.mulVecLin.continuous_of_finiteDimensional
    apply tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
    exact ((hm.continuousAt.tendsto.comp ht).add_const η).congr' (Eventually.of_forall
      fun n => (hP n).symm)
  have hb (n : ℕ) (i : Fin d) : 0 ≤ P n i ∧ P n i ≤ 1 := by
    induction n generalizing i with
    | zero => simp [P]
    | succ n ih =>
      rw [hP,Pi.add_apply,Matrix.mulVec_apply_eq_sum]
      have h₁ : 0 ≤ ∑ j, A i j * P n j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (ha _ _) (ih j).1)
      have h₂ : ∑ j, A i j * P n j ≤ ∑ j, A i j := Finset.sum_le_sum
        (fun j _ => mul_le_of_le_one_right (ha i j) (ih j).2)
      rw [hrow] at h₂
      unfold η
      split <;> split_ifs at h₂ <;> constructor <;> linarith
  have hsol (v : V) (i : Fin d) : (A.mulVec v + η) i =
      if i ∈ T then 1 else U.transpose.mulVec v i := by
    rw [Pi.add_apply,Matrix.mulVec_apply_eq_sum]
    by_cases hi : i ∈ T <;> simp [Matrix.mulVec_apply_eq_sum,η,A,hi]
  refine ⟨f,hsum.hasSum,?_,?_,?_,?_⟩
  · intro i
    exact isClosed_Icc.mem_of_tendsto (((continuous_apply i).tendsto f).comp ht)
      (Eventually.of_forall (fun n => hb n i))
  · intro i hi
    exact (congrFun hfix i).trans ((hsol f i).trans (ite_eq_left hi))
  · intro i hi
    exact (congrFun hfix i).trans ((hsol f i).trans (ite_eq_right hi))
  intro v h₁ h₂
  have hv : v = A.mulVec v + η := by
    ext i
    rw [hsol]
    split
    · exact h₁ _ (by assumption)
    exact h₂ _ (by assumption)
  have he : A.mulVec (v-f) = v-f := by
    rw [Matrix.mulVec_sub]
    exact (add_sub_add_right_eq_sub _ _ η).symm.trans (by rw [← hv,← hfix])
  have hn := hnorm (v-f)
  rw [he] at hn
  by_contra hne
  exact (not_lt_of_ge hn) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hlt)

end TK
end

section
open scoped Classical
namespace TK
set_option maxHeartbeats 1200000 in
theorem pIdent : ∀ (d : ℕ) (K : Matrix (Fin d) (Fin d) ℝ) (q : ℝ)
    (T : Finset (Fin d)),
    (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ j, ∑ i, K i j = 1) → 0 < q → q < 1 → T.Nonempty →
    let V := Fin d → ℝ
    let U := (1-q) • K
    let ip := fun v w : V => ∑ i, v i*w i
    let η : V := fun i => if i ∈ T then 1 else 0
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j => if i ∈ T then 0 else U j i
    let D := fun v : V => ip v (v - ((1/2:ℝ) • (U.mulVec v + U.transpose.mulVec v)))
    ∀ f : V, (∀ i ∈ T, f i = 1) →
      (∀ i, i ∉ T → f i = U.transpose.mulVec f i) →
      let g := f-η
      ip (U.mulVec η) f = (T.card : ℝ)-D f ∧
      ip (U.mulVec η) f = ip (U.mulVec η) η +
        ip ((U+U.transpose).mulVec η) g-D g ∧
      (∀ (back : Bool),
        let W := if back then U.transpose else U
        ip g g-ip (W.mulVec g) (W.mulVec g) =
          2*D g-ip (g-W.mulVec g) (g-W.mulVec g)) := by
  classical
  intro d K q T _ _ _ _ _ _ V U ip η A D f hf hfx g
  unfold V at *
  have comm (x y : Fin d → ℝ) : ip x y = ip y x :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have subr (x y z : Fin d → ℝ) : ip x (y-z) = ip x y - ip x z := by
    simp only [ip,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have subl (x y z : Fin d → ℝ) : ip (x-y) z = ip x z - ip y z := by
    simp only [ip,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have addr (x y z : Fin d → ℝ) : ip x (y+z) = ip x y + ip x z := by
    simp only [ip,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have addl (x y z : Fin d → ℝ) : ip (x+y) z = ip x z + ip y z := by
    simp only [ip,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have trans (x y : Fin d → ℝ) : ip (U.mulVec x) y = ip x (U.transpose.mulVec y) := by
    simp only [ip,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have Dt (x:Fin d → ℝ) : D x = ip x x - ip x (U.transpose.mulVec x) := by
    have hhalf (y:Fin d → ℝ) : ip x ((1/2:ℝ) • y) = (1/2:ℝ)*ip x y := by
      simp only [ip,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold D
    rw [subr,hhalf,addr,comm x (U.mulVec x),trans]
    ring
  have hη : ip η f = (T.card:ℝ) := by
    have he (i:Fin d) : η i*f i = if i∈T then 1 else 0 := by
      by_cases hi : i∈T
      · simp [η,hi,hf _ hi]
      · simp [η,hi]
    simp [ip,he]
  have hg0 (i) (hi:i∈T) : g i = 0 := by
    change f i - η i = 0
    simp [η,hi,hf i hi]
  have hηg : ip η g = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈T
    · rw [hg0 i hi]; simp
    · simp [η,hi]
  have hh : ip g f = ip g (U.transpose.mulVec f) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i∈T
    · rw [hg0 i hi]; simp
    · exact congrArg (fun t => g i*t) (hfx i hi)
  have h₁ : ip (U.mulVec η) f = (T.card:ℝ)-D f := by
    unfold g at hh
    rw [subl,subl,hη] at hh
    rw [trans,Dt]
    linarith only [hh]
  refine ⟨h₁,?_,?_⟩
  · have hfg : f = η + g := by unfold g; abel
    have he := h₁
    simp only [Dt,hfg,Matrix.mulVec_add,addl,addr,hηg,comm g η] at he
    rw [hfg,addr,Matrix.add_mulVec,addl,Dt]
    have hηη := hη
    rw [hfg,addr,hηg] at hηη
    linarith only [he,hηη,trans η η,trans η g,comm g (U.transpose.mulVec η)]
  · intro back W
    have he : ip g (W.mulVec g) = ip g (U.transpose.mulVec g) := by
      cases back
      · exact (comm g (U.mulVec g)).trans (trans g g)
      · rfl
    rw [Dt,subl g (W.mulVec g) _,subr g g (W.mulVec g),subr (W.mulVec g) g (W.mulVec g),
      comm (W.mulVec g) g,he]
    ring

end TK
end

section
open scoped Classical
namespace TK
set_option maxHeartbeats 1200000 in
theorem pHeat : ∀ (d : ℕ),
    let V := Fin d → ℝ
    let ip := fun v w : V => ∑ i, v i*w i
    ∀ (n : ℕ)
        (τ : Fin (n+1) → ℝ) (edge : Fin (n+1) → Fin d → Fin d → Bool)
        (perm : Fin n → Equiv.Perm (Fin d))
        (Y : Fin (n+1) → ℝ → V),
        let heat := fun (j : Fin (n+1)) (v : V) =>
          (1/2:ℝ) * ∑ i, ∑ k, if edge j i k then (v i-v k)^2 else 0
        (∀ j, 0 ≤ τ j) →
        (∀ j i k, edge j i k = edge j k i) →
        (∀ j, ContinuousOn (Y j) (Set.Icc 0 (τ j))) →
        (∀ j t, t ∈ Set.Ioo 0 (τ j) → ∀ i,
          HasDerivAt (fun t => Y j t i)
            (∑ k, if edge j i k then Y j t k-Y j t i else 0) t) →
        (∀ j : Fin n, ∀ i,
          Y j.succ 0 i = Y (Fin.castSucc j) (τ (Fin.castSucc j)) (perm j i)) →
        (∀ j t, t ∈ Set.Ioo 0 (τ j) →
          HasDerivAt (fun t => ip (Y j t) (Y j t)) (-2*heat j (Y j t)) t) ∧
        2 * (∑ j, ∫ t in (0:ℝ)..τ j, heat j (Y j t)) =
          ip (Y 0 0) (Y 0 0) -
          ip (Y (Fin.last n) (τ (Fin.last n))) (Y (Fin.last n) (τ (Fin.last n))) := by
  classical
  intro d V ip n τ edge perm Y heat hτ he hc hd hp
  have eq (j : Fin (n+1)) (v : V) :
      (∑ i, ((∑ k, if edge j i k then v k-v i else 0) * v i +
        v i * ∑ k, if edge j i k then v k-v i else 0)) = -2*heat j v := by
    unfold heat
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_mul,Finset.mul_sum]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he j k i]
    split <;> ring
  have hder (j : Fin (n+1)) (t : ℝ) (ht : t ∈ Set.Ioo 0 (τ j)) :
      HasDerivAt (fun t => ip (Y j t) (Y j t)) (-2*heat j (Y j t)) t := by
    rw [← eq]
    exact HasDerivAt.fun_sum fun i _ => (hd j t ht i).mul (hd j t ht i)
  refine ⟨hder,?_⟩
  let E := fun j t => ip (Y j t) (Y j t)
  have hstep (j : Fin (n+1)) :
      2 * (∫ t in (0:ℝ)..τ j, heat j (Y j t)) = E j 0 - E j (τ j) := by
    have hy (i) : ContinuousOn (fun t => Y j t i) (Set.Icc 0 (τ j)) :=
      (continuous_apply i).comp_continuousOn (hc j)
    have hE : ContinuousOn (E j) (Set.Icc 0 (τ j)) :=
      continuousOn_finsetSum _ fun i _ => (hy i).mul (hy i)
    have hterm (i k : Fin d) : ContinuousOn
        (fun t => if edge j i k then (Y j t i - Y j t k)^2 else 0)
        (Set.Icc 0 (τ j)) := by
      by_cases hk : edge j i k = true
      · simp only [hk,ite_true]
        exact ((hy i).sub (hy k)).pow 2
      simp only [hk]
      exact continuousOn_const
    have hh : ContinuousOn (fun t => -2*heat j (Y j t)) (Set.Icc 0 (τ j)) :=
      continuousOn_const.mul (continuousOn_const.mul (continuousOn_finsetSum Finset.univ
        fun i _ => continuousOn_finsetSum Finset.univ fun k _ => hterm i k))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hτ j) hE (hder j)
      (hh.intervalIntegrable_of_Icc (hτ j))
    rw [intervalIntegral.integral_const_mul] at h
    linarith
  have hperm (j : Fin n) : E j.succ 0 = E j.castSucc (τ j.castSucc) := by
    unfold E ip
    simp_rw [hp j]
    exact Equiv.sum_comp (perm j) (fun i => Y j.castSucc (τ j.castSucc) i *
      Y j.castSucc (τ j.castSucc) i)
  rw [Finset.mul_sum]
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ (fun j => E j 0),
    Fin.sum_univ_castSucc (fun j => E j (τ j))]
  simp_rw [hperm]
  unfold E
  ring
end TK
end

section
set_option maxHeartbeats 1600000 in

open scoped Classical in
private theorem hct1p0 : (∀ (d : ℕ) (K : Matrix (Fin d) (Fin d) ℝ) (q : ℝ)
    (T : Finset (Fin d)),
    (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ j, ∑ i, K i j = 1) → 0 < q → q < 1 → T.Nonempty →
    let V := Fin d → ℝ
    let U := (1-q) • K
    let ip := fun v w : V => ∑ i, v i*w i
    let η : V := fun i => if i ∈ T then 1 else 0
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j => if i ∈ T then 0 else U j i
    let D := fun v : V => ip v (v - ((1/2:ℝ) • (U.mulVec v + U.transpose.mulVec v)))
    (∀ v : V, q*ip v v ≤ D v) ∧
    ∃ f : V,
      HasSum (fun k : ℕ => (A^k).mulVec η) f ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ (∀ i ∈ T, f i = 1) ∧
      (∀ i, i ∉ T → f i = U.transpose.mulVec f i) ∧
      (∀ h : V, (∀ i ∈ T, h i = 1) →
        (∀ i, i ∉ T → h i = U.transpose.mulVec h i) → h = f) ∧
      let g := f-η
      (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ (∀ i ∈ T, g i = 0) ∧
      ip (U.mulVec η) f = (T.card : ℝ)-D f ∧
      ip (U.mulVec η) f = ip (U.mulVec η) η +
        ip ((U+U.transpose).mulVec η) g-D g ∧
      (∀ (back : Bool),
        let W := if back then U.transpose else U
        ip g g-ip (W.mulVec g) (W.mulVec g) =
          2*D g-ip (g-W.mulVec g) (g-W.mulVec g)) ∧
      ∀ (back : Bool) (n : ℕ)
        (τ : Fin (n+1) → ℝ) (edge : Fin (n+1) → Fin d → Fin d → Bool)
        (perm : Fin n → Equiv.Perm (Fin d))
        (Y : Fin (n+1) → ℝ → V),
        let W := if back then U.transpose else U
        let heat := fun (j : Fin (n+1)) (v : V) =>
          (1/2:ℝ) * ∑ i, ∑ k, if edge j i k then (v i-v k)^2 else 0
        (∀ j, 0 ≤ τ j) →
        (∀ j i k, edge j i k = edge j k i) →
        (∀ j, ContinuousOn (Y j) (Set.Icc 0 (τ j))) →
        (∀ j t, t ∈ Set.Ioo 0 (τ j) → ∀ i,
          HasDerivAt (fun t => Y j t i)
            (∑ k, if edge j i k then Y j t k-Y j t i else 0) t) →
        Y 0 0 = g →
        (∀ j : Fin n, ∀ i,
          Y j.succ 0 i = Y (Fin.castSucc j) (τ (Fin.castSucc j)) (perm j i)) →
        (1-q) • Y (Fin.last n) (τ (Fin.last n)) = W.mulVec g →
        (∀ j t, t ∈ Set.Ioo 0 (τ j) →
          HasDerivAt (fun t => ip (Y j t) (Y j t)) (-2*heat j (Y j t)) t) ∧
        (∑ j, ∫ t in (0:ℝ)..τ j, heat j (Y j t)) ≤ D g) := by
  classical
  intro d K q T hn hr hc hq hq' ht V U ip η A D
  refine ⟨TK.pCoercive d K q T hn hr hc hq hq' ht,?_⟩
  obtain ⟨f,hf,hbound,hpin,hout,huniq⟩ := TK.pKernel d K q T hn hr hc hq hq' ht
  refine ⟨f,hf,hbound,hpin,hout,huniq,?_⟩
  intro g
  have hg (i) (hi : i ∈ T) : g i = 0 := by
    change f i - η i = 0
    simp [η,hi,hpin i hi]
  obtain ⟨h1,h2,h3⟩ := TK.pIdent d K q T hn hr hc hq hq' ht f hpin hout
  refine ⟨?_,hg,h1,h2,h3,?_⟩
  · intro i
    by_cases hi : i ∈ T
    · simp [hg i hi]
    change 0 ≤ f i - η i ∧ f i - η i ≤ 1
    simpa [η,hi] using hbound i
  intro back n τ edge perm Y W heat hτ hsym hcont hd hz hj hl
  obtain ⟨hder,heq⟩ := TK.pHeat d n τ edge perm Y hτ hsym hcont hd hj
  refine ⟨hder,?_⟩
  let z := Y (Fin.last n) (τ (Fin.last n))
  have henergy : 2 * (∑ j, ∫ t in (0:ℝ)..τ j, heat j (Y j t)) =
      ip g g - ip z z := by rw [← hz];exact heq
  have loss : ip g g - ip (W.mulVec g) (W.mulVec g) =
      2*D g - ip (g-W.mulVec g) (g-W.mulVec g) := h3 back
  have hnonneg (y : V) : 0 ≤ ip y y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hterm : ip (W.mulVec g) (W.mulVec g) ≤ ip z z := by
    rw [← hl]
    change ip ((1-q) • z) ((1-q) • z) ≤ ip z z
    unfold ip
    refine Finset.sum_le_sum fun i _ => ?_
    change (1-q)*z i * ((1-q)*z i) ≤ z i*z i
    have hq2 : (1-q)^2 ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hq2 (sq_nonneg (z i))]
  linarith only [henergy,loss,hterm,hnonneg (g-W.mulVec g)]
end
end

theorem Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation : (by
  classical
  exact ∀ (d : ℕ) (K : Matrix (Fin d) (Fin d) ℝ) (q : ℝ)
    (T : Finset (Fin d)),
    (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    (∀ j, ∑ i, K i j = 1) → 0 < q → q < 1 → T.Nonempty →
    let V := Fin d → ℝ
    let U := (1-q) • K
    let ip := fun v w : V => ∑ i, v i*w i
    let η : V := fun i => if i ∈ T then 1 else 0
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j => if i ∈ T then 0 else U j i
    let D := fun v : V => ip v (v - ((1/2:ℝ) • (U.mulVec v + U.transpose.mulVec v)))
    (∀ v : V, q*ip v v ≤ D v) ∧
    ∃ f : V,
      HasSum (fun k : ℕ => (A^k).mulVec η) f ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ (∀ i ∈ T, f i = 1) ∧
      (∀ i, i ∉ T → f i = U.transpose.mulVec f i) ∧
      (∀ h : V, (∀ i ∈ T, h i = 1) →
        (∀ i, i ∉ T → h i = U.transpose.mulVec h i) → h = f) ∧
      let g := f-η
      (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ (∀ i ∈ T, g i = 0) ∧
      ip (U.mulVec η) f = (T.card : ℝ)-D f ∧
      ip (U.mulVec η) f = ip (U.mulVec η) η +
        ip ((U+U.transpose).mulVec η) g-D g ∧
      (∀ (back : Bool),
        let W := if back then U.transpose else U
        ip g g-ip (W.mulVec g) (W.mulVec g) =
          2*D g-ip (g-W.mulVec g) (g-W.mulVec g)) ∧
      ∀ (back : Bool) (n : ℕ)
        (τ : Fin (n+1) → ℝ) (edge : Fin (n+1) → Fin d → Fin d → Bool)
        (perm : Fin n → Equiv.Perm (Fin d))
        (Y : Fin (n+1) → ℝ → V),
        let W := if back then U.transpose else U
        let heat := fun (j : Fin (n+1)) (v : V) =>
          (1/2:ℝ) * ∑ i, ∑ k, if edge j i k then (v i-v k)^2 else 0
        (∀ j, 0 ≤ τ j) →
        (∀ j i k, edge j i k = edge j k i) →
        (∀ j, ContinuousOn (Y j) (Set.Icc 0 (τ j))) →
        (∀ j t, t ∈ Set.Ioo 0 (τ j) → ∀ i,
          HasDerivAt (fun t => Y j t i)
            (∑ k, if edge j i k then Y j t k-Y j t i else 0) t) →
        Y 0 0 = g →
        (∀ j : Fin n, ∀ i,
          Y j.succ 0 i = Y (Fin.castSucc j) (τ (Fin.castSucc j)) (perm j i)) →
        (1-q) • Y (Fin.last n) (τ (Fin.last n)) = W.mulVec g →
        (∀ j t, t ∈ Set.Ioo 0 (τ j) →
          HasDerivAt (fun t => ip (Y j t) (Y j t)) (-2*heat j (Y j t)) t) ∧
        (∑ j, ∫ t in (0:ℝ)..τ j, heat j (Y j t)) ≤ D g) := by
  exact hct1p0
