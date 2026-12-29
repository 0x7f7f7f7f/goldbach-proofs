import Conjectures.TriangleLogSaving.Wp02.Risk
import Conjectures.TriangleLogSaving.Wp02.Geo
import Conjectures.TriangleLogSaving.Wp02.Reindex
import Conjectures.TriangleLogSaving.Wp02.Change

/- The crude pair bound is from kamyururi's D02dV2. -/
noncomputable section
namespace WLo
open Real
open scoped Classical

private theorem shifted_crude {X x a K : ℝ} {j k : ℕ}
    (hX : 16 ≤ X) (hj : j ∈ J X) (ha : 1 ≤ a) (hk : (k:ℝ) + 1 ≤ j + a)
    (hK : ZUpper.crudeC ≤ K) :
    P x k ≤ K * (log X + a)^2 := by
  have hY := ypos k
  have hY1 := ypos1 k
  have h0 := log_nonneg (show 1 ≤ 2*Y k by linarith)
  have hu : log (2*Y k) ≤ log X + a := by
    have ht := log_le_log (ypos j) (mem_lt hX hj).le
    rw [log_y] at ht
    rw [Real.log_mul (by norm_num) hY.ne',log_y]
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h3 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    linarith [mul_le_mul_of_nonneg_right hk h3, mul_le_mul_of_nonneg_left
      (show log 2 ≤ 1 by linarith) (show 0 ≤ a by linarith)]
  unfold P
  rw [div_le_iff₀ hY]
  have hc := ZUpper.crudeC_pos
  refine (ZUpper.f_crude x hY1).trans ?_
  rw [mul_right_comm ZUpper.crudeC]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hK (pow_le_pow_left₀ h0 hu 2) (sq_nonneg _) (hc.le.trans hK)) hY.le

private theorem shifted_rows
    (hw : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X → Wk (log X) (J X) (P X) C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X x : ℝ) (r i n : ℕ),
      16 ≤ X → 1 ≤ x → |log x - log X| ≤ (r:ℝ)+1 → n ≤ i+1 →
      Wk (log X) ((J X).filter fun j => r ≤ j)
        (fun j => P x (j-r+n)) (C*((r:ℝ)+1)^4*((i:ℝ)+1)^4) := by
  obtain ⟨H,hH,w⟩ := hw
  obtain ⟨A,hA,ri⟩ := reindex
  let K := max H ZUpper.crudeC
  have hK : 1 ≤ K := hH.trans (le_max_left _ _)
  have hK0 : 0 < K := by linarith
  refine ⟨16*A*K, by positivity, ?_⟩
  intro X x r i n hX hx hd hn
  let a := 2*((r:ℝ)+1)*((i:ℝ)+1)
  have hr : (r:ℝ)+1 ≤ a := by unfold a; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hi : (n:ℝ)+1 ≤ a := by
    have hu : (n:ℝ) ≤ i+1 := by exact_mod_cast hn
    unfold a
    nlinarith [Nat.cast_nonneg (α := ℝ) r, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (Nat.cast_nonneg (α := ℝ) i)]
  have ha : 1 ≤ a := by linarith
  rw [show 16*A*K*((r:ℝ)+1)^4*((i:ℝ)+1)^4 = A*K*a^4 by unfold a; ring]
  refine ri X x a K _ (P x) (fun j => j-r+n) hX hx ha hK (hd.trans hr) ?_ ?_
    (Finset.filter_subset _ _) ?_ ?_
  · intro j hj
    rw [Nat.cast_add, Nat.cast_sub (Finset.mem_filter.mp hj).2, abs_le]
    constructor <;> linarith
  · intro j hj k hk he
    have hj' : r ≤ j := (Finset.mem_filter.mp hj).2
    have hk' : r ≤ k := (Finset.mem_filter.mp hk).2
    dsimp only at he
    omega
  · intro j hj
    apply shifted_crude hX (Finset.mem_filter.mp hj).1 ha _ (le_max_right _ _)
    rw [Nat.cast_add, Nat.cast_sub (Finset.mem_filter.mp hj).2]
    linarith
  · intro hx'
    exact (w x hx').enlarge (log_nonneg hx) (le_max_left _ _)

private theorem fee_le {x : ℝ} (hx : 0 < x) (k v : ℕ) :
    ZUpper.fee x (Y k) v ≤
      ∑ i ∈ Finset.range v, (3/4:ℝ)^i * ZUpper.risk x (Y (k+i)) := by
  have hw : 1 / √(2:ℝ) ≤ 3/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply Finset.sum_le_sum
  intro i _
  rw [show (2:ℝ)^i * Y k = Y (k+i) by unfold Y; rw [pow_add, mul_comm]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw i)
    (ZUpper.risk_pos hx (ypos _))

theorem zrow (hrh : RiemannHypothesis)
    (hw : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X → Wk (Real.log X) (J X) (P X) C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X x : ℝ) (r : ℕ) (v : ℕ → ℕ),
      16 ≤ X → 1 ≤ x → |Real.log x - Real.log X| ≤ (r:ℝ)+1 →
      Wk (Real.log X) ((J X).filter fun j => r ≤ j)
        (fun j => ZUpper.budget x (Y (j-r)) (v j)) (C*((r:ℝ)+1)^4) := by
  obtain ⟨C,hC,sh⟩ := shifted_rows hw
  obtain ⟨H,hH,hl⟩ := logWeak
  obtain ⟨R,hR,hr⟩ := riskBound hrh
  have hH' : 0 < H := by linarith
  have hg : 0 < geoC 4 := by linarith [geo_one 4]
  let K := (1+R)^2 * (4*(H+C))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max 1 (4*(C+geoC 4*K)), le_max_left _ _, ?_⟩
  intro X x r v hX hx hd
  let s := (J X).filter fun j => r ≤ j
  let a := ((r:ℝ)+1)^4
  have ha : 1 ≤ a := one_le_pow₀ (by simp)
  have ha' : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hL := one_log hX
  have hL0 : 0 ≤ log X := by linarith
  have hbase : Wk (log X) s (fun j => P x (j-r)) (C*a) := by
    simpa only [Nat.add_zero,Nat.cast_zero,zero_add,one_pow,mul_one] using
      sh X x r 0 0 hX hx hd (by norm_num)
  have hone : Wk (log X) s (fun _ => 1) H :=
    (hl X hX).sub (Finset.filter_subset _ _) (fun _ _ => hL)
  have hi (i : ℕ) : Wk (log X) s (fun j => ZUpper.risk x (Y (j-r+i)))
      (K*a*((i:ℝ)+1)^4) := by
    let b := ((i:ℝ)+1)^4
    have hb : 1 ≤ b := one_le_pow₀ (by simp)
    have hb' : 0 < b := by linarith
    have hone' : Wk (log X) s (fun _ => 1) (H*a*b) :=
      hone.enlarge hL0 ((le_mul_of_one_le_right hH'.le ha).trans
        (le_mul_of_one_le_right (by positivity) hb))
    have hp : Wk (log X) s (fun j => P x (j-r+i+1)) (C*a*b) := by
      simpa only [Nat.add_assoc] using sh X x r i (i+1) hX hx hd le_rfl
    have hs := (hone'.add hp hL0 (by positivity)).scale hL0 (by positivity)
      (show 1 ≤ 1+R by linarith)
    have he : (1+R)^2 * (4*(H*a*b+C*a*b)) = K*a*b := by unfold K; ring
    rw [he] at hs
    apply hs.mono
    intro j _
    refine (hr x hx0 (j-r+i)).trans ?_
    have hnn : 0 ≤ P x (j-r+i+1) :=
      div_nonneg (ZUpper.f_nonneg hx0 _) (ypos _).le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm := mix (s := s) 4 hL0 (show 0 ≤ K*a by positivity)
    (fun j => Finset.range (v j)) (fun i j => ZUpper.risk x (Y (j-r+i)))
    (fun i => (hi i).restrict (Finset.filter_subset _ _))
  have ht := hbase.add hm hL0 (by positivity)
  apply Wk.enlarge (A := 4*(C*a+geoC 4*(K*a))) _ hL0
  · exact (show 4*(C*a+geoC 4*(K*a)) = 4*(C+geoC 4*K)*a by ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha'.le)
  · exact ht.mono fun j _ => add_le_add le_rfl (fee_le hx0 (j-r) (v j))

end WLo
