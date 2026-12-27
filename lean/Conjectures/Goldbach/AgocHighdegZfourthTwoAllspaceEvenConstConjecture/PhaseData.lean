import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.DualTorus

noncomputable section
open Filter Finset Qrt2.Rank
open scoped Topology
namespace Qrt2.Fejer
variable {t : ℝ}

/-- Do not project away the angular part of the complex embedding. -/
def Root.phase (h : Root t) : Expo →* Dyn.Space where
  toFun g := (fun i => place t g i.castSucc, imPlace t (unitVec g))
  map_one' := by
    refine Prod.ext (funext fun i => place_one t i.castSucc) ?_
    change imPlace t (unitVec 1) = 1
    rw [unitVec_one]
    apply Complex.ext <;> simp [one,im_def]
  map_mul' g k := by
    refine Prod.ext (funext fun i => h.place_mul g k i.castSucc) ?_
    change imPlace t (unitVec (g*k)) = imPlace t (unitVec g) * imPlace t (unitVec k)
    rw [unitVec_mul,im_mul h.cubic]

lemma Root.phase_real (h : Root t) (g : Expo) (i : Fin 2) :
    (h.phase g).1 i = place t g i.castSucc := rfl

lemma Root.phase_sq (h : Root t) (g : Expo) : ‖(h.phase g).2‖ ^ 2 = |place t g 2| := by
  rw [place,complex_value,abs_of_nonneg (sq_nonneg _)]
  rfl

lemma Root.expands (h : Root t) : Dyn.Expands (h.phase grow) 0 := by
  refine ⟨h.grow0.trans_le (le_abs_self _),fun j hj => ?_,?_⟩
  · fin_cases j
    · exact (hj rfl).elim
    · exact h.grow1
  · nlinarith [h.phase_sq grow,h.grow2]

lemma Root.expands_one (h : Root t) : Dyn.Expands (h.phase turn⁻¹) 1 := by
  refine ⟨?_,fun j hj => ?_,?_⟩
  · change 1 < |place t turn⁻¹ 1|
    rw [h.place_inv,abs_inv,one_lt_inv₀ (abs_pos.mpr (h.place_ne _ _))]
    apply (Real.log_lt_log_iff (abs_pos.mpr (h.place_ne _ _)) zero_lt_one).mp
    rw [Real.log_one]
    exact h.log_turn1
  · fin_cases j
    · change |place t turn⁻¹ 0| < 1
      rw [h.place_inv,abs_inv]
      exact inv_lt_one_of_one_lt₀ (h.turn0.trans_le (le_abs_self _))
    · exact (hj rfl).elim
  · have e := h.phase_sq turn⁻¹
    rw [h.place_inv,abs_inv] at e
    nlinarith [inv_lt_one_of_one_lt₀ h.turn2]

lemma Root.phase_sep (h : Root t) (i j : Fin 2) (hij : i ≠ j) :
    ∃ g : ℕ → Expo,
      Tendsto (fun n => (h.phase (g n)).1 i) atTop (𝓝 1) ∧
      Tendsto (fun n => |(h.phase (g n)).1 j|) atTop atTop :=
  h.separate i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e))

lemma Root.phase_drive (h : Root t) (i : Fin 2) :
    ∃ g : Expo, Dyn.Expands (h.phase g) i := by
  fin_cases i
  · exact ⟨grow,h.expands⟩
  · exact ⟨turn⁻¹,h.expands_one⟩

set_option maxHeartbeats 1200000 in
/-- A single time length suffices for forward real coding and both
backward codes. This avoids changing the invariant component between
the codes. -/
lemma Root.time_length (h : Root t) :
    ∃ k : ℕ, Dyn.Expands (h.phase (grow^k)) 0 ∧
      Real.exp (step t) ≤ |(h.phase (grow^k)).1 0| ∧
      Real.exp (step t) ≤ |(h.phase (grow^k)⁻¹).1 1| ∧
      Real.exp (step t) ≤ ‖(h.phase (grow^k)⁻¹).2‖ := by
  have h0 : 1 < |(h.phase grow).1 0| := h.expands.1
  have h1 : 1 < |(h.phase grow⁻¹).1 1| := by
    change 1 < |place t grow⁻¹ 1|
    rw [h.place_inv,abs_inv]
    exact (one_lt_inv₀ (abs_pos.mpr (h.place_ne _ _))).mpr h.grow1
  have h2 : 1 < ‖(h.phase grow⁻¹).2‖ := by
    have he := h.phase_sq grow⁻¹
    rw [h.place_inv,abs_inv] at he
    have hl := (one_lt_inv₀ (abs_pos.mpr (h.place_ne _ _))).mpr h.grow2
    nlinarith [norm_nonneg (h.phase grow⁻¹).2]
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h.grow1
  have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h.expands.2.2
  obtain ⟨k,hk,hp,hq,hr,hs,hu⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_pow_atTop_atTop_of_one_lt h0).eventually (eventually_ge_atTop (Real.exp (step t)))).and
    (((tendsto_pow_atTop_atTop_of_one_lt h1).eventually (eventually_ge_atTop (Real.exp (step t)))).and
    (((tendsto_pow_atTop_atTop_of_one_lt h2).eventually (eventually_ge_atTop (Real.exp (step t)))).and
    ((h3.eventually (gt_mem_nhds zero_lt_one)).and
      (h4.eventually (gt_mem_nhds zero_lt_one))))))).exists
  refine ⟨k,?_,?_,?_,?_⟩
  · rw [map_pow]
    refine ⟨?_,fun j hj => ?_,?_⟩
    · change 1 < |(h.phase grow).1 0 ^ k|
      rw [abs_pow]
      exact one_lt_pow₀ h0 hk.ne'
    · fin_cases j
      · exact (hj rfl).elim
      · change |place t grow 1 ^ k| < 1
        rw [abs_pow]; exact hs
    · change ‖(h.phase grow).2 ^ k‖ < 1
      rw [norm_pow]; exact hu
  · rw [map_pow]
    change _ ≤ |(h.phase grow).1 0 ^ k|
    rw [abs_pow]; exact hp
  · rw [← inv_pow,map_pow]
    change _ ≤ |(h.phase grow⁻¹).1 1 ^ k|
    rw [abs_pow]; exact hq
  · rw [← inv_pow,map_pow]
    change _ ≤ ‖(h.phase grow⁻¹).2 ^ k‖
    rw [norm_pow]; exact hr

end Qrt2.Fejer
end
