import Mathlib

theorem Conjectures.LanglandsBridges.TernaryCompressionRankAndGrowth : (by
  classical
  exact
    let q := fun n : ℕ => n / 3 + (if n % 3 = 2 then 1 else 0)
    let B := fun (n d : ℕ) =>
      (∑ j ∈ Finset.range (min (q n) d + 1), Nat.choose (q n) j) *
        27 ^ (3*d+1) * Nat.choose (83*n+d) d
    let W := Fin 8 → ℕ
    let deg := fun x : W =>
      12*x 0 + 6*x 1 + 8*x 2 + 4*x 3 + 10*x 4 + 8*x 5 + 6*x 6 + 3*x 7
    let cut := fun (N d : ℕ) (x : W) =>
      N ≤ deg x + d ∧ deg x ≤ N ∧ x 7 ≤ d ∧
        ∀ i : Fin 8, (i.val ≤ 5 → x i ≤ 4*d+1)
    (∀ (n d b : ℕ) (arm : Bool), 1 ≤ n → 1 ≤ b →
      let N := n * ((if arm then 8 else 4) + 6*b)
      ∀ occurs : Finset W,
        let allowed := occurs.filter (cut N d)
        allowed.card ≤ (d+1)^2 * (4*d+2)^6 ∧
        ∀ (E : Type) [Field E] [CharZero E] (a e : ℕ) (u v : W → ℕ),
          let V := fun h : ℕ => Fin h → E
          ∀ (single : ∀ w : W, V (u w) →ₗ[E] V (v w))
            (sectionMap : V a →ₗ[E] V e)
            (m : ℕ) (label : Fin m → W)
            (inc : ∀ i, V a →ₗ[E] V (u (label i)))
            (out : ∀ i, V (v (label i)) →ₗ[E] V e),
            (∀ i, label i ∈ allowed) → m ≤ B n d →
            sectionMap = (∑ i, (out i).comp ((single (label i)).comp (inc i))) →
            Module.finrank E ↥(LinearMap.range sectionMap) ≤ B n d *
              allowed.sup (fun w => Module.finrank E ↥(LinearMap.range (single w)))) ∧
    (∀ d : ℕ, ∃ C : ℕ, ∀ n : ℕ, B n d ≤ C * (n+1) ^ (2*d)) ∧
    (∀ D : ℕ → ℕ,
      (Filter.Tendsto (fun n : ℕ => (D n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) →
       Filter.Tendsto (fun n : ℕ => Real.log (B n (D n) : ℝ) / (n : ℝ))
         Filter.atTop (nhds 0)))) := by
  classical
  intro q B W deg cut
  refine ⟨?_, ?_, ?_⟩
  · intro n d b arm hn hb N occurs allowed
    constructor
    · let f : W → (Fin 6 → ℕ) × ℕ := fun x =>
        (fun i : Fin 6 => x ⟨i.val, by have := i.isLt; omega⟩, x 7)
      let t : Finset ((Fin 6 → ℕ) × ℕ) :=
        (Fintype.piFinset (fun _ : Fin 6 => Finset.range (4*d+2))) ×ˢ Finset.range (d+1)
      have Hf : ∀ x ∈ allowed, f x ∈ t := by
        intro x hx
        have hxc : cut N d x := (Finset.mem_filter.mp hx).2
        rcases hxc with ⟨h1, h2, h7, hsmall⟩
        apply Finset.mem_product.mpr
        constructor
        · apply Fintype.mem_piFinset.mpr
          intro i
          apply Finset.mem_range.mpr
          exact Nat.lt_succ_of_le (hsmall _ (by have hi := i.isLt; simp; omega))
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h7)
      have ht_card : t.card = (4*d+2)^6 * (d+1) := by
        dsimp [t]
        rw [Finset.card_product, Fintype.card_piFinset]
        simp [Finset.card_range, mul_comm]
      have hfib : ∀ b ∈ t, (allowed.filter (fun a => f a = b)).card ≤ d+1 := by
        intro b hb
        by_cases hempty : (allowed.filter (fun a => f a = b)).Nonempty
        · obtain ⟨x0, hx0F, hx0min⟩ :=
            Finset.exists_min_image (allowed.filter (fun a => f a = b)) (fun a => a 6) hempty
          have hsub : (allowed.filter (fun a => f a = b)).card ≤
              (Finset.Icc (x0 6) (x0 6 + d)).card := by
            apply Finset.card_le_card_of_injOn (fun a : W => a 6)
            · intro a ha
              have haF := Finset.mem_filter.mp (show a ∈ allowed.filter (fun a => f a = b) from ha)
              have hx0F' := Finset.mem_filter.mp hx0F
              have hca : cut N d a := (Finset.mem_filter.mp haF.1).2
              have hc0 : cut N d x0 := (Finset.mem_filter.mp hx0F'.1).2
              have hfa : f a = b := haF.2
              have hf0 : f x0 = b := hx0F'.2
              have heq : f a = f x0 := hfa.trans hf0.symm
              have e0 : a 0 = x0 0 := congrFun (congrArg Prod.fst heq) 0
              have e1 : a 1 = x0 1 := congrFun (congrArg Prod.fst heq) 1
              have e2 : a 2 = x0 2 := congrFun (congrArg Prod.fst heq) 2
              have e3 : a 3 = x0 3 := congrFun (congrArg Prod.fst heq) 3
              have e4 : a 4 = x0 4 := congrFun (congrArg Prod.fst heq) 4
              have e5 : a 5 = x0 5 := congrFun (congrArg Prod.fst heq) 5
              have e7 : a 7 = x0 7 := congrArg Prod.snd heq
              have hmin : x0 6 ≤ a 6 := hx0min a (show a ∈ allowed.filter (fun a => f a = b) from ha)
              dsimp [cut, deg] at hca hc0
              apply Finset.mem_Icc.mpr
              dsimp only
              exact ⟨hmin, by omega⟩
            · intro a1 ha1 a2 ha2 h6
              have hfa1 : f a1 = b := (Finset.mem_filter.mp ha1).2
              have hfa2 : f a2 = b := (Finset.mem_filter.mp ha2).2
              have heq : f a1 = f a2 := hfa1.trans hfa2.symm
              funext k
              fin_cases k
              · exact congrFun (congrArg Prod.fst heq) 0
              · exact congrFun (congrArg Prod.fst heq) 1
              · exact congrFun (congrArg Prod.fst heq) 2
              · exact congrFun (congrArg Prod.fst heq) 3
              · exact congrFun (congrArg Prod.fst heq) 4
              · exact congrFun (congrArg Prod.fst heq) 5
              · exact h6
              · exact congrArg Prod.snd heq
          rw [Nat.card_Icc] at hsub
          omega
        · have : allowed.filter (fun a => f a = b) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
          simp [this]
      have hmain := Finset.card_le_mul_card_image_of_maps_to Hf (d+1) hfib
      rw [ht_card] at hmain
      convert hmain using 1 <;> ring
    · intro E _ _ a e u v V single sectionMap m label inc out hlabel hm hsec
      rw [hsec]
      set C0 := allowed.sup (fun w => Module.finrank E ↥(LinearMap.range (single w))) with hC0
      have hi_le : ∀ i : Fin m,
          Module.finrank E ↥(LinearMap.range ((out i).comp ((single (label i)).comp (inc i)))) ≤ C0 := by
        intro i
        have hle : LinearMap.range ((out i).comp ((single (label i)).comp (inc i))) ≤
            Submodule.map (out i) (LinearMap.range (single (label i))) := by
          rintro y hy
          rcases hy with ⟨x, rfl⟩
          exact ⟨single (label i) (inc i x), ⟨inc i x, rfl⟩, rfl⟩
        have h1 := Submodule.finrank_mono hle
        have h2 := Submodule.finrank_map_le (out i) (LinearMap.range (single (label i)))
        have h3 : Module.finrank E ↥(LinearMap.range (single (label i))) ≤ C0 := by
          rw [hC0]
          exact Finset.le_sup (f := fun w => Module.finrank E ↥(LinearMap.range (single w))) (hlabel i)
        omega
      have hsum_le : ∀ s : Finset (Fin m),
          Module.finrank E ↥(LinearMap.range (∑ i ∈ s, (out i).comp ((single (label i)).comp (inc i)))) ≤
            s.card * C0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            rw [Finset.sum_empty]
            have : LinearMap.range (0 : (Fin a → E) →ₗ[E] (Fin e → E)) = ⊥ := LinearMap.range_zero
            rw [this]
            simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
            have hle := LinearMap.range_add_le
              ((out a).comp ((single (label a)).comp (inc a)))
              (∑ i ∈ s, (out i).comp ((single (label i)).comp (inc i)))
            have h1 := Submodule.finrank_mono hle
            have h2 := Submodule.finrank_add_le_finrank_add_finrank
              (LinearMap.range ((out a).comp ((single (label a)).comp (inc a))))
              (LinearMap.range (∑ i ∈ s, (out i).comp ((single (label i)).comp (inc i))))
            have hia := hi_le a
            calc Module.finrank E ↥(LinearMap.range ((out a).comp ((single (label a)).comp (inc a)) +
                  ∑ i ∈ s, (out i).comp ((single (label i)).comp (inc i))))
                ≤ Module.finrank E ↥(LinearMap.range ((out a).comp ((single (label a)).comp (inc a)))) +
                  Module.finrank E ↥(LinearMap.range (∑ i ∈ s, (out i).comp ((single (label i)).comp (inc i)))) := by omega
              _ ≤ C0 + s.card * C0 := by omega
              _ = (s.card + 1) * C0 := by ring
      have h := hsum_le Finset.univ
      rw [Finset.card_fin] at h
      exact h.trans (Nat.mul_le_mul_right C0 hm)
  · intro d
    refine ⟨(d+1) * 27^(3*d+1) * 84^d, fun n => ?_⟩
    have hqn : q n ≤ n := by
      dsimp [q]
      split_ifs <;> omega
    have hS : (∑ j ∈ Finset.range (min (q n) d + 1), Nat.choose (q n) j) ≤ (d+1) * (n+1)^d := by
      calc (∑ j ∈ Finset.range (min (q n) d + 1), Nat.choose (q n) j)
          ≤ ∑ _j ∈ Finset.range (min (q n) d + 1), (n+1)^d := by
            apply Finset.sum_le_sum
            intro j hj
            have hj' : j ≤ d := by
              have := Finset.mem_range.mp hj
              omega
            calc Nat.choose (q n) j ≤ (q n)^j := Nat.choose_le_pow _ _
              _ ≤ (n+1)^j := by gcongr; omega
              _ ≤ (n+1)^d := by
                  apply Nat.pow_le_pow_right (by omega : 1 ≤ n+1) hj'
        _ = (min (q n) d + 1) * (n+1)^d := by simp
        _ ≤ (d+1) * (n+1)^d := by
            apply Nat.mul_le_mul_right
            omega
    have hchoose2 : Nat.choose (83*n+d) d ≤ 84^d * (n+1)^d := by
      have h := Nat.choose_add_le_add_one_pow (83*n) d
      calc Nat.choose (83*n+d) d ≤ (83*n+1)^d := h
        _ ≤ (84*(n+1))^d := by gcongr <;> omega
        _ = 84^d * (n+1)^d := by rw [mul_pow]
    dsimp [B]
    calc (∑ j ∈ Finset.range (min (q n) d + 1), Nat.choose (q n) j) * 27 ^ (3*d+1) * Nat.choose (83*n+d) d
        ≤ ((d+1) * (n+1)^d) * 27 ^ (3*d+1) * (84^d * (n+1)^d) := by gcongr
      _ = ((d+1) * 27^(3*d+1) * 84^d) * ((n+1)^d * (n+1)^d) := by ring
      _ = ((d+1) * 27^(3*d+1) * 84^d) * (n+1)^(2*d) := by
          congr 2
          rw [← pow_add]
          congr 1
          omega
  · intro D hD
    let r : ℕ → ℝ := fun n => (D n : ℝ) / (n : ℝ)
    have hr : Filter.Tendsto r Filter.atTop (nhds 0) := hD
    let C0 : ℝ := 2 + Real.log 84 + 3 * Real.log 27
    let H : ℕ → ℝ := fun n => r n * C0 - 2 * (r n * Real.log (r n)) + Real.log 27 / (n : ℝ)
    have hrl : Filter.Tendsto (fun n => r n * Real.log (r n)) Filter.atTop (nhds 0) := by
      have h := (Real.continuous_mul_log.tendsto 0).comp hr
      simpa only [Function.comp_def, zero_mul] using h
    have hH0 : Filter.Tendsto H Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n => r n * C0) Filter.atTop (nhds 0) := by
        simpa using hr.mul_const C0
      have h2 : Filter.Tendsto (fun n => 2 * (r n * Real.log (r n))) Filter.atTop (nhds 0) := by
        simpa using hrl.const_mul (2 : ℝ)
      have h4 : Filter.Tendsto (fun n : ℕ => Real.log 27 / (n : ℝ)) Filter.atTop (nhds 0) :=
        Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop
      have hcomb := (h1.sub h2).add h4
      simpa [H] using hcomb
    have hBpos : ∀ n d : ℕ, 1 ≤ B n d := by
      intro n d
      dsimp [B]
      have hsum : 1 ≤ ∑ j ∈ Finset.range (min (q n) d + 1), Nat.choose (q n) j := by
        have hmem : 0 ∈ Finset.range (min (q n) d + 1) := by simp
        have h := Finset.single_le_sum (f := fun j => Nat.choose (q n) j) (fun i _ => Nat.zero_le _) hmem
        simpa using h
      have h27 : 1 ≤ 27 ^ (3*d+1) := Nat.one_le_pow _ _ (by decide)
      have hc : 1 ≤ Nat.choose (83*n+d) d := Nat.choose_pos (by omega)
      calc 1 = 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have hqn_le : ∀ n : ℕ, q n ≤ n := by
      intro n
      dsimp [q]
      split_ifs <;> omega
    have h4q : ∀ n : ℕ, 2 ≤ n → n ≤ 4 * q n := by
      intro n hn
      dsimp [q]
      split_ifs <;> omega
    have hr_small : ∀ᶠ n : ℕ in Filter.atTop, r n < 1/8 :=
      hr.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/8))
    have hN2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
    have hbound : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ Real.log (B n (D n) : ℝ) / (n : ℝ) ∧
        Real.log (B n (D n) : ℝ) / (n : ℝ) ≤ H n := by
      filter_upwards [hr_small, hN2] with n hrn hn2
      have hn_pos : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hBn : 1 ≤ (B n (D n) : ℝ) := by exact_mod_cast hBpos n (D n)
      have hlogBn : 0 ≤ Real.log (B n (D n) : ℝ) := Real.log_nonneg hBn
      have hlow : 0 ≤ Real.log (B n (D n) : ℝ) / (n : ℝ) := div_nonneg hlogBn hn_pos.le
      refine ⟨hlow, ?_⟩
      by_cases hd0 : D n = 0
      · have hB0 : B n 0 = 27 := by simp [B]
        have hr0 : r n = 0 := by dsimp [r]; rw [hd0]; simp
        dsimp [H]
        rw [hr0, hd0, hB0]
        simp
      · have hdpos : 0 < D n := Nat.pos_of_ne_zero hd0
        have hd_lt : D n < q n := by
          have hr' := hrn
          dsimp [r] at hr'
          rw [div_lt_iff₀ hn_pos] at hr'
          have hd_real : (D n : ℝ) * 8 < (n : ℝ) := by linarith
          have hd_nat : D n * 8 < n := by exact_mod_cast hd_real
          have h4 := h4q n hn2
          omega
        have hdm : D n ≤ q n := hd_lt.le
        have hmin : min (q n) (D n) = D n := min_eq_right hdm
        have hn_cast_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hd_cast_pos : (0:ℝ) < (D n : ℝ) := by exact_mod_cast hdpos
        have hd_cast_ne : (D n : ℝ) ≠ 0 := hd_cast_pos.ne'
        have hS_real : ((∑ j ∈ Finset.range (min (q n) (D n) + 1), Nat.choose (q n) j : ℕ) : ℝ) ≤
            (Real.exp 1 / (D n : ℝ) * (n : ℝ)) ^ (D n) := by
          have h1 := Real.sum_choose_le_exp_pow (d := D n) (m := q n) hdm
          rw [hmin] at *
          push_cast at h1 ⊢
          refine h1.trans ?_
          apply pow_le_pow_left₀ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hqn_le n
        have hc2 : (Nat.choose (83*n+(D n)) (D n) : ℝ) ≤
            (Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ))) ^ (D n) := by
          have hd_le_m : D n ≤ 83*n + D n := by omega
          have h1s := Real.sum_choose_le_exp_pow (d := D n) (m := 83*n + D n) hd_le_m
          have hmem : D n ∈ Finset.range (D n + 1) := by simp
          have hsum_ge := Finset.single_le_sum
            (f := fun i => (Nat.choose (83*n+D n) i : ℝ)) (fun i _ => by positivity) hmem
          have hc_le : (Nat.choose (83*n+D n) (D n) : ℝ) ≤
              (Real.exp 1 / (D n : ℝ) * ((83*n + D n : ℕ) : ℝ)) ^ (D n) := hsum_ge.trans h1s
          have hcast_m : (((83*n + D n : ℕ)) : ℝ) = 83*(n:ℝ) + (D n : ℝ) := by push_cast; ring
          rw [hcast_m] at hc_le
          refine hc_le.trans ?_
          apply pow_le_pow_left₀ (by positivity)
          have hle_n : (D n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdm.trans (hqn_le n)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        have hXpos : 0 < (Real.exp 1 / (D n : ℝ) * (n : ℝ)) * (Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ))) := by
          positivity
        let UB : ℝ := (((Real.exp 1 / (D n : ℝ) * (n : ℝ)) * (Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ)))) ^ (D n)) * (27:ℝ)^(3*(D n)+1)
        have hUBpos : 0 < UB := by dsimp [UB]; positivity
        have hBleUB : (B n (D n) : ℝ) ≤ UB := by
          have hcast : (B n (D n) : ℝ) =
              ((∑ j ∈ Finset.range (min (q n) (D n) + 1), Nat.choose (q n) j : ℕ) : ℝ) *
                (27:ℝ)^(3*(D n)+1) * (Nat.choose (83*n+(D n)) (D n) : ℝ) := by
            dsimp [B]
            push_cast
            ring
          rw [hcast]
          dsimp only [UB]
          rw [mul_pow]
          calc _ ≤ (Real.exp 1 / (D n : ℝ) * (n : ℝ)) ^ (D n) * (27:ℝ)^(3*(D n)+1) *
                (Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ))) ^ (D n) := by gcongr
            _ = _ := by ring
        have hlogUB_le : Real.log (B n (D n) : ℝ) ≤ Real.log UB :=
          Real.log_le_log (by linarith) hBleUB
        have hdiv : Real.log (B n (D n) : ℝ) / (n : ℝ) ≤ Real.log UB / (n : ℝ) := by
          gcongr
        refine hdiv.trans (le_of_eq ?_)
        have h1 : Real.log (Real.exp 1 / (D n : ℝ) * (n : ℝ)) =
            1 - Real.log (D n : ℝ) + Real.log (n : ℝ) := by
          rw [Real.log_mul (by positivity) hn_cast_ne,
            Real.log_div (Real.exp_ne_zero 1) hd_cast_ne, Real.log_exp] <;> ring
        have h2 : Real.log (Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ))) =
            (1 + Real.log 84) - Real.log (D n : ℝ) + Real.log (n : ℝ) := by
          rw [Real.log_mul (by positivity : Real.exp 1 / (D n : ℝ) ≠ 0)
            (by positivity : (84:ℝ) * (n : ℝ) ≠ 0),
            Real.log_div (Real.exp_ne_zero 1) hd_cast_ne, Real.log_exp,
            Real.log_mul (by norm_num : (84:ℝ) ≠ 0) hn_cast_ne] <;> ring
        have hX : Real.log ((Real.exp 1 / (D n : ℝ) * (n : ℝ)) * (Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ)))) =
            (2 + Real.log 84) + 2*(Real.log (n : ℝ) - Real.log (D n : ℝ)) := by
          rw [Real.log_mul (by positivity : Real.exp 1 / (D n : ℝ) * (n : ℝ) ≠ 0)
            (by positivity : Real.exp 1 / (D n : ℝ) * (84 * (n:ℝ)) ≠ 0), h1, h2] <;> ring
        dsimp only [UB]
        rw [Real.log_mul (pow_ne_zero _ hXpos.ne') (pow_ne_zero _ (by norm_num)),
          Real.log_pow, Real.log_pow, hX]
        dsimp [H, C0, r]
        have hdiff : Real.log (n : ℝ) - Real.log (D n : ℝ) =
            - Real.log ((D n : ℝ) / (n : ℝ)) := by
          rw [Real.log_div hd_cast_ne hn_cast_ne]
          ring
        rw [hdiff]
        push_cast
        field_simp <;> ring
    apply squeeze_zero' (hbound.mono fun n hn => hn.1) (hbound.mono fun n hn => hn.2) hH0
