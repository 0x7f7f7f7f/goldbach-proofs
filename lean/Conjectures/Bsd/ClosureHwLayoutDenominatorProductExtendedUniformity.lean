import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout


open OAI.NumberTheory.RankCircuits.Assembly

private theorem layoutTaxBound (q : Strip) (d : Recipe) : Real.log 200 ≤ q.taxLog d := by
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ (mul_pos d.jitter q.pos)).mpr
  have hh := mul_le_mul d.small q.short q.pos.le (by norm_num)
  linarith only [hh, d.casts]

private theorem layoutCostBound (q : Strip) (d : Recipe) : 0 ≤ q.cost d := by
  have hx := q.pos
  have hm := q.weight
  have hb := zero_lt_one.trans_le q.bank_one
  have ht := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200)).trans (layoutTaxBound q d)
  have hf : 0 ≤ d.fee := by unfold Recipe.fee; split <;> positivity
  unfold Strip.cost Strip.diag Strip.lin Strip.tail
  positivity

private theorem layoutInt (d : Recipe) : ∃ k : ℕ, 5 ≤ k ∧ d.η = (2 * (k : ℝ))⁻¹ := by
  obtain ⟨k,hk⟩ := d.integer
  refine ⟨k, ?_, hk⟩
  have hp := d.jitter
  have hs := d.small
  rw [hk, inv_pos] at hp
  rw [hk, ← one_div, div_le_div_iff₀ hp (by norm_num)] at hs
  exact_mod_cast (show (5 : ℝ) ≤ k by linarith only [hs])

set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ClosureHwLayoutDenominatorProductExtendedUniformity : ((∀ {α : Type} {I E : α → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (E a)] (L : ∀ a, OAI.NumberTheory.RankCircuits.Assembly.Layout (I a) (E a)) (n D : ℕ) (K0 : ℝ), 1 ≤ K0 → 1 ≤ D → (∀ a, ((Finset.univ : Finset (I a × Bool)).card ≤ n ∧ (Finset.univ : Finset (E a)).card ≤ n ∧ (∀ j : I a × Bool, |((L a).slot j).b * ((L a).slot j).m| ≤ K0 ∧ |((L a).slot j).ℓ| ≤ K0 ∧ |((L a).slot j).taxLog (L a).d| ≤ K0 ∧ (∃ u : ℤ, ((L a).slot j).ℓ = (u : ℝ) / (D : ℝ)) ∧ (∃ u : ℤ, ((L a).slot j).b * ((L a).slot j).m = (u : ℝ) / (D : ℝ))) ∧ |(L a).cover| ≤ K0 ∧ |(L a).cost| ≤ K0 ∧ ((L a).ret.p.val : ℝ) ≤ K0 ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K0) ∧ |(L a).d.η| ≤ K0 ∧ ((L a).d.N : ℝ) ≤ K0 ∧ (∃ u : ℤ, (L a).d.η = (u : ℝ) / (D : ℝ)))) → ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ K = ((n : ℝ) + 1) * (K0 ^ 2 + K0 + 1) ∧ δ = (D : ℝ)⁻¹ ∧ ∀ a, ((∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≤ K ∧ |((L a).slot j).ℓ| ≤ K ∧ ((L a).slot j).taxLog (L a).d ≤ K ∧ |((L a).slot j).b * ((L a).slot j).m| ≤ K) ∧ (L a).cover ≤ K ∧ (L a).cost ≤ K ∧ ((L a).ret.p.val : ℝ) ≤ K ∧ (∀ x : E a, (((L a).step x).q.1.val : ℝ) ≤ K) ∧ ((Finset.univ.image (fun j : I a × Bool => ((L a).slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset (I a × Bool)).card : ℝ) ∧ (∀ j1 j2 : I a × Bool, ((L a).slot j1).ℓ ≠ ((L a).slot j2).ℓ → δ ≤ |((L a).slot j1).ℓ - ((L a).slot j2).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).ℓ ≠ 0 → δ ≤ |((L a).slot j).ℓ|) ∧ (∀ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m ≠ 0 → δ ≤ |((L a).slot j).b * ((L a).slot j).m|) ∧ (L a).cover ≤ K * (|(L a).cost| + 1) ∧ (L a).cost ≤ K * (|(L a).cover| + 1) ∧ (∑ j : I a × Bool, ((L a).slot j).b * ((L a).slot j).m) ≤ K ∧ (∑ j : I a × Bool, (((L a).slot j).b * ((L a).slot j).m) ^ 2) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).b * ((L a).slot j).m|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).ℓ|) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).taxLog (L a).d|) ≤ K ∧ (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ ((L a).ret.p.val : ℝ) + (∑ x : E a, (((L a).step x).q.1.val : ℝ)) ≤ K ∧ |(L a).d.η| ≤ K ∧ ((L a).d.N : ℝ) ≤ K ∧ ((L a).d.η ≠ 0 → δ ≤ |(L a).d.η|) ∧ |(L a).cover| ≤ K ∧ |(L a).cost| ≤ K ∧ (∀ j : I a × Bool, 0 < ((L a).slot j).ℓ ∧ ((L a).slot j).ℓ ≤ 1 / 10 ∧ 1000 < ((L a).slot j).b ∧ 0 < ((L a).slot j).m ∧ 0 < ((L a).slot j).b * ((L a).slot j).m ∧ Real.log 200 ≤ ((L a).slot j).taxLog (L a).d) ∧ 0 < (L a).d.η ∧ (L a).d.η ≤ 1 / 10 ∧ (∃ k : ℕ, 5 ≤ k ∧ (L a).d.η = (2 * (k : ℝ))⁻¹) ∧ 1 ≤ ((L a).d.N : ℝ) ∧ 0 ≤ (L a).cost ∧ (∑ j : I a × Bool, ((L a).slot j).ℓ * (((L a).slot j).b * ((L a).slot j).m) ^ 2) ≤ K ∧ (∑ j : I a × Bool, |((L a).slot j).ℓ * (((L a).slot j).b * ((L a).slot j).m)|) ≤ K))) := by
  intro α I E _ _ L n D B hB hD H
  classical
  let M := B ^ 2 + B + 1
  let K := ((n : ℝ) + 1) * M
  have hb0 : 0 ≤ B := zero_le_one.trans hB
  have h1 : B ≤ M := by dsimp [M]; linarith [sq_nonneg B]
  have h2 : B^2 ≤ M := by dsimp [M]; linarith
  have hm := hb0.trans h1
  have hk : M ≤ K := le_mul_of_one_le_left hm (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hbk := h1.trans hk
  have hkn := hb0.trans hbk
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hd0 := zero_lt_one.trans_le hd
  have grid {x : ℝ} (h : ∃ u : ℤ, x = (u : ℝ) / D) (hx : x ≠ 0) : (D : ℝ)⁻¹ ≤ |x| := by
    obtain ⟨u,rfl⟩ := h
    have hu : u ≠ 0 := by intro he; simp [he] at hx
    have hu' : (1 : ℝ) ≤ |(u : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |u| from Int.one_le_abs hu)
    rw [abs_div, abs_of_pos hd0, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_pos.mpr hd0).le hu'
  have agg {J : Type} [Fintype J] (hj : (Finset.univ : Finset J).card ≤ n)
      (f : J → ℝ) (hf : ∀ i, f i ≤ M) : ∑ i, f i ≤ (n : ℝ) * M := by
    calc
      _ ≤ ∑ _i : J, M := Finset.sum_le_sum fun i _ => hf i
      _ = ((Finset.univ : Finset J).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hm
  have hn : (n : ℝ) * M ≤ K := mul_le_mul_of_nonneg_right (by linarith) hm
  refine ⟨K, (D : ℝ)⁻¹, hB.trans hbk, inv_pos.mpr hd0, inv_le_one_of_one_le₀ hd, rfl, rfl, ?_⟩
  intro a
  obtain ⟨hi,he,hs,hv,hc,hp,hq,heta,hN,hg⟩ := H a
  have bv := ((le_abs_self _).trans hv).trans hbk
  have bc := ((le_abs_self _).trans hc).trans hbk
  have hq' := agg he (fun x => (((L a).step x).q.1.val : ℝ)) (fun x => (hq x).trans h1)
  refine ⟨?_,bv,bc,hp.trans hbk,fun x => (hq x).trans hbk,Nat.cast_le.mpr Finset.card_image_le,
    ?_,fun j => grid (hs j).2.2.2.1,fun j => grid (hs j).2.2.2.2,
    bv.trans (le_mul_of_one_le_right hkn (le_add_of_nonneg_left (abs_nonneg _))),
    bc.trans (le_mul_of_one_le_right hkn (le_add_of_nonneg_left (abs_nonneg _))),
    ?_,?_,?_,?_,?_,hq'.trans hn,?_,heta.trans hbk,hN.trans hbk,grid hg,hv.trans hbk,hc.trans hbk,?_,
    (L a).d.jitter,(L a).d.small,layoutInt _,(L a).d.casts,?_,?_,?_⟩
  · intro j
    obtain ⟨hb,hl,ht,_⟩ := hs j
    exact ⟨(le_abs_self _).trans (hb.trans hbk), hl.trans hbk, (le_abs_self _).trans (ht.trans hbk),hb.trans hbk⟩
  · intro i j hij
    refine grid ?_ (sub_ne_zero.mpr hij)
    obtain ⟨u,hu⟩ := (hs i).2.2.2.1
    obtain ⟨v,hv'⟩ := (hs j).2.2.2.1
    exact ⟨u-v, by rw [hu,hv',Int.cast_sub,sub_div]⟩
  · refine le_trans (agg hi _ ?_) hn
    exact fun j => (le_abs_self _).trans ((hs j).1.trans h1)
  · refine le_trans (agg hi _ ?_) hn
    intro j
    have t := pow_le_pow_left₀ (abs_nonneg _) (hs j).1 2
    rw [sq_abs] at t
    exact t.trans h2
  · refine le_trans (agg hi _ ?_) hn
    exact fun j => (hs j).1.trans h1
  · refine le_trans (agg hi _ ?_) hn
    exact fun j => (hs j).2.1.trans h1
  · refine le_trans (agg hi _ ?_) hn
    exact fun j => (hs j).2.2.1.trans h1
  · dsimp [K]
    rw [add_mul, one_mul, add_comm ((n : ℝ) * M)]
    exact add_le_add (hp.trans h1) hq'
  · intro j
    let q := (L a).slot j
    exact ⟨q.pos,q.short,by linarith only [q.bank,q.clip],q.weight,
      mul_pos (zero_lt_one.trans_le q.bank_one) q.weight,layoutTaxBound _ _⟩
  · exact Finset.sum_nonneg fun j _ => layoutCostBound ((L a).slot j) (L a).d
  · refine le_trans (agg hi _ ?_) hn
    intro j
    have t := pow_le_pow_left₀ (abs_nonneg _) (hs j).1 2
    rw [sq_abs] at t
    exact (mul_le_of_le_one_left (sq_nonneg _) (((L a).slot j).short.trans (by norm_num))).trans (t.trans h2)
  · refine le_trans (agg hi _ ?_) hn
    intro j
    rw [abs_mul,abs_of_pos ((L a).slot j).pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (((L a).slot j).short.trans (by norm_num))).trans ((hs j).1.trans h1)
