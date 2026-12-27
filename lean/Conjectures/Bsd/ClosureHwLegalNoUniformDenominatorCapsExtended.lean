import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout


open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

set_option maxHeartbeats 400000 in

theorem Conjectures.Bsd.ClosureHwLegalNoUniformDenominatorCapsExtended : ((∀ (D : ℕ) (K0 : ℝ), 1 ≤ D → ∃ (L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty) (S : Set Nat.Primes), L.Legal S ∧ (∀ D' : ℕ, 1 ≤ D' → ¬ ∃ u : ℤ, (L.slot ((), false)).ℓ = (u : ℝ) / (D' : ℝ)) ∧ (∀ D' : ℕ, 1 ≤ D' → ¬ ∃ u : ℤ, (L.slot ((), false)).b * (L.slot ((), false)).m = (u : ℝ) / (D' : ℝ)) ∧ (¬ ∃ u : ℤ, L.d.η = (u : ℝ) / (D : ℝ)) ∧ K0 < (L.slot ((), false)).b * (L.slot ((), false)).m ∧ K0 < (L.slot ((), false)).taxLog L.d ∧ K0 < (L.d.N : ℝ) ∧ (L.slot ((), false)).ℓ = Real.sqrt 2 / 20 ∧ L.d.η = (2 * (D : ℝ) + 10)⁻¹ ∧ L.d.rank = true ∧ L.ret.p.val = 2 ∧ K0 < L.cost)) := by
  classical
  intro D K0 hD
  obtain ⟨N,hN⟩ := exists_nat_gt (max K0 (Real.exp (max 1 K0)))
  have hK := lt_of_le_of_lt (le_max_left _ _) hN
  have he := lt_of_le_of_lt (le_max_right _ _) hN
  have hn : 0 < (N : ℝ) := (Real.exp_pos _).trans he
  have hn' : 0 < N := by exact_mod_cast hn
  have hd : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  let η := (2 * (D : ℝ) + 10)⁻¹
  have hη : 0 < η := by unfold η; positivity
  have hs : η ≤ 1/10 := by
    rw [show η = 1 / (2 * (D : ℝ) + 10) from (one_div _).symm]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let d : Recipe := ⟨true,N,η,hn',by simp,hη,hs,⟨D+5,by unfold η; push_cast; ring⟩⟩
  let r : Return := ⟨⟨2,Nat.prime_two⟩,1,1,by decide,Or.inl rfl⟩
  have hl : 0 < Real.sqrt 2 / 20 := by positivity
  have hu : Real.sqrt 2 / 20 ≤ 1/10 := by
    have h : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  let m := Real.sqrt 2 + (N : ℝ)
  have hm : 0 < m := by unfold m; positivity
  let q : Strip := ⟨0,Real.sqrt 2 / 20,m,1,2000,1,hl,hu,hm,by norm_num,by norm_num,Or.inl rfl⟩
  let q' : Strip := ⟨0-r.gap,Real.sqrt 2 / 20,m * Real.exp (-r.gap/2),1,2000,1,
    hl,hu,mul_pos hm (Real.exp_pos _),by norm_num,by norm_num,Or.inl rfl⟩
  let L : Layout Unit Empty := ⟨d,r,(fun j => if j.2 then q' else q),Empty.elim⟩
  have hg : 1 ≤ r.gap := by
    change 1 ≤ 2 * ((1 : ℕ) : ℝ) * logp r.p
    norm_num <;> linarith [half_le_logp r.p]
  have legal : L.Legal Set.univ := by
    refine ⟨Set.mem_univ _,?_,?_,?_,?_,(fun a => Empty.elim a),?_,(fun a => Empty.elim a)⟩
    · intro i
      exact ⟨rfl,rfl,rfl,rfl,rfl,(one_mul (1 : ℝ)).symm⟩
    · intro _
      refine ⟨rfl,?_⟩
      rintro ⟨_,b⟩
      cases b <;> rfl
    · rintro ⟨⟨⟩,b⟩ ⟨⟨⟩,c⟩ x hx hy
      cases b <;> cases c
      · rfl
      · change 0 < x ∧ x ≤ 0 + Real.sqrt 2 / 20 at hx
        change 0-r.gap < x ∧ x ≤ 0-r.gap + Real.sqrt 2 / 20 at hy
        linarith [hx.1,hy.2]
      · change 0-r.gap < x ∧ x ≤ 0-r.gap + Real.sqrt 2 / 20 at hx
        change 0 < x ∧ x ≤ 0 + Real.sqrt 2 / 20 at hy
        linarith [hx.2,hy.1]
      · rfl
    · intro i j
      change 0 + Real.sqrt 2 / 20 < 0 + logp r.p
      linarith [half_le_logp r.p]
    · intro a
      exact nomatch a
  have ht : max 1 K0 < Real.log (2 * (N : ℝ) / (η * (Real.sqrt 2/20))) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    apply (lt_div_iff₀ (mul_pos hη hl)).mpr
    have hz : η * (Real.sqrt 2/20) ≤ 1 := by
      nlinarith [mul_le_mul hs hu hl.le (by norm_num : (0:ℝ) ≤ 1/10)]
    linarith [mul_le_mul_of_nonneg_left hz (Real.exp_pos (max 1 K0)).le]
  have htax : 1 ≤ q.taxLog d := (le_max_left _ _).trans ht.le
  have lower (s : Strip) (hts : 1 ≤ s.taxLog d) : (d.N : ℝ) * s.diag d ≤ s.cost d := by
    have hb := s.bank_one
    have hm' := s.weight
    have hc := s.clip
    have hb' : 0 < s.b := by linarith
    have hj := d.jitter
    have hsl := s.pos
    have hlin : 0 ≤ s.lin d := by unfold Strip.lin Strip.tail; positivity
    have hf : 0 ≤ d.fee := by change 0 ≤ η^2; positivity
    unfold Strip.cost
    linarith
  have irr (x : ℝ) (hi : Irrational x) (n : ℕ) (_ : 1 ≤ n) :
      ¬ ∃ u : ℤ, x = (u : ℝ) / (n : ℝ) := by
    rintro ⟨u,h⟩
    exact hi.ne_rational u n (by simpa using h)
  refine ⟨L,Set.univ,legal,irr (Real.sqrt 2/20) ?_,irr (2000*m) ?_,?_,?_,(le_max_right _ _).trans_lt ht,hK,rfl,rfl,rfl,rfl,?_⟩
  · simpa using irrational_sqrt_two.div_natCast (m := 20) (by decide)
  · simpa [m] using (irrational_sqrt_two.add_natCast N).natCast_mul (m := 2000) (by decide)
  · rintro ⟨u,h⟩
    change η = (u : ℝ) / (D : ℝ) at h
    have e := (eq_div_iff hd.ne').mp h
    have hp : (0 : ℝ) < u := by rw [← e]; exact mul_pos hη hd
    have hp' : (0 : ℤ) < u := by exact_mod_cast hp
    have h1 : (1 : ℝ) ≤ u := by exact_mod_cast (show (1 : ℤ) ≤ u by omega)
    have h2 : η * (D : ℝ) < 1 := by
      unfold η
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  · change K0 < 2000 * m
    unfold m
    linarith [Real.sqrt_nonneg 2]
  · have hall (j : Unit × Bool) (_ : j ∈ Finset.univ) : 0 ≤ (L.slot j).cost L.d := by
      have ha : 1 ≤ (L.slot j).taxLog d := by
        rcases j with ⟨i,b⟩
        cases b <;> exact htax
      apply le_trans _ (lower _ ha)
      have hx := (L.slot j).pos
      have hy : 0 < (L.slot j).taxLog d := lt_of_lt_of_le zero_lt_one ha
      unfold Strip.diag
      positivity
    unfold Layout.cost
    apply lt_of_lt_of_le _ (Finset.single_le_sum hall (Finset.mem_univ ((),false)))
    change K0 < q.cost d
    apply lt_of_lt_of_le _ (lower q htax)
    apply lt_of_lt_of_le hK
    change (N : ℝ) ≤ (N : ℝ) * q.diag d
    apply le_mul_of_one_le_right hn.le
    unfold Strip.diag
    apply one_le_mul_of_one_le_of_one_le _ htax
    change 1 ≤ Real.sqrt 2 / 20 * (2000*m)^2
    have hr : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)]
    have hm1 : 1 ≤ m := by unfold m; linarith
    have hs1 : 4000000 ≤ (2000*m)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (2000*m))]
