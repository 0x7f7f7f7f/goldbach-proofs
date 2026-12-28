import Conjectures.TriangleLogSaving.Bv02.JetPoly

open Finset Filter Topology
noncomputable section
namespace BV

private theorem sample_limit (d : ℕ) (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) (m : ℕ → ℕ → ℝ)
    (l : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 l))
    (v : ℝ) (hv : 0 < v) (q : ℕ → ℝ × ℝ) (j : ℕ)
    (hp : Tendsto (fun n => phase v (M n) j) atTop (𝓝 (q j))) :
    Tendsto (fun n => ∑ k ∈ range d,
      jet W k (step (M n)) (freq (M n) (pick v (M n) j))
        (Real.cos (a (pick v (M n) j))) (Real.sin (a (pick v (M n) j))) 0 /
        (k.factorial : ℝ) * m n k) atTop
       (𝓝 (∑ k ∈ range d, jet W k 0 (limFreq v) (q j).1 (q j).2 0 /
           (k.factorial : ℝ) * l k)) := by
  apply tendsto_finsetSum
  intro k _
  have ht := (step_lim.comp hM).prodMk_nhds (((freq_lim hv j).comp hM).prodMk_nhds
    (hp.fst_nhds.prodMk_nhds (hp.snd_nhds.prodMk_nhds
      (tendsto_const_nhds (x := (0:ℝ))))))
  have ha := ((jet_cont W hw k).tendsto _).comp ht
  exact (ha.div_const _).mul (tendsto_pi_nhds.mp hm k)

theorem separate (d : ℕ) (W : ℂ → ℂ) (hw : Differentiable ℂ W) (h1 : 0 < (W 1).re) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
    ∀ m : ℕ → ℝ, m 0 = 0 → (∀ k, |m k| ≤ 1) →
      1 ≤ ∑ k ∈ range d, |m k| →
      ∃ n ∈ Icc 1 M, c ≤ |∑ k ∈ range d,
        jet W k (step M) (freq M n) (Real.cos (a n)) (Real.sin (a n)) 0 /
          (k.factorial : ℝ) * m k| := by
  by_contra! hn
  have hh (i : ℕ) := hn (1 / ((i:ℝ)+1)) (by positivity) (i+1) (by omega)
  choose M hM m hm0 hmb hms hn' using hh
  have hMt : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hM i)) tendsto_id
  have hc : IsCompact {x : ℕ → ℝ | ∀ j, x j ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨l, -, φ, hφ, hl⟩ := hc.tendsto_subseq (x := m) (by
    intro n j
    exact abs_le.mp (hmb n j))
  have hl0 : l 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_pi_nhds.mp hl 0) ?_
    simp only [Function.comp_apply,hm0]
    exact tendsto_const_nhds
  have hsz : 1 ≤ ∑ k ∈ range d, |l k| :=
    ge_of_tendsto (tendsto_finsetSum (range d) (fun k _ => (tendsto_pi_nhds.mp hl k).abs))
      (Eventually.of_forall fun i => hms (φ i))
  suffices ∀ k ∈ range d, l k = 0 by
    have ht : ∑ k ∈ range d, |l k| = 0 :=
      sum_eq_zero (fun k hk => by rw [this k hk, abs_zero])
    linarith
  apply jet_separates d W h1 l hl0
  intro v hv hv'
  obtain ⟨q, hq, ψ, hψ, hp⟩ := phase_limit v (M ∘ φ)
  refine ⟨q, hq, fun j => ?_⟩
  have ht := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hmt := hMt.comp ht
  have hres := sample_limit d W hw _ hmt (m ∘ φ ∘ ψ) l
    (hl.comp hψ.tendsto_atTop) v hv q j (hp j)
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hres.abs
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht)
  filter_upwards [hmt.eventually (pick_ok hv hv' j)] with i hi
  exact (hn' (φ (ψ i)) _ hi).le

end BV
