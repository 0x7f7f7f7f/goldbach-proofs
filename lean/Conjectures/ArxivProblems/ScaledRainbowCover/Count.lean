import Conjectures.ArxivProblems.ScaledRainbowCover.Layers

/- Sum the incidence bounds over all cuts. The 2^(k-2) choices on a row
   of k packets compensate for k of the coordinates prescribed by that row. -/
open Finset
open scoped Classical
namespace PartitionCuts.Cover.Scaled

variable {I V : Type} [LinearOrder V] [Fintype V] {F : I → Finset (Finset V)}
    {d z : ℕ} {C : Finset V} {J : Finset I} {r i : I}

lemma row_events (p : Plan F d C i) :
    2^C.card * Fintype.card (V → Bool) ≤
      (∑ t, (p.shade t).card) * (8*2^d) := by
  have hs (t : p.x.Cut) : (p.shade t).card = 2^(Fintype.card V - p.out.card) := face_card _ _
  have ht : Fintype.card p.x.Cut = 2^p.x.extra.card := by
    rw [Fintype.card_coe,card_powerset]
  have h₁ := p.out_size
  have h₂ := p.num
  have h₃ := p.x.length
  have h₄ := card_le_univ p.out
  simp only [hs,sum_const,card_univ,smul_eq_mul,ht,Fintype.card_fun,Fintype.card_bool]
  rw [show (8:ℕ) = 2^3 by decide,← pow_add,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem count_rows (X : ∀ i : ↥J, Plan F d C i.val)
    (hd : 224 ≤ d) (hn : ¬ Gain F d) (hc : ∃ B ∈ F r, C ⊆ B)
    (hr : r ∉ J) (hz : z^2 ≤ 16*C.card) :
    z * J.card ≤ 5408 * 2^d := by
  let N := Fintype.card (V → Bool)
  let M := ∑ t, (event X t).card
  have h₁ : J.card * (2^C.card * N) ≤ M * (8*2^d) := by
    unfold M
    rw [Fintype.sum_sigma, sum_mul]
    have h := sum_le_sum (s:=univ) fun i _ => row_events (X i)
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at h
    exact h
  have h₂ : z * M ≤ N * (676*2^C.card) := by
    unfold M
    rw [count_hits,mul_sum]
    have h := sum_le_sum (s:=univ) fun w _ => overlap X hd hn hc hr hz w
    rw [sum_const,card_univ,smul_eq_mul] at h
    exact h
  have hN : 0 < N := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^C.card*N by positivity)
  calc
    _ = z * (J.card * (2^C.card * N)) := by ring
    _ ≤ z * (M * (8*2^d)) := Nat.mul_le_mul_left _ h₁
    _ = (z*M)*(8*2^d) := by ring
    _ ≤ N * (676*2^C.card)*(8*2^d) := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

theorem long_bound (hd : 224 ≤ d) (hz : z^2 ≤ d+1) (hn : ¬ Gain F d)
    (ht : ∀ i, Row (F i) d) (K : Finset I) (hk : ∀ i ∈ K, ¬ Short F d i) :
    z * K.card ≤ 5409 * 2^d := by
  by_cases h : K.Nonempty
  · obtain ⟨r,hr⟩ := h
    obtain ⟨x⟩ := long_pair (ht r) (by omega) hn (hk _ hr)
    obtain ⟨C,hC,hsize⟩ := exists_subset_card_eq (long_first x hn (hk _ hr))
    let J := K.erase r
    have hex (i : ↥J) : Nonempty (Plan F d C i.val) :=
      plan_exists (ht i.val) (by omega) hn (hk _ (mem_of_mem_erase i.property)) hsize
    have hZ : z^2 ≤ 16*C.card := by omega
    have hbound := count_rows (fun i => Classical.choice (hex i)) hd hn
      (show ∃ B ∈ F r, C ⊆ B from ⟨x.first,x.left,hC⟩) (notMem_erase r K) hZ
    have hz' : z ≤ 2^d := by
      have h : z ≤ d+1 := by nlinarith
      exact h.trans Nat.lt_two_pow_self
    change z*J.card ≤ _ at hbound
    rw [← card_erase_add_one hr,mul_add,mul_one]
    exact (Nat.add_le_add hbound hz').trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
  exact Nat.zero_le _

theorem rows [Fintype I] (hz : z^2 ≤ d+1) (hn : 13220*2^d < z*Fintype.card I)
    (ht : ∀ i, Row (F i) d) : Gain F d := by
  by_cases hd : d = 0
  · exact ⟨∅,fun _ => ∅,by simp,by simp [hd]⟩
  by_cases h : z ≤ 14
  · have h' : 927*2^d < Fintype.card I := by
      by_contra! hp
      have := Nat.mul_le_mul h hp
      omega
    exact uniform_gain (by omega) ht h'
  have hd' : 224 ≤ d := by nlinarith
  by_contra bad
  let J := univ.filter (fun i => Short F d i)
  let K := univ.filter (fun i => ¬ Short F d i)
  have hJ := short_bound hd' hz ht J (fun _ hi => (mem_filter.mp hi).2)
  have hK := long_bound hd' hz bad ht K (fun _ hi => (mem_filter.mp hi).2)
  have he : J.card + K.card = Fintype.card I := by
    simpa only [card_univ] using
      (card_filter_add_card_filter_not (s:= (univ : Finset I)) (Short F d))
  rw [← he,mul_add] at hn
  omega

end PartitionCuts.Cover.Scaled
