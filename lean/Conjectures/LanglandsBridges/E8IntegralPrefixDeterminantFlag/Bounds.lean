import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Marks

noncomputable section
namespace Flag8
open EIC

theorem m_inj : Function.Injective m := by
  intro d d' h
  by_contra hn
  have hq := norm_pos _ (sub_ne_zero.mpr hn)
  have hz : ip (d-d') (d-d') = 0 := by
    rw [ip_expand]
    apply Finset.sum_eq_zero
    intro i _
    have h' := congrFun h i
    unfold m at h' ⊢
    rw [ip_sub_right,h',sub_self,mul_zero]
  unfold ip at hz
  omega

theorem top_marks (d : L) :
    d 7 = 6*m d 0 + 3*m d 1 + 4*m d 2 + 2*m d 3 +
      5*m d 4 + 4*m d 5 + 3*m d 6 + 2*m d 7 ∧
    d 0 = 30*m d 0 + 15*m d 1 + 20*m d 2 + 10*m d 3 +
      24*m d 4 + 18*m d 5 + 12*m d 6 + 6*m d 7 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := cartan d
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  constructor <;> ring

def Edge (τ : L) := τ = ν ∨ τ = μ
def Bounded (τ d : L) := ∀ i, 0 ≤ m d i ∧ d i ≤ τ i

theorem edge_pair {τ : L} (h : Edge τ) : τ 6 = 2*τ 7 := by
  rcases h with rfl | rfl <;> decide +kernel

set_option maxHeartbeats 650000 in
theorem exact_step {τ d : L} (ht : Edge τ) (h : Bounded τ d)
    (he : d 7 = τ 7) (hm : m d 7 = 0) : d = τ := by
  obtain ⟨h0,hb⟩ := h 0
  have h1 := (h 1).1
  have h2 := (h 2).1
  have h3 := (h 3).1
  have h4 := (h 4).1
  have h5 := (h 5).1
  have h6 := (h 6).1
  obtain ⟨ha,hc⟩ := top_marks d
  apply m_inj
  rcases ht with rfl | rfl
  · change d 7 = 2 at he
    have hh : m ν = ![0,0,0,1,0,0,0,0] := by decide +kernel
    rw [hh]
    funext i
    fin_cases i <;> norm_num <;> omega
  · change d 7 = 3 at he
    change d 0 ≤ 12 at hb
    have hh : m μ = ![0,0,0,0,0,0,1,0] := by decide +kernel
    rw [hh]
    funext i
    fin_cases i <;> norm_num <;> omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem table_top : ∀ i : Fin 240, ∀ j : I, -θ j ≤ EHist.roots i j := by
  decide +kernel

theorem Lab.top (l : Lab) {τ d : L} (h : Bounded τ d) (j : J) :
    0 ≤ d 7 + ip (l.root j) d ∧ (d 7 + ip (l.root j) d = 0 →
      0 < m d 7 → l.root j = -θ) := by
  have hle (i : I) : -θ i ≤ l.root j i := by
    rcases l.cases_root j with he|he
    · rw [he]
      revert i
      decide +kernel
    obtain ⟨v,hv⟩ := l.table he
    rw [← hv]
    exact table_top v i
  have ha : d 7 + ip (l.root j) d = ∑ i, (θ i + l.root j i) * m d i := by
    rw [← θ_ip d,ip_expand θ,ip_expand (l.root j),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (add_mul _ _ _).symm)
  have hp (i : I) (_ : i ∈ Finset.univ) : 0 ≤ (θ i + l.root j i) * m d i :=
    mul_nonneg (by have := hle i; omega) (h i).1
  rw [ha]
  refine ⟨Finset.sum_nonneg hp,?_⟩
  intro h₁ h₂
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg hp).mp h₁ 7 (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.mp h₃).resolve_right h₂.ne'
  change 2 + l.root j 7 = 0 at h₄
  rcases l.cases_root j with he|he
  · rw [he] at h₄
    norm_num at h₄
  by_contra hn
  by_cases hp : l.root j = θ
  · rw [hp] at h₄
    norm_num [θ] at h₄
  have h₅ := (ip_bound θ_rt he hp hn).1
  rw [θ_ip] at h₅
  omega

end Flag8
