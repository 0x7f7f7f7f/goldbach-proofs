import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Root

noncomputable section
namespace Flag8
open EIC

def m (d : L) (i : I) := ip (e i) d

def Small (d : L) := (∀ i : I, i.val < 6 → 0 ≤ m d i) ∧ ip beta d ≤ 1

theorem ip_expand (u d : L) : ip u d = ∑ i, u i * m d i := by
  have h := charge_cor ℤ d u
  simp only [charge,cor,cart,Int.cast_id] at h
  rw [ip_comm,h.symm]
  exact Finset.sum_congr rfl (fun i _ => by rw [ip_comm,m,mul_comm])

set_option maxHeartbeats 500000 in
theorem cartan (d : L) :
    m d 0 = 2*d 0 - d 1 - d 2 - d 4 ∧
    m d 1 = 2*d 1 - d 0 ∧ m d 2 = 2*d 2 - d 0 - d 3 ∧ m d 3 = 2*d 3 - d 2 ∧
    m d 4 = 2*d 4 - d 0 - d 5 ∧ m d 5 = 2*d 5 - d 4 - d 6 ∧
    m d 6 = 2*d 6 - d 5 - d 7 ∧ m d 7 = 2*d 7 - d 6 := by
  simp [m,ip,D,e]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

structure LeviData (d : L) : Prop where
  marks : m d 0 = 0 ∧ m d 1 = 0 ∧ m d 2 = 0 ∧ m d 4 = 0 ∧
    m d 3 = (if d 6 % 3 = 1 then 1 else 0) ∧ m d 5 = (if d 6 % 3 = 2 then 1 else 0)
  coords : d 0 = 2*d 6 + 2*m d 3 + 2*m d 5 ∧
    d 1 = d 6 + m d 3 + m d 5 ∧
    3*d 2 = 4*d 6 + 5*m d 3 + 4*m d 5 ∧
    3*d 3 = 2*d 6 + 4*m d 3 + 2*m d 5 ∧
    3*d 4 = 5*d 6 + 4*m d 3 + 5*m d 5 ∧
    3*d 5 = 4*d 6 + 2*m d 3 + 4*m d 5

variable {d d' τ : L}

set_option maxHeartbeats 800000 in
theorem Small.data (h : Small d) : LeviData d := by
  obtain ⟨hp,ht⟩ := h
  rw [ip_expand] at ht
  simp [Fin.sum_univ_eight,beta] at ht
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide)
  have h5 := hp 5 (by decide)
  have m0 : m d 0 = 0 := by omega
  have m1 : m d 1 = 0 := by omega
  have m2 : m d 2 = 0 := by omega
  have m4 : m d 4 = 0 := by omega
  obtain ⟨e0,e1,e2,e3,e4,e5,_⟩ := cartan d
  have hq : 3*d 3 = 2*d 6 + 4*m d 3 + 2*m d 5 := by omega
  refine ⟨⟨m0,m1,m2,m4,?_,?_⟩,?_,?_,?_,hq,?_,?_⟩
  · clear * - ht h0 h1 h2 h3 h4 h5 hq
    have he : d 6 = m d 3 + 2*m d 5 + 3*(d 6 - d 3 + m d 3) := by omega
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega
  · clear * - ht h0 h1 h2 h3 h4 h5 hq
    have he : d 6 = m d 3 + 2*m d 5 + 3*(d 6 - d 3 + m d 3) := by omega
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega
  all_goals omega

theorem Small.levi_ip (h : Small d) {u : L} (hu : levi u) :
    ip u d = (if d 6 % 3 = 1 then u 3 else if d 6 % 3 = 2 then u 5 else 0) := by
  obtain ⟨h0,h1,h2,h4,h3,h5⟩ := h.data.marks
  rw [ip_expand,Fin.sum_univ_eight,h0,h1,h2,h3,h4,h5,hu.1,hu.2]
  split_ifs <;> omega

theorem Small.exponent (h : Small d) :
    21 * d 3 = 14 * d 6 + if d 6 % 3 = 0 then 0 else if d 6 % 3 = 1 then 28 else 14 := by
  have he := h.data
  rcases he with ⟨⟨_,_,_,_,h3,h5⟩,_,_,_,hq,_⟩
  split_ifs at * <;> omega

set_option maxHeartbeats 1200000 in
theorem Small.diff (h : Small d) (h' : Small d') (ht : τ = ν ∨ τ = μ)
    (h6 : d' 6 - d 6 = τ 6) (h7 : d' 7 - d 7 = τ 7) :
    d' - d = if τ = ν then δ d else μ := by
  obtain ⟨⟨_,_,_,_,hm,hn⟩,a,b,c,e,f,g⟩ := h.data
  obtain ⟨⟨_,_,_,_,hm',hn'⟩,a',b',c',e',f',g'⟩ := h'.data
  rcases ht with rfl | rfl
  · change d' 6 - d 6 = 4 at h6
    change d' 7 - d 7 = 2 at h7
    rw [ite_eq_left rfl,δ]
    have hr : d 6 % 3 = 0 ∨ d 6 % 3 = 1 ∨ d 6 % 3 = 2 := by omega
    rcases hr with hr|hr|hr
    · have hs : d' 6 % 3 = 1 := by omega
      simp [hr,hs] at hm hn hm' hn'
      funext i
      fin_cases i <;> norm_num [hr,ν] <;> omega
    · have hs : d' 6 % 3 = 2 := by omega
      simp [hr,hs] at hm hn hm' hn'
      funext i
      fin_cases i <;> norm_num [hr,ν] <;> omega
    · have hs : d' 6 % 3 = 0 := by omega
      simp [hr,hs] at hm hn hm' hn'
      funext i
      fin_cases i <;> norm_num [hr,ν] <;> omega
  · change d' 6 - d 6 = 6 at h6
    change d' 7 - d 7 = 3 at h7
    rw [ite_eq_right (show μ ≠ ν by decide +kernel)]
    have hs : d' 6 % 3 = d 6 % 3 := by omega
    rw [hs,← hm] at hm'
    rw [hs,← hn] at hn'
    funext i
    fin_cases i <;> norm_num [μ] <;> omega

end Flag8
