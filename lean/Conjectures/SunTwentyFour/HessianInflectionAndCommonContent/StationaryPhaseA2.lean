import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.TangentParam

namespace SunHessianInflection

open Finset

noncomputable section

private lemma sum_range_filter_shell_split {p n : ℕ} (r : ℕ) (f : ℕ→ℂ) :
    ∑ u ∈ range (p^n),f u=(∑ v ∈ range r,∑ u ∈ (range (p^n)).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),f u)+∑ u ∈ (range (p^n)).filter (fun u => p^r∣u),f u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih,sum_range_succ,add_assoc]
    congr 1
    have hsplit := sum_filter_add_sum_filter_not
      ((range (p^n)).filter (fun u => p^r∣u)) (fun u => p^(r+1)∣u) f
    rw [← hsplit,add_comm]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext u;simp [mem_filter,and_assoc]
    · refine sum_congr ?_ fun _ _ => rfl
      ext u;simp only [mem_filter]
      exact ⟨fun ⟨⟨hu,_⟩,h1⟩ => ⟨hu,h1⟩,fun ⟨hu,h1⟩ => ⟨⟨hu,dvd_trans (pow_dvd_pow p (Nat.le_succ r)) h1⟩,h1⟩⟩

private lemma sum_filter_dvd_eq_mul {p n r : ℕ} (hp : 1 ≤ p) (hr : r ≤ n) (f : ℕ→ℂ) :
    ∑ u ∈ (range (p^n)).filter (fun u => p^r∣u),f u=∑ y ∈ range (p^(n - r)),f (p^r*y) := by
  have hpr_pos : 0 < p^r := pow_pos (by omega) r
  have hpn : p^n=p^r*p^(n - r) := by rw [← pow_add,Nat.add_sub_of_le hr]
  symm
  refine sum_bij (fun y _ => p^r*y) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpr_pos h) ?_ fun _ _ => rfl
  · intro y hy
    simp only [mem_filter,mem_range]
    exact ⟨hpn ▸ Nat.mul_lt_mul_of_pos_left (mem_range.mp hy) hpr_pos,dvd_mul_right _ _⟩
  · intro u hu
    simp only [mem_filter,mem_range] at hu
    obtain ⟨hlt,⟨y,rfl⟩⟩ := hu
    exact ⟨y,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (hpn ▸ hlt)),rfl⟩

private lemma sum_filter_shell_eq_mul {p n v : ℕ} (hp : 2 ≤ p) (hv : v+1 ≤ n) (f : ℕ→ℂ) :
    ∑ u ∈ (range (p^n)).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),f u=∑ y0 ∈ Ico 1 p,∑ u' ∈ range (p^(n - v - 1)),f (p^v*(y0+p*u')) := by
  have hp_pos : 0 < p := by omega
  have hpv_pos : 0 < p^v := pow_pos hp_pos v
  have hpn : p^n=p^v*(p*p^(n - v - 1)) := by
    rw [← pow_succ',← pow_add,show v+(n - v - 1+1)=n by omega]
  rw [← sum_product']
  symm
  refine sum_bij (fun yu _ => p^v*(yu.1+p*yu.2)) ?_ ?_ ?_ fun _ _ => rfl
  · intro yu hyu
    simp only [mem_product,mem_Ico,mem_range] at hyu
    obtain ⟨⟨h1,hlt1⟩,hlt2⟩ := hyu
    simp only [mem_filter,mem_range]
    refine ⟨hpn ▸ Nat.mul_lt_mul_of_pos_left (by have : yu.2+1 ≤ p^(n - v - 1) := hlt2;nlinarith) hpv_pos,dvd_mul_right _ _,fun hd => ?_⟩
    rw [pow_succ] at hd
    have h1d : p∣yu.1 := (Nat.dvd_add_left (dvd_mul_right p yu.2)).mp ((mul_dvd_mul_iff_left hpv_pos.ne').mp hd)
    have := Nat.le_of_dvd (by omega) h1d;omega
  · intro a ha b hb heq
    simp only [mem_product,mem_Ico,mem_range] at ha hb
    have hsum := Nat.eq_of_mul_eq_mul_left hpv_pos heq
    have hm : a.1=b.1 := by
      have := congrArg (· % p) hsum
      rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha.1.2,Nat.mod_eq_of_lt hb.1.2] at this
    have hd : a.2=b.2 := by
      have := congrArg (· / p) hsum
      rwa [Nat.add_mul_div_left _ _ hp_pos,Nat.add_mul_div_left _ _ hp_pos,Nat.div_eq_of_lt ha.1.2,Nat.div_eq_of_lt hb.1.2,zero_add,zero_add] at this
    exact Prod.ext hm hd
  · intro u hu
    simp only [mem_filter,mem_range] at hu
    obtain ⟨hlt,⟨y,rfl⟩,hnd⟩ := hu
    have hylt : y < p*p^(n - v - 1) := Nat.lt_of_mul_lt_mul_left (hpn ▸ hlt)
    have hym_pos : 1 ≤ y % p := by
      by_contra h0
      exact hnd (by rw [pow_succ];exact mul_dvd_mul_left (p^v) (Nat.dvd_of_mod_eq_zero (by omega)))
    refine ⟨(y % p,y / p),?_,by dsimp only;congr 1;exact Nat.mod_add_div y p⟩
    simp only [mem_product,mem_Ico,mem_range]
    exact ⟨⟨hym_pos,Nat.mod_lt y hp_pos⟩,Nat.div_lt_of_lt_mul hylt⟩

private lemma sum_range_mul_split (A B : ℕ) (g : ℕ→ℂ) :
    ∑ u ∈ range (A*B),g u=∑ q ∈ range B,∑ r ∈ range A,g (r+A*q) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]
    congr 1;exact sum_congr rfl fun r _ => by ring_nf

private lemma sum_range_extract_digit {p a c : ℕ} (f : ℕ→ℂ) :
    ∑ u ∈ range (p^(a+1+c)),f u=∑ u_hi ∈ range (p^c),∑ u_lo ∈ range (p^a),∑ w ∈ range p,f (u_lo+p^a*w+p^(a+1)*u_hi) := by
  rw [pow_add,sum_range_mul_split]
  exact sum_congr rfl fun u_hi _ => sum_range_split_last _

private lemma sum_range_periodic {p a b : ℕ} (f : ℕ→ℂ)
    (hper : ∀ u q : ℕ,f (u+p^a*q)=f u) :
    ∑ u ∈ range (p^(a+b)),f u=((p^b : ℕ) : ℂ)*∑ u ∈ range (p^a),f u := by
  rw [pow_add,sum_range_mul_split]
  have hc : ∀ q ∈ range (p^b),∑ r ∈ range (p^a),f (r+p^a*q)=∑ r ∈ range (p^a),f r :=
    fun q _ => sum_congr rfl fun r _ => hper r q
  rw [sum_congr rfl hc,sum_const,card_range,nsmul_eq_mul]

private lemma card_sq_mod_prime_le_two {p : ℕ} (hp : p.Prime) {A B : ℤ} (hA : ¬ (p : ℤ)∣A) :
    ((Ico 1 p).filter fun y : ℕ => (p : ℤ)∣A*(y : ℤ)^2 - B).card ≤ 2 := by
  set S := (Ico 1 p).filter fun y : ℕ => (p : ℤ)∣A*(y : ℤ)^2 - B
  by_cases hne : S.Nonempty
  · obtain ⟨y1,hy1⟩ := hne
    have hy1_lt := mem_Ico.mp (mem_filter.mp hy1).1
    have hy1_d := (mem_filter.mp hy1).2
    have hsub : S ⊆ ({y1,p - y1} : Finset ℕ) := by
      intro y hy
      have hy_lt := mem_Ico.mp (mem_filter.mp hy).1
      have hdiff : (p : ℤ)∣A*(((y : ℤ) - (y1 : ℤ))*((y : ℤ)+(y1 : ℤ))) := by
        have := dvd_sub (mem_filter.mp hy).2 hy1_d
        rwa [show (A*(y : ℤ)^2 - B) - (A*(y1 : ℤ)^2 - B)=A*(((y : ℤ) - (y1 : ℤ))*((y : ℤ)+(y1 : ℤ))) by ring] at this
      have hprod : (p : ℤ)∣((y : ℤ) - (y1 : ℤ))*((y : ℤ)+(y1 : ℤ)) := by
        simpa [pow_one] using prime_pow_dvd_of_coprime_mul' (j := 1) hp hA (by simpa [pow_one] using hdiff)
      simp only [mem_insert,mem_singleton]
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with h1 | h2
      · left;obtain ⟨q,hq⟩ := h1;have hq0 : q=0 := by nlinarith
        rw [hq0,mul_zero] at hq;omega
      · right;obtain ⟨q,hq⟩ := h2;have hq1 : q=1 := by nlinarith
        rw [hq1,mul_one] at hq;omega
    exact (card_le_card hsub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty];omega

private lemma rLift_dvd_inflection {p k N : ℕ} (hp : p.Prime)
    {a0 t0 u1 u2 s r : ℤ} (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ))
    (hH : (p : ℤ)^k∣Hpoly a0 t0) (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hr : (p : ℤ)∣r) (hQ : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 s r)
    {v : ℕ} (hv : 1 ≤ v) (hs : (p : ℤ)^v∣s) :
    (p : ℤ)^(min k (3*v))∣r := by
  have hQ0 : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 0 0 := by simpa [tnQ,tnA,tnT] using hF
  have hQs0 : (p : ℤ)^k∣tnQs a0 t0 u1 u2 0 0 := by rw [tnQs_zero_r];simp
  have hQss0 : (p : ℤ)^k∣tnQss2 a0 t0 u1 u2 0 0 := by
    rw [tnQss2_zero_r];simp only [mul_zero,sub_zero,zero_pow (show (2 : ℕ) ≠ 0 by norm_num),add_zero]
    rw [show 8*F0Z a0 t0*Hpoly a0 t0=(8*F0Z a0 t0)*Hpoly a0 t0 by ring]
    exact dvd_mul_of_dvd_right hH _
  simpa using rLift_sub_dvd hp hΔ (dvd_zero _) hr (dvd_zero _) hQ hQ0
    (j := v) (b := k) (c := k) (M := min k (3*v)) hv (min_le_left _ _)
    (le_trans (min_le_left _ _) (by omega)) (le_trans (min_le_left _ _) (by omega))
    (min_le_right _ _) (by simpa using hs) hQs0 hQss0

private lemma tnQs_inflection_cong {p k N : ℕ} {a0 t0 : ℤ} (u1 u2 : ℤ) {s r : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    {v : ℕ} (hs : (p : ℤ)^v∣s) (hr : (p : ℤ)^(min k (3*v))∣r) :
    (p : ℤ)^(min k (3*v))∣tnQs a0 t0 u1 u2 s r - (-192*(N : ℤ)*C3poly a0 t0*s^2) := by
  set M := min k (3*v)
  have h_r : (p : ℤ)^M∣tnQs a0 t0 u1 u2 s r - tnQs a0 t0 u1 u2 s 0 :=
    tnQs_sub_dvd (by simp) (by simpa using hr)
  have h_0 : (p : ℤ)^M∣tnQs a0 t0 u1 u2 s 0 - (-192*(N : ℤ)*C3poly a0 t0*s^2) := by
    rw [tnQs_zero_r]
    rw [show 16*F0Z a0 t0*Hpoly a0 t0*s - 192*F0Z a0 t0*C3poly a0 t0*s^2+4*F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^3 - (-192*(N : ℤ)*C3poly a0 t0*s^2)=(16*F0Z a0 t0*s)*Hpoly a0 t0 - (192*C3poly a0 t0*s^2)*(F0Z a0 t0 - (N : ℤ))+(4*F0Z (-FtZ a0 t0) (FaZ a0 t0))*s^3 by ring]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hH) _)
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hF) _))
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_right _ _))
        (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hs 3)) _)
  have h12 := dvd_add h_r h_0;rwa [sub_add_sub_cancel] at h12

private lemma tnQs_dvd_2v_inflection {p k N : ℕ} {a0 t0 : ℤ} (u1 u2 : ℤ) {s r : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    {v : ℕ} (hs : (p : ℤ)^v∣s) (hr : (p : ℤ)^(min k (3*v))∣r) :
    (p : ℤ)^(min k (2*v))∣tnQs a0 t0 u1 u2 s r := by
  have h1 := dvd_trans (pow_dvd_pow _ (by omega : min k (2*v) ≤ min k (3*v)))
    (tnQs_inflection_cong u1 u2 hF hH hs hr)
  have h2 : (p : ℤ)^(min k (2*v))∣-192*(N : ℤ)*C3poly a0 t0*s^2 :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_right _ _))
      (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hs 2)) _
  simpa [sub_add_cancel] using dvd_add h1 h2

private lemma tnQss2_inflection_cong {p k N : ℕ} {a0 t0 : ℤ} (u1 u2 : ℤ) {s r : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    {v : ℕ} (hs : (p : ℤ)^v∣s) (hr : (p : ℤ)^(min k (3*v))∣r) :
    (p : ℤ)^(min k (2*v))∣tnQss2 a0 t0 u1 u2 s r - (-192*(N : ℤ)*C3poly a0 t0*s) := by
  set M := min k (2*v)
  have hhr : (p : ℤ)^M∣r := dvd_trans (pow_dvd_pow _ (by omega)) hr
  have h_r : (p : ℤ)^M∣tnQss2 a0 t0 u1 u2 s r - tnQss2 a0 t0 u1 u2 s 0 :=
    F0Quad_sub_dvd (tnA_sub_dvd (by simp) (by simpa using hhr)) (tnT_sub_dvd (by simp) (by simpa using hhr))
  have h_0 : (p : ℤ)^M∣tnQss2 a0 t0 u1 u2 s 0 - (-192*(N : ℤ)*C3poly a0 t0*s) := by
    rw [tnQss2_zero_r]
    rw [show 8*F0Z a0 t0*Hpoly a0 t0 - 192*F0Z a0 t0*C3poly a0 t0*s+6*F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^2 - (-192*(N : ℤ)*C3poly a0 t0*s)=(8*F0Z a0 t0)*Hpoly a0 t0 - (192*C3poly a0 t0*s)*(F0Z a0 t0 - (N : ℤ))+(6*F0Z (-FtZ a0 t0) (FaZ a0 t0))*s^2 by ring]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hH) _)
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hF) _))
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_right _ _))
        (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hs 2)) _)
  have h12 := dvd_add h_r h_0;rwa [sub_add_sub_cancel] at h12

private lemma tnQss2_dvd_v_inflection {p k N : ℕ} {a0 t0 : ℤ} (u1 u2 : ℤ) {s r : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    {v : ℕ} (hs : (p : ℤ)^v∣s) (hr : (p : ℤ)^(min k (3*v))∣r) :
    (p : ℤ)^(min k v)∣tnQss2 a0 t0 u1 u2 s r := by
  have h1 := dvd_trans (pow_dvd_pow _ (by omega : min k v ≤ min k (2*v)))
    (tnQss2_inflection_cong u1 u2 hF hH hs hr)
  have h2 : (p : ℤ)^(min k v)∣-192*(N : ℤ)*C3poly a0 t0*s :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_right _ _)) hs) _
  simpa [sub_add_cancel] using dvd_add h1 h2

private lemma rLift_cubic_approx {p k N : ℕ} {a0 t0 u1 u2 s r : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    (hQ : (p : ℤ)^k∣tnQ N a0 t0 u1 u2 s r)
    {v : ℕ} (hs : (p : ℤ)^v∣s) (hr : (p : ℤ)^(min k (3*v))∣r) :
    (p : ℤ)^(min k (4*v))∣(u1*FaZ a0 t0+u2*FtZ a0 t0)*r - 64*(N : ℤ)*C3poly a0 t0*s^3 := by
  set L := min k (4*v);set Δ := u1*FaZ a0 t0+u2*FtZ a0 t0
  obtain ⟨Csr,Crr,C3d,C2d1r,C1d2r,C3r,hrem⟩ := tnQ_shift_remainder N a0 t0 u1 u2 s 0 0 r
  simp only [add_zero,zero_mul,zero_pow (show (2 : ℕ) ≠ 0 by norm_num),zero_pow (show (3 : ℕ) ≠ 0 by norm_num),zero_add] at hrem
  have hQr_diff : (p : ℤ)^v∣tnQr a0 t0 u1 u2 s 0 - Δ := tnQr_sub_Delta_dvd hs (dvd_zero _)
  have hQ0 : (p : ℤ)^L∣tnQ N a0 t0 u1 u2 s 0 - (-64*(N : ℤ)*C3poly a0 t0*s^3) := by
    rw [tnQ_zero_r]
    rw [show (F0Z a0 t0 - (N : ℤ))+8*F0Z a0 t0*Hpoly a0 t0*s^2 - 64*F0Z a0 t0*C3poly a0 t0*s^3+F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^4 - (-64*(N : ℤ)*C3poly a0 t0*s^3)=(1 - 64*C3poly a0 t0*s^3)*(F0Z a0 t0 - (N : ℤ))+(8*F0Z a0 t0*s^2)*Hpoly a0 t0+F0Z (-FtZ a0 t0) (FaZ a0 t0)*s^4 by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hF) _)
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hH) _))
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (min_le_right _ _))
        (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hs 4)) _)
  have hr2 : (p : ℤ)^L∣r^2 :=
    dvd_trans (pow_dvd_pow _ (by omega : L ≤ 2*min k (3*v))) (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hr 2)
  have hr3 : (p : ℤ)^L∣r^3 := by rw [show r^3=r*r^2 by ring];exact dvd_mul_of_dvd_right hr2 r
  have hcross : (p : ℤ)^L∣r*(tnQr a0 t0 u1 u2 s 0 - Δ) :=
    dvd_trans (pow_dvd_pow _ (by omega : L ≤ min k (3*v)+v)) (by rw [pow_add];exact mul_dvd_mul hr hQr_diff)
  rw [show Δ*r - 64*(N : ℤ)*C3poly a0 t0*s^3=tnQ N a0 t0 u1 u2 s r - (tnQ N a0 t0 u1 u2 s 0 - (-64*(N : ℤ)*C3poly a0 t0*s^3)) - r*(tnQr a0 t0 u1 u2 s 0 - Δ) - r^2*Crr - r^3*C3r by linear_combination -hrem]
  exact dvd_sub (dvd_sub (dvd_sub (dvd_sub (dvd_trans (pow_dvd_pow _ (min_le_left _ _)) hQ) hQ0) hcross)
    (dvd_mul_of_dvd_left hr2 _)) (dvd_mul_of_dvd_left hr3 _)

private lemma inflection_y0_shift_vanish {p k N v : ℕ} (hp : p.Prime)
    (hv : 1 ≤ v) (h3v : 3*v+2 ≤ k) {h : ℤ × ℤ} {a0 t0 u1 u2 invΔ cα : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hinvΔ : (p : ℤ)^k∣(u1*FaZ a0 t0+u2*FtZ a0 t0)*invΔ - 1)
    (hα_approx : (p : ℤ)^(2*v+1)∣(h.1*FtZ a0 t0 - h.2*FaZ a0 t0) - (p : ℤ)^(2*v)*cα)
    (rLift : ℤ→ℕ)
    (hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ))
    (hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (rLift s : ℤ))
    {y0 : ℕ} (hclin : ¬ (p : ℤ)∣192*(h.1*u1+h.2*u2)*invΔ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)^2 - cα) :
    ∑ u' ∈ range (p^(k - 1 - (v - 1) - 1)),eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*((p^(v - 1)*(y0+p*u') : ℕ) : ℤ))
            (rLift ((p : ℤ)*((p^(v - 1)*(y0+p*u') : ℕ) : ℤ)) : ℤ) +
          h.2*tnT a0 t0 u2 ((p : ℤ)*((p^(v - 1)*(y0+p*u') : ℕ) : ℤ))
            (rLift ((p : ℤ)*((p^(v - 1)*(y0+p*u') : ℕ) : ℤ)) : ℤ)) : ℤ) : ℝ) /
        ((p^k : ℕ) : ℝ))=0 := by
  have hpk1 : 1 ≤ p^k := Nat.one_le_pow k p hp.pos
  have hp0R : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set α := h.1*FtZ a0 t0 - h.2*FaZ a0 t0;set μ := h.1*u1+h.2*u2
  set Δ := u1*FaZ a0 t0+u2*FtZ a0 t0
  set A_lin : ℤ := 192*μ*invΔ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)^2 - cα
  have hsp : k - 1 - (v - 1) - 1=(k - 3*v - 2)+1+2*v := by omega
  rw [hsp,sum_range_extract_digit]
  refine sum_eq_zero fun u_hi _ => sum_eq_zero fun u_lo _ => ?_
  set s0 : ℤ := (p : ℤ)*((p^(v - 1)*(y0+p*(u_lo+p^(k - 3*v - 2+1)*u_hi)) : ℕ) : ℤ)
  have hs0_v : (p : ℤ)^v∣s0 := by
    dsimp only [s0];push_cast;rw [← mul_assoc,show (p : ℤ)*(p : ℤ)^(v - 1)=(p : ℤ)^v by
      conv_rhs => rw [show v=(v - 1)+1 by omega,pow_succ']];exact dvd_mul_right _ _
  have hs0_p : (p : ℤ)∣s0 := dvd_trans (dvd_pow_self _ (by omega)) hs0_v
  have hr0_3v := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s0 hs0_p) (hr_sol s0 hs0_p) hv hs0_v
  have hQs0 : (p : ℤ)^(2*v)∣tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ) := by
    simpa [show min k (2*v)=2*v by omega] using tnQs_dvd_2v_inflection u1 u2 hF hH hs0_v hr0_3v
  have hQss0 : (p : ℤ)^v∣tnQss2 a0 t0 u1 u2 s0 (rLift s0 : ℤ) := by
    simpa [show min k v=v by omega] using tnQss2_dvd_v_inflection u1 u2 hF hH hs0_v hr0_3v
  have hs0_mod : (p : ℤ)^(v+1)∣s0 - (p : ℤ)^v*(y0 : ℤ) := by
    dsimp only [s0];push_cast
    have hpv : (p : ℤ)*(p : ℤ)^(v - 1)=(p : ℤ)^v := by
      conv_rhs => rw [show v=(v - 1)+1 by omega,pow_succ']
    rw [show (p : ℤ)*((p : ℤ)^(v - 1)*((y0 : ℤ)+(p : ℤ)*((u_lo : ℤ)+(p : ℤ)^(k - 3*v - 2+1)*(u_hi : ℤ)))) - (p : ℤ)^v*(y0 : ℤ)=(p : ℤ)^(v+1)*((u_lo : ℤ)+(p : ℤ)^(k - 3*v - 2+1)*(u_hi : ℤ)) by
      rw [pow_succ];linear_combination ((y0 : ℤ)+(p : ℤ)*((u_lo : ℤ)+(p : ℤ)^(k - 3*v - 2+1)*(u_hi : ℤ)))*hpv]
    exact dvd_mul_right _ _
  have hs0_sq : (p : ℤ)^(2*v+1)∣s0^2 - (p : ℤ)^(2*v)*(y0 : ℤ)^2 := by
    rw [show s0^2 - (p : ℤ)^(2*v)*(y0 : ℤ)^2=(s0 - (p : ℤ)^v*(y0 : ℤ))*(s0+(p : ℤ)^v*(y0 : ℤ)) by rw [show (p : ℤ)^(2*v)=((p : ℤ)^v)^2 by rw [mul_comm,pow_mul]];ring,show 2*v+1=(v+1)+v by omega,pow_add]
    exact mul_dvd_mul hs0_mod (dvd_add hs0_v (dvd_mul_right _ _))
  have hQs_lead : (p : ℤ)^(2*v+1)∣tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*(p : ℤ)^(2*v)*(y0 : ℤ)^2) := by
    have h1 := dvd_trans (pow_dvd_pow _ (by omega : 2*v+1 ≤ min k (3*v)))
      (tnQs_inflection_cong u1 u2 hF hH hs0_v hr0_3v)
    have := dvd_add h1 (dvd_mul_of_dvd_right hs0_sq (-192*(N : ℤ)*C3poly a0 t0))
    rwa [show (tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ) - -192*(N : ℤ)*C3poly a0 t0*s0^2)+(-192*(N : ℤ)*C3poly a0 t0)*(s0^2 - (p : ℤ)^(2*v)*(y0 : ℤ)^2)=tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*(p : ℤ)^(2*v)*(y0 : ℤ)^2) by ring] at this
  have hterm : ∀ w ∈ range p,eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*((p^(v - 1)*(y0+p*(u_lo+p^(k - 3*v - 2)*w+p^(k - 3*v - 2+1)*u_hi)) : ℕ) : ℤ))
          (rLift ((p : ℤ)*((p^(v - 1)*(y0+p*(u_lo+p^(k - 3*v - 2)*w+p^(k - 3*v - 2+1)*u_hi)) : ℕ) : ℤ)) : ℤ) +
        h.2*tnT a0 t0 u2 ((p : ℤ)*((p^(v - 1)*(y0+p*(u_lo+p^(k - 3*v - 2)*w+p^(k - 3*v - 2+1)*u_hi)) : ℕ) : ℤ))
          (rLift ((p : ℤ)*((p^(v - 1)*(y0+p*(u_lo+p^(k - 3*v - 2)*w+p^(k - 3*v - 2+1)*u_hi)) : ℕ) : ℤ)) : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ)) =
      eC ((((h.1*tnA a0 t0 u1 s0 (rLift s0 : ℤ)+h.2*tnT a0 t0 u2 s0 (rLift s0 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))*eC (((A_lin*(w : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
    intro w _
    set s1 : ℤ := (p : ℤ)*((p^(v - 1)*(y0+p*(u_lo+p^(k - 3*v - 2)*w+p^(k - 3*v - 2+1)*u_hi)) : ℕ) : ℤ)
    set δ : ℤ := (p : ℤ)^(k - 2*v - 1)*(w : ℤ)
    have hs1_eq : s1=s0+δ := by
      dsimp only [s1,s0,δ];push_cast
      have hexp : (p : ℤ)*(p : ℤ)^(v - 1)*(p : ℤ)*(p : ℤ)^(k - 3*v - 2)=(p : ℤ)^(k - 2*v - 1) := by rw [← pow_succ',← pow_succ,← pow_add];congr 1;omega
      linear_combination (w : ℤ)*hexp
    have hs1_p : (p : ℤ)∣s1 := dvd_mul_right _ _
    have hρ_M := rLift_sub_dvd hp hΔ hs0_p (hr_dvd s1 hs1_p) (hr_dvd s0 hs0_p) (hr_sol s1 hs1_p)
      (hr_sol s0 hs0_p) (j := k - 2*v - 1) (b := 2*v) (c := v) (M := k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) ⟨(w : ℤ),by rw [hs1_eq];ring⟩ hQs0 hQss0
    have hrel := rLift_shift_quad_rel (by rw [← hs1_eq];exact hr_sol s1 hs1_p) (hr_sol s0 hs0_p)
      (j := k - 2*v - 1) (M := k - 1) (by omega) (by omega) (by omega) (dvd_mul_right _ _) hρ_M
    have hδ2_qss : (p : ℤ)^k∣δ^2*tnQss2 a0 t0 u1 u2 s0 (rLift s0 : ℤ) :=
      dvd_trans (pow_dvd_pow _ (by omega : k ≤ 2*(k - 2*v - 1)+v))
        (by rw [pow_add];exact mul_dvd_mul (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2) hQss0)
    have hlin : (p : ℤ)^k∣δ*tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ)+((rLift s1 : ℤ) - (rLift s0 : ℤ))*tnQr a0 t0 u1 u2 s0 (rLift s0 : ℤ) := by
      change (p : ℤ)^k∣δ*tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ)+((rLift s1 : ℤ) - (rLift s0 : ℤ))*tnQr a0 t0 u1 u2 s0 (rLift s0 : ℤ)+δ^2*tnQss2 a0 t0 u1 u2 s0 (rLift s0 : ℤ) at hrel
      simpa using dvd_sub hrel hδ2_qss
    have hΔρ : (p : ℤ)^k∣(-(p : ℤ)^(k - 1)*(192*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)^2*(w : ℤ)))+((rLift s1 : ℤ) - (rLift s0 : ℤ))*Δ := by
      have h1 : (p : ℤ)^k∣((rLift s1 : ℤ) - (rLift s0 : ℤ))*(tnQr a0 t0 u1 u2 s0 (rLift s0 : ℤ) - Δ) := by
        rw [show k=(k - 1)+1 by omega,pow_succ]
        exact mul_dvd_mul hρ_M (tnQr_sub_Delta_dvd hs0_p (hr_dvd s0 hs0_p))
      have h2' : (p : ℤ)^k∣δ*(tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*(p : ℤ)^(2*v)*(y0 : ℤ)^2)) := by
        rw [show k=(k - 2*v - 1)+(2*v+1) by omega,pow_add]
        exact mul_dvd_mul (dvd_mul_right _ _) hQs_lead
      have hpow : (p : ℤ)^(k - 2*v - 1)*(p : ℤ)^(2*v)=(p : ℤ)^(k - 1) := by
        rw [← pow_add];congr 1;omega
      rw [show -(p : ℤ)^(k - 1)*(192*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)^2*(w : ℤ))+((rLift s1 : ℤ) - (rLift s0 : ℤ))*Δ=(δ*tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ)+((rLift s1 : ℤ) - (rLift s0 : ℤ))*tnQr a0 t0 u1 u2 s0 (rLift s0 : ℤ)) - ((rLift s1 : ℤ) - (rLift s0 : ℤ))*(tnQr a0 t0 u1 u2 s0 (rLift s0 : ℤ) - Δ) - δ*(tnQs a0 t0 u1 u2 s0 (rLift s0 : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*(p : ℤ)^(2*v)*(y0 : ℤ)^2)) by
        dsimp only [δ];rw [← hpow];ring]
      exact dvd_sub (dvd_sub hlin h1) h2'
    have hρ_sol := rho_solve_mod hΔρ hinvΔ
    have hαδ : (p : ℤ)^k∣α*δ - (p : ℤ)^(k - 1)*(cα*(w : ℤ)) := by
      have hpow : (p : ℤ)^(2*v)*(p : ℤ)^(k - 2*v - 1)=(p : ℤ)^(k - 1) := by
        rw [← pow_add];congr 1;omega
      rw [show α*δ - (p : ℤ)^(k - 1)*(cα*(w : ℤ))=(α - (p : ℤ)^(2*v)*cα)*δ by dsimp only [δ];rw [← hpow];ring,show k=(2*v+1)+(k - 2*v - 1) by omega,pow_add]
      exact mul_dvd_mul hα_approx (dvd_mul_right _ _)
    have hΦ_diff : ((p^k : ℕ) : ℤ)∣(h.1*tnA a0 t0 u1 s1 (rLift s1 : ℤ)+h.2*tnT a0 t0 u2 s1 (rLift s1 : ℤ)) - ((h.1*tnA a0 t0 u1 s0 (rLift s0 : ℤ)+h.2*tnT a0 t0 u2 s0 (rLift s0 : ℤ))+(p : ℤ)^(k - 1)*(A_lin*(w : ℤ))) := by
      rw [phase_eq_linear_form,phase_eq_linear_form,hs1_eq]
      rw [show ((h.1*a0+h.2*t0) - α*(s0+δ)+μ*(rLift (s0+δ) : ℤ)) - (((h.1*a0+h.2*t0) - α*s0+μ*(rLift s0 : ℤ))+(p : ℤ)^(k - 1)*(A_lin*(w : ℤ)))=μ*(((rLift (s0+δ) : ℤ) - (rLift s0 : ℤ))+invΔ*(-(p : ℤ)^(k - 1)*(192*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)^2*(w : ℤ)))) - (α*δ - (p : ℤ)^(k - 1)*(cα*(w : ℤ))) by dsimp only [A_lin];ring]
      rw [Nat.cast_pow]
      exact dvd_sub (dvd_mul_of_dvd_right (by rw [← hs1_eq];exact hρ_sol) μ) hαδ
    rw [eC_div_eq_of_dvd hpk1 hΦ_diff,← eC_add];congr 1;push_cast
    rw [show (p : ℝ)^k=(p : ℝ)^(k - 1)*(p : ℝ) by
      conv_lhs => rw [show k=(k - 1)+1 by omega,pow_succ]]
    field_simp [hp0R]
  rw [sum_congr rfl hterm,← mul_sum,sum_eC_linear_eq_zero hp.one_le hclin,mul_zero]

private lemma inflection_rescaled_quad_bound {p k N q y0 : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (Lbad N)) (hq1 : 1 ≤ q) (h3q2 : 3*q+2 ≤ k)
    (hy0_lt : 1 ≤ y0∧y0 < p) {h : ℤ × ℤ} {a0 t0 u1 u2 invΔ : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hinvΔ : (p : ℤ)^k∣(u1*FaZ a0 t0+u2*FtZ a0 t0)*invΔ - 1)
    (hμ : ¬ (p : ℤ)∣h.1*u1+h.2*u2)
    (hα_2q : (p : ℤ)^(2*q)∣h.1*FtZ a0 t0 - h.2*FaZ a0 t0)
    (rLift : ℤ→ℕ)
    (hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ))
    (hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (rLift s : ℤ)) :
    ‖∑ u' ∈ range (p^(k - 1 - (q - 1) - 1)),eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ))
            (rLift ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℤ) +
          h.2*tnT a0 t0 u2 ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ))
            (rLift ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℤ)) : ℤ) : ℝ) /
        ((p^k : ℕ) : ℝ))‖ ≤
      Real.sqrt ((p^k : ℕ) : ℝ)*((p^(2*q) : ℕ) : ℝ)^((1 : ℝ) / 4) := by
  obtain ⟨h2,h3,_,_,_,hN,_⟩ := prime_coprime_Lbad_factors hp hcop
  have hp2 : p ≠ 2 := fun h2e => h2 (by rw [h2e])
  have hpk1 : 1 ≤ p^k := Nat.one_le_pow k p hp.pos
  have hp0R : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set α := h.1*FtZ a0 t0 - h.2*FaZ a0 t0;set μ := h.1*u1+h.2*u2
  set Δ := u1*FaZ a0 t0+u2*FtZ a0 t0
  have hC3 := not_dvd_C3poly_of_dvd_Hpoly hp (hp.coprime_iff_not_dvd.mp hcop)
    (dvd_trans (dvd_pow_self _ (by omega)) hF) (dvd_trans (dvd_pow_self _ (by omega)) hH)
  have hNZ : ¬ (p : ℤ)∣(N : ℤ) := fun hd => hN (Int.natCast_dvd_natCast.mp hd)
  have hinvΔ_nd : ¬ (p : ℤ)∣invΔ := fun hd => by
    have h2' := dvd_sub (dvd_mul_of_dvd_right hd Δ) (dvd_trans (dvd_pow_self _ (by omega)) hinvΔ)
    rw [sub_sub_cancel] at h2';exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by exact_mod_cast h2'))
  have hy0_nd : ¬ (p : ℤ)∣(y0 : ℤ) := fun hd => by
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd);omega
  have h2Z : ¬ (p : ℤ)∣(2 : ℤ) := fun hd => h2 (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
  have h3Z : ¬ (p : ℤ)∣(3 : ℤ) := fun hd => h3 (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
  have h192 : ¬ (p : ℤ)∣(192 : ℤ) := by
    rw [show (192 : ℤ)=3*(2 : ℤ)^6 by norm_num]
    exact not_dvd_mul_of_prime hp h3Z (fun hd => h2Z ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd))
  have h384 : ¬ (p : ℤ)∣(384 : ℤ) := by
    rw [show (384 : ℤ)=2*192 by norm_num];exact not_dvd_mul_of_prime hp h2Z h192
  set k' : ℕ := k - 3*q
  have hk' : 2 ≤ k' := by omega
  have hp3q_ne : (p : ℤ)^(3*q) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hp2q_ne : (p : ℤ)^(2*q) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  set s_y0 : ℤ := (p : ℤ)^q*(y0 : ℤ)
  have hs_param : ∀ u' : ℕ,(p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)=s_y0+(p : ℤ)^q*((p : ℤ)*(u' : ℤ)) := fun u' => by
    dsimp only [s_y0];push_cast
    have hpq : (p : ℤ)*(p : ℤ)^(q - 1)=(p : ℤ)^q := by
      conv_rhs => rw [show q=(q - 1)+1 by omega,pow_succ']
    linear_combination ((y0 : ℤ)+(p : ℤ)*(u' : ℤ))*hpq
  have hsx_q : ∀ x : ℤ,(p : ℤ)^q∣s_y0+(p : ℤ)^q*x := fun x => ⟨(y0 : ℤ)+x,by dsimp only [s_y0];ring⟩
  have hsx_p : ∀ x : ℤ,(p : ℤ)∣s_y0+(p : ℤ)^q*x := fun x => dvd_trans (dvd_pow_self _ (by omega)) (hsx_q x)
  let Φ (s : ℤ) : ℤ := h.1*tnA a0 t0 u1 s (rLift s : ℤ)+h.2*tnT a0 t0 u2 s (rLift s : ℤ)
  let invQr (s : ℤ) : ℤ :=
    if hs : (p : ℤ)∣s then
      Classical.choose (exists_inv_mod_prime_pow (k := k) hp (tnQr_not_dvd hΔ hs (hr_dvd s hs)))
    else 0
  have hinvQr : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQr a0 t0 u1 u2 s (rLift s : ℤ)*invQr s - 1 := fun s hs => by
    simp only [invQr,hs,↓reduceDIte]
    exact Classical.choose_spec (exists_inv_mod_prime_pow (k := k) hp (tnQr_not_dvd hΔ hs (hr_dvd s hs)))
  let D1 (s : ℤ) : ℤ := -α - μ*invQr s*tnQs a0 t0 u1 u2 s (rLift s : ℤ)
  have hΦ_div : ∀ x : ℤ,(p : ℤ)^(3*q)∣Φ (s_y0+(p : ℤ)^q*x) - Φ s_y0 := by
    intro x;dsimp only [Φ];rw [phase_eq_linear_form,phase_eq_linear_form]
    rw [show ((h.1*a0+h.2*t0) - α*(s_y0+(p : ℤ)^q*x)+μ*(rLift (s_y0+(p : ℤ)^q*x) : ℤ)) - ((h.1*a0+h.2*t0) - α*s_y0+μ*(rLift s_y0 : ℤ))=-(α*((p : ℤ)^q*x))+μ*((rLift (s_y0+(p : ℤ)^q*x) : ℤ) - (rLift s_y0 : ℤ)) by ring]
    have h1 : (p : ℤ)^(3*q)∣α*((p : ℤ)^q*x) := by
      rw [show 3*q=2*q+q by omega,pow_add];exact mul_dvd_mul hα_2q (dvd_mul_right _ _)
    have hr1 : (p : ℤ)^(3*q)∣(rLift (s_y0+(p : ℤ)^q*x) : ℤ) := by
      simpa [show min k (3*q)=3*q by omega] using
        rLift_dvd_inflection hp hF hH hΔ (hr_dvd _ (hsx_p x)) (hr_sol _ (hsx_p x)) hq1 (hsx_q x)
    have hr0 : (p : ℤ)^(3*q)∣(rLift s_y0 : ℤ) := by
      simpa [show min k (3*q)=3*q by omega] using
        rLift_dvd_inflection hp hF hH hΔ (hr_dvd _ (by simpa using hsx_p 0)) (hr_sol _ (by simpa using hsx_p 0))
          hq1 (by simpa using hsx_q 0)
    exact dvd_add h1.neg_right (dvd_mul_of_dvd_right (dvd_sub hr1 hr0) μ)
  have hD1_div : ∀ x : ℤ,(p : ℤ)^(2*q)∣D1 (s_y0+(p : ℤ)^q*x) := by
    intro x;dsimp only [D1]
    have hr3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd _ (hsx_p x)) (hr_sol _ (hsx_p x)) hq1 (hsx_q x)
    have hQs := tnQs_dvd_2v_inflection u1 u2 hF hH (hsx_q x) hr3
    rw [show min k (2*q)=2*q by omega] at hQs
    exact dvd_sub hα_2q.neg_right (dvd_mul_of_dvd_right hQs _)
  let Φ' (x : ℤ) : ℤ := (Φ (s_y0+(p : ℤ)^q*x) - Φ s_y0) / (p : ℤ)^(3*q)
  let D1' (x : ℤ) : ℤ := D1 (s_y0+(p : ℤ)^q*x) / (p : ℤ)^(2*q)
  let D2half' : ℤ := 192*μ*invΔ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)
  have hΦ'_mul (x : ℤ) : (p : ℤ)^(3*q)*Φ' x=Φ (s_y0+(p : ℤ)^q*x) - Φ s_y0 :=
    Int.mul_ediv_cancel' (hΦ_div x)
  have hD1'_mul (x : ℤ) : (p : ℤ)^(2*q)*D1' x=D1 (s_y0+(p : ℤ)^q*x) :=
    Int.mul_ediv_cancel' (hD1_div x)
  have hD2'_nd : ¬ (p : ℤ)∣D2half' :=
    not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp
      (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp h192 hμ) hinvΔ_nd) hNZ) hC3) hy0_nd
  have hper_u : ∀ u' t : ℕ,eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*(u'+p^(k' - 1)*t)) : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))=eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ)) := by
    intro u' t;rw [hs_param,hs_param]
    set s1 : ℤ := s_y0+(p : ℤ)^q*((p : ℤ)*((u'+p^(k' - 1)*t : ℕ) : ℤ))
    set s2 : ℤ := s_y0+(p : ℤ)^q*((p : ℤ)*(u' : ℤ))
    have hdiff : s1 - s2=(p : ℤ)^(k - 2*q)*(t : ℤ) := by
      dsimp only [s1,s2];push_cast
      have hexp : (p : ℤ)^q*(p : ℤ)*(p : ℤ)^(k' - 1)=(p : ℤ)^(k - 2*q) := by
        rw [← pow_succ,← pow_add];congr 1;omega
      linear_combination (t : ℤ)*hexp
    have hr2_3q := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s2 (hsx_p _)) (hr_sol s2 (hsx_p _)) hq1 (hsx_q _)
    have hr_eq := rLift_sub_dvd hp hΔ (hsx_p _) (hr_dvd s1 (hsx_p _)) (hr_dvd s2 (hsx_p _))
      (hr_sol s1 (hsx_p _)) (hr_sol s2 (hsx_p _)) (j := k - 2*q) (b := 2*q) (c := q) (M := k)
      (by omega) (le_refl k) (by omega) (by omega) (by omega) ⟨(t : ℤ),hdiff⟩
      (by simpa [show min k (2*q)=2*q by omega] using tnQs_dvd_2v_inflection u1 u2 hF hH (hsx_q _) hr2_3q)
      (by simpa [show min k q=q by omega] using tnQss2_dvd_v_inflection u1 u2 hF hH (hsx_q _) hr2_3q)
    apply eC_div_eq_of_dvd hpk1
    dsimp only [Φ];rw [phase_eq_linear_form,phase_eq_linear_form]
    rw [show ((h.1*a0+h.2*t0) - α*s1+μ*(rLift s1 : ℤ)) - ((h.1*a0+h.2*t0) - α*s2+μ*(rLift s2 : ℤ))=-(α*(s1 - s2))+μ*((rLift s1 : ℤ) - (rLift s2 : ℤ)) by ring]
    have hαs : (p : ℤ)^k∣α*(s1 - s2) := by
      rw [show k=2*q+(k - 2*q) by omega,pow_add];exact mul_dvd_mul hα_2q ⟨(t : ℤ),hdiff⟩
    exact_mod_cast dvd_add hαs.neg_right (dvd_mul_of_dvd_right hr_eq μ)
  have hlen : k - 1 - (q - 1) - 1=(k' - 1)+2*q := by omega
  change ‖∑ u' ∈ range (p^(k - 1 - (q - 1) - 1)),eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ _
  rw [hlen,sum_range_periodic (a := k' - 1) (b := 2*q) _ hper_u]
  have hterm_resc : ∀ u' ∈ range (p^(k' - 1)),eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))=eC ((Φ s_y0 : ℝ) / ((p^k : ℕ) : ℝ))*eC ((Φ' ((p : ℤ)*(u' : ℤ)) : ℝ) / ((p^k' : ℕ) : ℝ)) := by
    intro u' _;rw [hs_param,← eC_add];congr 1
    have hmulR : (p : ℝ)^(3*q)*(Φ' ((p : ℤ)*(u' : ℤ)) : ℝ)=(Φ (s_y0+(p : ℤ)^q*((p : ℤ)*(u' : ℤ))) : ℝ) - (Φ s_y0 : ℝ) := by
      exact_mod_cast hΦ'_mul ((p : ℤ)*(u' : ℤ))
    push_cast;rw [show k=3*q+k' by omega,pow_add];field_simp [hp0R];linear_combination -hmulR
  rw [sum_congr rfl hterm_resc,← mul_sum,norm_mul,norm_mul,Complex.norm_natCast,norm_eC,one_mul]
  have hQss_q1 : ∀ x : ℤ,(p : ℤ)∣x→(p : ℤ)^(q+1)∣tnQss2 a0 t0 u1 u2 (s_y0+(p : ℤ)^q*x)
        (rLift (s_y0+(p : ℤ)^q*x) : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*s_y0) := by
    intro x hx;set s := s_y0+(p : ℤ)^q*x
    have hr3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s (hsx_p x)) (hr_sol s (hsx_p x)) hq1 (hsx_q x)
    have h1 := dvd_trans (pow_dvd_pow _ (by omega : q+1 ≤ min k (2*q)))
      (tnQss2_inflection_cong u1 u2 hF hH (hsx_q x) hr3)
    have h2' : (p : ℤ)^(q+1)∣(-192*(N : ℤ)*C3poly a0 t0)*((p : ℤ)^q*x) := by
      rw [pow_succ];exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hx) _
    have := dvd_add h1 h2'
    rwa [show (tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - -192*(N : ℤ)*C3poly a0 t0*s)+(-192*(N : ℤ)*C3poly a0 t0)*((p : ℤ)^q*x)=tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*s_y0) by dsimp only [s];ring] at this
  have hquad : ‖∑ u' ∈ range (p^(k' - 1)),eC ((Φ' ((p : ℤ)*(u' : ℤ)) : ℝ) / ((p^k' : ℕ) : ℝ))‖ ≤ Real.sqrt ((p^k' : ℕ) : ℝ) := by
    refine stationary_phase_quad_1d hp hp2 hk' Φ' D1' D2half' hD2'_nd ?_ ?_ ?_
    · intro m hm hkm x w _
      set s := s_y0+(p : ℤ)^q*x;set δ : ℤ := (p : ℤ)^(q+m)*w
      have hs_eq : s_y0+(p : ℤ)^q*(x+(p : ℤ)^m*w)=s+δ := by dsimp only [s,δ];rw [pow_add];ring
      have hs1_p : (p : ℤ)∣s+δ := hs_eq ▸ hsx_p _
      have hr3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s (hsx_p x)) (hr_sol s (hsx_p x)) hq1 (hsx_q x)
      have hQss_q : (p : ℤ)^q∣tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) := by
        simpa [show min k q=q by omega] using tnQss2_dvd_v_inflection u1 u2 hF hH (hsx_q x) hr3
      have hρ := rLift_sub_dvd hp hΔ (hsx_p x) (hr_dvd _ hs1_p) (hr_dvd _ (hsx_p x))
        (hr_sol _ hs1_p) (hr_sol _ (hsx_p x)) (j := q+m) (b := 2*q) (c := q) (M := min k (3*q+m))
        (by omega) (min_le_left _ _) (le_trans (min_le_right _ _) (by omega))
        (le_trans (min_le_right _ _) (by omega)) (le_trans (min_le_right _ _) (by omega)) ⟨w,by ring⟩
        (by simpa [show min k (2*q)=2*q by omega] using tnQs_dvd_2v_inflection u1 u2 hF hH (hsx_q x) hr3) hQss_q
      have hrel := rLift_shift_quad_rel (hr_sol _ hs1_p) (hr_sol _ (hsx_p x))
        (j := q+m) (M := min k (3*q+m)) (by omega) (by omega) (by omega) (dvd_mul_right _ _) hρ
      have hδ2_qss : (p : ℤ)^k∣δ^2*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) :=
        dvd_trans (pow_dvd_pow _ (by omega : k ≤ 2*(q+m)+q))
          (by rw [pow_add];exact mul_dvd_mul (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2) hQss_q)
      have hρ_sol := rho_solve_mod (by simpa using dvd_sub hrel hδ2_qss) (hinvQr s (hsx_p x))
      have hΦ_sh : (p : ℤ)^k∣Φ (s+δ) - (Φ s+δ*D1 s) := by
        dsimp only [Φ,D1];rw [phase_eq_linear_form,phase_eq_linear_form]
        rw [show ((h.1*a0+h.2*t0) - α*(s+δ)+μ*(rLift (s+δ) : ℤ)) - (((h.1*a0+h.2*t0) - α*s+μ*(rLift s : ℤ))+δ*(-α - μ*invQr s*tnQs a0 t0 u1 u2 s (rLift s : ℤ)))=μ*(((rLift (s+δ) : ℤ) - (rLift s : ℤ))+invQr s*(δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ))) by ring]
        exact dvd_mul_of_dvd_right hρ_sol μ
      have hsc : (p : ℤ)^(3*q)*(p : ℤ)^k'∣(p : ℤ)^(3*q)*(Φ' (x+(p : ℤ)^m*w) - (Φ' x+(p : ℤ)^m*w*D1' x)) := by
        rw [← pow_add,show 3*q+k'=k by omega]
        have h1 := hΦ'_mul (x+(p : ℤ)^m*w);rw [hs_eq] at h1
        have hpow : (p : ℤ)^(3*q)*(p : ℤ)^m=(p : ℤ)^(q+m)*(p : ℤ)^(2*q) := by
          rw [← pow_add,← pow_add];congr 1;omega
        rwa [show (p : ℤ)^(3*q)*(Φ' (x+(p : ℤ)^m*w) - (Φ' x+(p : ℤ)^m*w*D1' x))=Φ (s+δ) - (Φ s+δ*D1 s) by
          dsimp only [δ];linear_combination h1 - hΦ'_mul x - w*D1' x*hpow - (p : ℤ)^(q+m)*w*hD1'_mul x]
      exact (mul_dvd_mul_iff_left hp3q_ne).mp hsc
    · intro m hm hkm x w hx
      set s := s_y0+(p : ℤ)^q*x;set δ : ℤ := (p : ℤ)^(q+m)*w
      have hs_eq : s_y0+(p : ℤ)^q*(x+(p : ℤ)^m*w)=s+δ := by dsimp only [s,δ];rw [pow_add];ring
      have hs1_p : (p : ℤ)∣s+δ := hs_eq ▸ hsx_p _
      have hr3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s (hsx_p x)) (hr_sol s (hsx_p x)) hq1 (hsx_q x)
      have hQss_q : (p : ℤ)^q∣tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) := by
        simpa [show min k q=q by omega] using tnQss2_dvd_v_inflection u1 u2 hF hH (hsx_q x) hr3
      have hρ := rLift_sub_dvd hp hΔ (hsx_p x) (hr_dvd _ hs1_p) (hr_dvd _ (hsx_p x))
        (hr_sol _ hs1_p) (hr_sol _ (hsx_p x)) (j := q+m) (b := 2*q) (c := q) (M := 3*q+m)
        (by omega) (by omega) (by omega) (by omega) (by omega) ⟨w,by ring⟩
        (by simpa [show min k (2*q)=2*q by omega] using tnQs_dvd_2v_inflection u1 u2 hF hH (hsx_q x) hr3) hQss_q
      have hrel := rLift_shift_quad_rel (hr_sol _ hs1_p) (hr_sol _ (hsx_p x))
        (j := q+m) (M := 3*q+m) (by omega) (by omega) (by omega) (dvd_mul_right _ _) hρ
      have hρ_sol := rho_solve_mod
        (X := δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ)+δ^2*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ))
        (by rwa [add_right_comm] at hrel) (hinvQr s (hsx_p x))
      have hinv_c := invQr_sub_invΔ_dvd hp (by omega) hΔ (tnQr_sub_Delta_dvd (hsx_p x) (hr_dvd s (hsx_p x)))
        hinvΔ (hinvQr s (hsx_p x))
      have hq_adj : (p : ℤ)^(q+1)∣invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(-192*(N : ℤ)*C3poly a0 t0*s_y0) := by
        rw [show invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(-192*(N : ℤ)*C3poly a0 t0*s_y0)=(invQr s - invΔ)*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ)+invΔ*(tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - (-192*(N : ℤ)*C3poly a0 t0*s_y0)) by ring]
        exact dvd_add (by rw [pow_succ'];exact mul_dvd_mul hinv_c hQss_q) (dvd_mul_of_dvd_right (hQss_q1 x hx) _)
      have hδ2_adj : (p : ℤ)^k∣δ^2*(invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(-192*(N : ℤ)*C3poly a0 t0*s_y0)) := by
        rw [show k=2*(q+m)+(q+1) by omega,pow_add]
        exact mul_dvd_mul (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2) hq_adj
      have hΦ_sh : (p : ℤ)^k∣Φ (s+δ) - (Φ s+δ*D1 s+(p : ℤ)^(3*q)*(p : ℤ)^(2*m)*w^2*D2half') := by
        dsimp only [Φ,D1,D2half'];rw [phase_eq_linear_form,phase_eq_linear_form]
        have hpow : (p : ℤ)^(3*q)*(p : ℤ)^(2*m)=((p : ℤ)^(q+m))^2*(p : ℤ)^q := by
          rw [← pow_mul,← pow_add,← pow_add];congr 1;omega
        rw [show ((h.1*a0+h.2*t0) - α*(s+δ)+μ*(rLift (s+δ) : ℤ)) - (((h.1*a0+h.2*t0) - α*s+μ*(rLift s : ℤ))+δ*(-α - μ*invQr s*tnQs a0 t0 u1 u2 s (rLift s : ℤ))+(p : ℤ)^(3*q)*(p : ℤ)^(2*m)*w^2*(192*μ*invΔ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)))=μ*(((rLift (s+δ) : ℤ) - (rLift s : ℤ))+invQr s*(δ*tnQs a0 t0 u1 u2 s (rLift s : ℤ)+δ^2*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ))) - μ*(δ^2*(invQr s*tnQss2 a0 t0 u1 u2 s (rLift s : ℤ) - invΔ*(-192*(N : ℤ)*C3poly a0 t0*s_y0))) by
          dsimp only [δ,s_y0];linear_combination -192*μ*invΔ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)*w^2*hpow]
        exact dvd_sub (dvd_mul_of_dvd_right hρ_sol μ) (dvd_mul_of_dvd_right hδ2_adj μ)
      have hsc : (p : ℤ)^(3*q)*(p : ℤ)^k'∣(p : ℤ)^(3*q)*(Φ' (x+(p : ℤ)^m*w) - (Φ' x+(p : ℤ)^m*w*D1' x+(p : ℤ)^(2*m)*w^2*D2half')) := by
        rw [← pow_add,show 3*q+k'=k by omega]
        have h1 := hΦ'_mul (x+(p : ℤ)^m*w);rw [hs_eq] at h1
        have hpow : (p : ℤ)^(3*q)*(p : ℤ)^m=(p : ℤ)^(q+m)*(p : ℤ)^(2*q) := by
          rw [← pow_add,← pow_add];congr 1;omega
        rwa [show (p : ℤ)^(3*q)*(Φ' (x+(p : ℤ)^m*w) - (Φ' x+(p : ℤ)^m*w*D1' x+(p : ℤ)^(2*m)*w^2*D2half'))=Φ (s+δ) - (Φ s+δ*D1 s+(p : ℤ)^(3*q)*(p : ℤ)^(2*m)*w^2*D2half') by
          dsimp only [δ];linear_combination h1 - hΦ'_mul x - w*D1' x*hpow - (p : ℤ)^(q+m)*w*hD1'_mul x]
      exact (mul_dvd_mul_iff_left hp3q_ne).mp hsc
    · intro x1 x2 hx1 hx2 j hjk'
      set s1 : ℤ := s_y0+(p : ℤ)^q*x1;set s2 : ℤ := s_y0+(p : ℤ)^q*x2
      have hstep : ∀ v : ℕ,1 ≤ v→v+1 ≤ k'→(p : ℤ)^v∣x1 - x2→((p : ℤ)^(v+1)∣D1' x1 - D1' x2↔(p : ℤ)^(v+1)∣x1 - x2) := by
        intro v hv hvk' hxv
        set r1 : ℤ := (rLift s1 : ℤ);set r2 : ℤ := (rLift s2 : ℤ)
        set Qr1 := tnQr a0 t0 u1 u2 s1 r1;set Qr2 := tnQr a0 t0 u1 u2 s2 r2
        set Qs1 := tnQs a0 t0 u1 u2 s1 r1;set Qs2 := tnQs a0 t0 u1 u2 s2 r2
        have hsv : (p : ℤ)^(q+v)∣s1 - s2 := by
          rw [show s1 - s2=(p : ℤ)^q*(x1 - x2) by dsimp only [s1,s2];ring,pow_add]
          exact mul_dvd_mul_left _ hxv
        have hr2_3q := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s2 (hsx_p x2)) (hr_sol s2 (hsx_p x2)) hq1 (hsx_q x2)
        have hQs2_2q : (p : ℤ)^(2*q)∣Qs2 := by
          simpa [show min k (2*q)=2*q by omega] using tnQs_dvd_2v_inflection u1 u2 hF hH (hsx_q x2) hr2_3q
        have hrv := rLift_sub_dvd hp hΔ (hsx_p x2) (hr_dvd s1 (hsx_p x1)) (hr_dvd s2 (hsx_p x2))
          (hr_sol s1 (hsx_p x1)) (hr_sol s2 (hsx_p x2)) (j := q+v) (b := 2*q) (c := q) (M := 3*q+v)
          (by omega) (by omega) (by omega) (by omega) (by omega) hsv hQs2_2q
          (by simpa [show min k q=q by omega] using tnQss2_dvd_v_inflection u1 u2 hF hH (hsx_q x2) hr2_3q)
        have hQs_r : (p : ℤ)^(2*q+v+1)∣Qs1 - tnQs a0 t0 u1 u2 s1 r2 :=
          tnQs_sub_dvd (by simp) (dvd_trans (pow_dvd_pow _ (by omega : 2*q+v+1 ≤ 3*q+v)) hrv)
        have hQs_s : (p : ℤ)^(2*q+v+1)∣tnQs a0 t0 u1 u2 s1 r2 - Qs2 - 2*(s1 - s2)*tnQss2 a0 t0 u1 u2 s2 r2 := by
          have hsq := tnQs_shift_s_sq a0 t0 u1 u2 s2 r2 (s1 - s2);rw [add_sub_cancel] at hsq
          exact dvd_trans (dvd_trans (pow_dvd_pow _ (by omega : 2*q+v+1 ≤ 2*(q+v)))
            (by rw [mul_comm,pow_mul];exact pow_dvd_pow_of_dvd hsv 2)) hsq
        have hQs_main : (p : ℤ)^(2*q+v+1)∣Qs1 - Qs2 - (-384*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2) := by
          have h3' : (p : ℤ)^(2*q+v+1)∣2*(s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - (-192*(N : ℤ)*C3poly a0 t0*s_y0)) := by
            rw [show 2*q+v+1=(q+v)+(q+1) by omega,pow_add,show 2*(s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - (-192*(N : ℤ)*C3poly a0 t0*s_y0))=2*((s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - (-192*(N : ℤ)*C3poly a0 t0*s_y0))) by ring]
            exact dvd_mul_of_dvd_right (mul_dvd_mul hsv (hQss_q1 x2 hx2)) 2
          have htot := dvd_add (dvd_add hQs_r hQs_s) h3'
          have hpow2q : (p : ℤ)^q*(p : ℤ)^q=(p : ℤ)^(2*q) := by rw [← pow_add,two_mul]
          rwa [show (Qs1 - tnQs a0 t0 u1 u2 s1 r2)+(tnQs a0 t0 u1 u2 s1 r2 - Qs2 - 2*(s1 - s2)*tnQss2 a0 t0 u1 u2 s2 r2)+2*(s1 - s2)*(tnQss2 a0 t0 u1 u2 s2 r2 - (-192*(N : ℤ)*C3poly a0 t0*s_y0))=Qs1 - Qs2 - (-384*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2) by
            dsimp only [s1,s2,s_y0];linear_combination -384*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)*(x1 - x2)*hpow2q] at htot
        have hQs_2qv : (p : ℤ)^(2*q+v)∣Qs1 - Qs2 := by
          have h1 := dvd_trans (pow_dvd_pow _ (by omega : 2*q+v ≤ 2*q+v+1)) hQs_main
          have h2' : (p : ℤ)^(2*q+v)∣(-384*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2) := by
            rw [mul_assoc,pow_add];exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hxv) _
          simpa [sub_add_cancel] using dvd_add h1 h2'
        have hQr_qv : (p : ℤ)^(q+v)∣Qr1 - Qr2 :=
          tnQr_sub_dvd hsv (dvd_trans (pow_dvd_pow _ (by omega : q+v ≤ 3*q+v)) hrv)
        have hD1_rel : (p : ℤ)^(2*q+v+1)∣Qr1*Qr2*(D1 s1 - D1 s2) - (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2) := by
          have hinv1 := dvd_trans (pow_dvd_pow _ (by omega : 2*q+v+1 ≤ k)) (hinvQr s1 (hsx_p x1))
          have hinv2 := dvd_trans (pow_dvd_pow _ (by omega : 2*q+v+1 ≤ k)) (hinvQr s2 (hsx_p x2))
          have hc1 : (p : ℤ)^(2*q+v+1)∣Qs2*(Qr1 - Qr2) :=
            dvd_trans (pow_dvd_pow _ (by omega : 2*q+v+1 ≤ 2*q+(q+v))) (by rw [pow_add];exact mul_dvd_mul hQs2_2q hQr_qv)
          have hc2 : (p : ℤ)^(2*q+v+1)∣(Qr2 - Δ)*(Qs1 - Qs2) := by
            rw [pow_succ'];exact mul_dvd_mul (tnQr_sub_Delta_dvd (hsx_p x2) (hr_dvd s2 (hsx_p x2))) hQs_2qv
          rw [show Qr1*Qr2*(D1 s1 - D1 s2) - (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2)=-μ*(Qr2*Qs1*(Qr1*invQr s1 - 1) - Qr1*Qs2*(Qr2*invQr s2 - 1)+(Qr2 - Δ)*(Qs1 - Qs2) - Qs2*(Qr1 - Qr2)+Δ*(Qs1 - Qs2 - (-384*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2))) by dsimp only [D1];ring]
          exact dvd_mul_of_dvd_right (dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_right hinv1 _)
            (dvd_mul_of_dvd_right hinv2 _)) hc2) hc1) (dvd_mul_of_dvd_right hQs_main _)) _
        have hD1'_rel : (p : ℤ)^(v+1)∣Qr1*Qr2*(D1' x1 - D1' x2) - (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(x1 - x2) := by
          have hsc : (p : ℤ)^(2*q)*(p : ℤ)^(v+1)∣(p : ℤ)^(2*q)*(Qr1*Qr2*(D1' x1 - D1' x2) - (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(x1 - x2)) := by
            rw [← pow_add,show 2*q+(v+1)=2*q+v+1 by omega]
            rwa [show (p : ℤ)^(2*q)*(Qr1*Qr2*(D1' x1 - D1' x2) - (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(x1 - x2))=Qr1*Qr2*(D1 s1 - D1 s2) - (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ))*(p : ℤ)^(2*q)*(x1 - x2) by
              linear_combination Qr1*Qr2*(hD1'_mul x1 - hD1'_mul x2)]
          exact (mul_dvd_mul_iff_left hp2q_ne).mp hsc
        have hQr_nd := not_dvd_mul_of_prime hp (tnQr_not_dvd hΔ (hsx_p x1) (hr_dvd s1 (hsx_p x1)))
          (tnQr_not_dvd hΔ (hsx_p x2) (hr_dvd s2 (hsx_p x2)))
        have hc_nd := not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp
          (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp h384 hμ) hΔ) hNZ) hC3) hy0_nd
        refine ⟨fun hD => prime_pow_dvd_of_coprime_mul' hp hc_nd ?_,fun hx' => prime_pow_dvd_of_coprime_mul' hp hQr_nd ?_⟩
        · simpa [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_right hD (Qr1*Qr2)) hD1'_rel
        · simpa [sub_add_cancel] using dvd_add hD1'_rel (dvd_mul_of_dvd_right hx' (384*μ*Δ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)))
      induction j with
      | zero => simp
      | succ v ih =>
        cases v with
        | zero =>
          rw [pow_one]
          refine ⟨fun _ => dvd_sub hx1 hx2,fun _ => ?_⟩
          have hs12 : (p : ℤ)^(q+1)∣s1 - s2 := by
            rw [show s1 - s2=(p : ℤ)^q*(x1 - x2) by dsimp only [s1,s2];ring,pow_succ]
            exact mul_dvd_mul_left _ (dvd_sub hx1 hx2)
          have hr1_3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s1 (hsx_p x1)) (hr_sol s1 (hsx_p x1)) hq1 (hsx_q x1)
          have hr2_3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s2 (hsx_p x2)) (hr_sol s2 (hsx_p x2)) hq1 (hsx_q x2)
          have hQs_diff : (p : ℤ)^(2*q+1)∣tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ) - tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ) := by
            have h1 := dvd_trans (pow_dvd_pow _ (by omega : 2*q+1 ≤ min k (3*q))) (tnQs_inflection_cong u1 u2 hF hH (hsx_q x1) hr1_3)
            have h2 := dvd_trans (pow_dvd_pow _ (by omega : 2*q+1 ≤ min k (3*q))) (tnQs_inflection_cong u1 u2 hF hH (hsx_q x2) hr2_3)
            have hsq : (p : ℤ)^(2*q+1)∣s1^2 - s2^2 := by
              rw [show s1^2 - s2^2=(s1 - s2)*(s1+s2) by ring,show 2*q+1=(q+1)+q by omega,pow_add]
              exact mul_dvd_mul hs12 (dvd_add (hsx_q x1) (hsx_q x2))
            have := dvd_add (dvd_sub h1 h2) (dvd_mul_of_dvd_right hsq (-192*(N : ℤ)*C3poly a0 t0))
            rwa [show (tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ) - -192*(N : ℤ)*C3poly a0 t0*s1^2) - (tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ) - -192*(N : ℤ)*C3poly a0 t0*s2^2)+-192*(N : ℤ)*C3poly a0 t0*(s1^2 - s2^2)=tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ) - tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ) by ring] at this
          have hQs2_2q : (p : ℤ)^(2*q)∣tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ) := by
            simpa [show min k (2*q)=2*q by omega] using tnQs_dvd_2v_inflection u1 u2 hF hH (hsx_q x2) hr2_3
          have hinv_diff : (p : ℤ)∣invQr s1 - invQr s2 := by
            have hc1 := invQr_sub_invΔ_dvd hp (by omega) hΔ (tnQr_sub_Delta_dvd (hsx_p x1) (hr_dvd s1 (hsx_p x1))) hinvΔ (hinvQr s1 (hsx_p x1))
            have hc2 := invQr_sub_invΔ_dvd hp (by omega) hΔ (tnQr_sub_Delta_dvd (hsx_p x2) (hr_dvd s2 (hsx_p x2))) hinvΔ (hinvQr s2 (hsx_p x2))
            simpa using dvd_sub hc1 hc2
          have hD1_sub : (p : ℤ)^(2*q+1)∣D1 s1 - D1 s2 := by
            dsimp only [D1]
            rw [show (-α - μ*invQr s1*tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ)) - (-α - μ*invQr s2*tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ))=-μ*(invQr s1*(tnQs a0 t0 u1 u2 s1 (rLift s1 : ℤ) - tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ))+(invQr s1 - invQr s2)*tnQs a0 t0 u1 u2 s2 (rLift s2 : ℤ)) by ring]
            exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hQs_diff _)
              (by rw [pow_succ'];exact mul_dvd_mul hinv_diff hQs2_2q)) _
          have hsc : (p : ℤ)^(2*q)*(p : ℤ)∣(p : ℤ)^(2*q)*(D1' x1 - D1' x2) := by
            rw [← pow_succ,show (p : ℤ)^(2*q)*(D1' x1 - D1' x2)=D1 s1 - D1 s2 by
              linear_combination hD1'_mul x1 - hD1'_mul x2];exact hD1_sub
          exact (mul_dvd_mul_iff_left hp2q_ne).mp hsc
        | succ v' =>
          have ih' := ih (by omega)
          exact ⟨fun hD => (hstep (v'+1) (by omega) hjk' (ih'.mp (dvd_trans (pow_dvd_pow _ (by omega)) hD))).mp hD,fun hx' => (hstep (v'+1) (by omega) hjk' (dvd_trans (pow_dvd_pow _ (by omega)) hx')).mpr hx'⟩
  calc
    ((p^(2*q) : ℕ) : ℝ)*‖∑ u' ∈ range (p^(k' - 1)),eC ((Φ' ((p : ℤ)*(u' : ℤ)) : ℝ) / ((p^k' : ℕ) : ℝ))‖
        ≤ ((p^(2*q) : ℕ) : ℝ)*Real.sqrt ((p^k' : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hquad (Nat.cast_nonneg _)
    _ ≤ Real.sqrt ((p^k : ℕ) : ℝ)*((p^(2*q) : ℕ) : ℝ)^((1 : ℝ) / 4) :=
          rpow_quarter_prod_le hp.one_le (by omega)

lemma inflection_fiber_bound {p k N : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hcop : Nat.Coprime p (Lbad N)) {h : ℤ × ℤ} (hprim : ¬ ((p : ℤ)∣h.1∧(p : ℤ)∣h.2))
    {a0 t0 u1 u2 : ℤ}
    (hF : (p : ℤ)^k∣F0Z a0 t0 - (N : ℤ)) (hH : (p : ℤ)^k∣Hpoly a0 t0)
    (hΔ : ¬ (p : ℤ)∣u1*FaZ a0 t0+u2*FtZ a0 t0)
    (hstat : (p : ℤ)∣h.1*FtZ a0 t0 - h.2*FaZ a0 t0)
    (rLift : ℤ→ℕ)
    (hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ))
    (hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a0 t0 u1 u2 s (rLift s : ℤ)) :
    ‖∑ u ∈ range (p^(k - 1)),eC ((((h.1*tnA a0 t0 u1 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)+h.2*tnT a0 t0 u2 ((p : ℤ)*(u : ℤ)) (rLift ((p : ℤ)*(u : ℤ)) : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ 2*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) := by
  obtain ⟨h2,h3,_,_,_,hN,hp5⟩ := prime_coprime_Lbad_factors hp hcop
  have hbad : ¬ p∣Lbad N := hp.coprime_iff_not_dvd.mp hcop
  have hpk1 : 1 ≤ p^k := Nat.one_le_pow k p hp.pos
  have hp0R : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set α := h.1*FtZ a0 t0 - h.2*FaZ a0 t0;set μ := h.1*u1+h.2*u2
  set Δ := u1*FaZ a0 t0+u2*FtZ a0 t0
  have hμ := mu_not_dvd_of_stat hp hprim hΔ hstat
  have hF1 := dvd_trans (dvd_pow_self _ (by omega)) hF
  have hC3 := not_dvd_C3poly_of_dvd_Hpoly hp hbad hF1 (dvd_trans (dvd_pow_self _ (by omega)) hH)
  have hNZ : ¬ (p : ℤ)∣(N : ℤ) := fun hd => hN (Int.natCast_dvd_natCast.mp hd)
  obtain ⟨invΔ,hinvΔ⟩ := exists_inv_mod_prime_pow (k := k) hp hΔ
  have hinvΔ_nd : ¬ (p : ℤ)∣invΔ := fun hd => by
    have h2' := dvd_sub (dvd_mul_of_dvd_right hd Δ) (dvd_trans (dvd_pow_self _ (by omega)) hinvΔ)
    rw [sub_sub_cancel] at h2';exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by exact_mod_cast h2'))
  have h2Z : ¬ (p : ℤ)∣(2 : ℤ) := fun hd => h2 (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
  have h3Z : ¬ (p : ℤ)∣(3 : ℤ) := fun hd => h3 (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
  have h64 : ¬ (p : ℤ)∣(64 : ℤ) := fun hd =>
    h2Z ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (by simpa using hd : (p : ℤ)∣(2 : ℤ)^6))
  have h192 : ¬ (p : ℤ)∣(192 : ℤ) := by
    rw [show (192 : ℤ)=3*64 by norm_num];exact not_dvd_mul_of_prime hp h3Z h64
  let e : ℕ := Nat.findGreatest (fun j => (p : ℤ)^j∣α) k
  have he_le : e ≤ k := Nat.findGreatest_le k
  have he_ge1 : 1 ≤ e := Nat.le_findGreatest (by omega) (by rw [pow_one];exact hstat)
  have he_dvd : (p : ℤ)^e∣α := Nat.findGreatest_spec (P := fun j => (p : ℤ)^j∣α) (Nat.zero_le k) (by simp)
  have he_max : ∀ j : ℕ,e < j→j ≤ k→¬ (p : ℤ)^j∣α := fun j hgt hle => Nat.findGreatest_is_greatest hgt hle
  have hpe_le_g2 : ((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) ≤ (((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
    have h6577 : ¬ p∣6*577*N := fun hd => hbad (dvd_trans hd ⟨11*59,by unfold Lbad;ring⟩)
    have hB2 := dvd_B2_of_stat_Hpoly hp h6577 hF1 he_dvd (dvd_trans (pow_dvd_pow _ he_le) hH)
    have hdvd : p^e∣(p^k).gcd (B2 h.1 h.2).natAbs :=
      Nat.dvd_gcd (pow_dvd_pow p he_le) (Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hB2))
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos k)) hdvd
  let Φ (s : ℤ) : ℤ := h.1*tnA a0 t0 u1 s (rLift s : ℤ)+h.2*tnT a0 t0 u2 s (rLift s : ℤ)
  suffices hmain : ‖∑ u ∈ range (p^(k - 1)),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ 2*Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) from
    hmain.trans (mul_le_mul_of_nonneg_left hpe_le_g2 (by positivity))
  have hshell0 : ∀ v : ℕ,1 ≤ v→3*v+2 ≤ k→2*v < e→∑ u ∈ (range (p^(k - 1))).filter (fun u => p^(v - 1)∣u∧¬ p^v∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))=0 := by
    intro v hv h3v h2v
    rw [filter_congr (q := fun u => p^(v - 1)∣u∧¬ p^(v - 1+1)∣u)
      (fun u _ => by rw [show v - 1+1=v by omega])]
    rw [sum_filter_shell_eq_mul (by omega) (by omega)]
    refine sum_eq_zero fun y0 hy0 => ?_
    have hy0_lt := mem_Ico.mp hy0
    have hy0_nd : ¬ (p : ℤ)∣(y0 : ℤ) := fun hd => by
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd);omega
    have hclin : ¬ (p : ℤ)∣192*μ*invΔ*(N : ℤ)*C3poly a0 t0*(y0 : ℤ)^2 - 0 := by
      rw [sub_zero]
      exact not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp
        (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp h192 hμ) hinvΔ_nd) hNZ) hC3)
        (by rw [sq];exact not_dvd_mul_of_prime hp hy0_nd hy0_nd)
    exact inflection_y0_shift_vanish hp hv h3v hF hH hΔ hinvΔ
      (by simpa using dvd_trans (pow_dvd_pow _ (by omega : 2*v+1 ≤ e)) he_dvd)
      rLift hr_dvd hr_sol hclin
  have hcore_lin : 3*e ≤ 2*k - 3→∑ u ∈ (range (p^(k - 1))).filter (fun u => p^(e / 2)∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))=0 := by
    intro h3e;set q := e / 2
    obtain ⟨α0,hα0⟩ := he_dvd
    have hα0_nd : ¬ (p : ℤ)∣α0 := fun ⟨c,hc⟩ =>
      he_max (e+1) (by omega) (by omega) ⟨c,by rw [hα0,hc,pow_succ];ring⟩
    rw [sum_filter_dvd_eq_mul hp.one_le (by omega),show k - 1 - q=(k - e - q - 2)+1+e by omega,sum_range_extract_digit]
    refine sum_eq_zero fun u_hi _ => sum_eq_zero fun u_lo _ => ?_
    set s0 : ℤ := (p : ℤ)*((p^q*(u_lo+p^(k - e - q - 2+1)*u_hi) : ℕ) : ℤ)
    have hs0_q1 : (p : ℤ)^(q+1)∣s0 := by
      dsimp only [s0];push_cast;rw [← mul_assoc,← pow_succ'];exact dvd_mul_right _ _
    have hs0_p : (p : ℤ)∣s0 := dvd_trans (dvd_pow_self _ (by omega)) hs0_q1
    have hr0_3 := rLift_dvd_inflection hp hF hH hΔ (hr_dvd s0 hs0_p) (hr_sol s0 hs0_p) (by omega) hs0_q1
    have hterm : ∀ w ∈ range p,eC ((Φ ((p : ℤ)*((p^q*(u_lo+p^(k - e - q - 2)*w+p^(k - e - q - 2+1)*u_hi) : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))=eC ((Φ s0 : ℝ) / ((p^k : ℕ) : ℝ))*eC ((((-α0)*(w : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
      intro w _
      set s1 : ℤ := (p : ℤ)*((p^q*(u_lo+p^(k - e - q - 2)*w+p^(k - e - q - 2+1)*u_hi) : ℕ) : ℤ)
      set δ : ℤ := (p : ℤ)^(k - e - 1)*(w : ℤ)
      have hs1_eq : s1=s0+δ := by
        dsimp only [s1,s0,δ];push_cast
        have hexp : (p : ℤ)*(p : ℤ)^q*(p : ℤ)^(k - e - q - 2)=(p : ℤ)^(k - e - 1) := by
          rw [← pow_succ',← pow_add];congr 1;omega
        linear_combination (w : ℤ)*hexp
      have hs1_p : (p : ℤ)∣s1 := dvd_mul_right _ _
      have hr_eq := rLift_sub_dvd hp hΔ hs0_p (hr_dvd s1 hs1_p) (hr_dvd s0 hs0_p) (hr_sol s1 hs1_p) (hr_sol s0 hs0_p)
        (j := k - e - 1) (b := min k (2*(q+1))) (c := min k (q+1)) (M := k)
        (by omega) (le_refl k) (by omega) (by omega) (by omega) ⟨(w : ℤ),by rw [hs1_eq];ring⟩
        (tnQs_dvd_2v_inflection u1 u2 hF hH hs0_q1 hr0_3) (tnQss2_dvd_v_inflection u1 u2 hF hH hs0_q1 hr0_3)
      have hΦ_diff : ((p^k : ℕ) : ℤ)∣Φ s1 - (Φ s0+(p : ℤ)^(k - 1)*((-α0)*(w : ℤ))) := by
        dsimp only [Φ];rw [phase_eq_linear_form,phase_eq_linear_form,hs1_eq]
        have hpow : (p : ℤ)^e*(p : ℤ)^(k - e - 1)=(p : ℤ)^(k - 1) := by rw [← pow_add];congr 1;omega
        rw [show ((h.1*a0+h.2*t0) - α*(s0+δ)+μ*(rLift (s0+δ) : ℤ)) - (((h.1*a0+h.2*t0) - α*s0+μ*(rLift s0 : ℤ))+(p : ℤ)^(k - 1)*(-α0*(w : ℤ)))=μ*((rLift (s0+δ) : ℤ) - (rLift s0 : ℤ)) by
          dsimp only [δ];rw [hα0];linear_combination -α0*(w : ℤ)*hpow]
        rw [Nat.cast_pow];exact dvd_mul_of_dvd_right (by rw [← hs1_eq];exact hr_eq) μ
      rw [eC_div_eq_of_dvd hpk1 hΦ_diff,← eC_add];congr 1;push_cast
      rw [show (p : ℝ)^k=(p : ℝ)^(k - 1)*(p : ℝ) by conv_lhs => rw [show k=(k - 1)+1 by omega,pow_succ]]
      field_simp [hp0R]
    rw [sum_congr rfl hterm,← mul_sum,sum_eC_linear_eq_zero hp.one_le (fun hd => hα0_nd (by simpa using hd.neg_right)),mul_zero]
  by_cases hcase : 2*k - 2 ≤ 3*e
  · set r := k / 3
    have hmod3 : k % 3=0 ∨ k % 3=1 ∨ k % 3=2 := by omega
    rcases hmod3 with hk0 | hk1 | hk2
    · -- `k=3*r`,`e ≥ 2*r`
      have hr1 : 1 ≤ r := by omega
      rw [sum_range_filter_shell_split (r - 1)]
      have hs0 : (∑ v ∈ range (r - 1),∑ u ∈ (range (p^(k - 1))).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ)))=0 :=
        sum_eq_zero fun v hv => by
          have hvlt := mem_range.mp hv;simpa using hshell0 (v+1) (by omega) (by omega) (by omega)
      rw [hs0,zero_add,sum_filter_dvd_eq_mul hp.one_le (by omega)]
      have htri : ‖∑ y ∈ range (p^(k - 1 - (r - 1))),eC ((Φ ((p : ℤ)*((p^(r - 1)*y : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ ((p^(2*r) : ℕ) : ℝ) := by
        calc _ ≤ ∑ y ∈ range (p^(k - 1 - (r - 1))),‖eC ((Φ ((p : ℤ)*((p^(r - 1)*y : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ := norm_sum_le _ _
          _=((p^(2*r) : ℕ) : ℝ) := by simp [norm_eC,show k - 1 - (r - 1)=2*r by omega]
      have hpow := rpow_quarter_prod_le (a := 2*r) (b := 0) (k := k) (e := e) hp.one_le (by omega)
      simp only [pow_zero,Nat.cast_one,Real.sqrt_one,mul_one] at hpow
      have hnn : 0 ≤ Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) := by positivity
      linarith
    · -- `k=3*r+1`,`e ≥ 2*r`: Cubic Weil bound!
      have hk_eq : k=3*r+1 := by omega
      have hr1 : 1 ≤ r := by omega
      rw [sum_range_filter_shell_split (r - 1)]
      have hs0 : (∑ v ∈ range (r - 1),∑ u ∈ (range (p^(k - 1))).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ)))=0 :=
        sum_eq_zero fun v hv => by
          have hvlt := mem_range.mp hv;simpa using hshell0 (v+1) (by omega) (by omega) (by omega)
      rw [hs0,zero_add,sum_filter_dvd_eq_mul hp.one_le (by omega)]
      obtain ⟨α1,hα1⟩ := dvd_trans (pow_dvd_pow _ (by omega : 2*r ≤ e)) he_dvd
      set γ : ℤ := 64*μ*invΔ*(N : ℤ)*C3poly a0 t0;set C0 : ℤ := h.1*a0+h.2*t0
      have hγ_nd : ¬ (p : ℤ)∣γ :=
        not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp
          (not_dvd_mul_of_prime hp h64 hμ) hinvΔ_nd) hNZ) hC3
      have hphase_y : ∀ y : ℕ,eC ((Φ ((p : ℤ)*((p^(r - 1)*y : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))=eC ((C0 : ℝ) / ((p^k : ℕ) : ℝ))*eC (((γ*(y : ℤ)^3+(-α1)*(y : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
        intro y;set s : ℤ := (p : ℤ)*((p^(r - 1)*y : ℕ) : ℤ)
        have hs_eq : s=(p : ℤ)^r*(y : ℤ) := by
          dsimp only [s];push_cast;rw [← mul_assoc];congr 1
          conv_rhs => rw [show r=(r - 1)+1 by omega,pow_succ']
        have hs_r : (p : ℤ)^r∣s := ⟨(y : ℤ),hs_eq⟩
        have hs_p : (p : ℤ)∣s := dvd_trans (dvd_pow_self _ (by omega)) hs_r
        have hcub := rLift_cubic_approx hF hH (hr_sol s hs_p) hs_r
          (rLift_dvd_inflection hp hF hH hΔ (hr_dvd s hs_p) (hr_sol s hs_p) hr1 hs_r)
        rw [show min k (4*r)=k by omega] at hcub
        have hr_approx : (p : ℤ)^k∣(rLift s : ℤ) - 64*invΔ*(N : ℤ)*C3poly a0 t0*s^3 := by
          rw [show (rLift s : ℤ) - 64*invΔ*(N : ℤ)*C3poly a0 t0*s^3=invΔ*(Δ*(rLift s : ℤ) - 64*(N : ℤ)*C3poly a0 t0*s^3) - (rLift s : ℤ)*(Δ*invΔ - 1) by ring]
          exact dvd_sub (dvd_mul_of_dvd_right hcub _) (dvd_mul_of_dvd_right hinvΔ _)
        have hΦ_diff : ((p^k : ℕ) : ℤ)∣Φ s - (C0+(p : ℤ)^(3*r)*(γ*(y : ℤ)^3+(-α1)*(y : ℤ))) := by
          dsimp only [Φ,C0,γ];rw [phase_eq_linear_form]
          have hs3 : s^3=(p : ℤ)^(3*r)*(y : ℤ)^3 := by rw [hs_eq,mul_pow,← pow_mul,mul_comm r 3]
          have hαs : α*s=(p : ℤ)^(3*r)*(α1*(y : ℤ)) := by
            rw [hα1,hs_eq];have : (p : ℤ)^(2*r)*(p : ℤ)^r=(p : ℤ)^(3*r) := by rw [← pow_add];congr 1;omega
            linear_combination α1*(y : ℤ)*this
          rw [show ((h.1*a0+h.2*t0) - α*s+μ*(rLift s : ℤ)) - ((h.1*a0+h.2*t0)+(p : ℤ)^(3*r)*(64*μ*invΔ*(N : ℤ)*C3poly a0 t0*(y : ℤ)^3+(-α1)*(y : ℤ)))=μ*((rLift s : ℤ) - 64*invΔ*(N : ℤ)*C3poly a0 t0*s^3) by rw [hs3,hαs];ring]
          exact_mod_cast dvd_mul_of_dvd_right hr_approx μ
        rw [eC_div_eq_of_dvd hpk1 hΦ_diff,← eC_add];congr 1;push_cast
        rw [hk_eq];field_simp [hp0R];rw [pow_succ];ring
      rw [show k - 1 - (r - 1)=1+2*r by omega,sum_range_periodic (a := 1) (b := 2*r) _ (fun y q => by
        rw [hphase_y,hphase_y];congr 1;apply eC_div_eq_of_dvd hp.one_le;push_cast;rw [pow_one]
        exact ⟨γ*(3*(y : ℤ)^2*(q : ℤ)+3*(y : ℤ)*(p : ℤ)*(q : ℤ)^2+(p : ℤ)^2*(q : ℤ)^3)+(-α1)*(q : ℤ),by ring⟩)]
      rw [pow_one,sum_congr rfl fun y _ => hphase_y y,← mul_sum,norm_mul,norm_mul,Complex.norm_natCast,norm_eC,one_mul]
      have hcw := norm_cubic_eC_sum_le hp hp5 (b := -α1) hγ_nd
      have hpow := rpow_quarter_prod_le (a := 2*r) (b := 1) (k := k) (e := e) hp.one_le (by omega)
      rw [pow_one] at hpow
      calc ((p^(2*r) : ℕ) : ℝ)*‖∑ x ∈ range p,eC (((γ*(x : ℤ)^3+(-α1)*(x : ℤ) : ℤ) : ℝ) / (p : ℝ))‖
          ≤ ((p^(2*r) : ℕ) : ℝ)*(2*Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hcw (Nat.cast_nonneg _)
        _=2*(((p^(2*r) : ℕ) : ℝ)*Real.sqrt (p : ℝ)) := by ring
        _ ≤ 2*(Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _=2*Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) := by ring
    · -- `k=3*r+2`,`e ≥ 2*r+1`
      rw [sum_range_filter_shell_split r]
      have hs0 : (∑ v ∈ range r,∑ u ∈ (range (p^(k - 1))).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ)))=0 :=
        sum_eq_zero fun v hv => by
          have hvlt := mem_range.mp hv;simpa using hshell0 (v+1) (by omega) (by omega) (by omega)
      rw [hs0,zero_add,sum_filter_dvd_eq_mul hp.one_le (by omega)]
      have htri : ‖∑ y ∈ range (p^(k - 1 - r)),eC ((Φ ((p : ℤ)*((p^r*y : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ ((p^(2*r+1) : ℕ) : ℝ) := by
        calc _ ≤ ∑ y ∈ range (p^(k - 1 - r)),‖eC ((Φ ((p : ℤ)*((p^r*y : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ := norm_sum_le _ _
          _=((p^(2*r+1) : ℕ) : ℝ) := by simp [norm_eC,show k - 1 - r=2*r+1 by omega]
      have hpow := rpow_quarter_prod_le (a := 2*r+1) (b := 0) (k := k) (e := e) hp.one_le (by omega)
      simp only [pow_zero,Nat.cast_one,Real.sqrt_one,mul_one] at hpow
      have hnn : 0 ≤ Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) := by positivity
      linarith
  · have h3e : 3*e ≤ 2*k - 3 := by omega
    rcases Nat.even_or_odd e with ⟨q,hqe⟩ | ⟨q,hqe⟩
    · -- Case C: `e=q+q=2*q` even (`q ≥ 1`,`3*q+2 ≤ k`).
      have hq1 : 1 ≤ q := by omega
      have h3q2 : 3*q+2 ≤ k := by omega
      obtain ⟨α0,hα0⟩ := he_dvd
      rw [sum_range_filter_shell_split q]
      have hc0 := hcore_lin h3e;rw [show e / 2=q by omega] at hc0
      rw [hc0,add_zero,show q=(q - 1)+1 by omega,sum_range_succ]
      have hs0 : (∑ v ∈ range (q - 1),∑ u ∈ (range (p^(k - 1))).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ)))=0 :=
        sum_eq_zero fun v hv => by
          have hvlt := mem_range.mp hv;simpa using hshell0 (v+1) (by omega) (by omega) (by omega)
      rw [hs0,zero_add,sum_filter_shell_eq_mul (by omega) (by omega)]
      set A_crit : ℤ := 192*μ*invΔ*(N : ℤ)*C3poly a0 t0
      have hA_crit_nd : ¬ (p : ℤ)∣A_crit :=
        not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp (not_dvd_mul_of_prime hp
          (not_dvd_mul_of_prime hp h192 hμ) hinvΔ_nd) hNZ) hC3
      have hy0_b : ∀ y0 ∈ Ico 1 p,‖∑ u' ∈ range (p^(k - 1 - (q - 1) - 1)),eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤ if (p : ℤ)∣A_crit*(y0 : ℤ)^2 - α0 then
            Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) else 0 := by
        intro y0 hy0
        by_cases hcrit : (p : ℤ)∣A_crit*(y0 : ℤ)^2 - α0
        · simp only [hcrit,ite_true]
          have hb := inflection_rescaled_quad_bound hp hcop hq1 h3q2 (mem_Ico.mp hy0)
            hF hH hΔ hinvΔ hμ (by rw [show 2*q=e by omega];exact ⟨α0,hα0⟩) rLift hr_dvd hr_sol
          rwa [show 2*q=e by omega] at hb
        · simp only [hcrit,ite_false]
          have h0 := inflection_y0_shift_vanish hp hq1 h3q2 hF hH hΔ hinvΔ (cα := α0)
            (by change (p : ℤ)^(2*q+1)∣α - (p : ℤ)^(2*q)*α0;rw [hα0,show e=2*q by omega,sub_self];exact dvd_zero _)
            rLift hr_dvd hr_sol hcrit
          rw [h0,norm_zero]
      calc ‖∑ y0 ∈ Ico 1 p,∑ u' ∈ range (p^(k - 1 - (q - 1) - 1)),eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖
          ≤ ∑ y0 ∈ Ico 1 p,‖∑ u' ∈ range (p^(k - 1 - (q - 1) - 1)),eC ((Φ ((p : ℤ)*((p^(q - 1)*(y0+p*u') : ℕ) : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ y0 ∈ Ico 1 p,if (p : ℤ)∣A_crit*(y0 : ℤ)^2 - α0 then
              Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) else 0 := sum_le_sum hy0_b
        _=(((Ico 1 p).filter fun y0 : ℕ => (p : ℤ)∣A_crit*(y0 : ℤ)^2 - α0).card : ℝ)*(Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4)) := by
            rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
        _ ≤ (2 : ℝ)*(Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_sq_mod_prime_le_two hp hA_crit_nd) (by positivity)
        _=2*Real.sqrt ((p^k : ℕ) : ℝ)*((p^e : ℕ) : ℝ)^((1 : ℝ) / 4) := by ring
    · -- Case B: `e=2*q+1` odd (`3e ≤ 2k - 3`) — all shells+core vanish identically!
      rw [sum_range_filter_shell_split q]
      have hc0 := hcore_lin h3e;rw [show e / 2=q by omega] at hc0
      have hs0 : (∑ v ∈ range q,∑ u ∈ (range (p^(k - 1))).filter (fun u => p^v∣u∧¬ p^(v+1)∣u),eC ((Φ ((p : ℤ)*(u : ℤ)) : ℝ) / ((p^k : ℕ) : ℝ)))=0 :=
        sum_eq_zero fun v hv => by
          have hvlt := mem_range.mp hv;simpa using hshell0 (v+1) (by omega) (by omega) (by omega)
      rw [hs0,hc0,add_zero,norm_zero];positivity

private lemma rho_prime_le {p N : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p (Lbad N)) :
    rho p N ≤ 5*p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,_,_,_,hN,hp5⟩ := prime_coprime_Lbad_factors hp hcop
  have hN_ne : (N : ZMod p) ≠ 0 := fun h0 => hN ((ZMod.natCast_eq_zero_iff N p).mp h0)
  have hquartic_le : ∀ c : ZMod p,((univ : Finset (ZMod p)).filter fun t : ZMod p => c*t^4=(N : ZMod p)).card ≤ 4 := by
    intro c
    by_cases hc : c=0
    · subst hc
      have hemp : ((univ : Finset (ZMod p)).filter fun t : ZMod p => (0 : ZMod p)*t^4=(N : ZMod p))=∅ := by
        ext t;simp [hN_ne.symm]
      rw [hemp,card_empty];omega
    · let P : Polynomial (ZMod p) := Polynomial.C c*Polynomial.X^4 - Polynomial.C (N : ZMod p)
      have hP_ne : P ≠ 0 := fun h0 => hc (by simpa [P] using congrArg (fun q : Polynomial (ZMod p) => q.coeff 4) h0)
      have hP_deg : P.natDegree ≤ 4 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [Polynomial.natDegree_X_pow])) (by rw [Polynomial.natDegree_C];omega))
      have hsub : ((univ : Finset (ZMod p)).filter fun t : ZMod p => c*t^4=(N : ZMod p)) ⊆ P.roots.toFinset := by
        intro t ht
        rw [Multiset.mem_toFinset,Polynomial.mem_roots hP_ne,Polynomial.IsRoot.def]
        simp [P,(mem_filter.mp ht).2]
      exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
  set T : Finset (ZMod p × ZMod p) :=
    (univ : Finset (ZMod p × ZMod p)).filter fun z => z.1^4+(z.2*(z.1+6*z.2))^2=(N : ZMod p)
  have hrho_le : rho p N ≤ T.card := by
    unfold rho
    refine card_le_card_of_injOn (fun z : ℕ × ℕ => ((z.1 : ZMod p),(z.2 : ZMod p))) ?_ ?_
    · intro z hz
      simp only [mem_coe,mem_filter,mem_product,mem_range] at hz
      simp only [T,mem_coe,mem_filter,mem_univ,true_and]
      have hZ : (F0 z.1 z.2 : ZMod p)=(N : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz.2
      simpa [F0] using hZ
    · intro z1 hz1 z2 hz2 heq
      simp only [mem_coe,mem_filter,mem_product,mem_range] at hz1 hz2
      have hv1 := congrArg ZMod.val (congrArg Prod.fst heq)
      have hv2 := congrArg ZMod.val (congrArg Prod.snd heq)
      rw [ZMod.val_natCast_of_lt hz1.1.1,ZMod.val_natCast_of_lt hz2.1.1] at hv1
      rw [ZMod.val_natCast_of_lt hz1.1.2,ZMod.val_natCast_of_lt hz2.1.2] at hv2
      exact Prod.ext hv1 hv2
  set T0 := T.filter fun z => z.2=0;set Tnz := T.filter fun z => z.2 ≠ 0
  have hT_split : T.card=T0.card+Tnz.card := by
    simpa [T0,Tnz] using (card_filter_add_card_filter_not (s := T) (p := fun z => z.2=0)).symm
  have hT0 : T0.card ≤ 4 := (card_le_card_of_injOn (fun z : ZMod p × ZMod p => z.1)
    (fun z hz => by
      simp only [T0,T,mem_coe,mem_filter,mem_univ,true_and] at hz ⊢
      simpa [hz.2] using hz.1)
    (fun z1 hz1 z2 hz2 heq => by
      simp only [T0,mem_coe,mem_filter] at hz1 hz2
      exact Prod.ext heq (hz1.2.trans hz2.2.symm))).trans (hquartic_le 1)
  have hTnz : Tnz.card ≤ 4*p := by
    have hcard_eq : Tnz.card=∑ u : ZMod p,(Tnz.filter fun z => z.1*z.2⁻¹=u).card := by
      rw [← card_biUnion];· congr 1;ext z;simp
      · intro u1 _ u2 _ hne;rw [Function.onFun,disjoint_left];intro z hz1 hz2
        exact hne ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
    rw [hcard_eq]
    calc ∑ u : ZMod p,(Tnz.filter fun z => z.1*z.2⁻¹=u).card
        ≤ ∑ _u : ZMod p,4 := sum_le_sum fun u _ =>
          (card_le_card_of_injOn (fun z : ZMod p × ZMod p => z.2)
            (fun z hz => by
              simp only [Tnz,T,mem_coe,mem_filter,mem_univ,true_and] at hz ⊢
              have hx : z.1=u*z.2 := by rw [← hz.2,mul_assoc,inv_mul_cancel₀ hz.1.2,mul_one]
              have hF := hz.1.1;rw [hx] at hF;linear_combination hF)
            (fun z1 hz1 z2 hz2 heq => by
              simp only [Tnz,mem_coe,mem_filter] at hz1 hz2
              have hx1 : z1.1=u*z1.2 := by rw [← hz1.2,mul_assoc,inv_mul_cancel₀ hz1.1.2,mul_one]
              have hx2 : z2.1=u*z2.2 := by rw [← hz2.2,mul_assoc,inv_mul_cancel₀ hz2.1.2,mul_one]
              dsimp only at heq;exact Prod.ext (by rw [hx1,hx2,heq]) heq)).trans (hquartic_le (u^4+(u+6)^2))
      _=4*p := by simp [ZMod.card,mul_comm]
  omega

private lemma Psi_prime_pow_primitive_bound {p k N : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hcop : Nat.Coprime p (Lbad N)) {h : ℤ × ℤ} (hprim : ¬ ((p : ℤ)∣h.1∧(p : ℤ)∣h.2)) :
    ‖Psi (p^k) N h‖ ≤ 24*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) := by
  obtain ⟨h2,_,_,_,_,hN,_⟩ := prime_coprime_Lbad_factors hp hcop
  have hpN2 : ¬ p∣2*N := fun hd => (hp.dvd_mul.mp hd).elim h2 hN
  have hPsi_eq : Psi (p^k) N h=∑ z0 ∈ range p ×ˢ range p,∑ z ∈ (range (p^k) ×ˢ range (p^k)).filter
          (fun z => z.1 % p=z0.1∧z.2 % p=z0.2∧F0 z.1 z.2 % p^k=N % p^k),
          eC ((((h.1*(z.1 : ℤ)+h.2*(z.2 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ)) := by
    unfold Psi;rw [sum_ite,sum_const_zero,add_zero]
    rw [← sum_fiberwise_of_maps_to (t := range p ×ˢ range p)
      (g := fun z : ℕ × ℕ => (z.1 % p,z.2 % p))
      (fun z _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩)]
    refine sum_congr rfl fun z0 _ => sum_congr ?_ fun _ _ => rfl
    ext z;simp only [mem_filter,Prod.ext_iff];tauto
  rw [hPsi_eq]
  have hfib_bound : ∀ z0 ∈ range p ×ˢ range p,‖∑ z ∈ (range (p^k) ×ˢ range (p^k)).filter
        (fun z => z.1 % p=z0.1∧z.2 % p=z0.2∧F0 z.1 z.2 % p^k=N % p^k),
        eC ((((h.1*(z.1 : ℤ)+h.2*(z.2 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))‖ ≤
      if F0 z0.1 z0.2 % p=N % p∧(p : ℤ)∣h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ) then
        2*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4)
      else 0 := by
    intro z0 hz0
    by_cases hmod0 : F0 z0.1 z0.2 % p=N % p
    · have hF0 : (p : ℤ)∣F0Z (z0.1 : ℤ) (z0.2 : ℤ) - (N : ℤ) := by
        rw [F0Z_natCast]
        have hme : ((F0 z0.1 z0.2 : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (p : ℤ)] := by
          exact_mod_cast (hmod0 : F0 z0.1 z0.2 ≡ N [MOD p])
        exact Int.modEq_iff_dvd.mp hme.symm
      have hbase : ∃ a1 t1 : ℤ,(p : ℤ)∣a1 - (z0.1 : ℤ)∧(p : ℤ)∣t1 - (z0.2 : ℤ)∧(p : ℤ)^k∣F0Z a1 t1 - (N : ℤ)∧((p : ℤ)^k∣Hpoly a1 t1 ∨ ¬ (p : ℤ)∣Hpoly a1 t1) := by
        by_cases hH0 : (p : ℤ)∣Hpoly (z0.1 : ℤ) (z0.2 : ℤ)
        · obtain ⟨a1,t1,ha,ht,hFk,hHk⟩ := exists_inflection_lift_2d hp hcop hF0 hH0 k (by omega)
          exact ⟨a1,t1,ha,ht,hFk,Or.inl hHk⟩
        · have hgrad0 := grad_not_both_dvd hp hpN2 hF0
          let u1 : ℤ := if (p : ℤ)∣FaZ (z0.1 : ℤ) (z0.2 : ℤ) then 0 else 1
          let u2 : ℤ := if (p : ℤ)∣FaZ (z0.1 : ℤ) (z0.2 : ℤ) then 1 else 0
          have hΔ0 : ¬ (p : ℤ)∣u1*FaZ (z0.1 : ℤ) (z0.2 : ℤ)+u2*FtZ (z0.1 : ℤ) (z0.2 : ℤ) := by
            by_cases hfa : (p : ℤ)∣FaZ (z0.1 : ℤ) (z0.2 : ℤ)
            · have hu1 : u1=0 := by simp [u1,hfa]
              have hu2 : u2=1 := by simp [u2,hfa]
              rw [hu1,hu2,zero_mul,one_mul,zero_add];exact fun hft => hgrad0 ⟨hfa,hft⟩
            · have hu1 : u1=1 := by simp [u1,hfa]
              have hu2 : u2=0 := by simp [u2,hfa]
              rw [hu1,hu2,one_mul,zero_mul,add_zero];exact hfa
          obtain ⟨r0,hr0p,hFk⟩ := exists_curve_lift_1d hp hF0 hΔ0 k (by omega)
          have ha : (p : ℤ)∣((z0.1 : ℤ)+r0*u1) - (z0.1 : ℤ) := by
            rw [add_sub_cancel_left];exact dvd_mul_of_dvd_left hr0p _
          have ht : (p : ℤ)∣((z0.2 : ℤ)+r0*u2) - (z0.2 : ℤ) := by
            rw [add_sub_cancel_left];exact dvd_mul_of_dvd_left hr0p _
          exact ⟨_,_,ha,ht,hFk,Or.inr (not_dvd_of_congr hH0 (Hpoly_sub_dvd ha ht))⟩
      obtain ⟨a1,t1,ha_d,ht_d,hFk,hH_cases⟩ := hbase
      have hgrad := grad_not_both_dvd hp hpN2 (dvd_trans (dvd_pow_self _ (by omega)) hFk)
      let u1 : ℤ := if (p : ℤ)∣FaZ a1 t1 then 0 else 1
      let u2 : ℤ := if (p : ℤ)∣FaZ a1 t1 then 1 else 0
      have hΔ : ¬ (p : ℤ)∣u1*FaZ a1 t1+u2*FtZ a1 t1 := by
        by_cases hfa : (p : ℤ)∣FaZ a1 t1
        · have hu1 : u1=0 := by simp [u1,hfa]
          have hu2 : u2=1 := by simp [u2,hfa]
          rw [hu1,hu2,zero_mul,one_mul,zero_add];exact fun hft => hgrad ⟨hfa,hft⟩
        · have hu1 : u1=1 := by simp [u1,hfa]
          have hu2 : u2=0 := by simp [u2,hfa]
          rw [hu1,hu2,one_mul,zero_mul,add_zero];exact hfa
      let rLift (s : ℤ) : ℕ :=
        if hs : (p : ℤ)∣s then Classical.choose (exists_rLift_and_unique hp (by omega) hFk hΔ hs).1 else 0
      have hr_dvd : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)∣(rLift s : ℤ) := fun s hs => by
        simp only [rLift,hs,↓reduceDIte]
        exact (Classical.choose_spec (exists_rLift_and_unique hp (by omega) hFk hΔ hs).1).2.1
      have hr_sol : ∀ s : ℤ,(p : ℤ)∣s→(p : ℤ)^k∣tnQ N a1 t1 u1 u2 s (rLift s : ℤ) := fun s hs => by
        simp only [rLift,hs,↓reduceDIte]
        exact (Classical.choose_spec (exists_rLift_and_unique hp (by omega) hFk hΔ hs).1).2.2
      rw [fiber_sum_eq_param hp hk h hz0 ha_d ht_d hFk hΔ rLift hr_dvd hr_sol]
      have hstat_iff : ((p : ℤ)∣h.1*FtZ a1 t1 - h.2*FaZ a1 t1)↔((p : ℤ)∣h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ)) := by
        have hdiff : (p : ℤ)∣(h.1*FtZ a1 t1 - h.2*FaZ a1 t1) - (h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ)) := by
          rw [show (h.1*FtZ a1 t1 - h.2*FaZ a1 t1) - (h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ))=h.1*(FtZ a1 t1 - FtZ (z0.1 : ℤ) (z0.2 : ℤ)) - h.2*(FaZ a1 t1 - FaZ (z0.1 : ℤ) (z0.2 : ℤ)) by ring]
          exact dvd_sub (dvd_mul_of_dvd_right (FtZ_sub_dvd ha_d ht_d) _) (dvd_mul_of_dvd_right (FaZ_sub_dvd ha_d ht_d) _)
        exact ⟨fun h1 => by simpa using dvd_sub h1 hdiff,fun h2 => by simpa [sub_add_cancel] using dvd_add hdiff h2⟩
      by_cases hst : (p : ℤ)∣h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ)
      · simp only [hmod0,hst,and_self,ite_true]
        rcases hH_cases with hHk | hHnd
        · exact inflection_fiber_bound hp hk hcop hprim hFk hHk hΔ (hstat_iff.mpr hst) rLift hr_dvd hr_sol
        · have hni := non_inflection_fiber_bound hp hk hcop hprim hFk hΔ (hstat_iff.mpr hst) hHnd rLift hr_dvd hr_sol
          have hg2_ge1 : (1 : ℝ) ≤ (((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) :=
            Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos k)) (by norm_num)
          have hs_nn : 0 ≤ Real.sqrt ((p^k : ℕ) : ℝ) := Real.sqrt_nonneg _
          exact hni.trans (by nlinarith)
      · simp only [hmod0,hst,and_false,ite_false]
        rw [non_stationary_fiber_eq_zero hp hk h hΔ (fun hc => hst (hstat_iff.mp hc)) rLift hr_dvd hr_sol,norm_zero]
    · simp only [hmod0,false_and,ite_false]
      have hemp : (range (p^k) ×ˢ range (p^k)).filter
          (fun z => z.1 % p=z0.1∧z.2 % p=z0.2∧F0 z.1 z.2 % p^k=N % p^k)=∅ := by
        ext z;simp only [mem_filter,notMem_empty,iff_false,not_and]
        intro _ h1 h2 hFk
        have hd : p∣p^k := dvd_pow_self p (by omega)
        have hFp : F0 z.1 z.2 % p=N % p := by
          have := congrArg (· % p) hFk;rwa [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd] at this
        have ha : z.1 ≡ z0.1 [MOD p] := by
          rw [Nat.ModEq,h1,Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hz0).1)]
        have ht : z.2 ≡ z0.2 [MOD p] := by
          rw [Nat.ModEq,h2,Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hz0).2)]
        have hred : F0 z.1 z.2 ≡ F0 z0.1 z0.2 [MOD p] := by
          unfold F0;exact (ha.pow 4).add ((ht.mul (ha.add (ht.mul_left 6))).pow 2)
        exact hmod0 (hred.symm.trans hFp)
      rw [hemp,sum_empty,norm_zero]
  calc ‖∑ z0 ∈ range p ×ˢ range p,∑ z ∈ (range (p^k) ×ˢ range (p^k)).filter
          (fun z => z.1 % p=z0.1∧z.2 % p=z0.2∧F0 z.1 z.2 % p^k=N % p^k),
          eC ((((h.1*(z.1 : ℤ)+h.2*(z.2 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))‖
      ≤ ∑ z0 ∈ range p ×ˢ range p,‖∑ z ∈ (range (p^k) ×ˢ range (p^k)).filter
            (fun z => z.1 % p=z0.1∧z.2 % p=z0.2∧F0 z.1 z.2 % p^k=N % p^k),
            eC ((((h.1*(z.1 : ℤ)+h.2*(z.2 : ℤ)) : ℤ) : ℝ) / ((p^k : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ z0 ∈ range p ×ˢ range p,if F0 z0.1 z0.2 % p=N % p∧(p : ℤ)∣h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ) then
            2*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4)
          else 0 := sum_le_sum hfib_bound
    _=(((range p ×ˢ range p).filter fun z0 =>
          F0 z0.1 z0.2 % p=N % p∧(p : ℤ)∣h.1*FtZ (z0.1 : ℤ) (z0.2 : ℤ) - h.2*FaZ (z0.1 : ℤ) (z0.2 : ℤ)).card : ℝ) *
          (2*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4)) := by
        rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
    _ ≤ (12 : ℝ)*(2*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_stationary_mod_p_le_twelve hp hcop hprim) (by positivity)
    _=24*Real.sqrt ((p^k : ℕ) : ℝ)*(((p^k).gcd (B2 h.1 h.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) := by ring

private lemma Psi_mul_prime_pow_of_dvd {p R N : ℕ} (m : ℕ) (k : ℤ × ℤ)
    (hp : p.Prime) (hR : 1 ≤ R) (hpR : p∣R) (hpN : ¬ p∣2*N) :
    Psi (R*p^m) N (((p^m : ℕ) : ℤ)*k.1,((p^m : ℕ) : ℤ)*k.2)=((p^m : ℕ) : ℂ)*Psi R N k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := Psi_mul_prime_of_dvd (R*p^m) p N (((p^m : ℕ) : ℤ)*k.1,((p^m : ℕ) : ℤ)*k.2)
      (Nat.mul_pos hR (pow_pos hp.pos m)) hp (dvd_mul_of_dvd_left hpR _) hpN
    rw [show R*p^(m+1)=R*p^m*p by rw [pow_succ,mul_assoc],show (((p^(m+1) : ℕ) : ℤ)*k.1,((p^(m+1) : ℕ) : ℤ)*k.2)=((p : ℤ)*(((p^m : ℕ) : ℤ)*k.1),(p : ℤ)*(((p^m : ℕ) : ℤ)*k.2)) by
        ext <;> (push_cast;rw [pow_succ];ring),hstep,ih]
    push_cast;rw [pow_succ];ring

private lemma Kd_prime_pow_bound_aux {C1 : ℝ} (hC1_ge : 1 ≤ C1)
    (hC1 : ∀ (p N : ℕ) (h : ℤ × ℤ),p.Prime→Nat.Coprime p (Lbad N)→¬ ((p : ℤ)∣h.1∧(p : ℤ)∣h.2)→‖Kd p N h‖ ≤ C1)
    {p k N : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hcop : Nat.Coprime (p^k) (Lbad N)) (h : ℤ × ℤ) :
    let g0 : ℕ := (p^k).gcd (h.1.natAbs.gcd h.2.natAbs)
    let g2 : ℕ := (p^k / g0).gcd (B2 (h.1 / (g0 : ℤ)) (h.2 / (g0 : ℤ))).natAbs
    ‖Kd (p^k) N h‖ ≤ max C1 24*Real.sqrt (g0 : ℝ)*(g2 : ℝ)^((1 : ℝ) / 4) := by
  intro g0 g2
  have hcop_p : Nat.Coprime p (Lbad N) := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
  obtain ⟨h2,_,_,_,_,hN,_⟩ := prime_coprime_Lbad_factors hp hcop_p
  have hpN2 : ¬ p∣2*N := fun hd => (hp.dvd_mul.mp hd).elim h2 hN
  have hg0_dvd : g0∣p^k := Nat.gcd_dvd_left _ _
  obtain ⟨m,hm_le,hg0_eq⟩ := (Nat.dvd_prime_pow hp).mp hg0_dvd
  have hC0_ge1 : (1 : ℝ) ≤ max C1 24 := le_trans hC1_ge (le_max_left _ _)
  have hC0_24 : (24 : ℝ) ≤ max C1 24 := le_max_right _ _
  have hpm_dvd1 : ((p^m : ℕ) : ℤ)∣h.1 :=
    Int.natCast_dvd.mpr (hg0_eq ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hpm_dvd2 : ((p^m : ℕ) : ℤ)∣h.2 :=
    Int.natCast_dvd.mpr (hg0_eq ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  by_cases hmk : m=k
  · have hg0_pk : g0=p^k := by rw [hg0_eq,hmk]
    have hg2_1 : g2=1 := by dsimp only [g2];rw [hg0_pk,Nat.div_self (pow_pos hp.pos k),Nat.gcd_one_left]
    have hPsi_eq : Psi (p^k) N h=(rho (p^k) N : ℂ) := by
      rw [← Psi_zero_freq]
      exact Psi_eq_of_modEq (Nat.one_le_pow k p hp.pos) (by simpa [hmk] using hpm_dvd1) (by simpa [hmk] using hpm_dvd2)
    rw [norm_Kd,hPsi_eq,Complex.norm_natCast,rho_prime_pow p k N hp hk hpN2,hg0_pk,hg2_1]
    simp only [Nat.cast_one,Real.one_rpow,mul_one]
    have hrho : ((p^(k - 1)*rho p N : ℕ) : ℝ) ≤ 5*((p^k : ℕ) : ℝ) := by
      have h1 := Nat.mul_le_mul_left (p^(k - 1)) (rho_prime_le hp hcop_p)
      have h2' : p^(k - 1)*(5*p)=5*p^k := by
        rw [show p^k=p^(k - 1)*p by conv_lhs => rw [show k=(k - 1)+1 by omega,pow_succ]];ring
      exact_mod_cast h1.trans_eq h2'
    have hsqrt_pos : 0 < Real.sqrt ((p^k : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hp.pos k))
    have hinv_mul : (Real.sqrt ((p^k : ℕ) : ℝ))⁻¹*((p^k : ℕ) : ℝ)=Real.sqrt ((p^k : ℕ) : ℝ) := by
      field_simp [hsqrt_pos.ne'];exact (Real.sq_sqrt (Nat.cast_nonneg (p^k))).symm
    calc (Real.sqrt ((p^k : ℕ) : ℝ))⁻¹*((p^(k - 1)*rho p N : ℕ) : ℝ)
        ≤ (Real.sqrt ((p^k : ℕ) : ℝ))⁻¹*(5*((p^k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrho (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _=5*Real.sqrt ((p^k : ℕ) : ℝ) := by rw [← mul_assoc,mul_comm _ (5 : ℝ),mul_assoc,hinv_mul]
      _ ≤ max C1 24*Real.sqrt ((p^k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · set r := k - m;have hr1 : 1 ≤ r := by omega
    set h' : ℤ × ℤ := (h.1 / (g0 : ℤ),h.2 / (g0 : ℤ))
    have hh1 : h.1=((p^m : ℕ) : ℤ)*h'.1 := by dsimp only [h'];rw [hg0_eq,Int.mul_ediv_cancel' hpm_dvd1]
    have hh2 : h.2=((p^m : ℕ) : ℤ)*h'.2 := by dsimp only [h'];rw [hg0_eq,Int.mul_ediv_cancel' hpm_dvd2]
    have hprim' : ¬ ((p : ℤ)∣h'.1∧(p : ℤ)∣h'.2) := by
      rintro ⟨hd1,hd2⟩
      have hdg0 : p^(m+1)∣g0 := Nat.dvd_gcd (pow_dvd_pow p (by omega)) (Nat.dvd_gcd
        (by rw [pow_succ,← Int.natCast_dvd];push_cast;rw [hh1];exact mul_dvd_mul_left _ hd1)
        (by rw [pow_succ,← Int.natCast_dvd];push_cast;rw [hh2];exact mul_dvd_mul_left _ hd2))
      rw [hg0_eq] at hdg0;have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdg0;omega
    have hdiv_eq : p^k / g0=p^r := by
      rw [hg0_eq,show p^k=p^r*p^m by rw [← pow_add,show r+m=k by omega]]
      exact Nat.mul_div_cancel _ (pow_pos hp.pos m)
    have hKd_red : ‖Kd (p^k) N h‖=Real.sqrt (g0 : ℝ)*‖Kd (p^r) N h'‖ := by
      have hPsi_red : Psi (p^k) N h=((p^m : ℕ) : ℂ)*Psi (p^r) N h' := by
        rw [show p^k=p^r*p^m by rw [← pow_add,show r+m=k by omega],show h=(((p^m : ℕ) : ℤ)*h'.1,((p^m : ℕ) : ℤ)*h'.2) from Prod.ext hh1 hh2]
        exact Psi_mul_prime_pow_of_dvd m h' hp (Nat.one_le_pow r p hp.pos) (dvd_pow_self p (by omega)) hpN2
      rw [norm_Kd,norm_Kd,hPsi_red,norm_mul,Complex.norm_natCast,hg0_eq,show p^k=p^r*p^m by rw [← pow_add,show r+m=k by omega],Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_inv]
      have hsm_pos : 0 < Real.sqrt ((p^m : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hp.pos m))
      have hinv_m : (Real.sqrt ((p^m : ℕ) : ℝ))⁻¹*((p^m : ℕ) : ℝ)=Real.sqrt ((p^m : ℕ) : ℝ) := by
        field_simp [hsm_pos.ne'];exact (Real.sq_sqrt (Nat.cast_nonneg (p^m))).symm
      calc (Real.sqrt ((p^r : ℕ) : ℝ))⁻¹*(Real.sqrt ((p^m : ℕ) : ℝ))⁻¹*(((p^m : ℕ) : ℝ)*‖Psi (p^r) N h'‖)
         =((Real.sqrt ((p^m : ℕ) : ℝ))⁻¹*((p^m : ℕ) : ℝ))*((Real.sqrt ((p^r : ℕ) : ℝ))⁻¹*‖Psi (p^r) N h'‖) := by ring
        _=Real.sqrt ((p^m : ℕ) : ℝ)*((Real.sqrt ((p^r : ℕ) : ℝ))⁻¹*‖Psi (p^r) N h'‖) := by rw [hinv_m]
    rw [hKd_red]
    have hKd_prim : ‖Kd (p^r) N h'‖ ≤ max C1 24*(g2 : ℝ)^((1 : ℝ) / 4) := by
      have hg2_eq : g2=(p^r).gcd (B2 h'.1 h'.2).natAbs := by dsimp only [g2];rw [hdiv_eq]
      rw [hg2_eq]
      by_cases hr_one : r=1
      · rw [hr_one,pow_one]
        have hg2_ge1 : (1 : ℝ) ≤ ((p.gcd (B2 h'.1 h'.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) :=
          Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_left _ hp.pos) (by norm_num)
        have h1 := (hC1 p N h' hp hcop_p hprim').trans (le_max_left C1 24)
        nlinarith
      · rw [norm_Kd]
        have hr2 : 2 ≤ r := by omega
        have hPsi_b := Psi_prime_pow_primitive_bound hp hr2 hcop_p hprim'
        have hsr_pos : 0 < Real.sqrt ((p^r : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hp.pos r))
        calc (Real.sqrt ((p^r : ℕ) : ℝ))⁻¹*‖Psi (p^r) N h'‖
            ≤ (Real.sqrt ((p^r : ℕ) : ℝ))⁻¹*(24*Real.sqrt ((p^r : ℕ) : ℝ)*(((p^r).gcd (B2 h'.1 h'.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hPsi_b (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _=24*(((p^r).gcd (B2 h'.1 h'.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) := by field_simp [hsr_pos.ne']
          _ ≤ max C1 24*(((p^r).gcd (B2 h'.1 h'.2).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hC0_24 (by positivity)
    calc Real.sqrt (g0 : ℝ)*‖Kd (p^r) N h'‖
        ≤ Real.sqrt (g0 : ℝ)*(max C1 24*(g2 : ℝ)^((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hKd_prim (Real.sqrt_nonneg _)
      _=max C1 24*Real.sqrt (g0 : ℝ)*(g2 : ℝ)^((1 : ℝ) / 4) := by ring

private lemma card_divisors_mul_coprime {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hcop : Nat.Coprime d1 d2) :
    (d1*d2).divisors.card=d1.divisors.card*d2.divisors.card := by
  rw [← card_product];symm
  refine card_bij (fun ab _ => ab.1*ab.2) ?_ ?_ ?_
  · intro ab hab;simp only [mem_product,Nat.mem_divisors] at hab
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hab.1.1 hab.2.1,Nat.mul_ne_zero (by omega) (by omega)⟩
  · intro a ha b hb heq;simp only [mem_product,Nat.mem_divisors] at ha hb
    have h1 : a.1∣b.1 := ((hcop.coprime_dvd_left ha.1.1).coprime_dvd_right hb.2.1).dvd_of_dvd_mul_right ⟨a.2,heq.symm⟩
    have h2 : b.1∣a.1 := ((hcop.coprime_dvd_left hb.1.1).coprime_dvd_right ha.2.1).dvd_of_dvd_mul_right ⟨b.2,heq⟩
    have hfst : a.1=b.1 := Nat.dvd_antisymm h1 h2
    have ha1_pos : 0 < a.1 := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
    rw [hfst] at heq;exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (hfst ▸ ha1_pos) heq)
  · intro c hc;obtain ⟨hcd,_⟩ := Nat.mem_divisors.mp hc
    refine ⟨(c.gcd d1,c.gcd d2),?_,?_⟩
    · simp only [mem_product,Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right _ _,by omega⟩,⟨Nat.gcd_dvd_right _ _,by omega⟩⟩
    · dsimp only;have hmul := hcop.gcd_mul c;rw [Nat.gcd_eq_left hcd] at hmul;exact hmul.symm

private lemma gcd_mul_coprime_left_cancel {a b c : ℕ} (hcop : Nat.Coprime a b) :
    a.gcd (b*c)=a.gcd c :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) b))

private lemma B2_mul_hom (c h1 h2 : ℤ) : B2 (c*h1) (c*h2)=c^4*B2 h1 h2 := by
  simp only [B2];ring

private lemma exists_bezout_coprime' {d1 d2 : ℕ} (hcop : Nat.Coprime d1 d2) :
    ∃ u1 u2 : ℤ,u1*(d2 : ℤ)+u2*(d1 : ℤ)=1 := by
  refine ⟨Nat.gcdB d1 d2,Nat.gcdA d1 d2,?_⟩
  have h := Nat.gcd_eq_gcd_ab d1 d2;rw [hcop.gcd_eq_one] at h;push_cast at h;linarith

private lemma coprime_natAbs_of_bezout {d1 d2 : ℕ} {u1 u2 : ℤ}
    (hu : u1*(d2 : ℤ)+u2*(d1 : ℤ)=1) :
    Nat.Coprime d1 u1.natAbs∧Nat.Coprime d2 u2.natAbs := by
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one];by_contra hne
    have hg_one : ((d1.gcd u1.natAbs : ℕ) : ℤ)∣1 := by
      rw [← hu];exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    exact hne (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hg_one)))
  · rw [Nat.coprime_iff_gcd_eq_one];by_contra hne
    have hg_one : ((d2.gcd u2.natAbs : ℕ) : ℤ)∣1 := by
      rw [← hu];exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
    exact hne (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hg_one)))

theorem Kd_global_bound :
    ∃ K : ℕ,∀ (N d : ℕ) (h : ℤ × ℤ),1 ≤ N→1 ≤ d→Nat.Coprime d (Lbad N)→h ≠ (0,0)→let g0 : ℕ := d.gcd (h.1.natAbs.gcd h.2.natAbs)
      let g2 : ℕ := (d / g0).gcd (B2 (h.1 / (g0 : ℤ)) (h.2 / (g0 : ℤ))).natAbs
      ‖Kd d N h‖ ≤ ((d.divisors.card : ℝ)^K)*Real.sqrt (g0 : ℝ)*(g2 : ℝ)^((1 : ℝ) / 4) := by
  obtain ⟨C1,hC1_ge,hC1⟩ := Kd_prime_primitive_bound
  obtain ⟨K,hK_gt⟩ := exists_nat_gt (max C1 24)
  have hC0_le : max C1 24 ≤ (2 : ℝ)^K := by
    have : (K : ℝ) ≤ (2 : ℝ)^K := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    linarith
  refine ⟨K,?_⟩
  suffices hall : ∀ (d N : ℕ) (h : ℤ × ℤ),1 ≤ N→1 ≤ d→Nat.Coprime d (Lbad N)→let g0 : ℕ := d.gcd (h.1.natAbs.gcd h.2.natAbs)
      let g2 : ℕ := (d / g0).gcd (B2 (h.1 / (g0 : ℤ)) (h.2 / (g0 : ℤ))).natAbs
      ‖Kd d N h‖ ≤ ((d.divisors.card : ℝ)^K)*Real.sqrt (g0 : ℝ)*(g2 : ℝ)^((1 : ℝ) / 4) from
    fun N d h hN hd hcop _ => hall d N h hN hd hcop
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro N h hN hd hcop
    by_cases hd1 : d=1
    · subst hd1
      simp only [Kd,Psi_one,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,inv_one,norm_one,Nat.gcd_one_left,Nat.div_one,Nat.divisors_one,card_singleton,one_pow,Real.one_rpow,mul_one,le_refl]
    · set p := d.minFac;have hp : p.Prime := Nat.minFac_prime hd1
      set k := d.factorization p;have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd d)
      obtain ⟨d2,hd_eq⟩ := Nat.ordProj_dvd d p
      have hd2_pos : 1 ≤ d2 := by
        rcases Nat.eq_zero_or_pos d2 with rfl | hpos
        · simp at hd_eq;omega
        · exact hpos
      have hpd2 : ¬ p∣d2 := fun ⟨q,hq⟩ => by
        have hpow : p^(k+1)∣d := by rw [hd_eq,hq,pow_succ];exact ⟨q,by ring⟩
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow;omega
      by_cases hd2_one : d2=1
      · have hd_pk : d=p^k := by rw [hd_eq,hd2_one,mul_one]
        have hcop_pk : Nat.Coprime (p^k) (Lbad N) := by rwa [← hd_pk]
        have hcard_ge2 : (2 : ℝ) ≤ ((p^k).divisors.card : ℝ) := by
          have hsub : ({1,p^k} : Finset ℕ) ⊆ (p^k).divisors := fun x hx => by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Nat.mem_divisors.mpr ⟨one_dvd _,pow_ne_zero k hp.ne_zero⟩
            · exact Nat.mem_divisors.mpr ⟨dvd_refl _,pow_ne_zero k hp.ne_zero⟩
          have hne : (1 : ℕ) ≠ p^k := by
            have : 2 ≤ p^k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
            omega
          exact_mod_cast (by have := card_le_card hsub;rwa [card_pair hne] at this : 2 ≤ (p^k).divisors.card)
        have hpow_le := hC0_le.trans (pow_le_pow_left₀ (by norm_num) hcard_ge2 K)
        have hpp := Kd_prime_pow_bound_aux hC1_ge hC1 hp hk hcop_pk h
        dsimp only at hpp ⊢
        rw [hd_pk]
        exact hpp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)) (by positivity))
      · set d1 := p^k
        have hd1_pos : 1 ≤ d1 := Nat.one_le_pow k p hp.pos
        have hd1_ge2 : 2 ≤ d1 := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have hd2_ge2 : 2 ≤ d2 := by omega
        have hd1_lt : d1 < d := by rw [hd_eq];nlinarith
        have hd2_lt : d2 < d := by rw [hd_eq];nlinarith
        have hcop12 : Nat.Coprime d1 d2 := (hp.coprime_iff_not_dvd.mpr hpd2).pow_left k
        obtain ⟨u1,u2,hu⟩ := exists_bezout_coprime' hcop12
        obtain ⟨hcu1,hcu2⟩ := coprime_natAbs_of_bezout hu
        set h1p : ℤ × ℤ := (u1*h.1,u1*h.2);set h2p : ℤ × ℤ := (u2*h.1,u2*h.2)
        have hKd_mul := Kd_mul_coprime d1 d2 N h u1 u2 hd1_pos hd2_pos hcop12 hu;rw [← hd_eq] at hKd_mul
        have hih1 := ih d1 hd1_lt N h1p hN hd1_pos (hcop.coprime_dvd_left ⟨d2,hd_eq⟩)
        have hih2 := ih d2 hd2_lt N h2p hN hd2_pos (hcop.coprime_dvd_left ⟨d1,by rw [hd_eq,mul_comm]⟩)
        dsimp only at hih1 hih2 ⊢
        set G := h.1.natAbs.gcd h.2.natAbs;set g0 := d.gcd G
        set g0_1 := d1.gcd (h1p.1.natAbs.gcd h1p.2.natAbs);set g0_2 := d2.gcd (h2p.1.natAbs.gcd h2p.2.natAbs)
        have hg0_1_eq : g0_1=d1.gcd G := by
          dsimp only [g0_1,h1p,G];rw [Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left];exact gcd_mul_coprime_left_cancel hcu1
        have hg0_2_eq : g0_2=d2.gcd G := by
          dsimp only [g0_2,h2p,G];rw [Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left];exact gcd_mul_coprime_left_cancel hcu2
        have hg0_mul : g0=g0_1*g0_2 := by
          dsimp only [g0];rw [hg0_1_eq,hg0_2_eq,hd_eq,Nat.gcd_comm (d1*d2),hcop12.gcd_mul,Nat.gcd_comm G d1,Nat.gcd_comm G d2]
        have hg0_1_dvd : g0_1∣d1 := Nat.gcd_dvd_left _ _
        have hg0_2_dvd : g0_2∣d2 := Nat.gcd_dvd_left _ _
        have hg0_1_pos : 0 < g0_1 := Nat.gcd_pos_of_pos_left _ (by omega)
        have hg0_2_pos : 0 < g0_2 := Nat.gcd_pos_of_pos_left _ (by omega)
        have hq_mul : d / g0=(d1 / g0_1)*(d2 / g0_2) := by
          obtain ⟨q1,hq1⟩ := hg0_1_dvd;obtain ⟨q2,hq2⟩ := hg0_2_dvd
          rw [hq1,hq2,Nat.mul_div_cancel_left _ hg0_1_pos,Nat.mul_div_cancel_left _ hg0_2_pos,hd_eq,hg0_mul,hq1,hq2,show g0_1*q1*(g0_2*q2)=(g0_1*g0_2)*(q1*q2) by ring]
          exact Nat.mul_div_cancel_left _ (Nat.mul_pos hg0_1_pos hg0_2_pos)
        have hcop_q12 := (hcop12.coprime_dvd_left (Nat.div_dvd_of_dvd hg0_1_dvd)).coprime_dvd_right (Nat.div_dvd_of_dvd hg0_2_dvd)
        have hq_rel : ∀ (x : ℤ) (hx : (g0 : ℤ)∣x) (u : ℤ) (a b : ℕ) (hab : g0=a*b) (ha : 0 < a)
            (hax : (a : ℤ)∣u*x),(u*x) / (a : ℤ)=(u*(b : ℤ))*(x / (g0 : ℤ)) := by
          intro x hx u a b hab ha hax
          apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr ha.ne')
          rw [Int.mul_ediv_cancel' hax]
          have hmul := Int.mul_ediv_cancel' hx;rw [hab] at hmul ⊢;push_cast at hmul ⊢;linear_combination u*hmul.symm
        have hg0_h1 : (g0 : ℤ)∣h.1 := Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have hg0_h2 : (g0 : ℤ)∣h.2 := Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        have hq1a := hq_rel h.1 hg0_h1 u1 g0_1 g0_2 hg0_mul hg0_1_pos
          (Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        have hq1b := hq_rel h.2 hg0_h2 u1 g0_1 g0_2 hg0_mul hg0_1_pos
          (Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        have hq2a := hq_rel h.1 hg0_h1 u2 g0_2 g0_1 (by rw [hg0_mul,mul_comm]) hg0_2_pos
          (Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        have hq2b := hq_rel h.2 hg0_h2 u2 g0_2 g0_1 (by rw [hg0_mul,mul_comm]) hg0_2_pos
          (Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        set B0 := (B2 (h.1 / (g0 : ℤ)) (h.2 / (g0 : ℤ))).natAbs
        have hg2_1_eq : (d1 / g0_1).gcd (B2 (h1p.1 / (g0_1 : ℤ)) (h1p.2 / (g0_1 : ℤ))).natAbs=(d1 / g0_1).gcd B0 := by
          dsimp only [h1p];rw [hq1a,hq1b,B2_mul_hom,Int.natAbs_mul,Int.natAbs_pow]
          exact gcd_mul_coprime_left_cancel (Nat.Coprime.pow_right 4 (by
            rw [Int.natAbs_mul,Int.natAbs_natCast]
            exact (hcu1.coprime_dvd_left (Nat.div_dvd_of_dvd hg0_1_dvd)).mul_right
              ((hcop12.coprime_dvd_left (Nat.div_dvd_of_dvd hg0_1_dvd)).coprime_dvd_right hg0_2_dvd)))
        have hg2_2_eq : (d2 / g0_2).gcd (B2 (h2p.1 / (g0_2 : ℤ)) (h2p.2 / (g0_2 : ℤ))).natAbs=(d2 / g0_2).gcd B0 := by
          dsimp only [h2p];rw [hq2a,hq2b,B2_mul_hom,Int.natAbs_mul,Int.natAbs_pow]
          exact gcd_mul_coprime_left_cancel (Nat.Coprime.pow_right 4 (by
            rw [Int.natAbs_mul,Int.natAbs_natCast]
            exact (hcu2.coprime_dvd_left (Nat.div_dvd_of_dvd hg0_2_dvd)).mul_right
              ((hcop12.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hg0_2_dvd)).coprime_dvd_right hg0_1_dvd)))
        have hg2_mul : (d / g0).gcd B0=(d1 / g0_1).gcd (B2 (h1p.1 / (g0_1 : ℤ)) (h1p.2 / (g0_1 : ℤ))).natAbs*(d2 / g0_2).gcd (B2 (h2p.1 / (g0_2 : ℤ)) (h2p.2 / (g0_2 : ℤ))).natAbs := by
          rw [hg2_1_eq,hg2_2_eq,hq_mul,Nat.gcd_comm ((d1 / g0_1)*(d2 / g0_2)),hcop_q12.gcd_mul,Nat.gcd_comm B0,Nat.gcd_comm B0]
        have hdiv_mul : d.divisors.card=d1.divisors.card*d2.divisors.card :=
          hd_eq ▸ card_divisors_mul_coprime hd1_pos hd2_pos hcop12
        rw [hKd_mul,norm_mul]
        calc ‖Kd d1 N h1p‖*‖Kd d2 N h2p‖
            ≤ (((d1.divisors.card : ℝ)^K)*Real.sqrt (g0_1 : ℝ)*(((d1 / g0_1).gcd (B2 (h1p.1 / (g0_1 : ℤ)) (h1p.2 / (g0_1 : ℤ))).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4))*(((d2.divisors.card : ℝ)^K)*Real.sqrt (g0_2 : ℝ)*(((d2 / g0_2).gcd (B2 (h2p.1 / (g0_2 : ℤ)) (h2p.2 / (g0_2 : ℤ))).natAbs : ℕ) : ℝ)^((1 : ℝ) / 4)) :=
              mul_le_mul hih1 hih2 (norm_nonneg _)
                (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          _=(((d1.divisors.card : ℝ)*(d2.divisors.card : ℝ))^K)*(Real.sqrt (g0_1 : ℝ)*Real.sqrt (g0_2 : ℝ))*((((d1 / g0_1).gcd (B2 (h1p.1 / (g0_1 : ℤ)) (h1p.2 / (g0_1 : ℤ))).natAbs : ℕ) : ℝ)*(((d2 / g0_2).gcd (B2 (h2p.1 / (g0_2 : ℤ)) (h2p.2 / (g0_2 : ℤ))).natAbs : ℕ) : ℝ))^((1 : ℝ) / 4) := by
              rw [mul_pow,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)];ring
          _=((d.divisors.card : ℝ)^K)*Real.sqrt (g0 : ℝ)*(((d / g0).gcd B0 : ℕ) : ℝ)^((1 : ℝ) / 4) := by
              rw [hdiv_mul,hg2_mul,hg0_mul];push_cast;rw [Real.sqrt_mul (Nat.cast_nonneg _)]

end

end SunHessianInflection
