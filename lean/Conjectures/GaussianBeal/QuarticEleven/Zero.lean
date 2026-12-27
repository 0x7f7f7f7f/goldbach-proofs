import Conjectures.GaussianBeal.QuarticEleven.FiniteDefs

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticNineteen.Zero.

namespace GQ11.ZeroCase

structure Cert where
  z : G
  k : G
  rr : G
  ss : G
  kk : G
  u : G
  v : G
  x : G
  y : G
  tab : List (G × ℤ × ℤ)

def factors3 : List G :=
  [⟨1,0⟩, ⟨0,1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨3,0⟩, ⟨0,3⟩, ⟨-3,0⟩, ⟨0,-3⟩]

private theorem factors3_complete (t : G) (ht : t ∣ 3) : t ∈ factors3 := by
  obtain ⟨u, hu⟩ := ht
  have hn : t.norm * u.norm = 9 := by
    rw [← Zsqrtd.norm_mul, ← hu]
    decide
  have hnp := GaussianInt.norm_nonneg t
  have hup := GaussianInt.norm_nonneg u
  have hupos : 1 ≤ u.norm := by
    by_contra! h
    have : u.norm = 0 := by omega
    rw [this, mul_zero] at hn
    omega
  have hle : t.norm ≤ 9 := by nlinarith
  obtain ⟨a,b⟩ := t
  let v := u.norm
  have hv : (a*a - (-1)*b*b)*v = 9 := hn
  change a*a - (-1)*b*b ≤ 9 at hle
  have ha : -3 ≤ a := by nlinarith [sq_nonneg b]
  have hb : a ≤ 3 := by nlinarith [sq_nonneg b]
  have hc : -3 ≤ b := by nlinarith [sq_nonneg a]
  have hd : b ≤ 3 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;>
    first | decide | (norm_num at hv; done) | (norm_num at hv; omega)

def delta (c : G) (f : Form) (q : G) : G :=
  (3*f.d*q^2)^2 - 12*f.b*(f.e*q^4+c^5*q)

def row (c : G) (f : Form) (q : G) (n b : ℤ) : Bool :=
  let d := delta c f q
  decide (160000^2 < N q ∨
    (0 ≤ n ∧ n^2 < d.norm ∧ d.norm < (n+1)^2) ∨
    (0 ≤ n ∧ d.norm = n^2 ∧ 0 ≤ b ∧
      ((2*b^2 < n+d.re ∧ n+d.re < 2*(b+1)^2) ∨
       (2*b^2 < n-d.re ∧ n-d.re < 2*(b+1)^2))) ∨
    (f.b = 1 ∧ f.d = 0 ∧ f.e = c ∧
      ((c = ⟨0,3⟩ ∧ q = ⟨-3,0⟩) ∨ (c = ⟨3,0⟩ ∧ q = ⟨3,0⟩))))

def check (c : G) (f : Form) (w : Ray) (a : Cert) : Bool :=
  decide (a.z ≠ 0 ∧ a.k ≠ 0 ∧
    w.r = a.k*a.rr ∧ w.s = a.k*a.z*a.ss ∧ c^5 = a.k*a.z*a.kk ∧
    a.u*a.z + a.v*a.rr = 1 ∧ a.x*c^5 + a.y*w.s = 3*a.z) &&
    (decide (160000^2 < N a.z) ||
      ((factors3.all fun t => decide (t ∈ a.tab.map Prod.fst)) &&
       (a.tab.all fun e => row c f (a.z*e.1) e.2.1 e.2.2)))

private theorem no_gap (t n : ℤ) (hn : 0 ≤ n) (ha : n^2 < t^2)
    (hb : t^2 < (n+1)^2) : False := by
  by_cases h : 0 ≤ t
  · by_cases h' : t ≤ n
    · nlinarith
    · have : n+1 ≤ t := by omega
      nlinarith
  · by_cases h' : -t ≤ n
    · nlinarith
    · have : n+1 ≤ -t := by omega
      nlinarith

private theorem exceptional (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (ha : f.a = 0) (hb : f.b = 1) (hd : f.d = 0) (he : f.e = c)
    (hq : (c = ⟨0,3⟩ ∧ q = ⟨-3,0⟩) ∨ (c = ⟨3,0⟩ ∧ q = ⟨3,0⟩)) : False := by
  have hv := h.value
  rw [V,ha,hb,hd,he] at hv
  have sq : ∃ u : G, p^2 = (q*u)^2 := by
    rcases hq with ⟨hc,hq⟩|⟨hc,hq⟩
    · refine ⟨⟨1,1⟩, ?_⟩
      rw [hc,hq] at hv
      rw [hq]
      apply mul_left_cancel₀ (by decide : (3:G)*⟨-3,0⟩ ≠ 0)
      calc
        _ = -(⟨0,3⟩:G)^5 - ⟨0,3⟩*(⟨-3,0⟩:G)^3 := by linear_combination hv
        _ = _ := by decide
    · refine ⟨⟨0,2⟩, ?_⟩
      rw [hc,hq] at hv
      rw [hq]
      apply mul_left_cancel₀ (by decide : (3:G)*⟨3,0⟩ ≠ 0)
      calc
        _ = -(⟨3,0⟩:G)^5 - ⟨3,0⟩*(⟨3,0⟩:G)^3 := by linear_combination hv
        _ = _ := by decide
  obtain ⟨u,hu⟩ := sq
  have hdv : q ∣ p := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with hu | hu
    · exact ⟨u,hu⟩
    · exact ⟨-u,by rw [hu,mul_neg]⟩
  have hbad := Zsqrtd.norm_eq_one_iff.mpr (h.prim.symm.isUnit_of_dvd hdv)
  rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
  · rw [hq] at hbad
    exact (by decide : (⟨-3,0⟩ : G).norm.natAbs ≠ 1) hbad
  · rw [hq] at hbad
    exact (by decide : (⟨3,0⟩ : G).norm.natAbs ≠ 1) hbad

private theorem row_sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (ha : f.a = 0) (n b : ℤ) (ht : row c f q n b = true) : False := by
  let t := 6*f.b*p*q + 3*f.d*q^2
  have hd : delta c f q = t^2 := by
    have hv := h.value
    rw [V, ha] at hv
    dsimp only [delta, t]
    linear_combination (-12*f.b*q) * hv
  have hn : (delta c f q).norm = t.norm^2 := by
    rw [hd, pow_two, Zsqrtd.norm_mul, pow_two]
  have hnn := GaussianInt.norm_nonneg t
  dsimp only [row] at ht
  rcases of_decide_eq_true ht with hbig | ⟨hn₀, hl, hu⟩ | ⟨hn₀, heq, hb, hcoord⟩ |
      ⟨hB, hD, hE, hq⟩
  · exact (not_lt_of_ge h.small) hbig
  · rw [hn] at hl hu
    exact no_gap _ _ hn₀ hl hu
  · rw [hn] at heq
    have he : n = t.norm := by nlinarith
    rw [he, hd] at hcoord
    rcases hcoord with ⟨hl,hu⟩ | ⟨hl,hu⟩
    · have ht' : t.norm+(t^2).re = 2*t.re^2 := by
        rw [Zsqrtd.norm_def, pow_two t, Zsqrtd.re_mul]
        ring
      rw [ht'] at hl hu
      exact no_gap t.re b hb (by linarith) (by linarith)
    · have ht' : t.norm-(t^2).re = 2*t.im^2 := by
        rw [Zsqrtd.norm_def, pow_two t, Zsqrtd.re_mul]
        ring
      rw [ht'] at hl hu
      exact no_gap t.im b hb (by linarith) (by linarith)
  · exact exceptional c f p q h ha hB hD hE hq

theorem sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (ha : f.a = 0) (w : Ray) (hw : OnRay c p q w)
    (z : Cert) (hz : check c f w z = true) : False := by
  unfold check at hz
  obtain ⟨hcert,hrest⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨hz0,hk0,hr,hs,hk,hcop,hlin⟩ := of_decide_eq_true hcert
  have hqK : q ∣ c^5 := by
    refine ⟨-(3*f.b*p^2 + 3*f.d*p*q + f.e*q^2), ?_⟩
    calc
      c^5 = -V f p q := by rw [h.value, neg_neg]
      _ = _ := by rw [V, ha]; ring
  have hqs : q ∣ w.s := by
    apply h.prim.symm.dvd_of_dvd_mul_left
    have hd : q ∣ p*w.s - q*w.r := hqK.trans hw
    simpa only [sub_add_cancel] using dvd_add hd (dvd_mul_right q w.r)
  have hq3 : q ∣ 3*z.z := by
    rw [← hlin]
    exact dvd_add (hqK.mul_left _) (hqs.mul_left _)
  have hdK : z.k*z.z ∣ c^5 := ⟨z.kk,hk⟩
  have hds : z.k*z.z ∣ w.s := ⟨z.ss,hs⟩
  have hdr : z.k*z.z ∣ q*w.r := by
    have hd : z.k*z.z ∣ p*w.s - q*w.r := hdK.trans hw
    simpa only [sub_sub_cancel] using dvd_sub (hds.mul_left p) hd
  rw [hr, mul_left_comm q z.k z.rr] at hdr
  have hcr : IsCoprime z.z z.rr := ⟨z.u,z.v,hcop⟩
  obtain ⟨t,hqt⟩ := hcr.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hk0).mp hdr)
  rw [hqt, mul_comm (3 : G) z.z] at hq3
  have ht : t ∣ 3 := (mul_dvd_mul_iff_left hz0).mp hq3
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (by decide : (3 : G) ≠ 0) (zero_dvd_iff.mp ht)
  rcases Bool.or_eq_true_iff.mp hrest with hbig | htab
  · have hn : N z.z ≤ N q := by
      rw [hqt]
      exact GaussianInt.norm_le_norm_mul_left _ ht0
    exact (not_lt_of_ge (hn.trans h.small)) (of_decide_eq_true hbig)
  · obtain ⟨hm,hrw⟩ := Bool.and_eq_true_iff.mp htab
    have hmem : t ∈ z.tab.map Prod.fst :=
      of_decide_eq_true (List.all_eq_true.mp hm t (factors3_complete t ht))
    obtain ⟨e,he,het⟩ := List.mem_map.mp hmem
    have hrow := List.all_eq_true.mp hrw e he
    rw [het, ← hqt] at hrow
    exact row_sound c f p q h ha _ _ hrow

end GQ11.ZeroCase
