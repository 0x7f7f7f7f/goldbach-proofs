import Conjectures.TriangleLogSaving.Hd04.SWPrimes
import Mathlib.Tactic.FieldSimp

open Filter

namespace HD04.SW

structure Window (R b d t t' p : ℕ) : Prop where
  prime : p.Prime
  low : R ≤ p
  high : p ≤ 4*R
  big : b < 20*p
  first : 20*(p*t) ≤ b*d
  last : b*d < 20*(p*t')

private theorem mk_window {R b d t t' p : ℕ}
    (hb : 24*R ≤ b) (hb' : b+1 ≤ 25*R)
    (ht : d < 2*t) (hu : t' ≤ d) (hp : p.Prime)
    (h1 : 20*(p*t) ≤ b*d) (h2 : b*d < 20*(p*t')) :
    Window R b d t t' p := by
  have hbig : b < 20*p := by
    by_contra! h
    have h' := Nat.mul_le_mul h hu
    rw [Nat.mul_assoc] at h'
    exact h2.not_ge h'
  have hsmall : 20*p ≤ 2*b := by
    have hl := Nat.mul_lt_mul_of_pos_left ht hp.pos
    by_contra! he
    have h' := Nat.mul_le_mul_right d he.le
    rw [Nat.mul_assoc, Nat.mul_assoc] at h'
    rw [show p*(2*t) = 2*(p*t) by ring] at hl
    omega
  exact ⟨hp,by omega,by omega,hbig,h1,h2⟩

def Windows (ε : ℝ) (R : ℕ) : Prop :=
  ∀ b d t t' : ℕ, 24*R ≤ b → b+1 ≤ 25*R →
    d < 2*t → t < t' → t' ≤ d → ε*(d:ℝ) ≤ (t':ℝ)-t →
      ∃ p q : ℕ, Window R b d t t' p ∧ Window R b d t t' q ∧ p ≠ q

theorem windows_eventually (ε : ℝ) (he : 0 < ε) : ∀ᶠ R : ℕ in atTop, Windows ε R := by
  obtain ⟨N,hN⟩ := two_primes ε he
  filter_upwards [eventually_ge_atTop N] with R hR
  intro b d t t' hb hb' ht hl hu hg
  have ht0' : 0 < (t':ℝ) := by exact_mod_cast (show 0 < t' by omega)
  let x := (b:ℝ)*d/(20*t')
  have hx : (R:ℝ) ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity : 0 < 20*(t':ℝ))]
    rw [show (R:ℝ)*(20*t') = (20*R:ℝ)*t' by ring]
    exact_mod_cast Nat.mul_le_mul (show 20*R ≤ b by omega) hu
  obtain ⟨p,q,hp,hq,hpx,hpq,hqx⟩ := hN x ((Nat.cast_le.mpr hR).trans hx)
  have hδ : (1+ε)*(t:ℝ) ≤ t' := by
    have htt : (t:ℝ) ≤ d := by exact_mod_cast (hl.le.trans hu)
    linarith [mul_le_mul_of_nonneg_left htt he.le]
  have h1 : 20*(q*t) ≤ b*d := by
    suffices h : (q:ℝ)*((1+ε)*t) ≤ ((b:ℝ)*d)/20*(1+ε) by
      have h' : ((q:ℝ)*t)*(1+ε) ≤ ((b:ℝ)*d)/20*(1+ε) := by
        rwa [show ((q:ℝ)*t)*(1+ε) = (q:ℝ)*((1+ε)*t) by ring]
      have h'' := le_of_mul_le_mul_right h' (by positivity : 0 < 1+ε)
      have : 20*((q:ℝ)*t) ≤ b*d := by linarith
      exact_mod_cast this
    calc
      _ ≤ (q:ℝ)*t' := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ ≤ (1+ε)*x*t' := mul_le_mul_of_nonneg_right hqx ht0'.le
      _ = _ := by unfold x; field_simp
  have h2 : b*d < 20*(p*t') := by
    have h := (div_lt_iff₀ (by positivity : 0 < 20*(t':ℝ))).mp hpx
    rw [show (p:ℝ)*(20*t') = 20*((p:ℝ)*t') by ring] at h
    exact_mod_cast h
  refine ⟨p,q,mk_window hb hb' ht hu hp ?_ h2,mk_window hb hb' ht hu hq h1 ?_,hpq.ne⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpq.le)).trans h1
  · exact h2.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpq.le))

end HD04.SW
