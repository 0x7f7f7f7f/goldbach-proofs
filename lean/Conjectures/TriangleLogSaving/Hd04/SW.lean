import Conjectures.TriangleLogSaving.Hd04.SWAlign
import Conjectures.TriangleLogSaving.Hd04.SWPick

open Filter

namespace HD04.SW

private theorem real_lower {a b : ℤ} (h : a*b ≠ 0) :
    1 ≤ |(a:ℝ)*(b:ℝ)| := by
  have h1 : (1 : ℤ) ≤ |a*b| := by
    have h2 := abs_pos.mpr h
    omega
  rw [← Int.cast_mul, ← Int.cast_abs]
  exact_mod_cast h1

theorem scale (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ A : ℕ, ∀ B : ℕ, ∃ L : ℕ, ∀ n d C D t t' s s' : ℕ,
      1 ≤ n → A*n ≤ d^16 → d^16 ≤ B*n → 0 < C → 0 < D →
      d < 2*t → t < t' → t' ≤ d → d < 2*s → s < s' → s' ≤ d →
      ε*(d:ℝ) ≤ (t':ℝ)-t → ε*(d:ℝ) ≤ (s':ℝ)-s →
      (∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ C ∧ ¬p ∣ D) →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ L ∧
        1 ≤ |(f (ℓ*n) (ℓ*C) t - f (ℓ*n) (ℓ*C) t') *
            (f (ℓ*n) (ℓ*D) s - f (ℓ*n) (ℓ*D) s')| := by
  filter_upwards [windows_eventually ε he, eventually_ge_atTop (5 : ℕ)] with R hw hR
  obtain ⟨A,hA⟩ := adjust_exists hR
  refine ⟨A,fun B => ?_⟩
  obtain ⟨L,hL⟩ := hA B
  refine ⟨L,?_⟩
  intro n d C D t t' s s' hn hdn hnd hC hD ht htt ht' hs hss hs' et es hf
  obtain ⟨b,hb,hu,ut,ut',us,us'⟩ := grid hR ht htt hs hss
  obtain ⟨p,_,hp,_,_⟩ := hw b d t t' hb hu ht htt ht' et
  obtain ⟨q₁,q₂,hq₁,hq₂,hne⟩ := hw b d s s' hb hu hs hss hs' es
  obtain ⟨q,hq,hpq⟩ : ∃ q, Window R b d s s' q ∧ p ≠ q := by
    by_cases e : p = q₁
    · exact ⟨q₂,hq₂,fun h => hne (e.symm.trans h)⟩
    · exact ⟨q₁,hq₁,e⟩
  obtain ⟨r,hr,hur,hgap⟩ := pick hC hD ht htt hs hss hp hq hpq hf
  obtain ⟨m,hm,hm',hml,ha⟩ := hL b d n hb hu hn hdn hnd r hr hur
  refine ⟨m*r,Nat.mul_pos hm.pos hr,hml,?_⟩
  rw [f_corrected hu hr hC ht hm hm' ha ut,
    f_corrected hu hr hC (show d < 2*t' by omega) hm hm' ha ut',
    f_corrected hu hr hD hs hm hm' ha us,
    f_corrected hu hr hD (show d < 2*s' by omega) hm hm' ha us',
    ← Int.cast_sub, ← Int.cast_sub]
  exact real_lower hgap

end HD04.SW
