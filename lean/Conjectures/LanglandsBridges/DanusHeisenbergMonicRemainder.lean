import Mathlib

open Polynomial

theorem Conjectures.LanglandsBridges.DanusHeisenbergMonicRemainder : (by
  classical
  exact
    ∀ (k : Type) [Field k] (q : Polynomial k) (m : ℕ) (x y z : Polynomial k),
      q.Monic → q.natDegree = m →
      ∃! p : Polynomial k × Polynomial k × Polynomial k,
        p.1.degree < m ∧ p.2.1.degree < m ∧ p.2.2.degree < 2*m ∧
        ∃ a b c : Polynomial k, p.1 = x + q*a ∧ p.2.1 = y + q*b ∧
          p.2.2 = z + q^2*c + x*(q*b)) := by
  intro k _ q m x y z hq hm
  have hd : q.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hq.ne_zero, hm]
  have hd2 : (q ^ 2).degree = 2 * (m : WithBot ℕ) := by
    rw [degree_pow, hd, two_smul, two_mul]
  let w := z + x * (q * (-(y /ₘ q)))
  refine ⟨(x %ₘ q, y %ₘ q, w %ₘ (q ^ 2)), ?_, ?_⟩
  · refine ⟨hd ▸ degree_modByMonic_lt x hq, hd ▸ degree_modByMonic_lt y hq,
      hd2 ▸ degree_modByMonic_lt w (hq.pow 2),
      -(x /ₘ q), -(y /ₘ q), -(w /ₘ (q ^ 2)), ?_, ?_, ?_⟩
    · simp [modByMonic_eq_sub_mul_div, sub_eq_add_neg]
    · simp [modByMonic_eq_sub_mul_div, sub_eq_add_neg]
    · change w %ₘ (q ^ 2) = _
      rw [modByMonic_eq_sub_mul_div]
      unfold w
      ring
  · rintro ⟨u,v,t⟩ ⟨hu,hv,ht,a,b,c,eu,ev,et⟩
    change u = _ at eu
    change v = _ at ev
    change t = _ at et
    obtain ⟨_,hx⟩ := div_modByMonic_unique (f := x) (-a) u hq
      ⟨by rw [eu]; ring, by rw [hd]; exact hu⟩
    obtain ⟨hb,hy⟩ := div_modByMonic_unique (f := y) (-b) v hq
      ⟨by rw [ev]; ring, by rw [hd]; exact hv⟩
    obtain ⟨_,hz⟩ := div_modByMonic_unique (f := w) (-c) t (hq.pow 2)
      ⟨by unfold w; rw [et, hb]; ring, by rw [hd2]; exact ht⟩
    exact Prod.ext hx.symm (Prod.ext hy.symm hz.symm)
