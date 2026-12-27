import Conjectures.TriangleLogSaving.Rv03.CoupleLaw

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Finset
open scoped Classical

variable {K p q n j : ℕ}

lemma reconstruct (q : ℕ) (hn : 0 < n) : smooth q n * rough q n = n :=
  Nat.mul_div_cancel' (s_dvd q hn)

lemma prime_break (hp : p.Prime) : P p = insert p (P (p-1)) := by
  ext j
  rw [PrimeRows.mem,mem_insert,PrimeRows.mem]
  have := hp.two_le
  constructor
  · rintro ⟨hj,hl⟩
    by_cases h : j = p
    · exact .inl h
    exact .inr ⟨hj,by omega⟩
  rintro (rfl|⟨hj,hl⟩)
  · exact ⟨hp,le_rfl⟩
  exact ⟨hj,by omega⟩

lemma prime_new (hp : p.Prime) : p ∉ P (p-1) := by
  rw [PrimeRows.mem]
  have := hp.two_le
  omega

lemma Switch.square_rough (h : Switch K p) (hn : n ∈ Icc 1 K) (hv : n.factorization p = 2) :
    rough p n = 1 ∧ rough (p-1) n = p^2 := by
  have ha : 0 < n := (mem_Icc.mp hn).1
  have hb : n ≤ K := (mem_Icc.mp hn).2
  have hm : smooth p n = p^2 * smooth (p-1) n := by
    rw [smooth,prime_break h.prime,prod_insert (prime_new h.prime),hv];rfl
  have he : rough (p-1) n = p^2 * rough p n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (s_ne (p-1) n))
    rw [reconstruct _ ha,←mul_assoc,mul_comm (smooth _ _),←hm,reconstruct _ ha]
  have ht : rough p n = 1 := by
    by_contra hd
    obtain ⟨r,hr,hdiv⟩ := Nat.exists_prime_and_dvd hd
    have hs : p ≤ rough p n := ((r_free p ha r hr hdiv).le).trans
      (Nat.le_of_dvd (r_pos _ ha) hdiv)
    apply h.high.not_ge
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ hs).trans (he ▸ (r_le (p-1) n).trans hb)
  exact ⟨ht,by rw [he,ht,mul_one]⟩

lemma Switch.flip_other (h : Switch K p) (x : X K) (hl : j ≤ K)
    (hj : j ≠ p) (hs : j ≠ p^2) : coord (flip p x) j = coord x j := by
  have h₁ : ix K j ≠ ix K p := fun e => hj (ix_inj hl h.le e)
  have h₂ : ix K j ≠ ix K (p^2) := fun e => hs (ix_inj hl h.low e)
  change x (Equiv.swap _ _ (ix K j)) = _
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂];rfl

lemma Switch.twice_other (h : Switch K p) (x : X K) (hl : j ≤ K)
    (hs : j ≠ p^2) : coord (twice p x) j = coord x j :=
  ite_eq_right (show ix K j ≠ ix K (p^2) from fun e => hs (ix_inj hl h.low e))

lemma Switch.less (h : Switch K p) : p < p^2 := by nlinarith [h.prime.two_le]

lemma Switch.agree (h : Switch K p) (hn : n ∈ Icc 1 K) (x y : X K)
    (hc : ∀ j ≤ K, j ≠ p → j ≠ p^2 → coord x j = coord y j)
    (he : n.factorization p = 0 ∨ coord x p = coord y p) :
    angle p x n = angle p y n := by
  have ha := r_free p (show 0 < n from (mem_Icc.mp hn).1)
  have hr : ¬p ∣ rough p n := fun hd => (lt_irrefl p) (ha _ h.prime hd)
  have hf := hc (rough p n) ((r_le _ _).trans (mem_Icc.mp hn).2)
    (fun e => hr (by rw [e])) (fun e => hr (by rw [e];exact dvd_pow_self _ (by decide)))
  rw [angle,angle,hf]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  by_cases hp : j = p
  · subst j
    rcases he with he|he <;> simp [he]
  have hl := (PrimeRows.mem.mp hj).2
  rw [hc _ (hl.trans h.le) hp (hl.trans_lt h.less).ne]

lemma Switch.swap_zero (h : Switch K p) (hn : n ∈ Icc 1 K)
    (hv : n.factorization p = 0) (x : X K) :
    angle p (flip p x) n = angle p x n :=
  h.agree hn _ _ (fun _ hl hj hs => h.flip_other x hl hj hs) (.inl hv)

lemma Switch.twice_fixed (h : Switch K p) (hn : n ∈ Icc 1 K) (x : X K) :
    angle p (twice p x) n = angle p x n :=
  h.agree hn _ _ (fun _ hl _ hs => h.twice_other x hl hs)
    (.inr (h.twice_other x h.le h.ne_sq))

lemma Switch.twice_square (h : Switch K p) (hn : n ∈ Icc 1 K)
    (hv : n.factorization p = 2) (x : X K) :
    ∃ m : ℤ, angle p (flip p x) n = angle (p-1) (twice p x) n + 2*Real.pi*m := by
  obtain ⟨hr,hq⟩ := h.square_rough hn hv
  have he : ∑ j ∈ P (p-1), (n.factorization j:ℝ)*coord (flip p x) j =
      ∑ j ∈ P (p-1), (n.factorization j:ℝ)*coord (twice p x) j := by
    refine sum_congr rfl fun j hj => ?_
    have hp := (PrimeRows.mem.mp hj).2
    have hl : j < p := by have := h.prime.pos;omega
    rw [h.flip_other x (hl.le.trans h.le) hl.ne (hl.trans h.less).ne,
      h.twice_other x (hl.le.trans h.le) (hl.trans h.less).ne]
  have ht : coord (flip p x) p = coord x (p^2) := by
    change x (Equiv.swap _ _ (ix K p)) = _
    rw [Equiv.swap_apply_left];rfl
  have hb : coord (twice p x) (p^2) = wrap (coord x (p^2)) := ite_eq_left rfl
  have hs : p^2 ≠ 1 := by have := h.prime.two_le;have := h.less;omega
  obtain ⟨m,hm⟩ := wrap_eq (coord x (p^2))
  refine ⟨m,?_⟩
  rw [angle,angle,hr,hq,ite_eq_left rfl,ite_eq_right hs,prime_break h.prime,
    sum_insert (prime_new h.prime),hv,ht,he,hb,Nat.cast_ofNat,hm]
  ring

lemma corner_diag (p : ℕ) (d : ℕ → ℝ) (x : X K) (i : Bool) :
    corner p d i i x = usual p d (if i then flip p x else x) := by
  funext n
  simp [corner]

lemma corner_trans (p : ℕ) (d : ℕ → ℝ) (x : X K) :
    corner p d true false x = corner p d false true (flip p x) := by
  funext n
  simp [corner,flip_twice]

theorem corner_mean {K p : ℕ} (h : Switch K p) (d : ℕ → ℝ)
    (O : (ℕ → ℝ) → ℝ)
    (ho : ∀ a b, (∀ n ∈ Finset.Icc 1 K, ∃ m : ℤ,
      a n = b n + 2*Real.pi*m) → O a = O b)
    (hi : ∀ a : Ph K, Valid d a → Integrable (fun x => O (a x)) (μ K)) (i j : Bool) :
    (∫ x, O (corner p d i j x) ∂μ K) =
      if i = j then (∫ x, O (usual p d x) ∂μ K) else (∫ x, O (mid p d x) ∂μ K) := by
  have hu := hi _ (valid_usual h.large h.low d)
  have hm := hi _ (valid_mid h d)
  have hf : (∫ x, O (corner p d false true x) ∂μ K) = ∫ x, O (mid p d x) ∂μ K := by
    refine Eq.trans ?_ (shift_mean (twice_mp K p) hm)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ho _ _ ?_)
    intro n hn
    by_cases hv : n.factorization p = 2
    · obtain ⟨m,he⟩ := h.twice_square hn hv x
      exact ⟨m,by simp [corner,mid,usual,hv,he];ring⟩
    exact ⟨0,by simp [corner,mid,usual,hv,h.twice_fixed hn x]⟩
  cases i <;> cases j
  · simp [corner_diag]
  · exact hf
  · simp only [corner_trans]
    exact (shift_mean (flip_mp K p) (hi _ (valid_corner h d false true))).trans hf
  · simp only [corner_diag,↓reduceIte]
    exact shift_mean (flip_mp K p) hu

end TriangleRv03
end
