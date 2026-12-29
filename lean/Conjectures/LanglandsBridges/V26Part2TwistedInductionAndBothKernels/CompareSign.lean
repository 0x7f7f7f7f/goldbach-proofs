import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitCalc

/-! Recovering negative real entries from diagonal characters on the dominant cone. -/
noncomputable section

namespace LiuSplit

open scoped Classical

variable {n : ℕ}

/-- The negative real ray inside the complex numbers. -/
def Negative (z : ℂ) : Prop := ∃ t : ℝ, 0 < t ∧ z = -(t : ℂ)

def negCount (α : Fin n → ℂ) : ℕ := ∑ i, if Negative (α i) then 1 else 0

private lemma neg_inv {z : ℂ} (h : Negative z) : Negative z⁻¹ := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t⁻¹, inv_pos.mpr ht, by rw [inv_neg, Complex.ofReal_inv]⟩

lemma negative_inv (z : ℂ) : Negative z⁻¹ ↔ Negative z :=
  ⟨fun h => by simpa only [inv_inv] using neg_inv h, neg_inv⟩

lemma negative_scale {t : ℝ} (ht : 0 < t) (z : ℂ) : Negative ((t : ℂ) * z) ↔ Negative z := by
  constructor
  · rintro ⟨r, hr, h⟩
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    refine ⟨r/t, div_pos hr ht, ?_⟩
    apply mul_left_cancel₀ ht'
    rw [h, Complex.ofReal_div, mul_neg, mul_div_cancel₀ _ ht']
  · rintro ⟨r, hr, rfl⟩
    exact ⟨t*r, mul_pos ht hr, by rw [mul_neg, Complex.ofReal_mul]⟩

/-- Equality up to strictly positive real scalar factors. -/
def SameRay (x y : ℂ) : Prop := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (a : ℂ)*x = (b : ℂ)*y

lemma SameRay.negative {x y : ℂ} (h : SameRay x y) : Negative x ↔ Negative y := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  rw [← negative_scale ha x, ← negative_scale hb y, e]

private lemma cancelRay {x y u v : ℂ} (h : SameRay (x*u) (y*v)) (h' : SameRay u v)
    (hu : u ≠ 0) : SameRay x y := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,e'⟩ := h'
  refine ⟨a*d, b*c, mul_pos ha hd, mul_pos hb hc, ?_⟩
  apply mul_right_cancel₀ hu
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = (d : ℂ) * ((a : ℂ) * (x*u)) := by ring
    _ = (d : ℂ) * ((b : ℂ) * (y*v)) := by rw [e]
    _ = (b : ℂ) * y * ((d : ℂ)*v) := by ring
    _ = _ := by rw [← e']; ring

private def entry (α : Fin n → ℂ) : Idx n → ℂ :=
  Sum.elim α (fun i => (α i)⁻¹)

private lemma entry_opp (α : Fin n → ℂ) (i : Idx n) :
    entry α (opp i) = (entry α i)⁻¹ := by
  cases i <;> simp [entry, opp, e, f]

private lemma count_signed (α : Fin n → ℂ) {w : Equiv.Perm (Idx n)} (hw : Signed w) :
    (∑ i, if Negative (entry α (w (e i))) then 1 else 0) = negCount α := by
  let c := fun i => if Negative (entry α i) then (1 : ℕ) else 0
  have he := Equiv.sum_comp w c
  have e₁ (i : Fin n) : c (w (Sum.inr i)) = c (w (Sum.inl i)) := by
    change c (w (opp (e i))) = c (w (e i))
    simp only [c, hw (e i), entry_opp, negative_inv]
  have e₂ (i : Fin n) : c (Sum.inr i) = c (Sum.inl i) := by
    change c (opp (e i)) = c (e i)
    simp only [c, entry_opp, negative_inv]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at he
  simp only [e₁, e₂] at he
  change (∑ i, c (w (Sum.inl i))) = ∑ i, c (Sum.inl i)
  omega

private def stair (n m : ℕ) (i : Fin n) : ℤ := if i.val < m then 1 else 0

private lemma stair_dom (n m : ℕ) : Dominant (stair n m) := by
  constructor
  · intro i
    unfold stair
    split <;> omega
  · intro i j h
    unfold stair
    split_ifs <;> omega

private def spike (j i : Fin n) : ℤ := if i = j then 1 else 0

private lemma stair_next (j : Fin n) :
    stair n (j.val + 1) = spike j + stair n j.val := by
  funext i
  simp only [Pi.add_apply, stair, spike, Fin.ext_iff]
  split_ifs <;> omega

private lemma spike_val (j : Fin n) (i : Idx n) :
    Sum.elim (spike j) (-spike j) i = if i = e j then 1 else if i = f j then -1 else 0 := by
  cases i <;> simp [e, f, spike, apply_ite Neg.neg]

private lemma spec_spike (α : Fin n → ℂ) {w : Equiv.Perm (Idx n)}
    (hw : Signed w) (j : Fin n) : spec α w (spike j) = entry α (w (e j)) := by
  have hf : w (f j) = opp (w (e j)) := hw (e j)
  simp only [spec, spike_val, Equiv.symm_apply_eq, hf]
  cases w (e j) <;> simp [entry, opp, e, f]

private lemma spec_add (α : Fin n → ℂ) (ha : ∀ i, α i ≠ 0) (w : Equiv.Perm (Idx n))
    (d t : Fin n → ℤ) : spec α w (d+t) = spec α w d * spec α w t := by
  unfold spec
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_add₀ (ha i)]
  cases w.symm (e i) <;> simp [add_comm]

private lemma spec_ne (α : Fin n → ℂ) (ha : ∀ i, α i ≠ 0) (w : Equiv.Perm (Idx n))
    (d : Fin n → ℤ) : spec α w d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (ha i))

theorem negCount_of_spec {α β : Fin n → ℂ} (ha : ∀ i, α i ≠ 0) (hb : ∀ i, β i ≠ 0)
    {w w' : Equiv.Perm (Idx n)} (hw : Signed w) (hw' : Signed w')
    (h : ∀ d, Dominant d → SameRay (spec α w d) (spec β w' d)) :
    negCount α = negCount β := by
  rw [← count_signed α hw, ← count_signed β hw']
  refine Finset.sum_congr rfl ?_
  intro i _
  have hh := h _ (stair_dom n (i.val + 1))
  rw [stair_next i, spec_add α ha, spec_add β hb, spec_spike α hw, spec_spike β hw'] at hh
  have he := (cancelRay hh (h _ (stair_dom n i.val)) (spec_ne α ha w _)).negative
  simp only [he]

theorem negCount_ends {α β : Fin n → ℂ} (hn : 2 ≤ n)
    (hmatch : ∀ i : Fin (n-1), α ⟨i.val, by omega⟩ = β ⟨i.val, by omega⟩)
    (hla : α ⟨n-1, by omega⟩ = 1) (hlb : β ⟨n-1, by omega⟩ = -1) :
    negCount α ≠ negCount β := by
  have hpos : ¬ Negative 1 := by
    rintro ⟨t, ht, h⟩
    have e := congrArg Complex.re h
    simp at e
    linarith
  have hneg : Negative (-1) := ⟨1, one_pos, by simp⟩
  cases n with
  | zero => omega
  | succ m =>
    have e (i : Fin m) : α i.castSucc = β i.castSucc := hmatch i
    change α (Fin.last m) = 1 at hla
    change β (Fin.last m) = -1 at hlb
    simp only [negCount, Fin.sum_univ_castSucc, e, hla, hlb, ite_eq_left hneg,
      ite_eq_right hpos, add_zero]
    omega

end LiuSplit
