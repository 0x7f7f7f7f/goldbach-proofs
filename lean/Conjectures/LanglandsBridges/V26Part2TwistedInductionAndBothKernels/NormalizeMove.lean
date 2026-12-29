import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.NormalizeDiag

/-! Mixed weighted inequalities compose under multiplication. A diagonal
translation centers all the weights in the interval from -1/2 to 1/2. -/

namespace LiuSplit.Normalize
noncomputable section
open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {a b : H}
  {x y z : Fin n → ℝ} {A B : Mat k n}

def Between (ord : k → ℤ) (x y : Fin n → ℝ) (A : Mat k n) : Prop :=
  ∀ i j, A i j ≠ 0 → 0 ≤ (ord (A i j) : ℝ) + wt x i - wt y j

def Move (g : H →* Mat k n) (ord : k → ℤ) (x y : Fin n → ℝ) : Prop :=
  ∃ a : H, Between ord x y (g a)

lemma Between.mul (h : Between ord x y A) (s : Scale k q ord π) (h' : Between ord y z B) :
    Between ord x z (A * B) := by
  intro i j hn
  obtain ⟨l, hi, hj, hl⟩ := ord_mul_entry s hn
  linarith only [h i l hi, h' l j hj, hl]

lemma Between.inv (h : Between ord x y (g a)) (hg : model g) :
    Between ord y x (g a⁻¹) := by
  intro i j hn
  rw [hg.inv_entry] at hn ⊢
  have hm := h _ _ hn
  rw [wt_opp, wt_opp] at hm
  linarith

lemma Between.conj (h : Between ord x y (g a)) (s : Scale k q ord π) (hg : model g)
    (hb : b ∈ level s g x) : a⁻¹*b*a ∈ level s g y := by
  have hm : Within ord y 0 (g (a⁻¹*b*a)) := by
    rw [map_mul, map_mul]
    exact ((h.inv hg).mul s (show Between ord x x (g b) from hb.1)).mul s h
  exact ⟨hm, hg.within_inv hm⟩

lemma Move.refl (s : Scale k q ord π) (g : H →* Mat k n) (x : Fin n → ℝ) :
    Move g ord x x := ⟨1, by rw [map_one]; exact within_one s x⟩

lemma Move.symm (h : Move g ord x y) (hg : model g) : Move g ord y x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a⁻¹, ha.inv hg⟩

lemma Move.trans (h : Move g ord x y) (s : Scale k q ord π) (h' : Move g ord y z) :
    Move g ord x z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a*b, by rw [map_mul]; exact ha.mul s hb⟩

lemma ord_power (s : Scale k q ord π) (m : ℤ) : ord (π ^ m) = m := by
  apply neg_injective
  apply (zpow_right_inj₀ s.ds.pos s.ds.big.ne').mp
  rw [← s.hn (π ^ m) (zpow_ne_zero _ s.hp), norm_zpow, s.hn π s.hp, s.ho, ← zpow_mul,
    neg_one_mul]

lemma center (s : Scale k q ord π) (hg : model g) (y : Fin n → ℝ) :
    ∃ x : Fin n → ℝ, (∀ i, |x i| ≤ 1/2) ∧ Move g ord x y := by
  let m := fun i => ⌊y i + 1/2⌋
  let x := fun i => y i - (m i : ℝ)
  let t := fun i => π ^ m i
  have ht (i) : t i ≠ 0 := zpow_ne_zero _ s.hp
  obtain ⟨a, ha⟩ := hasDiag hg t ht
  refine ⟨x, ?_, a, ?_⟩
  · intro i
    rw [abs_le]
    dsimp only [x, m]
    constructor <;> linarith [Int.floor_le (y i + 1/2), Int.lt_floor_add_one (y i + 1/2)]
  · rw [ha]
    intro i j hn
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      rcases i with i | i
      · change 0 ≤ (ord (π ^ m i) : ℝ) + x i - y i
        rw [ord_power s]
        unfold x
        linarith
      · change 0 ≤ (ord ((t i)⁻¹) : ℝ) + -x i - -y i
        rw [s.ord_inv (ht i), show ord (t i) = m i from ord_power s _, Int.cast_neg]
        unfold x
        linarith
    · exact (hn (Matrix.diagonal_apply_ne _ hij)).elim

end
end LiuSplit.Normalize
