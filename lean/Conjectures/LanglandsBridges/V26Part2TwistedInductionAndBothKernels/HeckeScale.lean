import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.HeckeOrder
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDiagDefs

/-! A dominant diagonal and its contribution to an induced character. -/
namespace LiuSplit.Hecke

open LiuInert.Inert (Scale)
open Matrix (diagonal diagonal_apply_eq)

variable {k H : Type} [NontriviallyNormedField k] [Group H]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n}
  {w w' : Equiv.Perm (Idx n)} {a b h h' t : H}

def power (d : Fin n → ℤ) : Idx n → ℤ := Sum.elim d (-d)

def scale (π : k) (d : Fin n → ℤ) (i : Idx n) := π ^ power d i

lemma scale_ne (s : Scale k q ord π) (d : Fin n → ℤ) (i : Idx n) :
    scale π d i ≠ 0 := zpow_ne_zero _ s.hp

lemma scale_norm (s : Scale k q ord π) (d : Fin n → ℤ) (i : Idx n) :
    ‖scale π d i‖ = (q:ℝ)^(-power d i) := by
  rw [scale, norm_zpow, s.hn _ s.hp, s.ho, zpow_neg_one, inv_zpow, zpow_neg]

lemma power_anti {d : Fin n → ℤ} (hd : Dominant d)
    (i j : Idx n) (h : pos i ≤ pos j) : power d j ≤ power d i := by
  rcases i with i | i <;> rcases j with j | j
  · exact hd.2 (show i ≤ j from h)
  · exact (neg_nonpos.mpr (hd.1 j)).trans (hd.1 i)
  · change 2*n - 1 - i.val ≤ j.val at h
    omega
  · change 2*n - 1 - i.val ≤ 2*n - 1 - j.val at h
    exact neg_le_neg (hd.2 (show j ≤ i by omega))

lemma scale_mono (s : Scale k q ord π) {d : Fin n → ℤ} (hd : Dominant d)
    (i j : Idx n) (h : pos i ≤ pos j) : ‖scale π d i‖ ≤ ‖scale π d j‖ := by
  rw [scale_norm s, scale_norm s, zpow_le_zpow_iff_right₀ s.ds.big]
  exact neg_le_neg (power_anti hd i j h)

lemma has_scale (s : Scale k q ord π) (hd : HasDiag g) (d : Fin n → ℤ) :
    ∃ t : H, g t = diagonal (scale π d) := by
  obtain ⟨t, ht⟩ := hd (fun i => π ^ d i) (fun i => zpow_ne_zero _ s.hp)
  refine ⟨t, ht.trans ?_⟩
  apply congrArg diagonal
  funext i
  cases i <;> simp [scale, power]

lemma match_order (s : Scale k q ord π) {d : Fin n → ℤ} {i : Idx n} {x : k}
    (h : ‖x‖ = ‖scale π d i‖) : ord x = power d i := by
  have hn := norm_pos_iff.mp (h.symm ▸ norm_pos_iff.mpr (scale_ne s d i) : 0 < ‖x‖)
  rw [s.hn x hn, scale_norm s] at h
  exact neg_injective ((zpow_right_inj₀ s.ds.pos s.ds.big.ne').mp h)

lemma positive_chi (s : Scale k q ord π) (α : Fin n → ℂ) {d : Fin n → ℤ}
    (hdiag : ∀ r, ‖g b r r‖ = ‖scale π d (w.symm r)‖) :
    ∃ c : ℝ, 0 < c ∧ chi g q ord α b = (c:ℂ) * spec α w d := by
  let C := fun i : Fin n => ((q:ℝ) ^ (n-1-i.val)) ^ (-power d (w.symm (e i)))
  refine ⟨∏ i, C i, Finset.prod_pos (fun i _ => zpow_pos (pow_pos s.ds.pos _) _), ?_⟩
  unfold chi spec
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [match_order s (hdiag _), div_zpow]
  unfold C
  rw [Complex.ofReal_zpow, Complex.ofReal_pow, Complex.ofReal_natCast, zpow_neg, div_eq_mul_inv,
    mul_comm]
  rfl

lemma eval_same (s : Scale k q ord π) (hg : model g) (hw : Signed w)
    (hh : TriFrame (g h) w) (hh' : TriFrame (g h') w)
    {α : Fin n → ℂ} {u : H → ℂ} (hu : PS g q ord α u) {d : Fin n → ℤ}
    (hdiag : ∀ r, ‖g (h'*h⁻¹) r r‖ = ‖scale π d (w.symm r)‖) :
    ∃ c : ℝ, 0 < c ∧ u h' = (c:ℂ) * spec α w d * u h := by
  obtain ⟨c, hc, he⟩ := positive_chi s α hdiag
  have hm := hu.1 (h'*h⁻¹) (TriFrame.related hg hw hh' hh) h
  rw [inv_mul_cancel_right, he] at hm
  exact ⟨c, hc, hm⟩

lemma eval_identity (s : Scale k q ord π) (hg : model g) (hw : Signed w)
    (hh : TriFrame (g h) w) {α : Fin n → ℂ} {u : H → ℂ} (hu : PS g q ord α u)
    {d : Fin n → ℤ} (ht : g t = diagonal (scale π d)) :
    ∃ c : ℝ, 0 < c ∧ u (h*t) = (c:ℂ) * spec α w d * u h := by
  have hf : TriFrame (g (h*t)) w := by
    intro i j hij
    rw [map_mul, ht, Matrix.mul_diagonal, hh _ _ hij, zero_mul]
  apply eval_same s hg hw hh hf hu
  intro r
  rw [diag_conjugate hg hw hh hf, inv_mul_cancel_left, ht, diagonal_apply_eq]

lemma eval_coset (s : Scale k q ord π) (hg : model g) (hel : Eliminates s g)
    (hw : Signed w) (hh : TriFrame (g h) w)
    {α : Fin n → ℂ} {u : H → ℂ} (hu : PS g q ord α u) (hf : IwFixed g u)
    (hz : ∀ w' h', Signed w' → TriFrame (g h') w' → Before w' w → u h' = 0)
    {d : Fin n → ℤ} (hd : Dominant d) (ht : g t = diagonal (scale π d)) (ha : Iw g a) :
    ∃ c : ℝ, 0 ≤ c ∧ u (h*(a*t)) = (c:ℂ) * spec α w d * u h := by
  obtain ⟨z, w', hz', hw', hh'⟩ := hel (std n) (h*(a*t))
  let h' := h*(a*t)*z
  have hb : Iw g z⁻¹ := (iw_eq_level s hg _).mpr ((level s g (std n)).inv_mem hz')
  have he : g a * diagonal (scale π d) = g (h⁻¹*h') * g z⁻¹ := by
    rw [← ht, ← map_mul, ← map_mul]
    congr 1
    unfold h'
    group
  have eu : u (h*(a*t)) = u h' :=
    (congrFun (hf z ((iw_eq_level s hg _).mpr hz')) (h*(a*t))).symm
  rw [eu]
  rcases frame_order s hg (scale_ne s d) (scale_mono s hd) ha hb hw hh hh' he with he' | ⟨rfl,hm⟩
  · exact ⟨0, le_rfl, by rw [hz w' h' hw' hh' he', Complex.ofReal_zero, zero_mul, zero_mul]⟩
  · obtain ⟨c, hc, e⟩ := eval_same s hg hw hh hh' hu hm
    exact ⟨c, hc.le, e⟩

end LiuSplit.Hecke
