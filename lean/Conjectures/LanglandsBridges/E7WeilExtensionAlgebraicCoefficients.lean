import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.DenseEmbedding

/- 刘济豪，liuxiv:2612.0205v1，定理 22.13 与 23.1，第 1010、1014 页。两条定理共用的连续延拓结论。 -/

-- 用三重指标归纳检验李括号与绝对值分次相容。
section
namespace WE

theorem bracket_norm {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) k) (br : Fin n → Fin n → Fin n → k)
    (htri : ∀ i j, (j < i ∨ ‖F i i‖ ≠ ‖F j j‖) → F i j = 0)
    (hbr : ∀ i j l, (∑ t, br i j t * F l t) = ∑ a, ∑ b, F a i * F b j * br a b l) :
    ∀ i j l, br i j l ≠ 0 → ‖F i i‖ * ‖F j j‖ = ‖F l l‖ := by
  have support (i j : Fin n) (h : F i j ≠ 0) : i ≤ j ∧ ‖F i i‖ = ‖F j j‖ :=
    ⟨le_of_not_gt (fun hlt => h (htri i j (.inl hlt))),
      by_contra fun hne => h (htri i j (.inr hne))⟩
  suffices H : ∀ d : ℕ, ∀ i j l : Fin n, i.val + j.val + (n - l.val) = d →
      br i j l ≠ 0 → ‖F i i‖ * ‖F j j‖ = ‖F l l‖ from fun i j l => H _ i j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j l hd hne
    by_contra hbad
    have left : ∑ t, br i j t * F l t = br i j l * F l l := by
      apply Finset.sum_eq_single_of_mem l (Finset.mem_univ l)
      intro t _ htl
      by_cases ht : F l t = 0
      · rw [ht, mul_zero]
      obtain ⟨hlt,he⟩ := support l t ht
      have hz : br i j t = 0 := by
        by_contra h
        apply hbad
        rw [he]
        exact ih (i.val + j.val + (n - t.val)) (by omega) i j t rfl h
      rw [hz, zero_mul]
    have off (a b : Fin n) (hab : a ≠ i ∨ b ≠ j) : F a i * F b j * br a b l = 0 := by
      by_cases ha : F a i = 0
      · rw [ha, zero_mul, zero_mul]
      by_cases hb : F b j = 0
      · rw [hb, mul_zero, zero_mul]
      obtain ⟨hai,hae⟩ := support a i ha
      obtain ⟨hbj,hbe⟩ := support b j hb
      have hz : br a b l = 0 := by
        by_contra h
        apply hbad
        rw [← hae, ← hbe]
        exact ih (a.val + b.val + (n - l.val)) (by omega) a b l rfl h
      rw [hz, mul_zero]
    have right : (∑ a, ∑ b, F a i * F b j * br a b l) = F i i * F j j * br i j l := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
          (fun b _ hb => off i b (.inr hb))
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => off a b (.inl ha)
    have he := hbr i j l
    rw [left, right, mul_comm (br i j l)] at he
    exact hbad (by rw [← norm_mul, mul_right_cancel₀ hne he])

end WE
end

-- 清除有理权重分母，非零权重会产生无穷多个不同比例变换。
section
namespace WE

theorem weights_zero {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (w : Fin n → ℚ) (br : Fin n → Fin n → Fin n → k)
    (hbr : ∀ i j l, br i j l ≠ 0 → w i + w j = w l)
    (hfin : Set.Finite {u : Fin n → k | (∀ i, u i ≠ 0) ∧
      (∀ i j l, br i j l ≠ 0 → u i * u j = u l) ∧ ∀ i j, w i = w j → u i = u j}) :
    ∀ i, w i = 0 := by
  let d : ℕ := ∏ i, (w i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (w i).den_ne_zero
  have integral (i : Fin n) : ∃ a : ℤ, (a : ℚ) = w i * d := by
    have hi : (w i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    obtain ⟨q,hq⟩ := hi
    refine ⟨(w i).num * q, ?_⟩
    rw [hq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  choose e he using integral
  have add (i j l : Fin n) (h : br i j l ≠ 0) : e i + e j = e l := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, he, he, he, ← add_mul, hbr i j l h]
  have same (i j : Fin n) (h : w i = w j) : e i = e j := by
    apply Int.cast_injective (α := ℚ)
    rw [he, he, h]
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm k
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc
    exact (not_lt.mpr zero_le_one) hc
  let u (m : ℤ) (i : Fin n) := c ^ (m * e i)
  have hf : (Set.range u).Finite := by
    apply hfin.subset
    rintro _ ⟨m,rfl⟩
    refine ⟨fun i => zpow_ne_zero _ hc0, ?_, ?_⟩
    · intro i j l h
      dsimp [u]
      rw [← add i j l h, mul_add, zpow_add₀ hc0]
    · intro i j h
      dsimp [u]
      rw [same i j h]
  intro i
  by_contra hi
  have hei : e i ≠ 0 := by
    intro hz
    have heq := he i
    rw [hz, Int.cast_zero] at heq
    exact mul_ne_zero hi (Nat.cast_ne_zero.mpr hd) heq.symm
  apply Set.infinite_range_of_injective _ hf
  intro a b h
  have hs := congrArg (fun g : Fin n → k => ‖g i‖) h
  change ‖c ^ (a * e i)‖ = ‖c ^ (b * e i)‖ at hs
  rw [norm_zpow, norm_zpow] at hs
  exact mul_right_cancel₀ hei ((zpow_right_strictMono₀ hc).injective hs)

end WE
end

-- 在紧集中达到坐标模长的最大值，以正反共轭比较两个对角元。
section
namespace WE

-- 在被 F 共轭保持的紧集中，范数不同的两个斜率之间没有非零矩阵元。
theorem compact_blocks {k : Type} [NontriviallyNormedField k] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) k)
    (htri : ∀ i j, (j < i ∨ ‖F i i‖ ≠ ‖F j j‖) → F i j = 0)
    (K : Set (Matrix (Fin n) (Fin n) k)) (hc : IsCompact K)
    (hf : ∀ X ∈ K, ∃ Y ∈ K, F * X = Y * F)
    (hb : ∀ X ∈ K, ∃ Y ∈ K, F * Y = X * F) :
    ∀ i j, ‖F i i‖ ≠ ‖F j j‖ → ∀ X ∈ K, X i j = 0 := by
  suffices hh : ∀ d : ℕ, ∀ i j : Fin n, n - i.val + j.val = d →
      ‖F i i‖ ≠ ‖F j j‖ → ∀ X ∈ K, X i j = 0 from
    fun i j => hh _ i j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j hd hne X hX
    by_contra hx
    have heq (B C : Matrix (Fin n) (Fin n) k) (hB : B ∈ K) (hC : C ∈ K)
        (h : F * B = C * F) : ‖F i i‖ * ‖B i j‖ = ‖C i j‖ * ‖F j j‖ := by
      have hl : (F * B) i j = F i i * B i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro a _ ha
        by_cases hh : a < i ∨ ‖F i i‖ ≠ ‖F a a‖
        · rw [htri _ _ hh, zero_mul]
        push Not at hh
        have hn : ‖F a a‖ ≠ ‖F j j‖ := fun he => hne (hh.2.trans he)
        rw [ih (n - a.val + j.val) (by omega) a j rfl hn B hB, mul_zero]
      have hr : (C * F) i j = C i j * F j j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        intro b _ hb'
        by_cases hh : j < b ∨ ‖F b b‖ ≠ ‖F j j‖
        · rw [htri _ _ hh, mul_zero]
        push Not at hh
        have hn : ‖F i i‖ ≠ ‖F b b‖ := fun he => hne (he.trans hh.2)
        rw [ih (n - i.val + b.val) (by omega) i b rfl hn C hC, zero_mul]
      rw [← norm_mul, ← norm_mul, ← hl, ← hr, h]
    have hcont : Continuous (fun B : Matrix (Fin n) (Fin n) k => ‖B i j‖) :=
      (continuous_id.matrix_elem i j).norm
    obtain ⟨B, hB, hm⟩ := hc.exists_isMaxOn ⟨X, hX⟩ hcont.continuousOn
    have hp : 0 < ‖B i j‖ := (norm_pos_iff.mpr hx).trans_le (hm hX)
    obtain ⟨C, hC, eC⟩ := hf B hB
    obtain ⟨D, hD, eD⟩ := hb B hB
    apply hne
    apply le_antisymm
    · apply le_of_mul_le_mul_right _ hp
      rw [heq B C hB hC eC, mul_comm ‖F j j‖]
      exact mul_le_mul_of_nonneg_right (hm hC) (norm_nonneg _)
    · apply le_of_mul_le_mul_right _ hp
      rw [mul_comm ‖F j j‖, ← heq D B hD hB eD]
      exact mul_le_mul_of_nonneg_left (hm hD) (norm_nonneg _)

end WE
end

-- 将矩阵分块应用到几何核，证明像的紧性归约和目标群全不连通。
section
namespace WE

open scoped Pointwise

theorem geom_compact {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [Group G] [TopologicalSpace G] (W N : Subgroup Γ) (σ : W →* G)
    (hle : N ≤ W) (hN : IsClosed (N : Set Γ))
    (hc : ContinuousOn σ {w : W | (w : Γ) ∈ N}) :
    IsCompact (σ '' {w : W | (w : Γ) ∈ N}) := by
  apply IsCompact.image_of_continuousOn _ hc
  rw [Subtype.isCompact_iff]
  have he : (Subtype.val '' {w : W | (w : Γ) ∈ N}) = (N : Set Γ) := by
    ext x
    exact ⟨fun ⟨_, hw, he⟩ => he ▸ hw, fun hx => ⟨⟨x, hle hx⟩, hx, rfl⟩⟩
  rw [he]
  exact hN.isCompact

theorem geom_blocks {Γ G k : Type} [Group Γ] [Group G] [TopologicalSpace G]
    [NontriviallyNormedField k] {n : ℕ}
    (W N : Subgroup Γ) (z : W) (σ : W →* G)
    (A : G →* Matrix (Fin n) (Fin n) k) (hn : N.Normal)
    (hc : IsCompact (σ '' {w : W | (w : Γ) ∈ N})) (hA : Continuous A)
    (ht : ∀ i j, (j < i ∨ ‖A (σ z) i i‖ ≠ ‖A (σ z) j j‖) → A (σ z) i j = 0) :
    ∀ w : W, (w : Γ) ∈ N → ∀ i j, ‖A (σ z) i i‖ ≠ ‖A (σ z) j j‖ → A (σ w) i j = 0 := by
  let K := A '' (σ '' {w : W | (w : Γ) ∈ N})
  have hK : IsCompact K := hc.image hA
  have hf : ∀ X ∈ K, ∃ Y ∈ K, A (σ z) * X = Y * A (σ z) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨A (σ (z * w * z⁻¹)), ⟨_, ⟨_, hn.conj_mem _ hw z, rfl⟩, rfl⟩, ?_⟩
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have hb : ∀ X ∈ K, ∃ Y ∈ K, A (σ z) * Y = X * A (σ z) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨A (σ (z⁻¹ * w * z)), ⟨_, ⟨_, hn.conj_mem' _ hw z, rfl⟩, rfl⟩, ?_⟩
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
  intro w hw i j h
  exact compact_blocks (A (σ z)) ht K hK hf hb i j h _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩

theorem image_compact {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (W N : Subgroup Γ) (z : W) (σ : W →* G)
    (hle : N ≤ W) (hdec : ∀ w : W, ∃ s : N, ∃ t : ℤ, (w : Γ) = (s : Γ) * (z : Γ) ^ t)
    (hc : IsCompact (σ '' {w : W | (w : Γ) ∈ N}))
    (hp : ∃ C : Set G, IsCompact C ∧ ∀ t : ℤ, σ z ^ t ∈ C) :
    IsCompact (closure (Set.range σ)) := by
  obtain ⟨C, hC, hp⟩ := hp
  refine (hc.mul hC).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hc.mul hC).isClosed)
  rintro _ ⟨w, rfl⟩
  obtain ⟨s, t, he⟩ := hdec w
  let u : W := ⟨s.val, hle s.property⟩
  have hw : w = u * z ^ t := Subtype.ext (by simpa [u] using he)
  refine ⟨σ u, ⟨u, s.property, rfl⟩, σ z ^ t, hp t, ?_⟩
  rw [hw, map_mul, map_zpow]

theorem matrix_disconnected {k G : Type} [NontriviallyNormedField k]
    [Group G] [TopologicalSpace G] {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) k)
    (h : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (hA : Topology.IsClosedEmbedding A) :
    TotallyDisconnectedSpace G := by
  let _ : IsUltrametricDist k := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm h
  refine ⟨fun s _ hs x hx y hy => hA.injective ?_⟩
  ext i j
  exact (hs.image (fun g => A g i j) (hA.continuous.matrix_elem i j).continuousOn).subsingleton
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

end WE
end

-- 以有限中心化子排除非零权重。
section
namespace WE

-- 衡量斜率的有理权重是李括号的分次。任何与权重相容的对角元素都中心化整个像。
theorem frob_norm_one {Γ G k : Type} [Group Γ] [Group G] [TopologicalSpace G]
    [NontriviallyNormedField k] {n : ℕ}
    (W N : Subgroup Γ) (z : W) (σ : W →* G)
    (A : G →* Matrix (Fin n) (Fin n) k) (br : Fin n → Fin n → Fin n → k) (v : k → ℚ)
    (hv : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (heq : ∀ x y, x ≠ 0 → y ≠ 0 → (v x = v y ↔ ‖x‖ = ‖y‖))
    (hle : N ≤ W) (hn : N.Normal)
    (hdec : ∀ w : W, ∃ s : N, ∃ t : ℤ, (w : Γ) = (s : Γ) * (z : Γ) ^ t)
    (hc : IsCompact (σ '' {w : W | (w : Γ) ∈ N})) (hA : Topology.IsClosedEmbedding A)
    (hbr : ∀ i j l, (∑ t, br i j t * A (σ z) l t) =
      ∑ a, ∑ b, A (σ z) a i * A (σ z) b j * br a b l)
    (hlift : ∀ u : Fin n → k, (∀ i, u i ≠ 0) →
      (∀ i j l, br i j l ≠ 0 → u i * u j = u l) → ∃ g, A g = Matrix.diagonal u)
    (hfin : Set.Finite {g : G | ∀ w : W, g * σ w = σ w * g})
    (ht : ∀ i j, (j < i ∨ ‖A (σ z) i i‖ ≠ ‖A (σ z) j j‖) → A (σ z) i j = 0) :
    ∀ i, ‖A (σ z) i i‖ = 1 := by
  let F := A (σ z)
  have hF : F.IsUpperTriangular := fun i j hij => ht i j (.inl hij)
  have hne : ∀ i, F i i ≠ 0 := hF.det_ne_zero_iff.mp
    (Matrix.det_ne_zero_of_left_inverse (B := A ((σ z)⁻¹)) (by simp [F, ← map_mul]))
  let w := fun i => v (F i i)
  have hb : ∀ i j l, br i j l ≠ 0 → w i + w j = w l := by
    intro i j l h
    change v (F i i) + v (F j j) = v (F l l)
    rw [← hv _ _ (hne i) (hne j), heq _ _ (mul_ne_zero (hne i) (hne j)) (hne l), norm_mul]
    exact bracket_norm F br ht hbr i j l h
  have hgeo := geom_blocks W N z σ A hn hc hA.continuous ht
  have hzero : ∀ i, w i = 0 := by
    apply weights_zero w br hb
    refine (hfin.image (fun g => (A g).diag)).subset ?_
    rintro u ⟨hu, hub, he⟩
    obtain ⟨g, hg⟩ := hlift u hu hub
    have comm (b : G)
        (hz : ∀ i j, ‖F i i‖ ≠ ‖F j j‖ → A b i j = 0) : Commute g b := by
      show g * b = b * g
      apply hA.injective
      rw [map_mul, map_mul, hg]
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : ‖F i i‖ = ‖F j j‖
      · rw [he i j ((heq _ _ (hne i) (hne j)).mpr h), mul_comm]
      · rw [hz i j h, mul_zero, zero_mul]
    have hgz := comm (σ z) fun i j h => ht i j (.inr h)
    refine ⟨g, ?_, by simp [hg]⟩
    intro x
    obtain ⟨s, t, hx⟩ := hdec x
    let y : W := ⟨s.val, hle s.property⟩
    have hex : x = y * z ^ t := Subtype.ext (by simpa [y] using hx)
    rw [hex, map_mul, map_zpow]
    exact (comm (σ y) (hgeo y s.property)).mul_right (hgz.zpow_right t)
  have ho : v 1 = 0 := by
    have h := hv 1 1 one_ne_zero one_ne_zero
    simpa using h.symm
  intro i
  have hi := (heq _ _ (hne i) one_ne_zero).mp ((hzero i).trans ho.symm)
  exact hi.trans (by simp)

end WE
end

-- 对上三角矩阵正幂逐行估计，再取逆得到全部整数幂的相对紧性。
section
noncomputable section
namespace WE

theorem compact_zpowers_of_powers {G : Type} [Group G] [TopologicalSpace G]
    [ContinuousInv G] (g : G) {C : Set G} (hc : IsCompact C)
    (hp : ∀ m : ℕ, g ^ m ∈ C) : ∃ D : Set G, IsCompact D ∧ ∀ t : ℤ, g ^ t ∈ D := by
  refine ⟨C ∪ Inv.inv '' C, hc.union (hc.image continuous_inv), ?_⟩
  rintro (m | m)
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact Or.inl (hp m)
  · rw [zpow_negSucc]
    exact Or.inr ⟨_, hp (m + 1), rfl⟩

variable {k : Type} [NontriviallyNormedField k] {n : ℕ}

theorem triangular_pow_bound (F : Matrix (Fin n) (Fin n) k)
    (hna : ∀ x y : k, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (htri : ∀ i j, j < i → F i j = 0) (hdiag : ∀ i, ‖F i i‖ = 1)
    {B : ℝ} (hb : 1 ≤ B) (hf : ∀ i j, ‖F i j‖ ≤ B) (m : ℕ) (i j : Fin n) :
    ‖(F ^ m) i j‖ ≤ B ^ (n - i.val) := by
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hna
  induction m generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split
    · rw [norm_one]; exact one_le_pow₀ hb
    · rw [norm_zero]; exact zero_le_one.trans (one_le_pow₀ hb)
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zero_le_one.trans (one_le_pow₀ hb)) ?_
    intro t _
    rcases lt_trichotomy t i with h | rfl | h
    · rw [htri i t h, zero_mul, norm_zero]
      exact zero_le_one.trans (one_le_pow₀ hb)
    · rw [norm_mul, hdiag, one_mul]
      exact ih _
    · rw [norm_mul]
      calc
        _ ≤ B * B ^ (n - t.val) :=
          mul_le_mul (hf i t) (ih t) (norm_nonneg _) (zero_le_one.trans hb)
        _ = B ^ (n - t.val + 1) := (pow_succ' _ _).symm
        _ ≤ B ^ (n - i.val) := pow_le_pow_right₀ hb (by omega)

theorem compact_powers {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : G →* Matrix (Fin n) (Fin n) k) (g : G)
    (hna : ∀ x y : k, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hpre : ∀ L : Finset k, ∀ r : ℝ, ∃ C : Set k, IsCompact C ∧
      ∀ x ∈ Subfield.closure (L : Set k), ‖x‖ ≤ r → x ∈ C)
    (hA : Topology.IsClosedEmbedding A)
    (htri : ∀ i j, j < i → A g i j = 0) (hdiag : ∀ i, ‖A g i i‖ = 1) :
    ∃ C : Set G, IsCompact C ∧ ∀ t : ℤ, g ^ t ∈ C := by
  let X := Set.range (fun ij : Fin n × Fin n => A g ij.1 ij.2)
  have hx : X.Finite := Set.finite_range _
  have hmem (i j : Fin n) : A g i j ∈ X := ⟨(i,j), rfl⟩
  obtain ⟨r, hr⟩ := (hx.image (fun x : k => ‖x‖)).bddAbove
  let B := max 1 r
  have hb : 1 ≤ B := le_max_left _ _
  have hf (i j : Fin n) : ‖A g i j‖ ≤ B :=
    le_trans (hr ⟨_, hmem i j, rfl⟩) (le_max_right _ _)
  obtain ⟨C, hc, hc'⟩ := hpre hx.toFinset (B ^ n)
  rw [Set.Finite.coe_toFinset] at hc'
  have hg : A g ∈ (Subfield.closure X).toSubring.matrix :=
    fun i j => Subfield.subset_closure (hmem i j)
  apply compact_zpowers_of_powers g (hA.isCompact_preimage hc.matrix)
  intro m
  change A (g ^ m) ∈ C.matrix
  rw [map_pow]
  have hpow : A g ^ m ∈ (Subfield.closure X).toSubring.matrix := pow_mem hg m
  intro i j
  exact hc' _ (hpow i j) ((triangular_pow_bound (A g) hna htri hdiag hb hf m i j).trans
    (pow_le_pow_right₀ hb (Nat.sub_le _ _)))

end WE
end
end

-- 图闭包在单位元上的纤维由几何核上的连续性决定。
section
namespace WE

variable {Γ C : Type} [Group Γ] [TopologicalSpace Γ]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [T2Space C] [TotallyDisconnectedSpace C]

theorem projection_injective (W N : Subgroup Γ) (z : W)
    (hdec : ∀ w : W, ∃ s : N, ∃ t : ℤ, (w : Γ) = (s : Γ) * (z : Γ) ^ t)
    (hmod : ∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ s : N, ∀ t : ℤ, ((s : Γ) * (z : Γ) ^ t ∈ U → (d : ℤ) ∣ t)))
    (l : W →* C) (q : C →* Γ) (hl : DenseRange l) (hq : Continuous q)
    (he : ∀ w : W, q (l w) = (w : Γ))
    (hcl : IsClosed (l '' {w : W | (w : Γ) ∈ N})) : Function.Injective q := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : x ∈ l '' {w : W | (w : Γ) ∈ N} := by
    by_contra hn
    have ho := hcl.isOpen_compl.preimage (continuous_const.mul continuous_id :
      Continuous (fun y : C => x * y))
    obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
      (by simpa using hn)
    let H := (V : Subgroup C)
    have hf : Finite (C ⧸ H) := H.quotient_finite_of_isOpen V.isOpen
    have hd : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
    obtain ⟨U,hU,h1,hu⟩ := hmod _ hd
    have ht : IsOpen {y : C | x⁻¹ * y ∈ V ∧ q y ∈ U} :=
      (V.isOpen.preimage (continuous_const.mul continuous_id :
        Continuous (fun y : C => x⁻¹ * y))).inter (hU.preimage hq)
    obtain ⟨w,hw,hq'⟩ := hl.exists_mem_open ht
      ⟨x,by rw [inv_mul_cancel]; exact V.one_mem,by rwa [hx]⟩
    obtain ⟨s,t,hst⟩ := hdec w
    rw [he,hst] at hq'
    obtain ⟨j,hj⟩ := hu s t hq'
    have hp : l (z ^ t) ∈ H := by
      rw [map_zpow,hj,zpow_mul,zpow_natCast]
      exact H.zpow_mem (H.pow_index_mem _) j
    have hlt : x⁻¹ * l (w * (z ^ t)⁻¹) ∈ H := by
      rw [map_mul,map_inv,← mul_assoc]
      exact H.mul_mem hw (H.inv_mem hp)
    have he' : x * (x⁻¹ * l (w * (z ^ t)⁻¹)) ∈ (l '' {w : W | (w : Γ) ∈ N})ᶜ :=
      hV hlt
    rw [mul_inv_cancel_left] at he'
    apply he'
    refine ⟨w * (z ^ t)⁻¹,?_,rfl⟩
    change (↑(w * (z ^ t)⁻¹) : Γ) ∈ N
    rw [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_zpow,hst,mul_inv_cancel_right]
    exact s.property
  obtain ⟨w,_,rfl⟩ := hmem
  rw [he] at hx
  have hw : w = 1 := Subtype.ext hx
  rw [hw,map_one]

end WE
end

-- 紧图的第一投影给出全群唯一延拓。
section
namespace WE

variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]

theorem extend (W N : Subgroup Γ) (z : W) (σ : W →* G)
    (hW : Dense (W : Set Γ)) (hle : N ≤ W) (_hn : N.Normal) (hN : IsClosed (N : Set Γ))
    (hdec : ∀ w : W, ∃ s : N, ∃ t : ℤ, (w : Γ) = (s : Γ) * (z : Γ) ^ t)
    (hmod : ∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ s : N, ∀ t : ℤ, ((s : Γ) * (z : Γ) ^ t ∈ U → (d : ℤ) ∣ t)))
    (hc : ContinuousOn σ {w : W | (w : Γ) ∈ N})
    (hcomp : IsCompact (closure (Set.range σ))) :
    ∃! f : Γ →* G, Continuous f ∧ ∀ w : W, f (w : Γ) = σ w := by
  let φ : W →* Γ × G := W.subtype.prod σ
  let C := φ.range.topologicalClosure
  have hC : IsCompact (C : Set (Γ × G)) := by
    apply (isCompact_univ.prod hcomp).of_isClosed_subset φ.range.isClosed_topologicalClosure
    apply closure_minimal _ (isClosed_univ.prod isClosed_closure)
    rintro _ ⟨w,rfl⟩
    exact ⟨Set.mem_univ _,subset_closure ⟨w,rfl⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let l : W →* C := φ.codRestrict C (fun w => φ.range.le_topologicalClosure ⟨w,rfl⟩)
  let q : C →* Γ := (MonoidHom.fst Γ G).comp C.subtype
  have he (w : W) : q (l w) = (w : Γ) := rfl
  have hq : Continuous q := continuous_fst.comp continuous_subtype_val
  have hd : DenseRange l := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    exact Set.Subset.rfl
  have hclosed : IsClosed (l '' {w : W | (w : Γ) ∈ N}) := by
    have hcompact : IsCompact {w : W | (w : Γ) ∈ N} := by
      rw [Subtype.isCompact_iff]
      have heq : (Subtype.val : W → Γ) '' {w : W | (w : Γ) ∈ N} = (N : Set Γ) := by
        ext x
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact hw
        · intro hx
          exact ⟨⟨x,hle hx⟩,hx,rfl⟩
      rw [heq]
      exact hN.isCompact
    have hc' : ContinuousOn l {w : W | (w : Γ) ∈ N} :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        (continuous_subtype_val.continuousOn.prodMk hc)
    exact (hcompact.image_of_continuousOn hc').isClosed
  have hi := projection_injective W N z hdec hmod l q hd hq he hclosed
  have hs : Function.Surjective q := by
    have hb : (W : Set Γ) ⊆ Set.range q := fun x hx => ⟨l ⟨x,hx⟩,rfl⟩
    have hr := closure_minimal hb (isCompact_range hq).isClosed
    exact fun x => hr (hW x)
  let e := MulEquiv.ofBijective q ⟨hi,hs⟩
  have hci : Continuous e.symm :=
    (hq.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  let f : Γ →* G := (MonoidHom.snd Γ G).comp (C.subtype.comp e.symm.toMonoidHom)
  have hf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp hci)
  have hres (w : W) : f (w : Γ) = σ w := by
    have hw : e.symm (w : Γ) = l w := e.symm_apply_eq.mpr (he w).symm
    change (e.symm (w : Γ)).val.2 = σ w
    rw [hw]
    rfl
  refine ⟨f,⟨hf,hres⟩,?_⟩
  rintro g ⟨hg,hr⟩
  have ha : DenseRange (Subtype.val : W → Γ) := by
    rw [DenseRange,Subtype.range_coe]
    exact hW
  exact DFunLike.coe_injective (ha.equalizer hg hf (funext fun w => (hr w).trans (hres w).symm))

end WE
end

theorem Conjectures.LanglandsBridges.E7WeilExtensionAlgebraicCoefficients : (by
  classical
  exact
    ∀ (k : Type) [NontriviallyNormedField k] [CharZero k] [IsAlgClosed k]
      (Γ G : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      let I := Fin 133
      let M := Matrix I I k
      ∀ (W N : Subgroup Γ) (z : ↥W) (σ : ↥W →* G) (A : G →* M)
        (br : I → I → I → k) (v : k → ℚ),
        (∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
        (∀ x y : k, (x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y)) →
        (∀ x y : k, (x ≠ 0 → y ≠ 0 → (v x = v y ↔ ‖x‖ = ‖y‖))) →
        (∀ L : Finset k, ∀ r : ℝ, ∃ C : Set k, IsCompact C ∧
          ∀ x ∈ Subfield.closure (L : Set k), (‖x‖ ≤ r → x ∈ C)) →
        Dense (W : Set Γ) → N ≤ W → N.Normal → IsClosed (N : Set Γ) →
        (∀ w : ↥W, ∃ s : ↥N, ∃ t : ℤ, (w : Γ) = (s : Γ) * (z : Γ) ^ t) →
        (∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
          ∀ s : ↥N, ∀ t : ℤ, ((s : Γ) * (z : Γ) ^ t ∈ U → (d : ℤ) ∣ t))) →
        ContinuousOn σ {w : ↥W | (w : Γ) ∈ N} →
        Topology.IsClosedEmbedding A →
        (∀ g : G, ∀ i j l : I,
          (∑ t, br i j t * A g l t) =
          ∑ a, ∑ b, A g a i * A g b j * br a b l) →
        (∀ u : I → k, ((∀ i, u i ≠ 0) →
          (∀ i j l, (br i j l ≠ 0 → u i * u j = u l)) →
          ∃ g : G, A g = Matrix.diagonal u)) →
        Set.Finite {g : G | ∀ w : ↥W, g * σ w = σ w * g} →
        let F := A (σ z)
        (∀ i j, ((j < i ∨ ‖F i i‖ ≠ ‖F j j‖) → F i j = 0)) →
        (∀ i, ‖F i i‖ = 1) ∧
        IsCompact (closure (Set.range σ)) ∧
        (∃! f : Γ →* G, Continuous f ∧ ∀ w : ↥W, f (w : Γ) = σ w) ∧
        (∀ f : Γ →* G, ((∀ w : ↥W, f (w : Γ) = σ w) →
          ∀ U : Subgroup Γ, (U ≤ N →
            (∀ w : ↥W, ((w : Γ) ∈ U → σ w = 1)) →
            ∀ s : ↥U, f (s : Γ) = 1)))) := by
  classical
  intro k _ _ _ Γ G _ _ _ _ _ _ _ _ _ _ I M W N z σ A br v hna hv heq hpre
    hW hle hn hN hdec hmod hc hA hbr hlift hfin F ht
  have hg := WE.geom_compact W N σ hle hN hc
  have hd := WE.frob_norm_one W N z σ A br v hv heq hle hn hdec hg hA (hbr (σ z)) hlift hfin ht
  have hp := WE.compact_powers A (σ z) hna hpre hA (fun i j h => ht i j (.inl h)) hd
  have hk := WE.image_compact W N z σ hle hdec hg hp
  let _ : TotallyDisconnectedSpace G := WE.matrix_disconnected A hna hA
  refine ⟨hd, hk, WE.extend W N z σ hW hle hn hN hdec hmod hc hk, ?_⟩
  intro f hf U hu hkill s
  let w : W := ⟨s.val, hle (hu s.property)⟩
  exact (hf w).trans (hkill w s.property)
