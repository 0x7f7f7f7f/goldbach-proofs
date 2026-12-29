import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.BruhatDefs

noncomputable section
open scoped Classical
namespace EFC

variable {K G : Type} [Field K] [Monoid G]

namespace BruhatAux

private structure Rules (x : L → K → G) : Prop where
  roots : BruhatRoots
  zero : ∀ a, Rt a → x a 0 = 1
  plus : ∀ a, Rt a → ∀ t u, x a t * x a u = x a (t + u)
  swap : ∀ a b, Rt a → Rt b → b ≠ a → b ≠ -a → ∀ z u,
    x a z * x b u = x b u * x a z ∨
      (Rt (a + b) ∧ ∃ v, x a z * x b u = x b u * x (a + b) v * x a z)
  slide : ∀ i t, t ≠ 0 → ∀ a, Rt a → ∀ z, ∃ u,
    nRep x i t * x a z = x (EFC.refl (base i) a) u * nRep x i t

private theorem ht_simple (i : I) : level (base i) = 1 := by
  revert i; decide +kernel

private theorem ht_opposite (a : L) : level (-a) = -level a := by
  simp only [level, ht, Pi.neg_apply, Finset.sum_neg_distrib]; ring

private theorem ht_sum (a b : L) : level (a + b) = level a + level b := by
  simp only [level, ht, Pi.add_apply, Finset.sum_add_distrib]; ring

private theorem reflect_opposite (a b : L) :
    EFC.refl a (-b) = -EFC.refl a b := by
  have h : ip a (-b) = -ip a b := by
    simp only [ip, D, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [EFC.refl, EFC.refl, h, neg_smul]
  abel

private theorem reflect_self {a : L} (ha : Rt a) : EFC.refl a a = -a := by
  rw [EFC.refl, ip, ha, add_smul, one_smul]
  abel

private def Split (x : L → K → G) (g : G) : Prop :=
  ∃ b ∈ lower x, ∃ n ∈ normalizer x, ∃ c ∈ lower x, g = b * n * c

variable {x : L → K → G}

omit [Field K] in
private theorem mem_lower {a : L} (ha : Rt a) (hl : level a < 0) (z : K) :
    x a z ∈ lower x :=
  Submonoid.subset_closure ⟨a, ha, hl, z, rfl⟩

private theorem mem_normalizer {t : K} (i : I) (level' : t ≠ 0) :
    nRep x i t ∈ normalizer x :=
  Submonoid.subset_closure ⟨i, t, level', rfl⟩

private theorem split_left {b g : G} (hb : b ∈ lower x) (hg : Split x g) :
    Split x (b * g) := by
  obtain ⟨b', hb', n, hn, c, hc, rfl⟩ := hg
  exact ⟨b * b', (lower x).mul_mem hb hb', n, hn, c, hc, by simp only [mul_assoc]⟩

private theorem split_right {c g : G} (hg : Split x g) (hc : c ∈ lower x) :
    Split x (g * c) := by
  obtain ⟨b, hb, n, hn, c', hc', rfl⟩ := hg
  exact ⟨b, hb, n, hn, c' * c, (lower x).mul_mem hc' hc, mul_assoc _ _ _⟩

private theorem rep_inverse (h : Rules x) (i : I) (t : K) :
    nRep x i t * nRep x i (-t) = 1 := by
  have ha := h.roots.simple i
  have hb := h.roots.neg _ ha
  unfold nRep
  rw [inv_neg]
  calc
    _ = x (base i) t * (x (-base i) t⁻¹ * (x (base i) t * x (base i) (-t)) *
          x (-base i) (-t⁻¹)) * x (base i) (-t) := by simp only [mul_assoc]
    _ = 1 := by
      rw [h.plus _ ha, add_neg_cancel, h.zero _ ha, mul_one, h.plus _ hb, add_neg_cancel,
        h.zero _ hb, mul_one, h.plus _ ha, add_neg_cancel, h.zero _ ha]

private theorem rep_left_inverse (h : Rules x) (i : I) (t : K) :
    nRep x i (-t) * nRep x i t = 1 := by
  simpa only [neg_neg] using rep_inverse h i (-t)

private theorem slide_right (h : Rules x) (i : I) {t : K} (level' : t ≠ 0)
    (a : L) (ha : Rt a) (z : K) :
    ∃ u, x a z * nRep x i t = nRep x i t * x (EFC.refl (base i) a) u := by
  obtain ⟨u, hu⟩ := h.slide i (-t) (neg_ne_zero.mpr level') a ha z
  refine ⟨u, ?_⟩
  calc
    _ = nRep x i t * (nRep x i (-t) * x a z) * nRep x i t := by
      rw [← mul_assoc, rep_inverse h, one_mul]
    _ = _ := by
      rw [hu, mul_assoc, mul_assoc, rep_left_inverse h, mul_one]

private theorem simple_factor (h : Rules x) (i : I) (z : K) :
    x (-base i) z = x (base i) (-z⁻¹) * nRep x i z⁻¹ * x (base i) (-z⁻¹) := by
  have ha := h.roots.simple i
  unfold nRep
  rw [inv_inv, ← mul_assoc, ← mul_assoc, h.plus _ ha, neg_add_cancel, h.zero _ ha,
    one_mul, mul_assoc, h.plus _ ha, add_neg_cancel, h.zero _ ha, mul_one]

private theorem cross_negative (h : Rules x) (i : I) {t : K} (level' : t ≠ 0)
    {a : L} (ha : Rt a) (hl : level a < 0) (hne : a ≠ -base i) (z : K) :
    ∃ p ∈ lower x, nRep x i t * x a z = p * nRep x i t := by
  obtain ⟨u, hu⟩ := h.slide i t level' a ha z
  exact ⟨_, mem_lower (h.roots.reflect i a ha) (h.roots.stable i a ha hl hne) u, hu⟩

private theorem cross_pair (h : Rules x) (i : I) {t : K} (level' : t ≠ 0)
    {a : L} (ha : Rt a) (hl : level a < 0) (z u : K) :
    ∃ p ∈ lower x, ∃ w, nRep x i t * (x (-base i) z * x a u) =
      p * (nRep x i t * x (-base i) w) := by
  have hb := h.roots.neg _ (h.roots.simple i)
  by_cases hne : a = -base i
  · subst a
    exact ⟨1, (lower x).one_mem, z + u, by rw [h.plus _ hb, one_mul]⟩
  have hop : a ≠ - -base i := by
    rintro rfl
    rw [neg_neg, ht_simple] at hl
    omega
  obtain ⟨p, hp, ep⟩ := cross_negative h i level' ha hl hne u
  rcases h.swap _ _ hb ha hne hop z u with he | ⟨hs, v, he⟩
  · exact ⟨p, hp, z, by rw [he, ← mul_assoc, ep, mul_assoc]⟩
  · have hl' : level (-base i + a) < level (-base i) := by rw [ht_sum]; omega
    have hl'' : level (-base i + a) < 0 :=
      hl'.trans (by rw [ht_opposite, ht_simple]; omega)
    have hn : -base i + a ≠ -base i := fun heq => hl'.ne (congrArg level heq)
    obtain ⟨q, hq, eq⟩ := cross_negative h i level' hs hl'' hn v
    refine ⟨p * q, (lower x).mul_mem hp hq, z, ?_⟩
    rw [he, ← mul_assoc, ← mul_assoc, ep, mul_assoc p, eq]
    simp only [mul_assoc]

/-- Across an arbitrary negative word only the opposite simple subgroup may remain. -/
private theorem cross_lower (h : Rules x) (i : I) {t : K} (level' : t ≠ 0)
    {b : G} (hb : b ∈ lower x) :
    ∃ p ∈ lower x, ∃ z, nRep x i t * b = p * (nRep x i t * x (-base i) z) := by
  unfold lower at hb
  induction hb using Submonoid.closure_induction_right with
  | one =>
    exact ⟨1, (lower x).one_mem, 0, by
      rw [h.zero _ (h.roots.neg _ (h.roots.simple i)), one_mul]⟩
  | mul_right b _ y hy ih =>
    obtain ⟨a, ha, hl, u, rfl⟩ := hy
    obtain ⟨p, hp, z, ep⟩ := ih
    obtain ⟨q, hq, w, eq⟩ := cross_pair h i level' ha hl z u
    refine ⟨p * q, (lower x).mul_mem hp hq, w, ?_⟩
    rw [← mul_assoc, ep, mul_assoc p, mul_assoc (nRep x i t), eq, mul_assoc]

/-- A word of reflection representatives transports a pair of opposite root groups
to another pair of opposite root groups. -/
private theorem cross_normalizer (h : Rules x) {m : G} (hm : m ∈ normalizer x)
    {a : L} (ha : Rt a) :
    ∃ b : L, Rt b ∧ (∀ z, ∃ u, x a z * m = m * x b u) ∧
      (∀ z, ∃ u, x (-a) z * m = m * x (-b) u) := by
  unfold normalizer at hm
  induction hm using Submonoid.closure_induction_right with
  | one =>
    exact ⟨a, ha, fun z => ⟨z, by rw [mul_one, one_mul]⟩,
      fun z => ⟨z, by rw [mul_one, one_mul]⟩⟩
  | mul_right m _ y hy ih =>
    obtain ⟨i, t, level', rfl⟩ := hy
    obtain ⟨b, hb, hp, hn⟩ := ih
    refine ⟨_, h.roots.reflect i b hb, ?_, ?_⟩
    · intro z
      obtain ⟨u, hu⟩ := hp z
      obtain ⟨v, hv⟩ := slide_right h i level' b hb u
      exact ⟨v, by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]⟩
    · intro z
      obtain ⟨u, hu⟩ := hn z
      obtain ⟨v, hv⟩ := slide_right h i level' (-b) (h.roots.neg b hb) u
      rw [reflect_opposite] at hv
      exact ⟨v, by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]⟩

private theorem split_middle (h : Rules x) (i : I) {t : K} (level' : t ≠ 0)
    (z : K) {m : G} (hm : m ∈ normalizer x) :
    Split x (nRep x i t * x (-base i) z * m) := by
  have ha := h.roots.simple i
  have hb := h.roots.neg _ ha
  have htN : nRep x i t ∈ normalizer x := mem_normalizer i level'
  by_cases hz : z = 0
  · subst z
    refine ⟨1, (lower x).one_mem, _, (normalizer x).mul_mem htN hm, 1, (lower x).one_mem, ?_⟩
    rw [h.zero _ hb, mul_one, one_mul, mul_one]
  obtain ⟨a, hra, hp, hn⟩ := cross_normalizer h hm ha
  rcases lt_or_gt_of_ne (h.roots.ht_ne _ hra) with hl | hl
  · obtain ⟨v, hv⟩ := h.slide i t level' _ ha (-z⁻¹)
    rw [reflect_self ha] at hv
    obtain ⟨u, hu⟩ := hp (-z⁻¹)
    have hzN : nRep x i z⁻¹ ∈ normalizer x := mem_normalizer i (inv_ne_zero hz)
    refine ⟨_, mem_lower hb (by rw [ht_opposite, ht_simple]; omega) v,
      _, (normalizer x).mul_mem ((normalizer x).mul_mem htN hzN) hm, _, mem_lower hra hl u, ?_⟩
    calc
      _ = (nRep x i t * x (base i) (-z⁻¹)) * nRep x i z⁻¹ * (x (base i) (-z⁻¹) * m) := by
        rw [simple_factor h i z]
        simp only [mul_assoc]
      _ = _ := by rw [hv, hu]; simp only [mul_assoc]
  · obtain ⟨u, hu⟩ := hn z
    refine ⟨1, (lower x).one_mem, _, (normalizer x).mul_mem htN hm,
      _, mem_lower (h.roots.neg a hra) (by rw [ht_opposite]; omega) u, ?_⟩
    rw [one_mul, mul_assoc, hu, mul_assoc]

private theorem split_rep (h : Rules x) (i : I) {t : K} (level' : t ≠ 0)
    {g : G} (hg : Split x g) : Split x (nRep x i t * g) := by
  obtain ⟨b, hb, m, hm, c, hc, rfl⟩ := hg
  obtain ⟨p, hp, z, ep⟩ := cross_lower h i level' hb
  rw [← mul_assoc, ← mul_assoc, ep, mul_assoc p]
  exact split_right (split_left hp (split_middle h i level' z hm)) hc

private theorem split_root (h : Rules x) (a : L) (ha : Rt a) (z : K)
    {g : G} (hg : Split x g) : Split x (x a z * g) := by
  suffices haux : ∀ n : ℕ, ∀ b, Rt b → (level b).toNat < n →
      ∀ u y, Split x y → Split x (x b u * y) from haux _ a ha (Nat.lt_succ_self _) z g hg
  intro n
  induction n with
  | zero => intro b _ hlt; omega
  | succ n ih =>
    intro b hb hlt u y hy
    rcases lt_or_gt_of_ne (h.roots.ht_ne _ hb) with hl | hl
    · exact split_left (mem_lower hb hl u) hy
    · obtain ⟨i, hi⟩ := h.roots.descend _ hb hl
      obtain ⟨v, hv⟩ := h.slide i 1 one_ne_zero b hb u
      have h₁ := split_rep h i (one_ne_zero : (1 : K) ≠ 0) hy
      have h₂ := ih _ (h.roots.reflect i b hb) (by omega) v _ h₁
      have h₃ := split_rep h i (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) h₂
      rw [← mul_assoc (x _ v), ← hv, ← mul_assoc, ← mul_assoc,
        rep_left_inverse h, one_mul] at h₃
      exact h₃

private theorem split_word (h : Rules x) (g : G) (hg : g ∈ rootWords x) : Split x g := by
  unfold rootWords at hg
  induction hg using Submonoid.closure_induction_left with
  | one =>
    exact ⟨1, (lower x).one_mem, 1, (normalizer x).one_mem, 1, (lower x).one_mem, by simp⟩
  | mul_left y hy _ _ ih =>
    obtain ⟨a, ha, z, rfl⟩ := hy
    exact split_root h a ha z ih

end BruhatAux

/-- Negative Bruhat decomposition by root subgroup relations. The two outside
factors use only negative roots and the middle factor uses simple reflections. -/
theorem bruhat (hr : BruhatRoots) (x : L → K → G)
    (hx0 : ∀ a, Rt a → x a 0 = 1)
    (hxa : ∀ a, Rt a → ∀ t u, x a t * x a u = x a (t + u))
    (hcomm : ∀ a b, Rt a → Rt b → b ≠ a → b ≠ -a → ∀ z u,
      x a z * x b u = x b u * x a z ∨
        (Rt (a + b) ∧ ∃ v, x a z * x b u = x b u * x (a + b) v * x a z))
    (hn : ∀ i t, t ≠ 0 → ∀ a, Rt a → ∀ z, ∃ u,
      nRep x i t * x a z = x (EFC.refl (base i) a) u * nRep x i t)
    (g : G) (hg : g ∈ rootWords x) :
    ∃ b ∈ lower x, ∃ n ∈ normalizer x, ∃ c ∈ lower x, g = b * n * c :=
  BruhatAux.split_word ⟨hr, hx0, hxa, hcomm, hn⟩ g hg

end EFC
