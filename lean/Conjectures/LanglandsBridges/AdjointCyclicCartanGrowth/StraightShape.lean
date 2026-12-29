import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.HighBasics

noncomputable section
open scoped Classical
open EIC
namespace ACG

namespace PBW

variable {a b c d : L}

def diff (i j : I) (w : ℤ) (a b : L) : ℤ := (a i - b i) + w * (a j - b j)

def Witness (a b : L) : Prop :=
  ∃ (i j : I) (w : ℤ), diff i j w a b ≠ 0 ∧
    ∀ c d : L, Rt c → Rt d → c + d = a + b → c ≠ a → c ≠ b → diff i j w c d ≠ 0 →
      (ht c < ht a ∧ ht c < ht b) ∨ (ht a < ht c ∧ ht b < ht c)

def OrderedCert : Prop :=
  ∀ {a b : L}, Rt a → Rt b → Positive a → Positive b → Rt (a+b) → ht a ≤ ht b → ¬ a ≤ b →
    ∃ (i j : I) (w : ℤ), (a i - b i) + w * (a j - b j) ≠ 0 ∧
      ∀ c, Rt c → Positive c → Rt (a+b-c) → ht a ≤ ht c → 2*ht c ≤ ht (a+b) →
        c ≠ a → c ≠ b → (c i - (a+b-c) i) + w * (c j - (a+b-c) j) = 0

private theorem diff_swap (i j : I) (w : ℤ) (a b : L) :
    diff i j w b a = -diff i j w a b := by unfold diff; ring

private theorem diff_neg (i j : I) (w : ℤ) (a b : L) :
    diff i j w (-a) (-b) = -diff i j w a b := by
  simp only [diff, Pi.neg_apply]
  ring

private theorem swap_witness (h : Witness a b) : Witness b a := by
  obtain ⟨i,j,w,hw,hs⟩ := h
  refine ⟨i, j, w, by rw [diff_swap]; exact neg_ne_zero.mpr hw, ?_⟩
  intro c d hc hd he hcb hca hcd
  rw [add_comm b a] at he
  rcases hs c d hc hd he hca hcb hcd with h₁ | h₂
  · exact Or.inl h₁.symm
  · exact Or.inr h₂.symm

private theorem neg_witness (h : Witness (-a) (-b)) : Witness a b := by
  obtain ⟨i,j,w,hw,hs⟩ := h
  rw [diff_neg] at hw
  refine ⟨i, j, w, neg_ne_zero.mp hw, ?_⟩
  intro c d hc hd he hca hcb hcd
  have h := hs (-c) (-d) (rt_neg hc) (rt_neg hd)
    (by rw [← neg_add, ← neg_add, he]) (neg_injective.ne hca) (neg_injective.ne hcb)
    (by rw [diff_neg]; exact neg_ne_zero.mpr hcd)
  simp only [ht_neg] at h
  omega

private theorem derive_ordered (cert : OrderedCert) (ha : Rt a) (hb : Rt b)
    (hp : Positive a) (hq : Positive b) (hr : Rt (a + b)) (hl : ht a ≤ ht b) (hn : ¬ a ≤ b) :
    Witness a b := by
  obtain ⟨i,j,w,hw,hs⟩ := cert ha hb hp hq hr hl hn
  refine ⟨i,j,w,hw,?_⟩
  intro c d hc hd he hca hcb hcd
  have ht' := congrArg ht he
  rw [ht_add, ht_add] at ht'
  by_contra! h
  have hp' := hp.ht_pos
  rcases le_total (ht c) (ht d) with hle | hle
  · have hd' : a + b - c = d := by rw [← he, add_sub_cancel_left]
    have hx := hs c hc ((root_pos_iff hc).mpr (by omega)) (by rw [hd']; exact hd)
      (by omega) (by rw [ht_add]; omega) hca hcb
    rw [hd'] at hx
    exact hcd hx
  · have hc' : a + b - d = c := by rw [← he, add_sub_cancel_right]
    have hda : d ≠ a := by
      intro hda
      apply hcb
      rw [← hc', hda, add_sub_cancel_left]
    have hdb : d ≠ b := by
      intro hdb
      apply hca
      rw [← hc', hdb, add_sub_cancel_right]
    have hx := hs d hd ((root_pos_iff hd).mpr (by omega)) (by rw [hc']; exact hc)
      (by omega) (by rw [ht_add]; omega) hda hdb
    rw [hc'] at hx
    apply hcd
    rw [diff_swap, show diff i j w d c = 0 from hx, neg_zero]

private theorem derive_positive (cert : OrderedCert) (ha : Rt a) (hb : Rt b)
    (hp : Positive a) (hq : Positive b) (hr : Rt (a + b))
    (hn : ¬ a ≤ b) (hm : ¬ b ≤ a) : Witness a b := by
  rcases le_total (ht a) (ht b) with h | h
  · exact derive_ordered cert ha hb hp hq hr h hn
  · exact swap_witness (derive_ordered cert hb ha hq hp (add_comm a b ▸ hr) h hm)

private theorem opposite_precedes (hp : Positive a) : precedes a (-a) := by
  obtain ⟨i, hi, _⟩ := positive_ip_coord hp
  refine ⟨fun j => ?_, Or.inr (Or.inr (Or.inl ⟨i, hi, ?_⟩))⟩
  · rw [Pi.neg_apply]
    exact (neg_nonpos.mpr (hp.1 j)).trans (hp.1 j)
  · rw [Pi.neg_apply]; omega

private theorem mixed_precedes (hp : Positive a) (hq : Positive (-b))
    (hr : Rt (a + b)) : precedes a b := by
  refine ⟨fun j => ?_, Or.inr (Or.inr (Or.inl ?_))⟩
  · have h₁ := hp.1 j
    have h₂ := hq.1 j
    rw [Pi.neg_apply] at h₂
    exact (neg_nonneg.mp h₂).trans h₁
  rcases root_sign hr with h | h
  · obtain ⟨i, hi, _⟩ := positive_ip_coord hq
    have he := h.1 i
    rw [Pi.add_apply] at he
    rw [Pi.neg_apply] at hi
    exact ⟨i, by omega, by omega⟩
  · obtain ⟨i, hi, _⟩ := positive_ip_coord hp
    have he := h.1 i
    rw [Pi.neg_apply, Pi.add_apply] at he
    exact ⟨i, hi, by omega⟩

private theorem root_sum (ha : Rt a) (hb : Rt b) (hn : ¬precedes a b)
    (hm : ¬precedes b a) (he : ip a b ≠ 0) : Rt (a + b) := by
  have h₁ : b ≠ a := by
    rintro rfl
    rcases root_sign hb with hp | hp
    · exact hn ⟨le_rfl, Or.inl hp.1⟩
    · exact hn ⟨le_rfl, Or.inr (Or.inl hp.1)⟩
  have h₂ : b ≠ -a := by
    rintro rfl
    rcases root_sign ha with hp | hp
    · exact hn (opposite_precedes hp)
    · exact hm (by simpa only [neg_neg] using opposite_precedes hp)
  have hbnd := ip_bound ha hb h₁ h₂
  have h₃ : ip a b ≠ 1 := by
    intro h
    rcases root_sign ((rt_sub_iff ha hb).mpr h) with hp | hp
    · exact hn ⟨sub_nonneg.mp hp.1, Or.inr (Or.inr (Or.inr (by omega)))⟩
    · have hba : 0 ≤ b - a := by rw [← neg_sub]; exact hp.1
      exact hm ⟨sub_nonneg.mp hba, Or.inr (Or.inr (Or.inr (by rw [ip_comm]; omega)))⟩
  exact (rt_add_iff ha hb).mpr (by omega)

theorem get_witness (cert : OrderedCert) (ha : Rt a) (hb : Rt b)
    (hn : ¬precedes a b) (hm : ¬precedes b a) (he : ip a b ≠ 0) :
    Rt (a + b) ∧ 0 < ht a * ht b ∧ Witness a b := by
  have hr := root_sum ha hb hn hm he
  refine ⟨hr, ?_⟩
  rcases root_sign ha with hp | hp <;> rcases root_sign hb with hq | hq
  · exact ⟨mul_pos hp.ht_pos hq.ht_pos, derive_positive cert ha hb hp hq hr
      (fun h => hm ⟨h, Or.inl hp.1⟩) (fun h => hn ⟨h, Or.inl hq.1⟩)⟩
  · exact (hn (mixed_precedes hp hq hr)).elim
  · exact (hm (mixed_precedes hq hp (add_comm a b ▸ hr))).elim
  · have hpa := hp.ht_pos
    have hqb := hq.ht_pos
    rw [ht_neg] at hpa hqb
    refine ⟨mul_pos_of_neg_of_neg (by omega) (by omega), neg_witness ?_⟩
    apply derive_positive cert (rt_neg ha) (rt_neg hb) hp hq (by rw [← neg_add]; exact rt_neg hr)
    · exact fun h => hn ⟨neg_le_neg_iff.mp h, Or.inr (Or.inl hp.1)⟩
    · exact fun h => hm ⟨neg_le_neg_iff.mp h, Or.inr (Or.inl hq.1)⟩

theorem total_cost {a b r : Root} (he : r.val = a.val + b.val)
    (hp : 0 < ht a.val * ht b.val) :
    cost (.inl a) + cost (.inl b) < cost (.inl r) := by
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add, cost_inl_cast, cost_inl_cast, cost_inl_cast, he, ht_add]
  nlinarith

theorem mixed_cost {a b r : Root} (he : a.val + b.val = r.val)
    (i : I) (hi : r.val i = 0) (hne : a.val i - b.val i ≠ 0) :
    cost (.inl r) < cost (.inl a) + cost (.inl b) := by
  have hp : ht a.val * ht b.val < 0 := by
    have hs := congrFun he i
    rw [Pi.add_apply, hi] at hs
    rcases root_sign a.property with ha | ha <;> rcases root_sign b.property with hb | hb
    · have := ha.1 i
      have := hb.1 i
      omega
    · have h := hb.ht_pos
      rw [ht_neg] at h
      exact mul_neg_of_pos_of_neg ha.ht_pos (by omega)
    · have h := ha.ht_pos
      rw [ht_neg] at h
      exact mul_neg_of_neg_of_pos (by omega) hb.ht_pos
    · have h₁ := ha.1 i
      have h₂ := hb.1 i
      rw [Pi.neg_apply] at h₁ h₂
      omega
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add, cost_inl_cast, cost_inl_cast, cost_inl_cast, ← he, ht_add]
  nlinarith

end PBW
end ACG
