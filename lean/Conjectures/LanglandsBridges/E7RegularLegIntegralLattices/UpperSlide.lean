import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Simple
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RankOne

noncomputable section
open scoped Classical
namespace ERL

variable {K : Type} [Field K] {a b : L} {z : K} {g : Op K}

private theorem lift_cross {P : L → Prop} (H : Submonoid (Op K)) (w : Op K)
    (hc : ∀ b, P b → ∀ t : K, ∃ v, v ∈ H ∧ x b t * w = w * v) (hg : g ∈ words K P) :
    ∃ v, v ∈ H ∧ g * w = w * v := by
  unfold words at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact ⟨1, H.one_mem, by rw [one_mul, mul_one]⟩
  | mul_left h hh f _ ih =>
    obtain ⟨b,hb,t,rfl⟩ := hh
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,he'⟩ := hc b hb t
    exact ⟨q * p, H.mul_mem hq hp, by rw [mul_assoc, he, ← mul_assoc, he', mul_assoc]⟩

private theorem single_word (ha : Rt a) (hg : g ∈ words K (fun b => b = a)) :
    ∃ t : K, g = x a t := by
  unfold words at hg
  induction hg using Submonoid.closure_induction with
  | one => exact ⟨0, (x_zero K a).symm⟩
  | mem h hh =>
    obtain ⟨b,hb,t,rfl⟩ := hh
    exact ⟨t, by rw [show b = a from hb]⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨t,rfl⟩ := ih
    obtain ⟨u,rfl⟩ := jh
    exact ⟨t + u, x_add a ha t u⟩

variable [CharP K 3]

private theorem root_cross {P : L → Prop} (ha : Rt a)
    (hc : ∀ b, P b → Rt b ∧ a ≠ -b ∧ (Rt (b + a) → P (b + a))) (z : K)
    (hg : g ∈ words K P) : ∃ v, v ∈ words K P ∧ g * x a z = x a z * v := by
  refine lift_cross _ _ ?_ hg
  intro b hb t
  have hx : x b t ∈ words K P := Submonoid.subset_closure ⟨b, hb, t, rfl⟩
  obtain ⟨hr,hne,hs⟩ := hc b hb
  rcases x_comm hr ha hne t z with he | ⟨hsum,he⟩
  · exact ⟨x b t, hx, he⟩
  · have hy : x (b+a) (z * (t * sign K b a)) ∈ words K P :=
      Submonoid.subset_closure ⟨b+a, hs hsum, _, rfl⟩
    exact ⟨_, (words K P).mul_mem hy hx, he.trans (mul_assoc _ _ _)⟩

private theorem word_split {P Q W : L → Prop} (hw : ∀ b, W b → P b ∨ Q b)
    (hp : ∀ a, P a → Rt a)
    (hc : ∀ a, P a → ∀ b, Q b → Rt b ∧ a ≠ -b ∧ (Rt (b + a) → Q (b + a)))
    (hg : g ∈ words K W) : ∃ m n, m ∈ words K P ∧ n ∈ words K Q ∧ g = m * n := by
  unfold words at hg
  induction hg using Submonoid.closure_induction_right with
  | one => exact ⟨1, 1, (words K P).one_mem, (words K Q).one_mem, (one_mul _).symm⟩
  | mul_right f _ h hh ih =>
    obtain ⟨a,ha,z,rfl⟩ := hh
    obtain ⟨m,n,hm,hn,rfl⟩ := ih
    rcases hw a ha with h₁ | h₂
    · have hx : x a z ∈ words K P := Submonoid.subset_closure ⟨a, h₁, z, rfl⟩
      obtain ⟨v,hv,he⟩ := root_cross (hp a h₁) (hc a h₁) z hn
      exact ⟨_, v, (words K P).mul_mem hm hx, hv, by rw [mul_assoc, he, mul_assoc]⟩
    · have hx : x a z ∈ words K Q := Submonoid.subset_closure ⟨a, h₂, z, rfl⟩
      exact ⟨m, _, hm, (words K Q).mul_mem hn hx, mul_assoc _ _ _⟩

private def away (i : I) (b : L) : Prop := Rt b ∧ 0 < ht b ∧ b ≠ e i

private theorem rep_cross (i : I) (hz : z ≠ 0) (hg : g ∈ words K (away i)) :
    ∃ v, v ∈ Upper K ∧ g * rep (e i) z = rep (e i) z * v := by
  refine lift_cross _ _ ?_ hg
  intro b hb t
  obtain ⟨hr,hp,hne⟩ := hb
  obtain ⟨s,_,he⟩ := rep_x (rt_e i) (neg_ne_zero.mpr hz) hr t
  let y := x (ERL.refl (e i) b) (t * (s * (-z) ^ (-ip (e i) b)))
  have hy : y ∈ Upper K :=
    Submonoid.subset_closure ⟨_, ⟨rt_refl (rt_e i) hr, simple_stable i hr hp hne⟩, _, rfl⟩
  have hinv : rep (e i) (-z) * rep (e i) z = 1 := by
    simpa only [neg_neg] using rep_inverse (rt_e i) (-z)
  refine ⟨y, hy, ?_⟩
  calc
    x b t * rep (e i) z =
        rep (e i) z * (rep (e i) (-z) * x b t * rep (e i) z) := by
      rw [← mul_assoc, ← mul_assoc, rep_inverse (rt_e i), one_mul]
    _ = rep (e i) z * y := by
      rw [he, mul_assoc _ (rep (e i) (-z)), hinv, mul_one]

theorem upper_slide (i : I) {z : K} (hz : z ≠ 0) {g : Op K} (hg : g ∈ Upper K) :
    ∃ (u : K) (v : Op K), v ∈ Upper K ∧ g * rep (e i) z = x (e i) u * rep (e i) z * v := by
  have hw (b : L) (hb : Rt b ∧ 0 < ht b) : b = e i ∨ away i b := by
    by_cases h : b = e i
    · exact Or.inl h
    · exact Or.inr ⟨hb.1, hb.2, h⟩
  have hc (a : L) (ha : a = e i) (b : L) (hb : away i b) :
      Rt b ∧ a ≠ -b ∧ (Rt (b + a) → away i (b + a)) := by
    subst a
    obtain ⟨hr,hp,_⟩ := hb
    refine ⟨hr, ?_, fun h => ⟨h, ?_, ?_⟩⟩
    · intro he
      have hh := congrArg ht he
      rw [ht_e, ht_neg] at hh
      omega
    · rw [ht_add, ht_e]
      omega
    · intro he
      have hh := congrArg ht he
      rw [ht_add, ht_e] at hh
      omega
  obtain ⟨m,n,hm,hn,he⟩ := word_split hw (fun a ha => ha.symm ▸ rt_e i) hc hg
  obtain ⟨u,hu⟩ := single_word (rt_e i) hm
  obtain ⟨v,hv,hv'⟩ := rep_cross i hz hn
  exact ⟨u, v, hv, by rw [he, hu, mul_assoc, hv', mul_assoc]⟩

theorem upper_parabolic {g : Op K} (hg : g ∈ Upper K) :
    ∃ (m n : Op K), m ∈ Levi K ∧ n ∈ Outer K ∧ g = m * n := by
  have hw (b : L) (hb : Rt b ∧ 0 < ht b) : levi b ∨ out b := by
    have hmin := rt_pos hb.1 hb.2 6
    have hmax := (degree_bound hb.1).2
    by_cases h : b 6 = 0
    · exact Or.inl ⟨hb.1, h⟩
    · exact Or.inr ⟨hb.1, by omega⟩
  have hc (a : L) (ha : levi a) (b : L) (hb : out b) :
      Rt b ∧ a ≠ -b ∧ (Rt (b + a) → out (b + a)) := by
    refine ⟨hb.1, ?_, fun h => ⟨h, ?_⟩⟩
    · intro he
      have hh := congrFun he 6
      rw [ha.2, Pi.neg_apply, hb.2] at hh
      omega
    · rw [Pi.add_apply, ha.2, hb.2, add_zero]
  exact word_split hw (fun _ h => h.1) hc hg

end ERL
