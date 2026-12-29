import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RootOrder
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.EicConjugate

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {K : Type} [Field K] {a : L} {g h : Op K}

theorem rv_mem_cone (K : Type) [Field K] (ha : Rt a) : rv K a ∈ Cone K := by
  constructor
  · intro hv
    have hc := coord_rv K a ha
    rw [hv, coord_zero, ite_eq_left rfl] at hc
    exact zero_ne_one hc
  · intro v
    refine ⟨2 * coord v (-a), ?_⟩
    rw [ad_rv K ha, ← mul_apply_eq_comp, rootOp_sq K ha, LinearMap.smul_apply, mul_smul]
    rfl

/-- The root action intertwines adjoints. Its inverse allows the test vector
in the cone condition to vary over the entire space. -/
theorem x_mem_cone_of_unit (h2 : IsUnit (2 : K)) (ha : Rt a) (t : K)
    {v : Space K} (hv : v ∈ Cone K) : x a t v ∈ Cone K := by
  have hinv (s : K) (w : Space K) : x a s (x a (-s) w) = w := by
    rw [← mul_apply_eq_comp, x_add a ha, add_neg_cancel, x_zero, one_apply_eq_self]
  constructor
  · intro hz
    have hh := hinv (-t) v
    rw [neg_neg, hz, map_zero] at hh
    exact hv.1 hh.symm
  · intro y
    have had (w : Space K) : x a t (ad v w) = ad (x a t v) (x a t w) :=
      congrArg (fun f : Op K => f w) (x_ad_of_unit h2 ha t v)
    obtain ⟨s, hs⟩ := hv.2 (x a (-t) y)
    refine ⟨s, ?_⟩
    have hm := congrArg (fun w => x a t w) hs
    rw [had, had, hinv, map_smul] at hm
    exact hm

theorem x_mem_cone [CharZero K] (ha : Rt a) (t : K) {v : Space K} (hv : v ∈ Cone K) :
    x a t v ∈ Cone K :=
  x_mem_cone_of_unit (show (2 : K) ≠ 0 by norm_num).isUnit ha t hv

/-- A lower operator preserves the cone and fixes the leading coordinates
of every vector in the filtration by height. -/
def Lower (g : Op K) : Prop :=
  (∀ v ∈ Cone K, g v ∈ Cone K) ∧
    ∀ (d : ℤ) (v : Space K), (∀ A : Letter, d < degree A → axis K A v = 0) →
      ∀ B : Letter, d ≤ degree B → axis K B (g v) = axis K B v

theorem lower_one (K : Type) [Field K] : Lower (1 : Op K) :=
  ⟨fun _ hv => hv, fun _ _ _ _ _ => rfl⟩

theorem Lower.mul (hg : Lower g) (hh : Lower h) : Lower (g * h) := by
  refine ⟨fun v hv => hg.1 _ (hh.1 v hv), ?_⟩
  intro d v hv B hB
  have hbound (A : Letter) (hA : d < degree A) : axis K A (h v) = 0 :=
    (hh.2 d v hv A hA.le).trans (hv A hA)
  exact (hg.2 d (h v) hbound B hB).trans (hh.2 d v hv B hB)

theorem lower_rv_mem (hg : Lower g) (ha : Rt a) : g (rv K a) ∈ Cone K :=
  hg.1 _ (rv_mem_cone K ha)

private theorem lower_axis_basis (K : Type) [Field K] (A B : Letter) :
    axis K B (basisV K A) = if B = A then 1 else 0 := by
  rcases A with a | i <;> rcases B with b | j
  · simp [axis, basisV, rv, Subtype.ext_iff]
  · simp [axis, basisV, rv]
  · simp [axis, basisV, cor, cart]
  · by_cases h : j = i
    · subst j
      simp [axis, basisV, cor, cart, e]
    · simp [axis, basisV, cor, cart, e, h, Ne.symm h]

theorem lower_axis (hg : Lower g) {A B : Letter} (h : degree A ≤ degree B) :
    axis K B (g (basisV K A)) = if B = A then 1 else 0 := by
  have hv (C : Letter) (hc : degree A < degree C) : axis K C (basisV K A) = 0 := by
    have hn : C ≠ A := fun he => hc.ne (congrArg degree he.symm)
    rw [lower_axis_basis, ite_eq_right hn]
  rw [hg.2 (degree A) _ hv B h, lower_axis_basis]

private theorem lower_coord_out {d : ℤ} {v : Space K}
    (hv : ∀ A : Letter, d < degree A → axis K A v = 0)
    {b : L} (hb : d < ht b) : coord v b = 0 := by
  by_cases hr : Rt b
  · rw [coord_rt _ hr]
    exact hv (.inl ⟨b, hr⟩) hb
  · exact coord_not _ hr

private theorem lower_root_axis (hp : 0 < ht a) (t : K) {d : ℤ} {v : Space K}
    (hv : ∀ A : Letter, d < degree A → axis K A v = 0)
    (b : Root) (hb : d ≤ ht b.val) :
    coord (x (-a) t v) b.val = coord v b.val := by
  have hs : coord v (b.val - -a) = 0 := by
    apply lower_coord_out hv
    rw [sub_neg_eq_add, ht_add]
    omega
  rw [x_apply]
  simp only [coord_add, coord_smul, coord_rootOp _ _ b.property, coord_rv K _ b.property,
    hs, neg_neg, mul_zero, add_zero]
  by_cases he : b.val = -a
  · rw [he, ht_neg] at hb
    have hd : d < 0 := by omega
    have hc : v.1 = 0 := funext fun i => hv (.inr i) hd
    have hr : coord v a = 0 := lower_coord_out hv (hd.trans hp)
    simp [he, hc, hr]
  · simp [he]

theorem lower_x [CharZero K] (ha : Rt a) (hp : Positive a) (t : K) :
    Lower (x (-a) t) := by
  refine ⟨fun _ hv => x_mem_cone (rt_neg ha) t hv, ?_⟩
  intro d v hv B hB
  rcases B with b | i
  · have hc := lower_root_axis hp.ht_pos t hv b hB
    rw [coord_rt _ b.property, coord_rt _ b.property] at hc
    exact hc
  · change d ≤ 0 at hB
    have hz : coord v a = 0 := lower_coord_out hv (hB.trans_lt hp.ht_pos)
    change (x (-a) t v).1 i = v.1 i
    simp [x_apply, rootOp, rv, hz]

end ACG
