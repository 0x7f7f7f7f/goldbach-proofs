import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Near

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ} {s l u h L a : ℝ} {x : Fin N → Point d} {o z y : Point d}

theorem penalty_nonneg (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ penalty s r := by
  unfold penalty
  split_ifs <;> positivity

theorem penalty_le (s : ℝ) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    penalty s r ≤ penalty s t := by
  rcases lt_trichotomy 0 s with hp | rfl | hn
  · simp [penalty, hp]
  · simpa [penalty] using hrt
  · simp only [penalty, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

theorem penalty_twice {s r : ℝ} (hs : -2 < s) (hr : 0 ≤ r) :
    penalty s (2*r) ≤ 4 * penalty s r := by
  rcases lt_trichotomy 0 s with hp | rfl | hn
  · simp [penalty, hp]
  · simp only [penalty, lt_self_iff_false, ↓reduceIte]
    linarith
  · simp only [penalty, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 2*r)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -s ≤ (2:ℝ) by linarith)).trans (by norm_num)

theorem scale_triangle (o z y : Point d) (hh : 0 < h) :
    chord o y/h ≤ chord o z/h + chord z y/h := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right (chord_tri o z y) hh.le

theorem base_le_budget (s : ℝ) (hL : 1 ≤ L) (hh : 0 < h) (o z : Point d) :
    (N:ℝ)*h^d ≤ budget s h L d N o z :=
  le_add_of_nonneg_right (penalty_nonneg _
    (add_nonneg (le_trans zero_le_one hL) (div_nonneg (chord_nn o z) hh.le)))

theorem budget_pos (s : ℝ) (hL : 1 ≤ L) (hc : Coarse x l u h) (o z : Point d) :
    0 < budget s h L d N o z :=
  zero_lt_one.trans_le (hc.2.2.1.trans (base_le_budget s hL hc.1 o z))

theorem penalty_in_window (s : ℝ) (hh : 0 < h) (o : Point d) (hy : chord z y/h ≤ L) :
    penalty s (chord o y/h) ≤ budget s h L d N o z := by
  unfold budget
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact penalty_le _ (div_nonneg (chord_nn o y) hh.le)
    (by linarith [scale_triangle o z y hh])

theorem budget_in_window (hs : -2 < s) (hh : 0 < h) (hL : 1 ≤ L)
    (o : Point d) (hy : chord z y/h ≤ L) :
    budget s h L d N o y ≤ 4 * budget s h L d N o z := by
  have h₁ := div_nonneg (chord_nn o y) hh.le
  have h₂ := div_nonneg (chord_nn o z) hh.le
  have he := penalty_le s (show 0 ≤ L + chord o y / h by linarith)
    (show L + chord o y / h ≤ 2*(L + chord o z/h) by
      linarith [scale_triangle o z y hh])
  unfold budget
  linarith [penalty_twice hs (show 0 ≤ L + chord o z/h by linarith),
    show 0 ≤ (N:ℝ)*h^d by positivity]

theorem far_kernel_le (s : ℝ) {r : ℝ} (hr : 1 ≤ r) : kernel s r ≤ 1 := by
  rcases lt_trichotomy 0 s with hp | rfl | hn
  · simp only [kernel, ite_eq_left hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  · simpa [kernel] using (show -Real.log r ≤ 1 by linarith [Real.log_nonneg hr])
  · have := Real.rpow_nonneg (zero_le_one.trans hr) (-s)
    simp only [kernel, ite_eq_right hn.not_gt, ite_eq_right hn.ne]
    linarith

theorem ray_majorant (s a : ℝ) (hL : 1 ≤ L) (hh : 0 < h)
    (hx : ∀ j, sphere (x j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, sphere z → |rayField s h L a x z z| ≤ M := by
  let K := 1 + penalty s (2/h) + penalty s 0
  have hp := penalty_nonneg s (show 0 ≤ 2/h by positivity)
  have hq := penalty_nonneg s le_rfl
  have hK : 1 ≤ K := by unfold K; linarith
  have hK0 : 0 ≤ K := by linarith
  refine ⟨(N:ℝ)*K + |a|, by positivity, fun z hz => ?_⟩
  unfold rayField
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (N:ℝ) * K = ∑ _j : Fin N, K by simp]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hnear
  · simpa using hK0
  · have hlow := kernel_bound s (by positivity : 0 ≤ 2/h) le_rfl
      (div_nonneg (chord_nn z (x j)) hh.le)
      (by simpa using div_le_div_of_nonneg_right (chord_upper hz (hx j)) hh.le)
    rw [abs_le]
    refine ⟨?_, (far_kernel_le s (by linarith)).trans hK⟩
    unfold K
    linarith

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ} {s l u h L a : ℝ} {x : Fin N → Point d} {o z y : Point d}

/-- The particles retained by the hard cutoff. -/
def closeSites (x : Fin N → Point d) (z : Point d) (h L : ℝ) : Finset (Fin N) :=
  univ.filter fun j => chord z (x j) / h ≤ 32*L

theorem near_count (hc : Coarse x l u h) (hL : 1 ≤ L)
    (hsmall : 34*L*h ≤ 2) (hz : sphere z) :
    ((closeSites x z h L).card : ℝ) ≤ u*(32*L)^d * ((N:ℝ)*h^d) := by
  have ht : h < 32*L*h := by nlinarith [hc.1]
  have hq : 32*L*h ≤ 2 := by nlinarith [hc.1]
  have hp := (hc.2.2.2 _ ht hq _ hz).2
  have he : population x z (32*L*h) = ((closeSites x z h L).card : ℝ) := by
    simp only [population, closeSites, div_le_iff₀ hc.1, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  rw [he, mul_pow] at hp
  exact hp.trans_eq (by ring)

theorem nearest_coarse (hc : Coarse x l u h) (hl : 0 < l)
    (hsmall : 2*h ≤ 2) (hz : sphere z) :
    ∃ i, chord z (x i)/h ≤ 2 := by
  have hh := hc.1
  have hp := (hc.2.2.2 (2*h) (by linarith) hsmall _ hz).1
  have hn : 0 < (N:ℝ) := by
    by_contra! H
    nlinarith [hc.2.2.1, show 0 < h^d by positivity]
  by_contra! hfar
  have hempty : population x z (2*h) = 0 := by
    refine sum_eq_zero fun i _ => ite_eq_right ?_
    exact ((lt_div_iff₀ hh).mp (hfar i)).not_ge
  have : 0 < l*((N:ℝ)*(2*h)^d) := by positivity
  linarith

theorem field_split (x : Fin N → Point d) (z y : Point d) (s a h L : ℝ) :
    total s h x y - a =
    rayField s h L a x z y +
    ∑ j ∈ closeSites x z h L, kernel s (chord y (x j)/h) := by
  unfold total rayField closeSites
  rw [sum_filter, sub_add_eq_add_sub, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem scaled_at_site (x : Fin N → Point d) (i : Fin N) (s h : ℝ) :
    scaled s h x i (x i) = total s h x (x i) := by
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    rcases lt_trichotomy 0 s with hp | rfl | hn
    · simp [chord_self, kernel, hp, Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
    · simp [chord_self, kernel]
    · simp [chord_self, kernel, hn.ne, hn.not_gt, Real.zero_rpow (neg_ne_zero.mpr hn.ne)]
  · simp [e]

theorem anchor_sample_upper (hL : 2 ≤ L) (hl : 0 < l) (hu : 0 < u)
    (hc : Coarse x l u h) (hsmall : 34*L*h ≤ 2)
    (ha : Anchor s h x o a) (hz : sphere z) :
    ∃ i, chord z (x i)/h ≤ 2 ∧
      rayField s h L a x z (x i) ≤
        (1+(penalty s 2+penalty s (32*L))*(u*(32*L)^d)) * budget s h L d N o z := by
  have h₁ : 1 ≤ L := by linarith
  have hh := hc.1
  obtain ⟨i,hi⟩ := nearest_coarse hc hl (by nlinarith) hz
  refine ⟨i,hi,?_⟩
  let B := penalty s 2 + penalty s (32*L)
  have hL0 : 0 < L := by linarith
  have hB : 0 ≤ B := add_nonneg (penalty_nonneg _ (by norm_num))
    (penalty_nonneg _ (by positivity))
  have hlow : -(B * ((closeSites x z h L).card : ℝ)) ≤
      ∑ j ∈ closeSites x z h L, kernel s (chord (x i) (x j)/h) := by
    rw [mul_comm B]
    have he : ∑ _j ∈ closeSites x z h L, -B =
        -(((closeSites x z h L).card : ℝ) * B) := by simp
    rw [← he]
    refine sum_le_sum fun j hj => ?_
    have hdist := (mem_filter.mp hj).2
    have ht := scale_triangle (x i) z (x j) hh
    rw [chord_symm (x i) z] at ht
    have hj' : chord (x i) (x j)/h ≤ 2 + 32*L := by linarith
    simpa only [B, neg_add_rev, sub_eq_add_neg, add_comm] using
      kernel_bound s (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 32*L)
        (div_nonneg (chord_nn (x i) (x j)) hh.le) hj'
  have hc' := (near_count hc h₁ hsmall hz).trans
    (mul_le_mul_of_nonneg_left (base_le_budget s h₁ hh o z) (by positivity))
  have hi' := (ha.1 i).trans (penalty_in_window (N := N) s hh o (hi.trans hL))
  rw [scaled_at_site, field_split x z _ s a h L] at hi'
  change -( (penalty s 2 + penalty s (32*L)) * _) ≤ _ at hlow
  linarith only [hi', hlow, mul_le_mul_of_nonneg_left hc' hB]

theorem selectable_near (hsd : s < (d:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {h : ℝ}, 0 < h → h ≤ 2 →
      ∀ z : Point d, sphere z → ∀ x : Fin N → Point d,
      (∀ i, sphere (x i)) → ∀ I : Finset (Fin N),
      ∃ y : Point d, sphere y ∧ chord z y ≤ h ∧ (0 ≤ s → ∀ i, y ≠ x i) ∧
        ∑ i ∈ I, kernel s (chord y (x i)/h) ≤ C * I.card := by
  rcases le_or_gt 0 s with hp | hn
  · obtain ⟨C,hC,h⟩ := near_average hp hsd
    refine ⟨C,hC,?_⟩
    intro N h' hh hu z hz x hx I
    obtain ⟨y,hy,he,hj,hi⟩ := h hh hu z hz x hx I
    exact ⟨y,hy,he,fun _ => hj,hi⟩
  · refine ⟨1,zero_lt_one,?_⟩
    intro N h hh _ z hz x _ I
    refine ⟨z,hz,by simpa [chord_self] using hh.le,fun hpos => (hn.not_ge hpos).elim,?_⟩
    refine le_trans (b := 0) (sum_nonpos fun i _ => ?_) (by positivity)
    simpa [kernel,hn.not_gt,hn.ne] using
      Real.rpow_nonneg (div_nonneg (chord_nn z (x i)) hh.le) (-s)

/-- Upper and lower measurements within scaled radius two of every center.
The same far source set is used for both samples. -/
theorem anchor_samples (hsd : s < (d:ℝ)) (hL : 2 ≤ L) (hl : 0 < l) (hu : 0 < u) :
    ∃ H : ℝ, 0 < H ∧
    ∀ {N : ℕ} {x : Fin N → Point d} {h a : ℝ} {o z : Point d},
      (∀ i, sphere (x i)) → Coarse x l u h → 34*L*h ≤ 2 →
      Anchor s h x o a → sphere z →
        (∃ y, sphere y ∧ chord z y/h ≤ 2 ∧
          rayField s h L a x z y ≤ H * budget s h L d N o z) ∧
        (∃ y, sphere y ∧ chord z y/h ≤ 2 ∧
          -(H * budget s h L d N o z) ≤ rayField s h L a x z y) := by
  obtain ⟨C,hC,hnear⟩ := selectable_near hsd
  let A := 1+(penalty s 2+penalty s (32*L))*(u*(32*L)^d)
  let B := 1+C*(u*(32*L)^d)
  have hL0 : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max A B, hB.trans_le (le_max_right _ _), ?_⟩
  intro n X h a o z hx hc hh ha hz
  have hw := budget_pos s h₁ hc o z
  constructor
  · obtain ⟨i,hi,hy⟩ := anchor_sample_upper hL hl hu hc hh ha hz
    exact ⟨X i,hx i,hi,hy.trans (mul_le_mul_of_nonneg_right (le_max_left A B) hw.le)⟩
  · obtain ⟨y,hy,he,hgood,hcost⟩ := hnear hc.1 hc.2.1 z hz X hx (closeSites X z h L)
    have ht := (div_le_one hc.1).mpr he
    refine ⟨y,hy, ht.trans (by norm_num), ?_⟩
    have hm := penalty_in_window (N := n) s hc.1 o (ht.trans h₁)
    have hv := ha.2 y hy hgood
    rw [field_split X z _ s a h L] at hv
    have hk := (near_count hc h₁ hh hz).trans (mul_le_mul_of_nonneg_left
      (base_le_budget s h₁ hc.1 o z) (by positivity))
    have hu' := mul_le_mul_of_nonneg_right (le_max_right A B) hw.le
    unfold B at hu' ⊢
    linarith only [hu', hm, hv, hcost, mul_le_mul_of_nonneg_left hk hC.le]

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange

private theorem annulus_kernel (s L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ∈ Set.Icc (1:ℝ) (34*L), |kernel s r| ≤ K := by
  have hn : ∀ r ∈ Set.Icc (1:ℝ) (34*L), id r ≠ 0 :=
    fun _ hr => (zero_lt_one.trans_le hr.1).ne'
  have hc : ContinuousOn (fun r => kernel s r) (Set.Icc 1 (34*L)) := by
    unfold kernel
    split_ifs
    · exact continuousOn_id.rpow_const fun r hr => Or.inl (hn r hr)
    · exact (continuousOn_id.log hn).neg
    · exact (continuousOn_id.rpow_const fun r hr => Or.inl (hn r hr)).neg
  obtain ⟨K,hK,hb⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨K,hK,fun r hr => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hb _ (Set.mem_image_of_mem _ hr)

/-- The two cutoffs can disagree only away from the kernel singularity
and inside the enlarged cap about the original center. -/
private theorem annulus_switch {s L K p q : ℝ} (hL : 1 ≤ L) (hK : 0 < K)
    (hb : ∀ r ∈ Set.Icc (1:ℝ) (34*L), |kernel s r| ≤ K)
    (hpq : p ≤ L + q) (hqp : q ≤ L + p) :
    |(if p ≤ 32*L then 0 else kernel s q) - (if q ≤ 32*L then 0 else kernel s q)| ≤
      K * (if p ≤ 34*L then 1 else 0) := by
  have hz : 0 ≤ K * (if p ≤ 34*L then 1 else 0) :=
    mul_nonneg hK.le (by split <;> norm_num)
  by_cases hp : p ≤ 32*L <;> by_cases hq : q ≤ 32*L
  · simpa only [ite_eq_left hp, ite_eq_left hq, sub_self, abs_zero] using hz
  · have hr : p ≤ 34*L := by linarith
    rw [ite_eq_left hp, ite_eq_right hq, zero_sub, abs_neg, ite_eq_left hr, mul_one]
    exact hb q ⟨by linarith, by linarith⟩
  · have hr : p ≤ 34*L := by linarith
    rw [ite_eq_right hp, ite_eq_left hq, sub_zero, ite_eq_left hr, mul_one]
    exact hb q ⟨by linarith, by linarith⟩
  · simpa only [ite_eq_right hp, ite_eq_right hq, sub_self, abs_zero] using hz

theorem ray_change {d : ℕ} (s : ℝ) {u L : ℝ} (hu : 0 < u) (hL : 1 ≤ L) :
    ∃ E : ℝ, 0 < E ∧ ∀ {N : ℕ} {x : Fin N → Point d} {l h : ℝ},
      Coarse x l u h → 34*L*h ≤ 2 →
      ∀ (a : ℝ) (z y : Point d), sphere z → chord z y/h ≤ L →
        |rayField s h L a x z y - rayField s h L a x y y| ≤ E*((N:ℝ)*h^d) := by
  obtain ⟨K,hK,hb⟩ := annulus_kernel s L
  have hL0 := zero_lt_one.trans_le hL
  refine ⟨K*u*(34*L)^d, by positivity, ?_⟩
  intro N x l h hc hsmall a z y hz hzy
  have hh := hc.1
  have hr := lt_mul_of_one_lt_left hh (show 1 < 34*L by linarith)
  have hpop := (hc.2.2.2 _ hr hsmall z hz).2
  unfold rayField
  rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ K * population x z (34*L*h) := by
      rw [population, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h₁ := div_le_div_of_nonneg_right (chord_tri z y (x j)) hh.le
      have h₂ := div_le_div_of_nonneg_right (chord_tri y z (x j)) hh.le
      rw [add_div] at h₁
      rw [chord_symm y z, add_div] at h₂
      simpa only [div_le_iff₀ hh] using
        annulus_switch hL hK hb (h₁.trans (add_le_add_left hzy _))
          (h₂.trans (add_le_add_left hzy _))
    _ ≤ K * (u*((N:ℝ)*(34*L*h)^d)) := mul_le_mul_of_nonneg_left hpop hK.le
    _ = _ := by rw [mul_pow (34*L) h]; ring

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange
variable {d : ℕ}

private theorem transport_pair (x z v : Point d) (a b c : ℝ) :
    dot x (fun j => (a * z j + b * v j) / c) = (a * dot x z + b * dot x v) / c := by
  unfold dot
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem transport_sq (z v : Point d) (a b c : ℝ) :
    dot (fun j => (a * z j + b * v j) / c) (fun j => (a * z j + b * v j) / c) =
      (a^2 * dot z z + 2*a*b * dot z v + b^2 * dot v v) / c^2 := by
  unfold dot
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem transport_unit {z : Point d} (hz : sphere z) : dot z z = 1 := by
  simpa only [sphere, dot, pow_two] using hz

private theorem transport_den (v : Point d) (t : ℝ) :
    1 ≤ 1 + dot v v / 4 * t * t := by
  rw [mul_assoc]
  have h : 0 ≤ dot v v := sum_nonneg fun _ _ => mul_self_nonneg _
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg h (by norm_num)) (mul_self_nonneg t))

theorem ray_zero (z v : Point d) : ray z v 0 = z := by
  funext j
  simp [ray]

theorem ray_sphere {z v : Point d} (hz : sphere z) (hv : dot z v = 0) (t : ℝ) :
    sphere (ray z v t) := by
  have hden := (lt_of_lt_of_le zero_lt_one (transport_den v t)).ne'
  have hu : dot (ray z v t) (ray z v t) = 1 := by
    unfold ray
    rw [transport_sq, transport_unit hz, hv, div_eq_iff (pow_ne_zero 2 hden)]
    ring
  simpa only [sphere, dot, pow_two] using hu

theorem chord_ray_sq {z v : Point d} (hz : sphere z) (hv : dot z v = 0) (t : ℝ) :
    chord z (ray z v t) ^ 2 = dot v v * t^2 / (1 + dot v v / 4 * t * t) := by
  rw [chord_sq_dot hz (ray_sphere hz hv t)]
  unfold ray
  rw [transport_pair, transport_unit hz, hv]
  have hden := (lt_of_lt_of_le zero_lt_one (transport_den v t)).ne'
  rw [eq_div_iff hden, sub_mul, mul_assoc 2, div_mul_cancel₀ _ hden]
  ring

theorem chord_ray_le {z v : Point d} (hz : sphere z) (hv : dot z v = 0)
    (hvv : dot v v ≤ 1) (t : ℝ) : chord z (ray z v t) ≤ |t| := by
  apply le_of_sq_le_sq _ (abs_nonneg t)
  rw [sq_abs, chord_ray_sq hz hv, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (transport_den v t))]
  rw [mul_comm (t^2)]
  exact mul_le_mul_of_nonneg_right (hvv.trans (transport_den v t)) (sq_nonneg t)

theorem exists_ray {z y : Point d} (hz : sphere z) (hy : sphere y)
    (hp : 0 < chord z y) (hc : chord z y ≤ 1) :
    ∃ v : Point d, dot z v = 0 ∧ dot v v ≤ 1 ∧
      ∃ r ∈ Set.Icc (0:ℝ) (2 * chord z y), ray z v r = y := by
  let c := dot z y
  have hsq : chord z y ^ 2 = 2 - 2*c := chord_sq_dot hz hy
  have hc0 : 0 ≤ c := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg (chord z y)]
  have hd : 0 < 1+c := by positivity
  let v : Point d := fun j => (-c * z j + 1 * y j) / chord z y
  let r := 2 * chord z y / (1+c)
  have ht : dot z v = 0 := by
    unfold v
    rw [transport_pair, transport_unit hz]
    unfold c
    ring
  have hm : dot v v = (1+c)/2 := by
    unfold v
    rw [transport_sq, transport_unit hz, transport_unit hy, div_eq_iff (pow_ne_zero 2 hp.ne'), hsq]
    unfold c
    ring
  have hw : dot v v / 4 * r * r = (1-c)/(1+c) := by
    calc
      _ = chord z y ^ 2 / (2 * (1+c)) := by
        rw [hm]
        unfold r
        field_simp
        ring
      _ = _ := by rw [hsq]; field_simp
  refine ⟨v, ht, by rw [hm]; linarith, r, ⟨by unfold r; positivity, ?_⟩, ?_⟩
  · exact div_le_self (by positivity) (by linarith)
  · funext j
    unfold ray
    apply (div_eq_iff (lt_of_lt_of_le zero_lt_one (transport_den v r)).ne').2
    rw [hw]
    unfold v r
    field_simp
    ring

end PotentialRange
end

noncomputable section
open Finset Filter Topology
namespace PotentialRange
variable {d N : ℕ} {s l u h L a : ℝ} {x : Fin N → Point d} {o z y : Point d}

/-- A local improvement of every weighted bound yields a uniform one. -/
theorem weighted_contraction {α : Type*} {S : Set α} (hne : S.Nonempty)
    {w f : α → ℝ} (hw : ∀ z ∈ S, 1 ≤ w z)
    (hb : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ S, |f z| ≤ A)
    {B : ℝ}
    (step : ∀ M : ℝ, 0 ≤ M → (∀ z ∈ S, |f z| ≤ M*w z) →
      ∀ z ∈ S, |f z| ≤ (M/4+B)*w z) :
    ∀ z ∈ S, |f z| ≤ (4*B/3)*w z := by
  let R := (fun z => |f z| / w z) '' S
  let M := sSup R
  have wh (z) (hz : z ∈ S) : 0 < w z := zero_lt_one.trans_le (hw z hz)
  have hbdd : BddAbove R := by
    obtain ⟨A,hA,hf⟩ := hb
    refine ⟨A,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (div_le_iff₀ (wh z hz)).mpr ((hf z hz).trans (le_mul_of_one_le_right hA (hw z hz)))
  have upper (z) (hz : z ∈ S) : |f z| / w z ≤ M :=
    le_csSup hbdd ⟨z,hz,rfl⟩
  have hM : 0 ≤ M := by
    obtain ⟨z,hz⟩ := hne
    exact (div_nonneg (abs_nonneg _) (wh z hz).le).trans (upper z hz)
  have hq : M ≤ M/4+B := by
    have better := step M hM fun z hz => (div_le_iff₀ (wh z hz)).mp (upper z hz)
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (div_le_iff₀ (wh z hz)).mpr (better z hz)
  intro z hz
  exact (div_le_iff₀ (wh z hz)).mp ((upper z hz).trans (by linarith))

theorem ray_parameter (hh : 0 < h) (hL : 1 ≤ L) (hz : sphere z) (hy : sphere y)
    (hle : chord z y ≤ 1) :
    ∃ v : Point d, dot z v = 0 ∧ dot v v ≤ 1 ∧
      ∃ t ∈ Set.Icc (0:ℝ) (2 * (chord z y / h) / L), ray z v (h*(L*t)) = y := by
  have hLp := zero_lt_one.trans_le hL
  by_cases e : z = y
  · subst y
    refine ⟨0,by simp [dot],by simp [dot],0,?_,?_⟩
    · simp [chord_self]
    · simp [ray_zero]
  obtain ⟨v,hv,hvv,r,⟨hr,hb⟩,he⟩ := exists_ray hz hy (chord_pos e) hle
  refine ⟨v,hv,hvv,(r/h)/L,⟨by positivity,?_⟩,?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb hh.le) hLp.le
  · rw [mul_div_cancel₀ _ hLp.ne', mul_div_cancel₀ _ hh.ne']
    exact he

theorem inner_ray (hh : 0 < h) (hL : 1 ≤ L) (hz : sphere z)
    {v : Point d} (hv : dot z v = 0) (hvv : dot v v ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    chord z (ray z v (h*(L*t))) / h ≤ L := by
  have hLp := zero_lt_one.trans_le hL
  rw [div_le_iff₀ hh]
  refine (chord_ray_le hz hv hvv _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hh.le (mul_nonneg hLp.le ht.1)), mul_comm L h]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hLp.le ht.2) hh.le

theorem transported_value {E M : ℝ} (hE : 0 < E) (hM : 0 ≤ M)
    (hs : -2 < s) (hL : 1 ≤ L) (hc : Coarse x l u h)
    (ht : chord z y/h ≤ L)
    (hmove : |rayField s h L a x z y - rayField s h L a x y y| ≤ E*((N:ℝ)*h^d))
    (hmajor : |rayField s h L a x y y| ≤ M*budget s h L d N o y) :
    |rayField s h L a x z y| ≤ (4*M+E) * budget s h L d N o z := by
  have hm := hmajor.trans (mul_le_mul_of_nonneg_left
    (budget_in_window hs hc.1 hL o ht) hM)
  have he := hmove.trans (mul_le_mul_of_nonneg_left (base_le_budget s hL hc.1 o z) hE.le)
  linarith only [hm, (abs_sub_abs_le_abs_sub _ _).trans he]
def curve (s h L a : ℝ) (x : Fin N → Point d) (z v : Point d) (t : ℝ) :=
  rayField s h L a x z (ray z v (h*(L*t)))

/-- A single short path estimate controls both values measured by the two
local witnesses as well as all first differences on the unit ball. -/
theorem ray_capture {ε A B C : ℝ} (hε : ε ≤ 1) (hL : 1 ≤ L)
    (hεL : 4 ≤ ε*L) (hh : 0 < h) (hsmall : 2*h ≤ 1)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : sphere z) (hy : sphere y) (hyz : chord z y / h ≤ 2)
    (hcurve : ∀ v : Point d, dot z v = 0 → dot v v ≤ 1 →
      (∀ t ∈ Set.Icc (0:ℝ) ε, |curve s h L a x z v t - curve s h L a x z v 0| ≤ A/16+C*B) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, |curve s h L a x z v t - curve s h L a x z v 0| ≤ C*(A+B)*t) :
    |rayField s h L a x z y - rayField s h L a x z z| ≤ A/16+C*B ∧
    |rayField s h L a x z y - rayField s h L a x z z| ≤ 2*C*(A+B)*(chord z y / h) := by
  have hle := ((div_le_iff₀ hh).mp hyz).trans hsmall
  obtain ⟨v,hv,hv',t,⟨ht,htd⟩,he⟩ := ray_parameter hh hL hz hy hle
  have htε : t ≤ ε := htd.trans ((div_le_iff₀ (zero_lt_one.trans_le hL)).mpr (by linarith))
  obtain ⟨h₁,h₂⟩ := hcurve v hv hv'
  have hshort := h₁ t ⟨ht,htε⟩
  have hdiff := h₂ t ⟨ht,htε.trans hε⟩
  simp only [curve, mul_zero, ray_zero, he] at hshort hdiff
  refine ⟨hshort,hdiff.trans ?_⟩
  have ht' : t ≤ 2 * (chord z y / h) :=
    (le_mul_of_one_le_right ht hL).trans ((le_div_iff₀ (zero_lt_one.trans_le hL)).mp htd)
  exact (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ C*(A+B))).trans_eq (by ring)

theorem two_witnesses {g : Point d → ℝ} {A B : ℝ}
    (hu : ∃ y, sphere y ∧ chord z y/h ≤ 2 ∧ g y ≤ B)
    (hl : ∃ y, sphere y ∧ chord z y/h ≤ 2 ∧ -B ≤ g y)
    (ho : ∀ y, sphere y → chord z y/h ≤ 2 → |g y - g z| ≤ A) : |g z| ≤ A+B := by
  obtain ⟨y,hy,hd,hmax⟩ := hu
  obtain ⟨w,hw,hq,hmin⟩ := hl
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (ho w hw hq)).2],
    by linarith [(abs_le.mp (ho y hy hd)).1]⟩

end PotentialRange
end
