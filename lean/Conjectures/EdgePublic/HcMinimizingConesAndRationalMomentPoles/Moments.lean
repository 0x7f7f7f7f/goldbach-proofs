import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Exchange

noncomputable section
open scoped Classical
open Finset
namespace ConeGF
namespace MomentProof

variable {r k a : ℕ}

private theorem hs_mul {α β : Type} {f : α → ℝ} {g : β → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) (hp : 0 ≤ f) (hq : 0 ≤ g) :
    HasSum (fun z : α × β => f z.1 * g z.2) (u * v) :=
  hf.mul hg (Summable.mul_of_nonneg hf.summable hg.summable hp hq)

private theorem geom (x : Fin k → ℝ) (hx : ∀ j, 0 < x j) :
    HasSum (fun z : N k => ∏ j, Real.exp (-x j) ^ z j)
      (∏ j, (1 - Real.exp (-x j))⁻¹) := by
  induction k with
  | zero =>
    simp [N]
  | succ k ih =>
    have h := ih (fun j => x j.succ) (fun j => hx j.succ)
    have h0 := hasSum_geometric_of_lt_one (Real.exp_pos (-x 0)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hx 0)))
    have hn : 0 ≤ (fun z : N k => ∏ j : Fin k, Real.exp (-x j.succ) ^ z j) := by
      intro z
      exact prod_nonneg fun j _ => pow_nonneg (Real.exp_pos _).le _
    have hn0 : 0 ≤ (fun i : ℕ => Real.exp (-x 0) ^ i) :=
      fun i => pow_nonneg (Real.exp_pos _).le i
    have hm := hs_mul h0 h hn0 hn
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).hasSum_iff.mp
    refine hm.congr_fun ?_
    rintro ⟨i, z⟩
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private theorem den_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))

private theorem upper_factor {x b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ 1)
    (hx : b * d ≤ x) : (1 - Real.exp (-x))⁻¹ * d ≤ 1 + b⁻¹ := by
  have hx' := lt_of_lt_of_le (mul_pos hb hd) hx
  have h : (x + 1) * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x), one_mul]
    exact Real.add_one_le_exp x
  rw [inv_mul_le_iff₀ (den_pos hx')]
  have h1 : d * (x+1) ≤ (1+b⁻¹) * x := by
    have h2 : d ≤ b⁻¹ * x := (le_inv_mul_iff₀ hb).mpr hx
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < x+1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (show x ≤ (1 - Real.exp (-x)) * (x+1) by nlinarith)
    (show 0 ≤ 1+b⁻¹ by positivity)
  exact h1.trans (by simpa only [mul_comm, mul_assoc, mul_left_comm] using h2)

private theorem lower_factor {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    1 ≤ b * (1 - Real.exp (-(b*d)))⁻¹ * d := by
  rw [mul_right_comm, le_mul_inv_iff₀ (den_pos (mul_pos hb hd))]
  linarith [Real.add_one_le_exp (-(b*d))]

private theorem upper_product (e b : Fin k → ℝ) (he : ∀ j, 0 ≤ e j) (hb : ∀ j, 0 < b j)
    (ha : #{j | e j = 0} ≤ a) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → d ≤ 1 →
      (∏ j, (1 - Real.exp (-(e j + b j*d)))⁻¹) * d^a ≤ C := by
  let t := fun j => if e j = 0 then b j else e j
  refine ⟨∏ j, (1 + (t j)⁻¹), ?_⟩
  intro d hd hd'
  let f := fun j => (1 - Real.exp (-(e j + b j*d)))⁻¹
  have hf : ∀ j, 0 ≤ f j := fun j =>
    (inv_pos.mpr (den_pos (add_pos_of_nonneg_of_pos (he j) (mul_pos (hb j) hd)))).le
  let g := fun j => if e j = 0 then d else 1
  have hprod : ∏ j, g j = d ^ #{j | e j = 0} := by
    simp [g, prod_ite]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd' ha)
    (prod_nonneg (s := univ) fun j _ => hf j)).trans ?_
  rw [← hprod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => mul_nonneg (hf j) ?_) ?_
  · dsimp [g]
    split <;> positivity
  · intro j _
    by_cases hj : e j = 0
    · simp only [g, t, hj, ite_true]
      exact upper_factor (hb j) hd hd' (le_add_of_nonneg_left (he j))
    · simp only [g, t, hj, ite_false]
      exact upper_factor (lt_of_le_of_ne (he j) (Ne.symm hj)) zero_lt_one le_rfl
        (by rw [mul_one]; exact le_add_of_nonneg_right (mul_pos (hb j) hd).le)

private theorem L_comb (w : N r) (D : ℕ) (u : Fin k → N r) (z : E k) :
    L w D (comb u z) = ∑ j, z j * L w D (X (u j)) := by
  simp only [L, comb, mul_sum, ← mul_div_assoc, ← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

private theorem L_pos {D : ℕ} (hD : 0 < D) {w : N r} {u : Fin k → N r}
    (hinj : Function.Injective (comb u)) (hf : ∀ j, face w (u j)) (j : Fin k) :
    0 < L w D (X (u j)) := by
  have hne : ∃ i, u j i ≠ 0 := by
    by_contra! h
    have he : comb u (fun l => if j = l then 1 else 0) = comb u 0 := by
      funext i
      simp [comb, ite_mul, X, h]
    simpa using congrFun (hinj he) j
  obtain ⟨i, hi⟩ := hne
  have hwi := Nat.pos_of_ne_zero (mt (hf j i) hi)
  refine div_pos (sum_pos' (fun _ _ => by unfold X; positivity) ?_) (by positivity)
  exact ⟨i, mem_univ _, mul_pos (by exact_mod_cast hwi) (by unfold X; positivity)⟩

private theorem restrict_flat {w : N r} {D : ℕ} {H : E r → ℝ} {c : ℚ}
    {u : Fin k → N r} (hinj : Function.Injective (comb u)) (hf : ∀ j, face w (u j))
    (hH : ∀ z : E k, (∀ j, 0 ≤ z j) → H (comb u z) = ∑ j, z j * H (X (u j)))
    (ι : Fin a → Fin k) (hi : Function.Injective ι)
    (he : ∀ j, H (X (u (ι j))) = (c:ℝ) * L w D (X (u (ι j)))) :
    flat w D H c (u ∘ ι) := by
  let t := fun z : E a => Function.extend ι z (0 : E k)
  have ht (z : E a) (i : Fin k) (h : i ∉ Set.range ι) : t z i = 0 := by
    simp [t, show ¬∃ j, ι j = i from h]
  have heq (z : E a) : comb (u ∘ ι) z = comb u (t z) := by
    funext i
    refine Fintype.sum_of_injective ι hi _ _ ?_ ?_
    · intro j hj
      rw [ht z j hj, zero_mul]
    · intro j
      simp [t, hi.extend_apply]
  refine ⟨fun j => hf _, ?_, ?_⟩
  · intro z y h
    rw [heq, heq] at h
    funext i
    simpa [t, hi.extend_apply] using congrFun (hinj h) (ι i)
  · intro z hz
    have htz (i : Fin k) : 0 ≤ t z i := by
      by_cases h : i ∈ Set.range ι
      · obtain ⟨j,rfl⟩ := h
        simpa [t, hi.extend_apply] using hz j
      · exact (ht z i h).ge
    rw [heq, hH _ htz, L_comb, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := h
      rw [he j, mul_left_comm]
    · simp [ht z i h]

private def grid (u : Fin k → N r) (z : N k) : N r :=
  fun i => ∑ j, z j * u j i

private theorem grid_X (u : Fin k → N r) (z : N k) :
    X (grid u z) = comb u (X z) := by
  funext i
  simp [grid, comb, X]

private theorem grid_inj {u : Fin k → N r} (hi : Function.Injective (comb u)) :
    Function.Injective (grid u) := by
  intro z y h
  have hx := congrArg X h
  rw [grid_X, grid_X] at hx
  funext i
  simpa [X] using congrFun (hi hx) i

variable {D q : ℕ} {w : N r} {H : E r → ℝ} {c : ℚ} {μ : N r → ℝ}

private def slope (w : N r) (D q : ℕ) (n : N r) : ℝ :=
  Real.log q * L w D (X n)

private def rate (w : N r) (D q : ℕ) (H : E r → ℝ) (s : ℝ) (n : N r) : ℝ :=
  Real.log q * (H (X n) - s * L w D (X n))

private def ray (w : N r) (D q : ℕ) (H : E r → ℝ) (s : ℝ) (u : Fin k → N r) (z : N k) :=
  ∏ j, Real.exp (-rate w D q H s (u j)) ^ z j

private def mass (w : N r) (D q : ℕ) (μ : N r → ℝ) (s : ℝ) (n : N r) :=
  if face w n then tail μ n * (q:ℝ)^(s * L w D (X n)) else 0

private theorem mass_nonneg (hμ : ∀ n, 0 ≤ μ n) (s : ℝ) (n : N r) :
    0 ≤ mass w D q μ s n := by
  unfold mass
  split
  · refine mul_nonneg (tsum_nonneg ?_) (by positivity)
    intro y
    split <;> simp [hμ]
  · exact le_rfl

private theorem rate_nn (hq : 2 ≤ q) (hm : ∀ x ∈ Q r, (c:ℝ) * L w D x ≤ H x)
    {s : ℝ} (hs : s ≤ c) (n : N r) : 0 ≤ rate w D q H s n := by
  have hl : 0 ≤ L w D (X n) := by unfold L X; positivity
  refine mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))) ?_
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hs hl).trans
    (hm _ (show X n ∈ Q r from fun i => Nat.cast_nonneg _)))

private theorem rate_eq (hq : 2 ≤ q) (s : ℝ) (n : N r) :
    (q:ℝ)^(-H (X n)) * (q:ℝ)^(s * L w D (X n)) = Real.exp (-rate w D q H s n) := by
  have hp : 0 < (q:ℝ) := by positivity
  rw [← Real.rpow_add hp, Real.rpow_def_of_pos hp]
  unfold rate
  congr 1
  ring

private theorem rate_lin (u : Fin k → N r) (s : ℝ) (z : E k) (n : N r)
    (hx : X n = comb u z)
    (hl : H (comb u z) = ∑ j, z j * H (X (u j))) :
    rate w D q H s n = ∑ j, z j * rate w D q H s (u j) := by
  simp only [rate, hx, hl, L_comb, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

private theorem ray_eq (u : Fin k → N r) (s : ℝ) (z : N k) :
    ray w D q H s u z =
      Real.exp (-(∑ j, (z j:ℝ) * rate w D q H s (u j))) := by
  simp [ray, sum_neg_distrib, ← Real.exp_sum, ← Real.exp_nat_mul, mul_neg]

private theorem ray_upper (hq : 2 ≤ q) (hD : 0 < D)
    (hm : ∀ x ∈ Q r, (c:ℝ) * L w D x ≤ H x)
    (ha : ∀ m (v : Fin m → N r), flat w D H c v → m ≤ a)
    {u : Fin k → N r} (hi : Function.Injective (comb u)) (hf : ∀ j, face w (u j))
    (hH : ∀ z : E k, (∀ j, 0 ≤ z j) → H (comb u z) = ∑ j, z j * H (X (u j))) :
    ∃ C : ℝ, ∀ s : ℝ, s < c → (c:ℝ)-s ≤ 1 →
      Summable (ray w D q H s u) ∧
      (∑' z, ray w D q H s u z) * ((c:ℝ)-s)^a ≤ C := by
  have hq' := Real.log_pos (show 1 < (q:ℝ) by exact_mod_cast (show 1 < q by omega))
  let b := fun j => slope w D q (u j)
  let e := fun j => rate w D q H c (u j)
  have he j : 0 ≤ e j := rate_nn hq hm le_rfl _
  have hb j : 0 < b j := mul_pos hq' (L_pos hD hi hf j)
  let S := univ.filter fun j => e j = 0
  have hcard : S.card ≤ a := by
    let ι := fun j => (S.equivFin.symm j).val
    have hi' : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
    refine ha _ _ (restrict_flat hi hf hH ι hi' ?_)
    intro j
    have h : e (ι j) = 0 := (mem_filter.mp (S.equivFin.symm j).property).2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq'.ne')
  obtain ⟨C,hC⟩ := upper_product e b he hb hcard
  refine ⟨C, ?_⟩
  intro s hs hd
  have hd' : 0 < (c:ℝ)-s := sub_pos.mpr hs
  have h j : rate w D q H s (u j) = e j + b j * ((c:ℝ)-s) := by
    dsimp [e,b,rate,slope]
    ring
  have hpos j : 0 < rate w D q H s (u j) := by
    rw [h]
    exact add_pos_of_nonneg_of_pos (he j) (mul_pos (hb j) hd')
  have hg := geom _ hpos
  refine ⟨hg.summable, ?_⟩
  unfold ray
  rw [hg.tsum_eq]
  simp_rw [h]
  exact hC _ hd' hd

private theorem mass_le {B : ℝ} (hq : 2 ≤ q) (hm : ∀ x ∈ Q r, (c:ℝ) * L w D x ≤ H x)
    (hB : 1 ≤ B) (ht : ∀ n, tail μ n ≤ B * (q:ℝ)^(-H (X n)))
    {u : Fin k → N r}
    (hH : ∀ z : E k, (∀ j, 0 ≤ z j) → H (comb u z) = ∑ j, z j * H (X (u j)))
    {s : ℝ} (hs : s < c) {n : N r} (hn : face w n) {e : N r} (z : N k)
    (he : ∃ t : E k, (∀ j, 0 ≤ t j ∧ t j < 1) ∧ X e = comb u t)
    (hz : ∀ i, n i = e i + ∑ j, z j * u j i) :
    mass w D q μ s n ≤ B * ray w D q H s u z := by
  obtain ⟨t, ht', he⟩ := he
  have hx : X n = comb u (t + X z) := by
    funext i
    change (n i : ℝ) = _
    rw [hz, Nat.cast_add, Nat.cast_sum]
    have hi : (e i : ℝ) = _ := congrFun he i
    rw [hi]
    simp [comb, X, add_mul, sum_add_distrib]
  have hn' : rate w D q H s n = rate w D q H s e +
      ∑ j, (z j:ℝ) * rate w D q H s (u j) := by
    rw [rate_lin u s _ n hx (hH _ fun j => add_nonneg (ht' j).1 (Nat.cast_nonneg _)),
      rate_lin u s _ e he (hH _ fun j => (ht' j).1)]
    simp [X, add_mul, sum_add_distrib]
  rw [mass, ite_eq_left hn, ray_eq]
  refine (mul_le_mul_of_nonneg_right (ht n) (by positivity)).trans ?_
  rw [mul_assoc, rate_eq hq, hn']
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (le_add_of_nonneg_left (rate_nn hq hm hs.le e)))) (by linarith)

private theorem covered_sum {α β : Type} {f : α → ℝ} {g : β → ℝ} (R : β → α)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (hs : Summable g)
    (h : ∀ i, f i ≠ 0 → ∃ j, R j = i ∧ f i ≤ g j) :
    Summable f ∧ ∑' i, f i ≤ ∑' j, g j := by
  let S := Function.support f
  have hw (i : S) : ∃ j, R j = i.val ∧ f i.val ≤ g j := h _ i.property
  choose ι hι hle using hw
  have hi : Function.Injective ι := by
    intro x y hxy
    apply Subtype.ext
    exact (hι x).symm.trans ((congrArg R hxy).trans (hι y))
  have ht : Summable (f ∘ (Subtype.val : S → α)) :=
    (hs.comp_injective hi).of_nonneg_of_le (fun i => hf i.val) hle
  constructor
  · have hh : S.indicator f = f := by
      funext i
      by_cases hi : f i = 0 <;> simp [Set.indicator,S,Function.mem_support,hi]
    exact hh ▸ (summable_subtype_iff_indicator.mp ht)
  · rw [← tsum_subtype_eq_of_support_subset (s := S) (f := f) (by exact Set.Subset.rfl)]
    exact ht.tsum_le_tsum_of_inj ι hi (fun j _ => hg j) hle hs

private theorem mass_upper {B : ℝ} (hq : 2 ≤ q) (hD : 0 < D) (hμ : ∀ n, 0 ≤ μ n)
    (hm : ∀ x ∈ Q r, (c:ℝ) * L w D x ≤ H x)
    (hB : 1 ≤ B) (ht : ∀ n, tail μ n ≤ B * (q:ℝ)^(-H (X n)))
    (ha : ∀ m (v : Fin m → N r), flat w D H c v → m ≤ a) (hc : cover w H) :
    ∃ C : ℝ, ∀ s : ℝ, s < c → (c:ℝ)-s ≤ 1 →
      Summable (mass w D q μ s) ∧ (∑' n, mass w D q μ s n) * ((c:ℝ)-s)^a ≤ C := by
  obtain ⟨b,k,v,P,hv,hn⟩ := hc
  choose C hC using fun j => ray_upper hq hD hm ha (hv j).1 (hv j).2.1 (hv j).2.2.1
  let I := (j : Fin b) × ↥(P j)
  let Z := fun i : I => N (k i.1)
  refine ⟨∑ i : I, B * C i.1, ?_⟩
  intro s hs hd
  let g := fun z : (i : I) × Z i => B * ray w D q H s (v z.1.1) z.2
  let R := fun z : (i : I) × Z i => z.1.2.val + grid (v z.1.1) z.2
  have hB0 : 0 ≤ B := by linarith
  have hg (z) : 0 ≤ g z := mul_nonneg hB0 (prod_nonneg fun j _ =>
    pow_nonneg (Real.exp_pos _).le _)
  have hsum : Summable g := by
    refine (summable_sigma_of_nonneg hg).mpr ⟨?_, (hasSum_fintype _).summable⟩
    exact fun i => (hC i.1 s hs hd).1.mul_left B
  have hm' := covered_sum R (mass_nonneg (w:=w) (q:=q) (D:=D) hμ s) hg hsum
  have hcov (n : N r) (h : mass w D q μ s n ≠ 0) :
      ∃ z, R z = n ∧ mass w D q μ s n ≤ g z := by
    have hf : face w n := by
      by_contra h'
      exact h (ite_eq_right h')
    obtain ⟨j,e,he,z,hz⟩ := hn n hf
    refine ⟨⟨⟨j,⟨e,he⟩⟩,z⟩, funext (fun i => (hz i).symm), ?_⟩
    exact mass_le hq hm hB ht (hv j).2.2.1 hs hf z (((hv j).2.2.2 e).mp he) hz
  obtain ⟨hsum',hle⟩ := hm' hcov
  refine ⟨hsum', (mul_le_mul_of_nonneg_right hle (pow_nonneg (sub_nonneg.mpr hs.le) _)).trans ?_⟩
  rw [hsum.tsum_sigma, tsum_fintype, sum_mul]
  refine sum_le_sum fun i _ => ?_
  change (∑' z, B * ray w D q H s (v i.1) z) * _ ≤ _
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i.1 s hs hd).2 hB0

private theorem mass_lower {B : ℝ} (hq : 2 ≤ q) (hD : 0 < D) (hμ : ∀ n, 0 ≤ μ n)
    (hB : 1 ≤ B) (ht : ∀ n, (q:ℝ)^(-H (X n)) ≤ B * tail μ n)
    {u : Fin a → N r} (hu : flat w D H c u) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, s < c → Summable (mass w D q μ s) →
      1 ≤ C * (∑' n, mass w D q μ s n) * ((c:ℝ)-s)^a := by
  let b := fun j => slope w D q (u j)
  have hq' := Real.log_pos (show 1 < (q:ℝ) by exact_mod_cast (show 1 < q by omega))
  have hb j : 0 < b j := mul_pos hq' (L_pos hD hu.2.1 hu.1 j)
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hp : 0 < ∏ j, b j := prod_pos fun j _ => hb j
  refine ⟨(∏ j, b j) * B, mul_pos hp hB', ?_⟩
  intro s hs hsum
  let d := (c:ℝ) - s
  have hd : 0 < d := sub_pos.mpr hs
  let F := fun z : N a => ∏ j, Real.exp (-(b j * d)) ^ z j
  have hg : HasSum F (∏ j, (1 - Real.exp (-(b j * d)))⁻¹) :=
    geom (fun j => b j * d) fun j => mul_pos (hb j) hd
  have hlow : 1 ≤ (∏ j, b j) * (∑' z, F z) * d ^ a := by
    have h := prod_le_prod₀ (s := univ) (f := fun _ : Fin a => (1:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => lower_factor (hb j) hd)
    rw [hg.tsum_eq]
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, one_pow] using h
  have hle (z : N a) : F z ≤ B * mass w D q μ s (grid u z) := by
    have hf : face w (grid u z) := by
      intro i hi
      simp [grid, fun j => hu.1 j i hi]
    have he : rate w D q H s (grid u z) = ∑ j, (z j:ℝ) * (b j * d) := by
      rw [rate, grid_X, hu.2.2 (X z) (fun j => Nat.cast_nonneg _), L_comb]
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp [X, b, slope, d]
      ring
    have hF : F z = Real.exp (-rate w D q H s (grid u z)) := by
      rw [he]
      simp [F, ← Real.exp_nat_mul, mul_neg, sum_neg_distrib, ← Real.exp_sum]
    rw [hF, ← rate_eq hq, mass, ite_eq_left hf, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht _) (by positivity)
  have hcomp : ∑' z, F z ≤ ∑' n, B * mass w D q μ s n :=
    hg.summable.tsum_le_tsum_of_inj (grid u) (grid_inj hu.2.1)
      (fun n _ => mul_nonneg hB'.le (mass_nonneg hμ s n)) hle (hsum.mul_left B)
  rw [tsum_mul_left] at hcomp
  rw [mul_assoc (∏ j, b j) B]
  exact hlow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hp.le)
    (pow_nonneg hd.le _))

end MomentProof

open MomentProof
theorem moments : ∀ (r q D : ℕ), 2 ≤ q → 0 < D → ∀ (w : N r) (H : E r → ℝ) (μ : N r → ℝ) (c : ℚ),
 (∀ n, 0 ≤ μ n) → HasSum μ 1 → 0 < c →
 (∀ x ∈ Q r, (c : ℝ) * L w D x ≤ H x) →
 (∃ B : ℝ, 1 ≤ B ∧ ∀ n, (q:ℝ)^(-H (X n)) ≤ B * tail μ n ∧
  tail μ n ≤ B * (q:ℝ)^(-H (X n))) →
 cover w H → ∀ a : ℕ, 0 < a → (∃ u : Fin a → N r, flat w D H c u) →
 (∀ k (u : Fin k → N r), flat w D H c u → k ≤ a) → bounds w D q μ c a := by
  intro r q D hq hD w H μ c hμ hm hc hmin htail hcov a _ha hflat hmax
  obtain ⟨B,hB,hB'⟩ := htail
  obtain ⟨u,hu⟩ := hflat
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  obtain ⟨K,hK,hK'⟩ := exchange hq hD w μ hμ hm ((c:ℝ)/2) (by positivity)
  obtain ⟨C,hC⟩ := mass_upper hq hD hμ hmin hB (fun n => (hB' n).2) hmax hcov
  obtain ⟨A,hA,hA'⟩ := mass_lower hq hD hμ hB (fun n => (hB' n).1) hu
  refine ⟨max 1 (max C (A*K)), min 1 ((c:ℝ)/2), le_max_left _ _, by positivity, ?_⟩
  intro s hs hs'
  have hd : 0 ≤ ((c:ℝ)-s)^a := pow_nonneg (sub_nonneg.mpr hs'.le) _
  obtain ⟨hf,hf'⟩ := hC s hs' (by linarith [min_le_left (1:ℝ) ((c:ℝ)/2)])
  obtain ⟨h1,h2,h3⟩ := hK' s (by linarith [min_le_right (1:ℝ) ((c:ℝ)/2)]) hf
  refine ⟨h1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right h2 hd).trans
      (hf'.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hnn : 0 ≤ ∑' n, moment w D q μ s n :=
      tsum_nonneg fun n => mul_nonneg (hμ n) (by positivity)
    refine (hA' s hs' hf).trans (mul_le_mul_of_nonneg_right ?_ hd)
    refine (mul_le_mul_of_nonneg_left h3 hA.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hnn

end ConeGF
