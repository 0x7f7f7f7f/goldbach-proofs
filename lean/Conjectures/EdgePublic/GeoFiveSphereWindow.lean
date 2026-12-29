import Mathlib

open Filter Topology Real
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace Five

abbrev E:= EuclideanSpace ℝ (Fin 6)
abbrev S:= ↥(Metric.sphere (0: E) 1)
abbrev V:= Fin 6 → ℝ

lemma unit (x: S): ‖x.val‖ = 1:= mem_sphere_zero_iff_norm.mp x.property

lemma diam (x y: S): dist x y ≤ 2:= by
  change dist x.val y.val ≤ 2
  simpa [unit, one_add_one_eq_two] using dist_le_norm_add_norm x.val y.val

lemma dsq (x y: S): dist x y ^ 2 = 2 - 2 * ⟪x.val,y.val⟫:= by
  change dist x.val y.val ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, unit, unit]
  ring

variable {n: ℕ}
def row (x: Fin n → S) (i: Fin n) (z: S): ℝ:=
  ∑ j ∈ Finset.univ.erase i, (dist z (x j))⁻¹

def cost (x: Fin n → S): ℝ:=
  ∑ i, ∑ j, if i = j then (0: ℝ) else (dist (x i) (x j))⁻¹

def Best (x: Fin n → S): Prop:=
  Function.Injective x ∧ ∀ y: Fin n → S, Function.Injective y → cost x ≤ cost y

lemma cost_split (x: Fin n → S) (i: Fin n) :
    cost x = 2 * row x i (x i) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        if j = k then (0: ℝ) else (dist (x j) (x k))⁻¹:= by
  unfold cost row
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h: (∑ j, if i = j then (0: ℝ) else (dist (x i) (x j))⁻¹) =
      ∑ j ∈ Finset.univ.erase i, (dist (x i) (x j))⁻¹:= by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1.symm
  rw [h, two_mul, add_assoc]
  apply congrArg ((∑ j ∈ Finset.univ.erase i, (dist (x i) (x j))⁻¹) + ·)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ite_eq_right (Finset.mem_erase.mp hj).1, dist_comm (x j) (x i)]

lemma contact {x: Fin n → S} (hx: Best x) (i: Fin n) (z: S)
    (hz: ∀ j, i ≠ j → z ≠ x j): row x i (x i) ≤ row x i z:= by
  let y:= Function.update x i z
  have ye: ∀ j, j ≠ i → y j = x j:= fun j hj => Function.update_of_ne hj z x
  have yi: y i = z:= Function.update_self i z x
  have hy: Function.Injective y:= by
    intro j k h
    by_cases hj: j = i
    · subst j
      by_contra hk
      exact hz k hk (yi.symm.trans (h.trans (ye k (Ne.symm hk))))
    by_cases hk: k = i
    · subst k
      exact (hz j (Ne.symm hj) (yi.symm.trans (h.symm.trans (ye j hj)))).elim
    exact hx.1 ((ye j hj).symm.trans (h.trans (ye k hk)))
  have e:= hx.2 y hy
  rw [cost_split x i, cost_split y i, yi] at e
  have hrow: row y i z = row x i z:= by
    unfold row
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ye j (Finset.mem_erase.mp hj).1]
  rw [hrow] at e
  have er: (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      if j = k then (0: ℝ) else (dist (y j) (y k))⁻¹) =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      if j = k then (0: ℝ) else (dist (x j) (x k))⁻¹:= by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    rw [ye j (Finset.mem_erase.mp hj).1, ye k (Finset.mem_erase.mp hk).1]
  rw [er] at e
  exact le_of_mul_le_mul_left (le_of_add_le_add_right e) (by norm_num: (0:ℝ) < 2)

lemma row_lb {x: Fin n → S} (hx: Best x) (i: Fin n) :
    ((n: ℝ) - 1) / 2 ≤ row x i (x i):= by
  have hn: 1 ≤ n:= Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
  calc
    _ = ∑ _j ∈ Finset.univ.erase i, (2: ℝ)⁻¹:= by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      ring
    _ ≤ _:= Finset.sum_le_sum fun j hj => by
      exact (inv_le_inv₀ (by norm_num: (0: ℝ) < 2)
        (dist_pos.mpr (hx.1.ne (Finset.mem_erase.mp hj).1.symm))).mpr (diam _ _)

def proj (x: S) (v: E): E:= v - ⟪x.val,v⟫ • x.val

lemma proj_perp (x: S) (v: E): ⟪x.val,proj x v⟫ = 0:= by
  simp [proj, inner_sub_right, real_inner_smul_right]

lemma proj_sq (x: S) (v: E): ‖proj x v‖ ^ 2 = ‖v‖ ^ 2 - ⟪x.val,v⟫ ^ 2:= by
  rw [← real_inner_self_eq_norm_sq, proj, inner_sub_left]
  change ⟪v,proj x v⟫ - ⟪⟪x.val,v⟫ • x.val,proj x v⟫ = _
  rw [real_inner_smul_left, proj_perp, proj, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v x.val]
  ring

def e (i: Fin 6): E:= EuclideanSpace.single i 1

lemma proj_coord (x: S) (v: E) (i: Fin 6) :
    ⟪proj x (e i),v⟫ = proj x v i:= by
  simp [proj, e, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, mul_comm]

lemma proj_trace (x: S): ∑ i, ‖proj x (e i)‖ ^ 2 = 5:= by
  have h:= EuclideanSpace.real_norm_sq_eq x.val
  rw [unit] at h
  have he (i: Fin 6): ⟪x.val,e i⟫ = x.val i:= by
    rw [e, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  have hn (i: Fin 6): ‖e i‖ = 1:= by rw [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
  simp only [proj_sq, he, hn, one_pow, Finset.sum_sub_distrib]
  rw [← h]
  norm_num

def move (x: S) (i: Fin 6) (t: ℝ): S:=
  let v:= proj x (e i)
  let b:= t^2 * ‖v‖^2
  ⟨((4-b)/(4+b)) • x.val + (4*t/(4+b)) • v, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
    have h: ⟪x.val,v⟫ = 0:= proj_perp _ _
    rw [h, norm_smul, norm_smul, unit, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
    dsimp [b]
    field_simp
    ring⟩

def Exp2 (f: ℝ → ℝ) (a b c: ℝ): Prop:=
  Tendsto (fun t => (f t - a - t*b)/t^2) (𝓝[≠] 0) (𝓝 c)

variable {f g: ℝ → ℝ} {a b c d u v: ℝ}

lemma Exp2.first (h: Exp2 f a b c) :
    Tendsto (fun t => (f t - a)/t) (𝓝[≠] 0) (𝓝 b):= by
  have ht: Tendsto (fun t: ℝ => t) (𝓝[≠] 0) (𝓝 0):= tendsto_id.mono_left nhdsWithin_le_nhds
  have k:= (ht.mul h).add_const b
  rw [zero_mul, zero_add] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne: t ≠ 0:= ht
  field_simp; ring

lemma Exp2.plus (h: Exp2 f a b c) (k: Exp2 g d u v) :
    Exp2 (fun t => f t + g t) (a+d) (b+u) (c+v):= by
  apply (Tendsto.add h k).congr
  intro t
  dsimp
  ring

lemma Exp2.scale (h: Exp2 f a b c) (r: ℝ) :
    Exp2 (fun t => r*f t) (r*a) (r*b) (r*c):= by
  apply (Tendsto.const_mul r h).congr
  intro t
  dsimp
  ring

lemma Exp2.times (h: Exp2 f a b c) (k: Exp2 g d u v) :
    Exp2 (fun t => f t * g t) (a*d) (a*u+d*b) (a*v+d*c+b*u):= by
  apply (((Tendsto.const_mul a k).add (Tendsto.const_mul d h)).add
    (h.first.mul k.first)).congr
  intro t
  dsimp
  ring

lemma Exp2.pos (h: Exp2 f a b c) (hm: ∀ᶠ t in 𝓝[≠] 0, a ≤ f t): 0 ≤ c:= by
  have he:= h.first
  have hp: 0 ≤ b:= by
    apply ge_of_tendsto (he.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [hm.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with t ht ht'
    exact div_nonneg (sub_nonneg.mpr ht) (le_of_lt ht')
  have hn: b ≤ 0:= by
    apply le_of_tendsto (he.mono_left (nhdsLT_le_nhdsNE 0))
    filter_upwards [hm.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin] with t ht ht'
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (le_of_lt ht')
  have h0:= le_antisymm hn hp
  apply ge_of_tendsto h
  filter_upwards [hm] with t ht
  rw [h0, mul_zero, sub_zero]
  exact div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)

def K (r: ℝ) (y x: S): ℝ:= (√(r^2 + dist x y ^ 2))⁻¹

lemma Ks {r: ℝ} {x y: S} (h: 0 < r^2 + dist x y^2) :
    (r^2 + dist x y^2) * K r y x ^ 2 = 1:= by
  rw [K, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

set_option maxHeartbeats 900000 in
lemma Ke (x y: S) (i: Fin 6) (r: ℝ) (h: 0 < r^2 + dist x y^2) :
    Exp2 (fun t => K r y (move x i t)) (K r y x)
      (K r y x ^ 3 * proj x y.val i)
      ((3 * K r y x ^ 5 * (proj x y.val i)^2 -
        K r y x ^ 3 * ‖proj x (e i)‖^2 * ⟪x.val,y.val⟫)/2):= by
  let p:= proj x y.val i
  let q:= ⟪x.val,y.val⟫
  let m:= ‖proj x (e i)‖^2
  let A:= r^2 + dist x y^2
  let z:= K r y x
  let w:= fun t => K r y (move x i t)
  have ha: ∀ t, r^2 + dist (move x i t) y^2 =
      A + t * ((-8*p+4*t*m*q)/(4+t^2*m)):= by
    intro t
    simp only [A, dsq, move, inner_add_left, real_inner_smul_left, proj_coord, p, m, q]
    field_simp
    ring
  have ht: Tendsto (fun t: ℝ => t) (𝓝[≠] 0) (𝓝 0):= tendsto_id.mono_left nhdsWithin_le_nhds
  let D:= fun t: ℝ => (-8*p+4*t*m*q)/(4+t^2*m)
  have hd: Tendsto D (𝓝[≠] 0) (𝓝 (-2*p)):= by
    have hd0: ContinuousAt D 0:= by unfold D; fun_prop (disch:= norm_num)
    rw [show -2*p = D 0 by dsimp [D]; ring]
    exact hd0.continuousWithinAt
  have hw: Tendsto w (𝓝[≠] 0) (𝓝 z):= by
    have hA:= (ht.mul hd).const_add A
    rw [zero_mul, add_zero] at hA
    simp only [w, z, K, ha]
    exact hA.sqrt.inv₀ (Real.sqrt_pos.2 h).ne'
  have hz: 0 < z:= inv_pos.2 (Real.sqrt_pos.2 h)
  have hsq: A*z^2 = 1:= Ks h
  have eq: ∀ᶠ t in 𝓝[≠] 0, (A + t * D t) * w t ^ 2 = 1:= by
    have hp:= (ht.mul hd).const_add A
    rw [zero_mul, add_zero] at hp
    filter_upwards [hp.eventually (Ioi_mem_nhds h)] with t ht'
    rw [show A + t * D t = r^2 + dist (move x i t) y^2 from (ha t).symm] at ht' ⊢
    exact Ks ht'
  have h1: Tendsto (fun t => (w t-z)/t) (𝓝[≠] 0) (𝓝 (z^3*p)):= by
    have aux:= ((hd.neg.mul (hw.pow 2)).mul_const (z^2)).div (hw.add_const z)
      (by positivity)
    rw [show -(-2*p)*z^2*z^2/(z+z) = z^3*p by field_simp; ring] at aux
    apply aux.congr'
    filter_upwards [eq, self_mem_nhdsWithin, hw.eventually (Ioi_mem_nhds hz)] with t he ht' hw'
    have t0: t ≠ 0:= ht'
    dsimp
    field_simp
    linear_combination w t ^ 2 * hsq - z^2 * he
  have h2: Tendsto (fun t => (D t+2*p)/t) (𝓝[≠] 0) (𝓝 (m*q)):= by
    have aux:= (((ht.const_mul (2*p*m)).const_add (4*m*q))).div
      (((ht.pow 2).mul_const m).const_add 4) (by norm_num)
    rw [show (4*m*q+2*p*m*0)/(4+0^2*m) = m*q by ring] at aux
    apply aux.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have t0: t ≠ 0:= ht'
    have hm: 0 ≤ m:= sq_nonneg _
    dsimp [D]
    field_simp
    ring
  have aux:= (((((h1.mul (hw.add_const z)).const_mul (2*p)).sub
    (h2.mul (hw.pow 2))).mul_const (z^2)).sub (h1.const_mul (z^3*p))).div
      (hw.add_const z) (by positivity)
  rw [show ( (2*p*(z^3*p*(z+z)) - m*q*z^2)*z^2 - z^3*p*(z^3*p))/(z+z) =
      (3*z^5*p^2-z^3*m*q)/2 by field_simp; ring] at aux
  change Exp2 w z (z^3*p) ((3*z^5*p^2-z^3*m*q)/2)
  apply aux.congr'
  filter_upwards [eq, self_mem_nhdsWithin, hw.eventually (Ioi_mem_nhds hz)] with t he ht' hw'
  have t0: t ≠ 0:= ht'
  dsimp
  field_simp
  linear_combination w t ^ 2 * hsq - z^2 * he

def J (f: (S → ℝ)) (g: S → V) (l: (S → ℝ)): Prop:=
  Continuous f ∧ Continuous l ∧ (∀ i, Continuous fun x => g x i) ∧
  ∀ x, ∃ B: V, 2 * ∑ i, B i = l x ∧
    ∀ i, Exp2 (fun t => f (move x i t)) (f x) (g x i) (B i)

variable {f₁ f₂ l₁ l₂: (S → ℝ)} {g₁ g₂: S → V}

lemma J.const (r: ℝ): J (fun _ => r) 0 0:= by
  refine ⟨continuous_const, continuous_const, fun _ => continuous_const, fun _ => ⟨0, by simp, ?_⟩⟩
  intro i
  simp only [Exp2, Pi.zero_apply, sub_self, mul_zero, zero_div]
  exact tendsto_const_nhds

lemma J.plus (h: J f₁ g₁ l₁) (k: J f₂ g₂ l₂) :
    J (f₁+f₂) (g₁+g₂) (l₁+l₂):= by
  refine ⟨h.1.add k.1, h.2.1.add k.2.1,
    fun i => (h.2.2.1 i).add (k.2.2.1 i), fun x => ?_⟩
  obtain ⟨B,hb,e₁⟩:= h.2.2.2 x
  obtain ⟨C,hc,e₂⟩:= k.2.2.2 x
  exact ⟨B+C, by simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, hb, hc],
    fun i => (e₁ i).plus (e₂ i)⟩

lemma J.scale (h: J f₁ g₁ l₁) (r: ℝ) :
    J (r • f₁) (r • g₁) (r • l₁):= by
  refine ⟨continuous_const.mul h.1, continuous_const.mul h.2.1,
    fun i => continuous_const.mul (h.2.2.1 i), fun x => ?_⟩
  obtain ⟨B,hb,e₁⟩:= h.2.2.2 x
  refine ⟨r • B, ?_, fun i => (e₁ i).scale r⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_left_comm, hb]

lemma J.times (h: J f₁ g₁ l₁) (k: J f₂ g₂ l₂) :
    J (f₁*f₂) (fun x i => f₁ x * g₂ x i + f₂ x * g₁ x i)
    (fun x => f₁ x * l₂ x + f₂ x * l₁ x + 2 * ∑ i, g₁ x i * g₂ x i):= by
  refine ⟨h.1.mul k.1, ((h.1.mul k.2.1).add (k.1.mul h.2.1)).add
    (continuous_const.mul (continuous_finsetSum (f:= fun i (x: S) => g₁ x i * g₂ x i) Finset.univ fun i _ =>
      (h.2.2.1 i).mul (k.2.2.1 i))),
    fun i => (h.1.mul (k.2.2.1 i)).add (k.1.mul (h.2.2.1 i)), fun x => ?_⟩
  obtain ⟨B,hb,e₁⟩:= h.2.2.2 x
  obtain ⟨C,hc,e₂⟩:= k.2.2.2 x
  refine ⟨fun i => f₁ x*C i + f₂ x*B i + g₁ x i*g₂ x i, ?_,
    fun i => (e₁ i).times (e₂ i)⟩
  dsimp only
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hb, ← hc]
  ring

lemma J.minimum (h: J f₁ g₁ l₁) {x: S} (hx: ∀ y, f₁ x ≤ f₁ y): 0 ≤ l₁ x:= by
  obtain ⟨B,hb,e₁⟩:= h.2.2.2 x
  rw [← hb]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    (e₁ i).pos (Eventually.of_forall fun _ => hx _))

def kg (r: ℝ) (y x: S) (i: Fin 6):= K r y x ^ 3 * proj x y.val i
def kl (r: ℝ) (y x: S):=
  7/4 * K r y x - (2+r^2) * K r y x^3 - 3/4*r^2*(4+r^2)*K r y x^5

lemma ktrace (x y: S) (r: ℝ) (h: 0 < r^2 + dist x y^2) :
    2 * ∑ i, (3 * K r y x ^ 5 * (proj x y.val i)^2 -
        K r y x ^ 3 * ‖proj x (e i)‖^2 * ⟪x.val,y.val⟫)/2 = kl r y x:= by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
    proj_sq, unit, proj_trace]
  have he:= Ks h
  rw [dsq] at he
  unfold kl
  linear_combination (7/4 * K r y x + 3/4 * (2+r^2+2*⟪x.val,y.val⟫) * K r y x^3) * he

lemma kc {r: ℝ} (hr: 0 < r) (y: S): Continuous (K r y):= by
  unfold K
  fun_prop (disch:= intro x; positivity)

lemma J.Kern {r: ℝ} (hr: 0 < r) (y: S): J (K r y) (kg r y) (kl r y):= by
  have ha:= kc hr y
  refine ⟨ha, by unfold kl; fun_prop, fun i => ?_, fun x =>
    ⟨_, ktrace x y r (by positivity), fun i => Ke x y i r (by positivity)⟩⟩
  unfold kg proj
  fun_prop

lemma kg_sq {r: ℝ} (hr: 0 < r) (y x: S) :
    ∑ i, kg r y x i ^ 2 =
      -(1/4)*K r y x^2 + (2+r^2)/2*K r y x^4 - r^2*(4+r^2)/4*K r y x^6:= by
  simp only [kg, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
    proj_sq, unit]
  have he:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
  rw [dsq] at he
  linear_combination (-(1/4)*K r y x^2 + (2+r^2+2*⟪x.val,y.val⟫)/4*K r y x^4) * he

lemma move_limit (x: S) (i: Fin 6) :
    Tendsto (move x i) (𝓝[≠] 0) (𝓝 x):= by
  have h: ContinuousAt (fun t => (move x i t).val) 0:= by
    simp only [move]
    fun_prop (disch:= norm_num)
  have he: move x i 0 = x:= by
    apply Subtype.ext
    norm_num [move]
  have hh: ContinuousAt (move x i) 0:= tendsto_subtype_rng.mpr h
  have ht: Tendsto (move x i) (𝓝[≠] 0) (𝓝 (move x i 0)):= hh.continuousWithinAt
  rw [he] at ht
  exact ht

lemma row_trace {x: Fin n → S} (hx: Best x) (i: Fin n) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, kl 0 (x j) (x i):= by
  let A:= Finset.univ.erase i
  let B:= fun (j: Fin n) (k: Fin 6) =>
    (3 * K 0 (x j) (x i) ^ 5 * (proj (x i) (x j).val k)^2 -
      K 0 (x j) (x i) ^ 3 * ‖proj (x i) (e k)‖^2 * ⟪(x i).val,(x j).val⟫)/2
  have hdist (j: Fin n) (hj: j ∈ A) :
      0 < (0:ℝ)^2 + dist (x i) (x j)^2:= by
    have: 0 < dist (x i) (x j):= dist_pos.mpr (hx.1.ne (Finset.mem_erase.mp hj).1.symm)
    positivity
  have hp (k: Fin 6): 0 ≤ ∑ j ∈ A, B j k:= by
    have he: Exp2 (fun t => row x i (move (x i) k t)) (row x i (x i))
        (∑ j ∈ A, kg 0 (x j) (x i) k) (∑ j ∈ A, B j k):= by
      have hh:= tendsto_finsetSum A fun j hj => (show Exp2
        (fun t => K 0 (x j) (move (x i) k t)) (K 0 (x j) (x i))
        (kg 0 (x j) (x i) k) (B j k) from Ke (x i) (x j) k 0 (hdist j hj))
      apply hh.congr
      intro t
      simp only [K, zero_pow (by norm_num: (2: ℕ) ≠ 0), zero_add,
        Real.sqrt_sq (dist_nonneg), ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.mul_sum, row, A]
    apply he.pos
    have hg: ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j ∈ A, move (x i) k t ≠ x j:= by
      refine (eventually_all_finset A).mpr fun j hj => ?_
      exact (move_limit (x i) k).eventually
        (isOpen_ne.mem_nhds (hx.1.ne (Finset.mem_erase.mp hj).1.symm))
    filter_upwards [hg] with t ht
    exact contact hx i _ fun j hj => ht j (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
  have ht: (∑ j ∈ A, kl 0 (x j) (x i)) = 2 * ∑ k, ∑ j ∈ A, B j k:= by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => (ktrace (x i) (x j) 0 (hdist j hj)).symm
  rw [show Finset.univ.erase i = A from rfl, ht]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => hp k)

lemma cube_control {x: Fin n → S} (hx: Best x) (i: Fin n) :
    (∑ j ∈ Finset.univ.erase i, ((dist (x i) (x j))⁻¹)^3) ≤ (n: ℝ):= by
  have ht:= row_trace hx i
  have h1: (∑ j ∈ Finset.univ.erase i, (kl 0 (x j) (x i) +
      ((dist (x i) (x j))⁻¹)^3)) ≤ ∑ _j ∈ Finset.univ.erase i, (1:ℝ):= by
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [kl, K, zero_pow (by norm_num: (2: ℕ) ≠ 0), zero_add, add_zero,
      Real.sqrt_sq dist_nonneg, mul_zero, zero_mul, sub_zero]
    set a:= (dist (x i) (x j))⁻¹
    have ha: 0 ≤ a:= by positivity
    nlinarith [mul_nonneg (sq_nonneg (a-1)) (show 0 ≤ a + 2 by positivity),
      mul_nonneg (sq_nonneg (a-3/4)) (show 0 ≤ a + 3/2 by positivity)]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have hc: (Finset.univ.erase i).card ≤ n:= by
    simp
  exact (le_add_of_nonneg_left ht).trans (h1.trans (Nat.cast_le.mpr hc))

lemma separation_cube {x: Fin n → S} (hx: Best x) (i j: Fin n) (hij: i ≠ j) :
    1 ≤ (n: ℝ) * dist (x i) (x j)^3:= by
  have hd: 0 < dist (x i) (x j):= dist_pos.mpr (hx.1.ne hij)
  have h:= (Finset.single_le_sum (f:= fun k => ((dist (x i) (x k))⁻¹)^3)
    (fun k _ => by positivity) (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)).trans
    (cube_control hx i)
  rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)] at h
  exact h

structure Mean where
  I: (S → ℝ) →ₗ[ℝ] ℝ
  mono: ∀ {f g: (S → ℝ)}, Continuous f → Continuous g → (∀ x, f x ≤ g x) → I f ≤ I g
  const: ∀ r, I (fun _ => r) = r
  lap: ∀ {f g l}, J f g l → I l = 0

lemma mean_exists (o: S): Nonempty Mean:= by
  let T: Submodule ℝ C(S,ℝ):= {
    carrier:= {l | ∃ f g, J f g l}
    zero_mem':= ⟨_, _, J.const 0⟩, add_mem':= by
      rintro l m ⟨f,g,h⟩ ⟨a,b,k⟩
      exact ⟨_, _, h.plus k⟩
    smul_mem':= by
      rintro r l ⟨f,g,h⟩
      exact ⟨_, _, h.scale r⟩ }
  have em: ∀ l: C(S,ℝ), ∃ x, ∀ y, l y ≤ l x:= by
    intro l
    obtain ⟨x,_,h⟩:= isCompact_univ.exists_isMaxOn (show (Set.univ: Set S).Nonempty from ⟨o,Set.mem_univ o⟩)
      l.continuous.continuousOn
    exact ⟨x, fun y => h (Set.mem_univ y)⟩
  choose m hm using em
  let N:= fun l: C(S,ℝ) => l (m l)
  have hom: ∀ r: ℝ, 0 < r → ∀ l, N (r • l) = r * N l:= by
    intro r hr l
    exact le_antisymm (mul_le_mul_of_nonneg_left (hm l _) hr.le) (hm (r • l) (m l))
  have sub: ∀ l k, N (l+k) ≤ N l + N k:=
    fun l k => add_le_add (hm l _) (hm k _)
  have pos: ∀ l: T, (0: ℝ) ≤ N l:= by
    rintro ⟨l, f, g, h⟩
    obtain ⟨x,_,hx⟩:= isCompact_univ.exists_isMinOn (show (Set.univ: Set S).Nonempty from ⟨o,Set.mem_univ o⟩)
      h.1.continuousOn
    exact (h.minimum (x:= x) fun y => hx (Set.mem_univ y)).trans (hm l x)
  obtain ⟨A,hA,hB⟩:= exists_extension_of_le_sublinear ⟨T,0⟩ N hom sub pos
  let U: C(S,ℝ) →ₗ[ℝ] (S → ℝ):=
    ⟨⟨fun f => ⇑f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨B,hC⟩:= U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (show Function.Injective U from fun _ _ h => ContinuousMap.ext (congrFun h)))
  have hD (f: (S → ℝ)) (hf: Continuous f): B f = ⟨f,hf⟩:=
    DFunLike.congr_fun hC (⟨f,hf⟩: C(S,ℝ))
  have up (f: (S → ℝ)) (hf: Continuous f) (r: ℝ) (h: ∀ x, f x ≤ r) :
      (A.comp B) f ≤ r:= by
    rw [LinearMap.comp_apply, hD _ hf]
    exact (hB _).trans (h _)
  refine ⟨⟨A.comp B, ?_, ?_, ?_⟩⟩
  · intro f g hf hg h
    rw [← sub_nonpos, ← map_sub]
    exact up _ (hf.sub hg) _ fun x => sub_nonpos.mpr (h x)
  · intro r
    refine le_antisymm (up _ continuous_const _ fun _ => le_rfl) ?_
    rw [← neg_le_neg_iff, ← map_neg]
    exact up _ continuous_const _ fun _ => le_rfl
  · intro f g l h
    rw [LinearMap.comp_apply, hD _ h.2.1]
    exact hA ⟨⟨l,h.2.1⟩, f,g,h⟩

def L (f l: (S → ℝ)): Prop:= ∃ g, J f g l

lemma L.cont (h: L f₁ l₁): Continuous f₁:= h.choose_spec.1
lemma L.cont' (h: L f₁ l₁): Continuous l₁:= h.choose_spec.2.1
lemma L.plus (h: L f₁ l₁) (k: L f₂ l₂): L (f₁+f₂) (l₁+l₂):=
  ⟨_, h.choose_spec.plus k.choose_spec⟩
lemma L.scale (h: L f₁ l₁) (r: ℝ): L (r • f₁) (r • l₁):=
  ⟨_, h.choose_spec.scale r⟩

def angle (y x: S):= ⟪x.val,y.val⟫
def tangent (y x: S) (i: Fin 6):= proj x y.val i

lemma angle_J (y: S): J (angle y) (tangent y) ((-5:ℝ) • angle y):= by
  have hc: Continuous (angle y):= by unfold angle; fun_prop
  refine ⟨hc,continuous_const.mul hc,fun i => ?_,fun x => ?_⟩
  · unfold tangent proj
    fun_prop
  refine ⟨fun i => -angle y x * ‖proj x (e i)‖^2/2, ?_, fun i => ?_⟩
  · rw [← Finset.sum_div,← Finset.mul_sum,proj_trace,Pi.smul_apply,smul_eq_mul]
    ring
  let m:= ‖proj x (e i)‖^2
  let f:= fun t: ℝ => (-2*m*angle y x - t*m*tangent y x i)/(4+t^2*m)
  have hf: ContinuousAt f 0:= by unfold f; fun_prop (disch:= norm_num)
  have ht: Tendsto f (𝓝[≠] 0) (𝓝 (f 0)):= hf.continuousWithinAt
  rw [show f 0 = -angle y x * ‖proj x (e i)‖^2/2 by dsimp [f,m]; ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hne: t ≠ 0:= ht'
  simp only [f,m,angle,tangent,move,inner_add_left,real_inner_smul_left,proj_coord]
  field_simp
  ring

set_option maxHeartbeats 500000 in
lemma angle_Jpow (y: S) (n: ℕ) :
    J (angle y^(n+1)) (fun x i => ((n:ℝ)+1)*angle y x^n*tangent y x i)
      (fun x => ((n:ℝ)+1)*n*angle y x^(n-1) -
        ((n:ℝ)+1)*(n+5)*angle y x^(n+1)):= by
  induction n with
  | zero =>
    rw [pow_one]
    convert angle_J y using 1
    · funext x i
      simp
    · funext x
      simp only [Nat.cast_zero, Pi.smul_apply, smul_eq_mul]
      ring
  | succ n ih =>
    have h:= ih.times (angle_J y)
    rw [pow_succ _ (n+1)]
    convert h using 1
    · funext x i
      simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one]
      ring
    funext x
    have he: ∑ i, tangent y x i^2 = 1 - angle y x^2:= by
      unfold tangent angle
      rw [← EuclideanSpace.real_norm_sq_eq, proj_sq,unit,one_pow]
    simp only [Pi.pow_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,mul_assoc,← Finset.mul_sum,← sq,he]
    cases n with
    | zero => norm_num; ring
    | succ n => rw [Nat.succ_sub_one]; ring

lemma Mean.angle_pow (m: Mean) (x y: S) (n: ℕ) :
    m.I (angle x^n) = m.I (angle y^n):= by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hm (z: S): ((n:ℝ)+1)*n*m.I (angle z^(n-1)) -
          ((n:ℝ)+1)*(n+5)*m.I (angle z^(n+1)) = 0:= by
        have h: m.I ((((n:ℝ)+1)*n) • (angle z^(n-1)) -
            (((n:ℝ)+1)*(n+5)) • (angle z^(n+1))) = 0:= m.lap (angle_Jpow z n)
        rwa [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
      have h₁:= hm x
      rw [ih (n-1) (by omega)] at h₁
      apply mul_left_cancel₀ (by positivity: ((n:ℝ)+1)*(n+5) ≠ 0)
      linarith only [h₁,hm y]

lemma Mean.radial (m: Mean) (x y: S) (f: ℝ → ℝ)
    (hf: ContinuousOn f (Set.Icc (-1) 1)) :
    m.I (fun z => f (angle x z)) = m.I (fun z => f (angle y z)):= by
  have ha (z: S): Continuous (angle z):= (angle_J z).1
  have hr (z w: S): angle z w ∈ Set.Icc (-1:ℝ) 1:= by
    have ht:= abs_real_inner_le_norm w.val z.val
    rw [unit,unit,one_mul] at ht
    exact abs_le.mp ht
  have hp (p: Polynomial ℝ): m.I (fun z => p.eval (angle x z)) =
      m.I (fun z => p.eval (angle y z)):= by
    have he (w: S): (fun z => p.eval (angle w z)) =
        ∑ i ∈ p.support, p.coeff i • (angle w^i):= by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,Pi.pow_apply]
      exact Polynomial.eval_eq_sum
    rw [he,he,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,m.angle_pow x y]
  have hc (w: S): Continuous fun z => f (angle w z):=
    hf.comp_continuous (ha w) (hr w)
  have he: ∀ ε: ℝ, 0 < ε →
      |m.I (fun z => f (angle x z)) - m.I (fun z => f (angle y z))| ≤ ε:= by
    intro ε hε
    obtain ⟨p,hp'⟩:= exists_polynomial_near_of_continuousOn (-1) 1 f hf (ε/2) (by positivity)
    have hh (w: S): |m.I (fun z => p.eval (angle w z)) - m.I (fun z => f (angle w z))| ≤ ε/2:= by
      have hcc:= (p.continuous.comp (ha w)).sub (hc w)
      have h₁:= m.mono (continuous_const (y:= -(ε/2))) hcc fun z =>
        (abs_lt.mp (hp' _ (hr w z))).1.le
      have h₂:= m.mono hcc (continuous_const (y:= ε/2)) fun z =>
        (abs_lt.mp (hp' _ (hr w z))).2.le
      rw [m.const,map_sub] at h₁ h₂
      exact abs_le.mpr ⟨h₁,h₂⟩
    have a:= abs_le.mp (hh x)
    have b:= abs_le.mp (hh y)
    rw [hp p] at a
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_contra h
  have ht:= abs_pos.mpr (sub_ne_zero.mpr h)
  linarith [he _ (half_pos ht)]

def Lj (r p: ℝ) (j: ℕ) (y x: S):=
  p*(8-p)/4*K r y x^j + p*(p-3)/2*(2+r^2)*K r y x^(j+2) -
  p*(p+2)/4*r^2*(4+r^2)*K r y x^(j+4)

lemma J.powK {r: ℝ} (hr: 0 < r) (y: S) (n: ℕ) :
    J (K r y ^ (n+1)) (fun x i => ((n:ℝ)+1)*K r y x^n * kg r y x i)
      (Lj r (n+1) (n+1) y):= by
  induction n with
  | zero =>
    have he: Lj r ((0:ℕ)+1) 1 y = kl r y:= by
      funext x
      simp only [Lj, kl, Nat.cast_zero]
      ring
    rw [he, pow_one]
    simpa using J.Kern hr y
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    have h:= ih.times (J.Kern hr y)
    have h1: (fun (x: S) (i: Fin 6) => (K r y^(n+1)) x * kg r y x i +
        K r y x * (((n:ℝ)+1)*K r y x^n * kg r y x i)) =
        (fun x i => (((n+1:ℕ):ℝ)+1)*K r y x^(n+1) * kg r y x i):= by
      funext x i
      simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1] at h
    convert h using 1
    funext x
    simp only [Pi.pow_apply, Lj, kl, Nat.cast_add, Nat.cast_one, mul_assoc,
      ← Finset.mul_sum, ← sq, kg_sq hr]
    ring

lemma L.Kpow {r: ℝ} (hr: 0 < r) (y: S) (j: ℕ) :
    L (K r y ^ (j+1)) (Lj r (j+1) (j+1) y):= ⟨_, J.powK hr y j⟩

def P (f h: (S → ℝ)):= ∃ u v: (S → ℝ), L f u ∧ L u v ∧
    ∀ x, h x = v x - (11/2)*u x + (105/16)*f x

lemma P.plus {h k: (S → ℝ)} (hf: P f₁ h) (hg: P f₂ k): P (f₁+f₂) (h+k):= by
  obtain ⟨u,v,p,q,e⟩:= hf
  obtain ⟨s,t,a,b,d⟩:= hg
  refine ⟨_,_,p.plus a,q.plus b,fun x => ?_⟩
  simp only [Pi.add_apply,e,d]
  ring

lemma P.scale {h: (S → ℝ)} (hf: P f₁ h) (r: ℝ): P (r • f₁) (r • h):= by
  obtain ⟨u,v,p,q,e⟩:= hf
  refine ⟨_,_,p.scale r,q.scale r,fun x => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,e]
  ring

lemma P.K1 {r: ℝ} (hr: 0 < r) (y: S): P (K r y)
    (fun x => (105/16)*(r^2*(4+r^2))^2 * K r y x^9):= by
  have a: L (K r y) (kl r y):= ⟨_, J.Kern hr y⟩
  have b:= ((a.scale (7/4)).plus ((L.Kpow hr y 2).scale (-(2+r^2)))).plus
    ((L.Kpow hr y 4).scale (-(3/4)*r^2*(4+r^2)))
  have he: (7/4:ℝ) • K r y + (-(2+r^2)) • (K r y^(2+1)) +
      (-(3/4)*r^2*(4+r^2)) • (K r y^(4+1)) = kl r y:= by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, kl]
    ring
  rw [he] at b
  refine ⟨_,_,a,b, fun x => ?_⟩
  norm_num only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kl, Lj, Nat.cast_ofNat]
  ring

lemma P.K3 {r: ℝ} (hr: 0 < r) (y: S): P (K r y ^ 3)
    (fun x => -15/4*r^2*(4+r^2) *
      (14*(2+r^2)*K r y x^9 - 63/4*r^2*(4+r^2)*K r y x^11)):= by
  have a:= L.Kpow hr y 2
  have b:= (a.scale (15/4)).plus ((L.Kpow hr y 6).scale (-15/4*r^2*(4+r^2)))
  have he: (15/4:ℝ) • (K r y ^ (2+1)) + (-15/4*r^2*(4+r^2)) •
      (K r y^(6+1)) = Lj r ((2:ℕ)+1) (2+1) y:= by
    funext x
    norm_num only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Lj, Nat.cast_ofNat]
    ring
  rw [he] at b
  refine ⟨_,_,a,b,fun x => ?_⟩
  norm_num only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Lj, Nat.cast_ofNat]
  ring

def G (r: ℝ) (y x: S):= K r y x + r^2/4*K r y x^3
def H (r: ℝ) (y x: S):= 105/16*r^6*(4+r^2)*
  (9/4*(4+r^2) - (r^2+dist x y^2)) * K r y x^11

lemma P.smooth {r: ℝ} (hr: 0 < r) (y: S): P (G r y) (H r y):= by
  have h:= (P.K1 hr y).plus ((P.K3 hr y).scale (r^2/4))
  change P (K r y + (r^2/4) • (K r y ^ 3)) (H r y)
  convert h using 1
  funext x
  simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have k:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
  linear_combination (-(105/16)*r^6*(4+r^2)*K r y x^9) * k

lemma H_bounds {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (y x: S) :
    100 * r^6 * K r y x^11 ≤ H r y x ∧ H r y x ≤ 400 * r^6 * K r y x^11:= by
  have hd: dist x y^2 ≤ 4:= by nlinarith [diam x y, dist_nonneg (x:= x) (y:= y)]
  have hr2: r^2 ≤ 1:= by nlinarith
  have hp: 5 ≤ 9/4*(4+r^2) - (r^2+dist x y^2):= by nlinarith
  have hq: 9/4*(4+r^2) - (r^2+dist x y^2) ≤ 12:= by nlinarith [sq_nonneg (dist x y)]
  have hk: 0 ≤ K r y x:= by unfold K; positivity
  have h₁: 100 ≤ 105/16*(4+r^2)*(9/4*(4+r^2) - (r^2+dist x y^2)):= by
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith: 0 ≤ 9/4*(4+r^2) - (r^2+dist x y^2))]
  have h₂: 105/16*(4+r^2)*(9/4*(4+r^2) - (r^2+dist x y^2)) ≤ 400:= by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2)
      (by linarith: 0 ≤ 9/4*(4+r^2) - (r^2+dist x y^2))]
  unfold H
  constructor
  · apply le_of_eq_of_le (by ring: 100*r^6*K r y x^11 = 100*(r^6*K r y x^11))
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity: 0 ≤ r^6*K r y x^11)).trans_eq (by ring)
  · exact (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right h₂
      (by positivity: 0 ≤ r^6*K r y x^11))).trans_eq (by ring)

lemma Mean.pos (m: Mean) {f: (S → ℝ)} (hc: Continuous f) (hp: ∀ x, 0 ≤ f x) :
    0 ≤ m.I f:= (m.const 0).symm.le.trans (m.mono continuous_const hc hp)

lemma Mean.applyP (m: Mean) {f h: (S → ℝ)} (hp: P f h): m.I h = (105/16) * m.I f:= by
  obtain ⟨u,v,⟨_,a⟩,⟨_,b⟩,e⟩:= hp
  have eh: h = v - (11/2: ℝ) • u + (105/16: ℝ) • f:= funext e
  rw [eh, map_add, map_sub, map_smul, map_smul, m.lap a, m.lap b]
  simp

lemma Kpos {r: ℝ} (hr: 0 < r) (y x: S): 0 < K r y x:= by
  unfold K
  positivity

lemma Mean.boundK (m: Mean) {r: ℝ} (hr: 0 < r) (y: S): m.I (K r y) ≤ 1:= by
  have hj:= J.Kern hr y
  have hp: m.I (K r y + (1/4: ℝ) • kl r y) ≤ m.I (fun _ => (1: ℝ)):= by
    refine m.mono (hj.1.add (continuous_const.mul hj.2.1)) continuous_const fun x => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kl]
    have hk:= Kpos hr y x
    have ha: 0 ≤ 3/4*r^2*(4+r^2)*K r y x^5:= by positivity
    have hb: 0 ≤ r^2*K r y x^3:= by positivity
    have hz:= mul_nonneg (sq_nonneg (K r y x - 1))
      (show 0 ≤ K r y x + 2 by positivity)
    linarith only [ha,hb,hz,hk]
  rwa [map_add, map_smul, m.lap hj, smul_zero, add_zero, m.const] at hp

lemma Mean.boundH (m: Mean) {r: ℝ} (hr: 0 < r) (hr': r ≤ 1) (y: S) :
    2 ≤ m.I (H r y) ∧ m.I (H r y) ≤ 10:= by
  rw [m.applyP (P.smooth hr y)]
  have hk:= kc hr y
  have hg: Continuous (G r y):= by unfold G; fun_prop
  have hl: m.I (fun _ => (1:ℝ)/3) ≤ m.I (G r y):= by
    refine m.mono continuous_const hg fun x => ?_
    have hq: 1/3 ≤ K r y x:= by
      unfold K
      rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, one_mul,
        Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith [diam x y, dist_nonneg (x:= x) (y:= y)]⟩
    exact hq.trans (le_add_of_nonneg_right (by have:= Kpos hr y x; positivity))
  have hu: m.I (G r y) ≤ m.I ((5/4: ℝ) • K r y):= by
    refine m.mono hg (continuous_const.mul hk) fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, G]
    have hp:= Kpos hr y x
    have hh:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
    have ht: r^2*K r y x^2 ≤ 1:= by nlinarith [sq_nonneg (dist x y * K r y x)]
    nlinarith [mul_le_mul_of_nonneg_right ht hp.le]
  rw [map_smul, smul_eq_mul] at hu
  rw [m.const] at hl
  constructor <;> linarith [m.boundK hr y]

lemma Mean.K7 (m: Mean) {r: ℝ} (hr: 0 < r) (y: S) :
    r^2 * m.I (K r y ^ 7) ≤ 1:= by
  have hk:= kc hr y
  have h7:= m.pos (show Continuous (K r y ^ 7) from hk.pow 7)
    (fun x => pow_nonneg (Kpos hr y x).le _)
  have ht:= m.lap (J.powK hr y 2)
  have e: Lj r ((2:ℕ)+1) (2+1) y =
      (15/4: ℝ) • (K r y ^ 3) - (15/4 * r^2 * (4+r^2)) • (K r y ^ 7):= by
    funext x
    simp only [Lj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Nat.cast_ofNat]
    ring
  rw [e, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ht
  have hu: m.I (kl r y + (2:ℝ) • (K r y^3)) ≤ m.I ((7/4: ℝ) • K r y):= by
    refine m.mono ((J.Kern hr y).2.1.add (continuous_const.mul (hk.pow 3)))
      (continuous_const.mul hk) fun x => ?_
    simp only [kl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    have hp:= Kpos hr y x
    linarith only [show 0 ≤ r^2*K r y x^3 by positivity,
      show 0 ≤ 3/4*r^2*(4+r^2)*K r y x^5 by positivity]
  rw [map_add, m.lap (J.Kern hr y), map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hu
  linarith only [m.boundK hr y, hu, ht,
    show 0 ≤ r^4*m.I (K r y^7) by positivity]

def cap (r: ℝ) (y x: S):=
  let z:= (r*K r y x)^2
  K r y x * (1 + z/2 + 3*z^2/8)

lemma capCont {r: ℝ} (hr: 0 < r) (y: S): Continuous (cap r y):= by
  have h:= kc hr y
  unfold cap
  fun_prop

lemma capDeriv (y x: S) {r: ℝ} (hr: 0 < r) :
    HasDerivAt (fun u => cap u y x) (-15/8*r^5*K r y x^7) r:= by
  have hd:= hasDerivAt_id' r
  have hk: HasDerivAt (fun u => K u y x) (-r*K r y x^3) r:= by
    have hh:= (hd.pow 2).add_const (dist x y^2)
    have hp: 0 < r^2 + dist x y^2:= by positivity
    convert (hh.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne' using 1
    · rfl
    simp only [K,Pi.pow_apply]
    ring
  have hz:= (hd.mul hk).pow 2
  convert hk.mul (((hasDerivAt_const r (1:ℝ)).add (hz.div_const 2)).add
    (((hz.pow 2).const_mul 3).div_const 8)) using 1
  · rfl
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

lemma Mean.cap_diff (m: Mean) {s r: ℝ} (hs: 0 < s) (hsr: s < r) (hr: r ≤ 2*s)
    (y: S): m.I (cap s y) ≤ m.I (cap r y) + 8*r^4:= by
  have hp:= hs.trans hsr
  have hz: m.I (cap s y) ≤ m.I (cap r y + (2*r^6) • (K s y^7)):= by
    refine m.mono (capCont hs y) ((capCont hp y).add
      (continuous_const.mul ((kc hs y).pow 7))) fun x => ?_
    have hder (t: ℝ) (ht: s ≤ t):= capDeriv y x (hs.trans_le ht)
    obtain ⟨t,⟨hst,htr⟩,he⟩:= exists_hasDerivAt_eq_slope (fun t => cap t y x)
      (fun t => -15/8*t^5*K t y x^7) hsr
      (fun t ht => (hder t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => hder t ht.1.le)
    rw [eq_div_iff (sub_pos.mpr hsr).ne'] at he
    have ht:= hs.trans hst
    have hk: K t y x ≤ K s y x:= by
      unfold K
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (Real.sqrt_le_sqrt (by gcongr))
    have h0:= Kpos ht y x
    have hz: (15:ℝ)/8*t^5*K t y x^7*(r-s) ≤ 2*r^5*K s y x^7*r:= by
      have hr': r-s ≤ r:= sub_le_self _ hs.le
      have h0':= Kpos hs y x
      gcongr; norm_num
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    linarith only [he,hz]
  rw [map_add, map_smul, smul_eq_mul] at hz
  have hh:= m.pos ((kc hs y).pow 7) (fun x => pow_nonneg (Kpos hs y x).le _)
  have h2: r^2 ≤ 4*s^2:= by nlinarith
  have h3:= mul_le_mul_of_nonneg_right h2 hh
  have h4: r^2 * m.I (K s y^7) ≤ 4:= by linarith only [m.K7 hs y,h3]
  linarith only [hz, mul_le_mul_of_nonneg_left h4 (by positivity: 0 ≤ r^4)]

lemma Mean.cap_all (m: Mean) {s r: ℝ} (hs: 0 < s) (hsr: s ≤ r) (y: S) :
    m.I (cap s y) ≤ m.I (cap r y) + 10*r^4:= by
  obtain ⟨j,hj⟩:= pow_unbounded_of_one_lt (r/s) (by norm_num: (1:ℝ) < 2)
  rw [div_lt_iff₀ hs] at hj
  induction j generalizing r with
  | zero => rw [pow_zero, one_mul] at hj; exact (hj.not_ge hsr).elim
  | succ j ih =>
    rcases hsr.eq_or_lt with he|he
    · subst r
      exact le_add_of_nonneg_right (by positivity)
    by_cases h: r ≤ 2*s
    · linarith only [m.cap_diff hs he h y,show 0 ≤ r^4 by positivity]
    have hr:= hs.trans he
    rw [pow_succ] at hj
    have ht:= ih (r:= r/2) (by linarith) (by linarith)
    linarith only [ht, m.cap_diff (by positivity: 0 < r/2) (by linarith: r/2 < r)
      (by linarith) y, show 0 ≤ r^4 by positivity]

lemma Mean.radial_cap (m: Mean) {r: ℝ} (hr: 0 < r) (x y: S) :
    m.I (cap r x) = m.I (cap r y):= by
  let k:= fun t: ℝ => (√(r^2+(2-2*t)))⁻¹
  let f:= fun t => k t * (1 + (r*k t)^2/2 + 3*((r*k t)^2)^2/8)
  have hk: ContinuousOn k (Set.Icc (-1) 1):= by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact (Real.sqrt_pos.mpr (by nlinarith [ht.2])).ne'
  have hf: ContinuousOn f (Set.Icc (-1) 1):= by
    have hp: Continuous (fun z: ℝ => z * (1 + (r*z)^2/2 + 3*((r*z)^2)^2/8)):= by fun_prop
    exact hp.comp_continuousOn hk
  have he (w: S): cap r w = fun z => f (angle w z):= by
    funext z
    simp only [cap,K,f,k,angle,dsq]
  rw [he,he,m.radial x y f hf]

lemma Mean.cap_bounds (m: Mean) {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (y: S) :
    1/3 ≤ m.I (cap r y) ∧ m.I (cap r y) ≤ 2:= by
  have hk:= kc hr y
  have hc:= capCont hr y
  constructor
  · rw [← m.const (1/3)]
    refine m.mono continuous_const hc fun x => ?_
    have ha: 1/3 ≤ K r y x:= by
      unfold K
      rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, one_mul,
        Real.sqrt_le_iff]
      exact ⟨by norm_num,by nlinarith [diam x y,dist_nonneg (x:= x) (y:= y)]⟩
    apply ha.trans
    have hp:= Kpos hr y x
    unfold cap
    exact le_mul_of_one_le_right hp.le (by
      linarith only [sq_nonneg (r*K r y x),sq_nonneg ((r*K r y x)^2)])
  · have hu: m.I (cap r y) ≤ m.I ((2:ℝ) • K r y):= by
      refine m.mono hc (continuous_const.mul hk) fun x => ?_
      have he:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
      have h0: (r*K r y x)^2 ≤ 1:= by nlinarith [sq_nonneg (dist x y*K r y x)]
      rw [Pi.smul_apply,smul_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Kpos hr y x).le
      nlinarith [sq_nonneg (r*K r y x)]
    rw [map_smul,smul_eq_mul] at hu
    linarith [m.boundK hr y]

lemma row_ub {x: Fin n → S} (hx: Best x) (i: Fin n) :
    row x i (x i) ≤ (n:ℝ):= by
  have ht: 3 * row x i (x i) ≤ ∑ j ∈ Finset.univ.erase i,
      (((dist (x i) (x j))⁻¹)^3 + 2):= by
    unfold row
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set t:= (dist (x i) (x j))⁻¹
    have h: 0 ≤ t:= by positivity
    nlinarith [mul_nonneg (sq_nonneg (t-1)) (by positivity: 0 ≤ t+2)]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at ht
  have hc: (((Finset.univ.erase i).card:ℕ):ℝ) ≤ n:= by exact_mod_cast (show
    (Finset.univ.erase i).card ≤ n by simp)
  linarith [cube_control hx i]

def contactLevel (x: Fin n → S):= sSup (Set.range fun i => row x i (x i))
def avg (m: Mean) (x: Fin n → S) (h: ℝ):=
  sSup {u | ∃ i r, 0 < r ∧ r ≤ h ∧ u = m.I (cap r (x i))}
def mass (m: Mean) (x: Fin n → S) (h: ℝ):= contactLevel x / avg m x h

lemma normalization {x: Fin n → S} {h: ℝ} (hx: Best x) (hn: 2 ≤ n)
    (hh: 0 < h) (hh1: h ≤ 1) (m: Mean) :
    (n:ℝ)/8 ≤ mass m x h ∧ mass m x h ≤ 4*n ∧
      ∀ i, ∃ s, 0 < s ∧ s ≤ h ∧ row x i (x i) ≤ mass m x h*m.I (cap s (x i)) + 1/h:= by
  let i₀: Fin n:= ⟨0,by omega⟩
  have hm: ∀ i, row x i (x i) ≤ contactLevel x:= fun i =>
    le_csSup (Set.finite_range (fun j => row x j (x j))).bddAbove (Set.mem_range_self i)
  have hn': (2:ℝ) ≤ n:= by exact_mod_cast hn
  have hl: (n:ℝ)/4 ≤ contactLevel x:= by linarith [row_lb hx i₀,hm i₀]
  have hu: contactLevel x ≤ (n:ℝ):= by
    apply csSup_le ⟨_,Set.mem_range_self i₀⟩
    rintro _ ⟨i,rfl⟩
    exact row_ub hx i
  let T: Set ℝ:= {u | ∃ i r, 0 < r ∧ r ≤ h ∧ u = m.I (cap r (x i))}
  have ht: m.I (cap h (x i₀)) ∈ T:= ⟨i₀,h,hh,le_rfl,rfl⟩
  have ha: ∀ u ∈ T, u ≤ 2:= by
    rintro _ ⟨i,r,hr,hr',rfl⟩
    exact (m.cap_bounds hr (hr'.trans hh1) (x i)).2
  have hb: 1/3 ≤ avg m x h:=
    (m.cap_bounds hh hh1 (x i₀)).1.trans (le_csSup ⟨2,ha⟩ ht)
  have hc: avg m x h ≤ 2:= csSup_le ⟨_,ht⟩ ha
  have hp: 0 < avg m x h:= by linarith
  have h1: (n:ℝ)/8 ≤ mass m x h:= (le_div_iff₀ hp).mpr (by nlinarith)
  have h2: mass m x h ≤ 4*n:= (div_le_iff₀ hp).mpr (by nlinarith)
  refine ⟨h1,h2, fun i => ?_⟩
  have hpos: 0 < mass m x h:= by linarith
  by_contra! hno
  have hh': avg m x h ≤ (row x i (x i) - 1/h) / mass m x h:= by
    apply csSup_le (show T.Nonempty from ⟨_,ht⟩)
    rintro _ ⟨j,s,hs,hs',rfl⟩
    rw [m.radial_cap hs (x j) (x i),le_div_iff₀ hpos]
    linarith only [hno s hs hs']
  rw [le_div_iff₀ hpos,mul_comm,mass,div_mul_cancel₀ _ hp.ne'] at hh'
  linarith only [hh',hm i,show 0 < 1/h by positivity]

lemma P.K5 {r: ℝ} (hr: 0 < r) (y: S): P (K r y ^ 5)
    (fun x => (70*(2+r^2)^2 + 35*r^2*(4+r^2))*K r y x^9 -
      315*(2+r^2)*r^2*(4+r^2)*K r y x^11 +
      3465/16*(r^2*(4+r^2))^2*K r y x^13):= by
  have a:= L.Kpow hr y 4
  have b:= ((a.scale (15/4)).plus ((L.Kpow hr y 6).scale (5*(2+r^2)))).plus
    ((L.Kpow hr y 8).scale (-35/4*r^2*(4+r^2)))
  have he: (15/4:ℝ) • (K r y ^ (4+1)) + (5*(2+r^2)) • (K r y^(6+1)) +
      (-35/4*r^2*(4+r^2)) • (K r y^(8+1)) = Lj r ((4:ℕ)+1) (4+1) y:= by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Lj, Nat.cast_ofNat]
    ring
  rw [he] at b
  refine ⟨_,_,a,b,fun x => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Lj, Nat.cast_ofNat]
  ring

def capRhs (r: ℝ) (y x: S):=
  r^6*K r y x^11 * (105/16*(8+3*r^2)*(r^2+dist x y^2) -
    945/32*(4+r^2)*(4+3*r^2) + 10395/128*(4+r^2)^2*(r*K r y x)^2)

set_option maxHeartbeats 600000 in
lemma P.capped {r: ℝ} (hr: 0 < r) (y: S): P (cap r y) (capRhs r y):= by
  have a:= ((P.K1 hr y).plus ((P.K3 hr y).scale (r^2/2))).plus
    ((P.K5 hr y).scale (3*r^4/8))
  convert a using 1
  · funext x
    simp only [cap, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  funext x
  simp only [capRhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have k:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
  linear_combination (105/16*r^6*(8+3*r^2)*K r y x^9)*k

lemma capRhs_bound {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (y x: S) :
    |capRhs r y x| ≤ 40 * H r y x:= by
  have hd: dist x y^2 ≤ 4:= by nlinarith [diam x y, dist_nonneg (x:= x) (y:= y)]
  have hur: r^2 ≤ 1:= by nlinarith
  have hk:= Kpos hr y x
  have hu: (r * K r y x)^2 ≤ 1:= by
    have he:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
    nlinarith [sq_nonneg (dist x y * K r y x)]
  have ha: 105/16*(8+3*r^2)*(r^2+dist x y^2) ≤ (105:ℝ)/16*(8+3*1)*(1+4):= by gcongr
  have hb: 945/32*(4+r^2)*(4+3*r^2) ≤ (945:ℝ)/32*(4+1)*(4+3*1):= by gcongr
  have hc: 10395/128*(4+r^2)^2*(r*K r y x)^2 ≤ (10395:ℝ)/128*(4+1)^2*1:= by gcongr
  have hn: 0 ≤ r^6*K r y x^11:= by positivity
  unfold capRhs
  rw [abs_mul, abs_of_nonneg hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H_bounds hr hr1 y x).1
    (by norm_num: (0:ℝ) ≤ 40))
  rw [show 40 * (100*r^6*K r y x^11) = r^6*K r y x^11 * 4000 by ring]
  apply mul_le_mul_of_nonneg_left _ hn
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hb, show 0 ≤ 105/16*(8+3*r^2)*(r^2+dist x y^2) by positivity,
      show 0 ≤ 10395/128*(4+r^2)^2*(r*K r y x)^2 by positivity]
  · linarith only [ha,hc,show 0 ≤ 945/32*(4+r^2)*(4+3*r^2) by positivity]

def probe (r: ℝ) (y: S): (S → ℝ):= r^6 • (K r y^11)

def probeRhs (r: ℝ) (y x: S):=
  let z:= (r*K r y x)^2
  probe r y x * (120*r^4 - 1320*r^2*(2+r^2)*z +
    (1430*r^2*(4+r^2)+2860*(2+r^2)^2)*z^2 -
    10725/2*(2+r^2)*(4+r^2)*z^3 + 36465/16*(4+r^2)^2*z^4)

set_option maxHeartbeats 900000 in
lemma P.probe_test {r: ℝ} (hr: 0 < r) (y: S) :
    P (r^4 • probe r y) (probeRhs r y):= by
  have a:= L.Kpow hr y 10
  have b:= ((a.scale (-33/4)).plus ((L.Kpow hr y 12).scale (44*(2+r^2)))).plus
    ((L.Kpow hr y 14).scale (-143/4*r^2*(4+r^2)))
  have he: (-33/4:ℝ) • (K r y ^ (10+1)) + (44*(2+r^2)) • (K r y^(12+1)) +
      (-143/4*r^2*(4+r^2)) • (K r y^(14+1)) = Lj r ((10:ℕ)+1) (10+1) y:= by
    funext x
    simp only [Lj, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [he] at b
  refine ⟨_,_,(a.scale (r^6)).scale (r^4),(b.scale (r^6)).scale (r^4),fun x => ?_⟩
  simp only [probeRhs, probe, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    Lj,Nat.cast_ofNat]
  ring

lemma probeRhs_bound {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (y x: S) :
    |probeRhs r y x| ≤ 1000 * H r y x:= by
  set z:= (r*K r y x)^2
  have hz: 0 ≤ z:= sq_nonneg _
  have hz1: z ≤ 1:= by
    have he:= Ks (x:= x) (y:= y) (show 0 < r^2 + dist x y^2 by positivity)
    unfold z
    nlinarith [sq_nonneg (dist x y * K r y x)]
  have hu: r^2 ≤ 1:= by nlinarith
  have ha: 120*r^4 + (1430*r^2*(4+r^2)+2860*(2+r^2)^2)*z^2 +
      36465/16*(4+r^2)^2*z^4 ≤ 100000:= by
    calc
      _ ≤ (120:ℝ)*1^4 + (1430*1*(4+1)+2860*(2+1)^2)*1^2 +
          36465/16*(4+1)^2*1^4:= by gcongr
      _ ≤ _:= by norm_num
  have hb: 1320*r^2*(2+r^2)*z + 10725/2*(2+r^2)*(4+r^2)*z^3 ≤ 100000:= by
    calc
      _ ≤ (1320:ℝ)*1*(2+1)*1 + 10725/2*(2+1)*(4+1)*1^3:= by gcongr
      _ ≤ _:= by norm_num
  have hk:= Kpos hr y x
  have hp: 0 ≤ probe r y x:= mul_nonneg (by positivity) (pow_nonneg hk.le 11)
  unfold probeRhs
  rw [abs_mul, abs_of_nonneg hp]
  have hh: 100 * probe r y x ≤ H r y x:= by
    change 100 * (r^6*K r y x^11) ≤ _
    rw [← mul_assoc]
    exact (H_bounds hr hr1 y x).1
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num: (0:ℝ) ≤ 1000))
  rw [show 1000*(100*probe r y x) = probe r y x*100000 by ring]
  apply mul_le_mul_of_nonneg_left _ hp
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hb, show 0 ≤ 120*r^4 + (1430*r^2*(4+r^2)+2860*(2+r^2)^2)*z^2 +
      36465/16*(4+r^2)^2*z^4 by positivity]
  · linarith only [ha, show 0 ≤ 1320*r^2*(2+r^2)*z + 10725/2*(2+r^2)*(4+r^2)*z^3
      by positivity]

lemma probe_bounds {r: ℝ} (hr: 0 < r) (hr': r ≤ 1) (y x: S) :
    100 * probe r y x ≤ H r y x ∧ H r y x ≤ 400 * probe r y x:= by
  simpa only [probe, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,mul_assoc] using H_bounds hr hr' y x

lemma Mean.probe_bound (m: Mean) {r: ℝ} (hr: 0 < r) (hr': r ≤ 1) (y: S) :
    1/200 ≤ m.I (probe r y) ∧ m.I (probe r y) ≤ 1/10:= by
  have hk:= kc hr y
  have hp: Continuous (probe r y):= continuous_const.mul (hk.pow 11)
  have hh: Continuous (H r y):= by unfold H; fun_prop
  have h1: m.I ((100:ℝ) • probe r y) ≤ m.I (H r y):=
    m.mono (continuous_const.mul hp) hh (fun x => (probe_bounds hr hr' y x).1)
  have h2: m.I (H r y) ≤ m.I ((400:ℝ) • probe r y):=
    m.mono hh (continuous_const.mul hp) (fun x => (probe_bounds hr hr' y x).2)
  rw [map_smul,smul_eq_mul] at h1 h2
  obtain ⟨a,b⟩:= m.boundH hr hr' y
  constructor <;> linarith

lemma L.compare {w l: (S → ℝ)} (h: L w l) {a: ℝ} (ha: 0 < a)
    (hb: ∀ x, l x ≤ a*w x) (x: S): 0 ≤ w x:= by
  obtain ⟨g,hj⟩:= h
  obtain ⟨y,_,hy⟩:= isCompact_univ.exists_isMinOn
    (show (Set.univ: Set S).Nonempty from ⟨x,Set.mem_univ x⟩) hj.1.continuousOn
  have h0:= hj.minimum (x:= y) fun z => hy (Set.mem_univ z)
  have h1: 0 ≤ a*w y:= h0.trans (hb y)
  rw [← mul_zero a, mul_le_mul_iff_right₀ ha] at h1
  exact h1.trans (hy (Set.mem_univ x))

lemma P.compare {w h: (S → ℝ)} (hw: P w h) (hh: ∀ x, 0 ≤ h x) (x: S): 0 ≤ w x:= by
  obtain ⟨u,v,h₁,h₂,h₃⟩:= hw
  apply h₁.compare (a:= 7/4) (by norm_num) _ x
  intro y
  have hl:= (h₁.scale (7/4)).plus (h₂.scale (-1))
  have hp: 0 ≤ ((7/4:ℝ) • w + (-1:ℝ) • u) y:= by
    refine hl.compare (a:= 15/4) (by norm_num) (fun z => ?_) y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [h₃ z,hh z]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hp
  linarith

lemma P.cont {w h: (S → ℝ)} (hw: P w h): Continuous h:= by
  obtain ⟨u,v,h₁,h₂,h₃⟩:= hw
  rw [show h = fun x => v x - 11/2*u x + 105/16*w x from funext h₃]
  have hf:= h₁.cont
  have hu:= h₁.cont'
  have hv:= h₂.cont'
  fun_prop

lemma P.constant (a: ℝ): P (fun _ => a) (fun _ => (105/16)*a):= by
  refine ⟨0,0,⟨_,J.const a⟩,⟨_,J.const 0⟩,fun _ => ?_⟩
  simp

lemma P.abs_bound {w h: (S → ℝ)} (hw: P w h) {A: ℝ} (hh: ∀ x, |h x| ≤ A) (x: S) :
    |w x| ≤ 16/105*A:= by
  have ha (e: ℝ) (he: e = 1 ∨ e = -1) :
      0 ≤ (fun _: S => 16/105*A) x + e*w x:= by
    apply ((P.constant (16/105*A)).plus (hw.scale e)).compare _ x
    intro y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases he with rfl|rfl <;> linarith [(abs_le.mp (hh y)).1,(abs_le.mp (hh y)).2]
  exact abs_le.mpr ⟨by linarith [ha 1 (.inl rfl)],by linarith [ha (-1) (.inr rfl)]⟩

lemma Mean.abs_le' (m: Mean) {f: (S → ℝ)} {r: ℝ} (hf: Continuous f)
    (h: ∀ x, |f x| ≤ r): |m.I f| ≤ r:= by
  apply abs_le.mpr
  constructor
  · exact (m.const (-r)).symm.le.trans
      (m.mono continuous_const hf fun x => (abs_le.mp (h x)).1)
  · exact (m.mono hf continuous_const fun x => (abs_le.mp (h x)).2).trans (m.const r).le

lemma Mean.quad (m: Mean) {d: ℝ} (hd: 0 < d) :
    ∃ (s: Finset S) (w: (S → ℝ)), (∀ y, 0 ≤ w y) ∧ (∑ y ∈ s, w y) = 1 ∧
      ∀ (f: (S → ℝ)) (r: ℝ), Continuous f → 0 ≤ r →
        (∀ x y, dist x y < d → |f x - f y| ≤ r) →
        |m.I f - ∑ y ∈ s, w y*f y| ≤ r:= by
  classical
  obtain ⟨t,_,ht,hc⟩:= (isCompact_univ (X:= S)).finite_cover_balls hd
  let s:= ht.toFinset
  let a:= fun (y x: S) => max (d-dist x y) 0
  let b:= fun x => ∑ y ∈ s, a y x
  have ha (y: S): Continuous (a y):= by unfold a; fun_prop
  have hb (x: S): 0 < b x:= by
    have hh:= hc (Set.mem_univ x)
    simp only [Set.mem_iUnion,Metric.mem_ball] at hh
    obtain ⟨y,hy,he⟩:= hh
    exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
      ⟨y,ht.mem_toFinset.mpr hy,lt_max_of_lt_left (sub_pos.mpr he)⟩
  let p:= fun (y x: S) => a y x / b x
  have hp (y: S): Continuous (p y):=
    (ha y).div (continuous_finsetSum s fun i _ => ha i) fun x => (hb x).ne'
  have hn (y x: S): 0 ≤ p y x:= div_nonneg (le_max_right _ _) (hb x).le
  have he (x: S): ∑ y ∈ s, p y x = 1:= by
    unfold p
    rw [← Finset.sum_div]
    exact div_self (hb x).ne'
  refine ⟨s,fun y => m.I (p y),fun y => m.pos (hp y) (hn y),?_,?_⟩
  · rw [← map_sum,show ∑ y ∈ s, p y = fun _ => (1:ℝ) by
      funext x; rw [Finset.sum_apply]; exact he x,m.const]
  intro f r hf _hr hv
  have eq: ∑ y ∈ s, m.I (p y)*f y = m.I (∑ y ∈ s, f y • p y):= by
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [eq,← map_sub]
  have hsum: Continuous (∑ y ∈ s, f y • p y):= by
    rw [show (∑ y ∈ s, f y • p y) = (fun x => ∑ y ∈ s, f y * p y x) by
      funext x; simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul]]
    exact continuous_finsetSum s fun y _ => continuous_const.mul (hp y)
  apply m.abs_le' (hf.sub hsum)
  intro x
  have e: (f - ∑ y ∈ s, f y • p y) x = ∑ y ∈ s, p y x*(f x-f y):= by
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul,he,one_mul]
    exact congrArg (f x - ·) (Finset.sum_congr rfl fun y _ => mul_comm _ _)
  rw [e]
  calc
    _ ≤ ∑ y ∈ s, |p y x * (f x - f y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ s, p y x * r:= by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (hn y x)]
      by_cases h: dist x y < d
      · exact mul_le_mul_of_nonneg_left (hv _ _ h) (hn _ _)
      have hz: p y x = 0:= by
        simp only [p,a,max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),zero_div]
      simp [hz]
    _ = _:= by rw [← Finset.sum_mul,he,one_mul]

def gap (m: Mean) (x: Fin n → S) (a: ℝ): (S → ℝ) →ₗ[ℝ] ℝ:=
  { toFun:= fun f => (∑ i, f (x i)) - a*m.I f
    map_add':= fun f g => by simp only [Pi.add_apply,Finset.sum_add_distrib,map_add]; ring
    map_smul':= fun r f => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,map_smul,← Finset.mul_sum]
      ring }

lemma gap_eq (m: Mean) (x: Fin n → S) (a: ℝ) (f: (S → ℝ)) :
    gap m x a f = (∑ i, f (x i)) - a*m.I f:= by
  rfl

lemma Hsym (r: ℝ) (y x: S): H r y x = H r x y:= by
  simp only [H,K,dist_comm y x]

lemma Mean.H_same (m: Mean) {r: ℝ} (hr: 0 < r) (x y: S) :
    m.I (H r x) = m.I (H r y):= by
  rw [m.applyP (P.smooth hr x),m.applyP (P.smooth hr y)]
  let k:= fun t: ℝ => (√(r^2+(2-2*t)))⁻¹
  let f:= fun t => k t + r^2/4*k t^3
  have hk: ContinuousOn k (Set.Icc (-1) 1):= by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact (Real.sqrt_pos.mpr (by nlinarith [ht.2])).ne'
  have hf: ContinuousOn f (Set.Icc (-1) 1):= by unfold f; fun_prop
  have he (w: S): G r w = fun z => f (angle w z):= by
    funext z
    simp only [G,K,f,k,angle,dsq]
  rw [he,he,m.radial x y f hf]

lemma gap_bound {m: Mean} {x: Fin n → S} {a C: ℝ} {f: (S → ℝ)}
    (ha: 0 ≤ a) (hc: Continuous f) (h: ∀ z, |f z| ≤ C) :
    |gap m x a f| ≤ ((n:ℝ)+a)*C:= by
  rw [gap_eq,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s:= Finset.univ) (fun i _ => h (x i))
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (m.abs_le' hc h) ha

lemma G_lower (x: Fin n → S) (hx: Best x) (hn: 2 ≤ n)
    {s ε: ℝ} (hs: 0 < s) (hε: 0 < ε) (hε1: ε ≤ 1)
    (hsmall: s*((n:ℝ)+1)^2 ≤ ε) (z: S) :
    contactLevel x - ε ≤ ∑ i, G s z (x i):= by
  let R:= (n:ℝ)+1
  have hp: 0 < R:= by unfold R; positivity
  have hM: contactLevel x ≤ (n:ℝ):= by
    apply csSup_le ⟨_,Set.mem_range_self (⟨0,by omega⟩: Fin n)⟩
    rintro _ ⟨i,rfl⟩
    exact row_ub hx i
  have hk: ∀ i, K s z (x i) ≤ G s z (x i):= by
    intro i
    have:= Kpos hs z (x i)
    unfold G
    exact le_add_of_nonneg_right (by positivity)
  apply le_trans _ (Finset.sum_le_sum (s:= Finset.univ) fun i _ => hk i)
  by_cases h: ∃ i, R ≤ K s z (x i)
  · obtain ⟨i,hi⟩:= h
    apply le_trans _ (Finset.single_le_sum (f:= fun j => K s z (x j))
      (fun j _ => (Kpos hs _ _).le) (Finset.mem_univ i))
    unfold R at hi
    linarith
  push Not at h
  have hrel (i: Fin n): (1 - s*R) ≤ dist z (x i)*K s z (x i):= by
    have ht: 1 ≤ (s+dist z (x i))*K s z (x i):= by
      rw [K,← div_eq_mul_inv, le_div_iff₀ (by positivity),one_mul,dist_comm (x i) z,
        Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [mul_nonneg hs.le (dist_nonneg (x:= z) (y:= x i))]⟩
    linarith only [ht,mul_lt_mul_of_pos_left (h i) hs]
  have h1: 0 < 1 - s*R:= by
    have hr: 1 < R:= by
      unfold R
      have: 0 < (n:ℝ):= by exact_mod_cast (by omega: 0 < n)
      linarith
    have h2: s*R < s*R^2:= mul_lt_mul_of_pos_left (by nlinarith) hs
    change s*R^2 ≤ ε at hsmall
    linarith
  have hz (j: Fin n): z ≠ x j:= by
    intro he
    have:= hrel j
    rw [he,dist_self,zero_mul] at this
    linarith
  have hw: contactLevel x ≤ ∑ j, (dist z (x j))⁻¹:= by
    apply csSup_le ⟨_,Set.mem_range_self (⟨0,by omega⟩: Fin n)⟩
    rintro _ ⟨i,rfl⟩
    refine (contact hx i z fun j _ => hz j).trans ?_
    unfold row
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => by positivity
  have hu: (1-s*R)*contactLevel x ≤ ∑ i, K s z (x i):= by
    refine (mul_le_mul_of_nonneg_left hw h1.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (dist_pos.mpr (hz i)),mul_comm (K s z (x i))]
    exact hrel i
  have hq:= mul_le_mul_of_nonneg_left (show contactLevel x ≤ R by unfold R; linarith)
    (show 0 ≤ s*R by positivity)
  change s*R^2 ≤ ε at hsmall
  linarith only [hq,hsmall,hu]

lemma H_approx (m: Mean) (g: (S → ℝ)) (hg: Continuous g) {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, |m.I (H t z * g) - m.I (H t z)*g z| ≤ ε:= by
  obtain ⟨δ,hδ,hd⟩:= Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
    (ε/20) (by positivity)
  obtain ⟨B,hB⟩:= isBounded_iff_forall_norm_le.mp (isCompact_range hg).isBounded
  have hb (x: S): |g x| ≤ B:= by simpa only [Real.norm_eq_abs] using hB _ (Set.mem_range_self x)
  have ht: Tendsto (fun t: ℝ => 400*t^6*(δ⁻¹)^11*(B+B)) (𝓝[>] 0) (𝓝 0):= by
    have h: Continuous (fun t: ℝ => 400*t^6*(δ⁻¹)^11*(B+B)):= by fun_prop
    have h':= h.continuousAt (x:= (0:ℝ)) |>.tendsto
    simpa only [zero_pow (by norm_num: (6:ℕ) ≠ 0),mul_zero,zero_mul] using
      h'.mono_left (nhdsWithin_le_nhds (s:= Set.Ioi 0))
  have hlo: ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1:= mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hlo,ht.eventually (Iio_mem_nhds (half_pos hε))]
    with t ht0 ht1 hsmall
  have hp: 0 < t:= ht0
  have hu: t ≤ 1:= le_of_lt ht1
  intro z
  let R:= H t z
  have hc: Continuous R:= (P.smooth hp z).cont
  let f:= R*g - g z • R
  let q:= (ε/20) • R + (fun _: S => ε/2)
  have he (x: S): |f x| ≤ q x:= by
    have hk:= Kpos hp z x
    have hR: 0 ≤ R x:= (show 0 ≤ 100*t^6*K t z x^11 by positivity).trans
      (H_bounds hp hu z x).1
    change |R x*g x - g z*R x| ≤ ε/20*R x + ε/2
    rw [mul_comm (g z),← mul_sub,abs_mul,abs_of_nonneg hR]
    by_cases h: dist x z < δ
    · have he': |g x - g z| < ε/20:= by simpa [Real.dist_eq] using hd h
      linarith only [mul_le_mul_of_nonneg_left he'.le hR,hε]
    have hk': K t z x ≤ δ⁻¹:= by
      unfold K
      apply (inv_le_inv₀ (by positivity) hδ).mpr
      rw [Real.le_sqrt hδ.le (by positivity)]
      nlinarith [le_of_not_gt h]
    have h': |g x - g z| ≤ B+B:= (abs_sub _ _).trans (add_le_add (hb x) (hb z))
    have h'': R x ≤ 400*t^6*(δ⁻¹)^11:= (H_bounds hp hu z x).2.trans (by gcongr)
    have hs: 400*t^6*(δ⁻¹)^11*(B+B) < ε/2:= hsmall
    exact (mul_le_mul h'' h' (abs_nonneg _) (by positivity)).trans
      (hs.le.trans (le_add_of_nonneg_left (by positivity)))
  have hf: Continuous f:= (hc.mul hg).sub (continuous_const.mul hc)
  have hq: Continuous q:= (continuous_const.mul hc).add continuous_const
  have e: |m.I f| ≤ m.I q:= by
    refine abs_le.mpr ⟨?_,m.mono hf hq fun x => (abs_le.mp (he x)).2⟩
    rw [← map_neg]
    exact m.mono hq.neg hf fun x => (abs_le.mp (he x)).1
  unfold f q R at e
  rw [map_sub,map_smul,smul_eq_mul,mul_comm (g z),map_add,map_smul,smul_eq_mul,m.const] at e
  linarith only [e,mul_le_mul_of_nonneg_left (m.boundH hp hu z).2 hε.le]

lemma P.sum {ι: Type} {s: Finset ι} {f g: ι → (S → ℝ)} (hp: ∀ i, P (f i) (g i)) :
    P (∑ i ∈ s, f i) (∑ i ∈ s, g i):= by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h:= P.constant 0
    simp only [mul_zero] at h
    simp only [Finset.sum_empty]
    exact h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hp i).plus ih

lemma gap_smooth_lower {x: Fin n → S} (hx: Best x) (hn: 2 ≤ n)
    {h: ℝ} (hh: 0 < h) (hh1: h ≤ 1) (m: Mean)
    {s ε: ℝ} (hs: 0 < s) (hsh: s ≤ h) (he: 0 < ε) (he1: ε ≤ 1)
    (hsmall: s*((n:ℝ)+1)^2 ≤ ε) (y: S) :
    -ε ≤ gap m x (mass m x h) (G s y):= by
  obtain ⟨ha,_,_⟩:= normalization hx hn hh hh1 m
  have hna: 0 ≤ mass m x h:= (show 0 ≤ (n:ℝ)/8 by positivity).trans ha
  have hm: m.I (G s y) ≤ m.I (cap s y):= by
    have hK:= kc hs y
    refine m.mono (by unfold G; fun_prop) (capCont hs y) fun z => ?_
    unfold G cap
    have:= Kpos hs y z
    linarith only [show 0 ≤ s^2*K s y z^3 by positivity,
      show 0 ≤ s^4*K s y z^5 by positivity]
  let i: Fin n:= ⟨0,by omega⟩
  rw [m.radial_cap hs y (x i)] at hm
  let T: Set ℝ:= {u | ∃ j r, 0 < r ∧ r ≤ h ∧ u = m.I (cap r (x j))}
  have hb: BddAbove T:= by
    refine ⟨2,?_⟩
    rintro _ ⟨j,r,hr,hr',rfl⟩
    exact (m.cap_bounds hr (hr'.trans hh1) (x j)).2
  have ht: m.I (cap s (x i)) ≤ avg m x h:= le_csSup hb ⟨i,s,hs,hsh,rfl⟩
  have hav: 0 < avg m x h:= by linarith [(m.cap_bounds hs (hsh.trans hh1) (x i)).1]
  have heq: mass m x h * avg m x h = contactLevel x:= div_mul_cancel₀ _ hav.ne'
  rw [gap_eq]
  linarith only [heq,mul_le_mul_of_nonneg_left (hm.trans ht) hna,G_lower x hx hn hs he he1 hsmall y]

set_option maxHeartbeats 1100000 in
lemma gap_positive {x: Fin n → S} (hx: Best x) (hn: 2 ≤ n)
    {h: ℝ} (hh: 0 < h) (hh1: h ≤ 1) (m: Mean)
    {f g: (S → ℝ)} (hp: P f g) (hg: ∀ y, 0 ≤ g y) :
    0 ≤ gap m x (mass m x h) f:= by
  let a:= mass m x h
  let A:= gap m x a
  obtain ⟨ha,_,_⟩:= normalization hx hn hh hh1 m
  have hna: 0 ≤ a:= (show 0 ≤ (n:ℝ)/8 by positivity).trans ha
  have gc:= hp.cont
  obtain ⟨B,hB,hB'⟩:= (isCompact_range gc).isBounded.exists_pos_norm_le
  have gb (y: S): g y ≤ B:= le_trans (le_abs_self _) (by
    simpa only [Real.norm_eq_abs] using hB' _ (Set.mem_range_self y))
  by_contra! hf
  change A f < 0 at hf
  let ε:= min 1 (-A f / (B+n+a+1))
  have he: 0 < ε:= lt_min zero_lt_one (div_pos (neg_pos.mpr hf) (by positivity))
  have he1: ε ≤ 1:= min_le_left _ _
  have hz: ε*(B+n+a+1) ≤ -A f:= (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsmall: 0 < ε / ((n:ℝ)+1)^2:= by positivity
  obtain ⟨s,hs,hs₁,hs₂,hs₃⟩:= ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t < h from
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)).and ((show ∀ᶠ t in 𝓝[>] (0:ℝ),
    t < ε / ((n:ℝ)+1)^2 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsmall)).and
    (H_approx m g gc he)))).exists
  let o:= x (⟨0,by omega⟩: Fin n)
  let c:= m.I (H s o)
  have hc: 2 ≤ c:= (m.boundH hs (hs₁.le.trans hh1) o).1
  have hcont: Continuous (fun p: S × S => H s p.1 p.2*g p.2):= by
    unfold H K
    fun_prop (disch:= intros; positivity)
  obtain ⟨δ,hδ,hu⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hcont) ε he
  obtain ⟨t,w,hw,hw1,hq⟩:= m.quad hδ
  let F₀:= ∑ y ∈ t, (w y*g y) • G s y
  let H₀:= ∑ y ∈ t, (w y*g y) • H s y
  have pp: P (F₀ + (-c) • f) (H₀ + (-c) • g):=
    (P.sum (s:= t) (f:= fun y => (w y*g y) • G s y) (g:= fun y => (w y*g y) • H s y)
      fun y => (P.smooth hs y).scale _).plus (hp.scale _)
  have hq' (z: S): |(H₀ + (-c) • g) z| ≤ 2*ε:= by
    have b:= hq (H s z * g) ε ((P.smooth hs z).cont.mul gc) he.le (fun i j hij => by
      have ht: dist (z,i) (z,j) < δ:= by simpa [Prod.dist_eq] using hij
      simpa only [Real.dist_eq, Pi.mul_apply] using (hu ht).le)
    have d:= hs₃ z
    rw [m.H_same hs z o] at d
    have eq: H₀ z = ∑ y ∈ t, w y * (H s z * g) y:= by
      simp only [H₀,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      exact Finset.sum_congr rfl fun y _ => by rw [Hsym s y z]; ring
    rw [Pi.add_apply,eq,Pi.smul_apply,smul_eq_mul]
    unfold c
    obtain ⟨e₁,e₂⟩:= abs_le.mp b
    obtain ⟨e₃,e₄⟩:= abs_le.mp d
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hF: Continuous (F₀ + (-c) • f):= pp.choose_spec.choose_spec.1.cont
  have hhA: |A (F₀ + (-c) • f)| ≤ ((n:ℝ)+a)*ε:= by
    apply gap_bound hna hF
    intro y
    exact (pp.abs_bound hq' y).trans (by linarith)
  have hF₀: -(B*ε) ≤ A F₀:= by
    unfold F₀
    rw [map_sum]
    calc
      _ = ∑ y ∈ t, w y * (-(B*ε)):= by rw [← Finset.sum_mul,hw1,one_mul]
      _ ≤ _:= by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [map_smul,smul_eq_mul,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hw y)
        have hhg:= gap_smooth_lower hx hn hh hh1 m hs hs₁.le he he1
          ((lt_div_iff₀ (by positivity)).mp hs₂).le y
        change -ε ≤ A (G s y) at hhg
        linarith only [mul_le_mul_of_nonneg_right (gb y) he.le,
          mul_le_mul_of_nonneg_left hhg (hg y)]
  rw [map_add,map_smul,smul_eq_mul] at hhA
  linarith only [hF₀,(abs_le.mp hhA).2,hz,hf,he,
    mul_le_mul_of_nonpos_right hc hf.le]

lemma L.unique {w u v: (S → ℝ)} (h: L w u) (k: L w v): u = v:= by
  suffices ∀ (u v: (S → ℝ)), L w u → L w v → ∀ x, u x ≤ v x from
    funext fun x => le_antisymm (this _ _ h k x) (this _ _ k h x)
  rintro a b ⟨g,hg⟩ ⟨j,hj⟩ x
  have hh:= hj.plus (hg.scale (-1))
  have he:= hh.minimum (x:= x) (fun y => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; linarith)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  linarith

def D (f g: (S → ℝ)):= L f ((15/4:ℝ) • f - g)

lemma D.plus {x y z w} (a: D x y) (b: D z w): D (x+z) (y+w):= by
  unfold D at *
  convert a.plus b using 1
  rw [smul_add]
  abel

lemma D.scale {x y} (a: D x y) (r: ℝ): D (r • x) (r • y):= by
  unfold D at *
  convert a.scale r using 1
  rw [smul_sub,smul_comm r]

lemma D.sum {s: Finset S} {f g: S → (S → ℝ)} (hp: ∀ i, D (f i) (g i)) :
    D (∑ i ∈ s, f i) (∑ i ∈ s, g i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,D,smul_zero,sub_zero]; exact ⟨_,J.const 0⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hp i).plus ih

def Y (r: ℝ) (y: S): (S → ℝ):=
  (7/4:ℝ) • G r y - (kl r y + (r^2/4) • Lj r 3 3 y)

lemma Ysym (r: ℝ) (x y: S): Y r x y = Y r y x:= by
  simp only [Y,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,kl,G,Lj,K,dist_comm y x]

lemma D.kernel {r: ℝ} (hr: 0 < r) (y: S): D (Five.Y r y) (H r y):= by
  obtain ⟨u,v,h,k,e⟩:= P.smooth hr y
  have k3:= L.Kpow hr y 2
  norm_num at k3
  have h1: L (G r y) (kl r y + (r^2/4) • Lj r 3 3 y):=
    (show L (K r y) (kl r y) from ⟨_,J.Kern hr y⟩).plus (k3.scale (r^2/4))
  unfold D Five.Y
  rw [← h.unique h1,sub_eq_add_neg,← neg_one_smul ℝ u]
  convert (h.scale (7/4)).plus (k.scale (-1)) using 1
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,e]
  ring

lemma D.bound {f g: (S → ℝ)} (h: D f g) {a: ℝ} (ha: 0 ≤ a) (hb: ∀ x, |g x| ≤ a)
    (x: S): |f x| ≤ a:= by
  have hc: D (fun _ => a) (fun _ => 15/4*a):= by
    unfold D
    convert (show L _ 0 from ⟨_,J.const a⟩) using 1
    funext i
    simp
  have hh (r: ℝ) (hr: r = 1 ∨ r = -1): 0 ≤ a + r*f x:= by
    have hl:= hc.plus (h.scale r)
    unfold D at hl
    refine hl.compare (a:= 15/4) (by norm_num) (fun y => ?_) x
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases hr with rfl|rfl <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
  exact abs_le.mpr ⟨by linarith [hh 1 (.inl rfl)],by linarith [hh (-1) (.inr rfl)]⟩

def quadOK (m: Mean) (s: Finset S) (w: (S → ℝ)) (d: ℝ):=
  ∀ (f: (S → ℝ)) (r: ℝ), Continuous f → 0 ≤ r →
    (∀ x y, dist x y < d → |f x - f y| ≤ r) → |m.I f - ∑ y ∈ s, w y*f y| ≤ r

lemma D.reg (m: Mean) (o: S) {f g: (S → ℝ)} (hf: D f g) {ε: ℝ} (he: 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ > 0, ∀ d, d ≤ δ → ∀ s w, quadOK m s w d →
      ∀ z, |(∑ y ∈ s, w y*g y*Y r y z) - m.I (H r o)*f z| ≤ 2*ε:= by
  have hg: Continuous g:= by
    unfold D at hf
    have hc: Continuous ((15/4:ℝ) • f):= continuous_const.mul hf.cont
    simpa using hc.sub hf.cont'
  filter_upwards [H_approx m g hg he,self_mem_nhdsWithin] with r hh hr
  have hr': 0 < r:= hr
  have hcont: Continuous (fun p: S × S => H r p.1 p.2*g p.2):= by
    unfold H K
    fun_prop (disch:= intros; positivity)
  obtain ⟨δ,hδ,hu⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hcont) ε he
  refine ⟨δ,hδ,fun d hd s w hq z => ?_⟩
  let c:= m.I (H r o)
  have hD:= (D.sum (s:= s) (f:= fun y => (w y*g y) • Y r y)
    (g:= fun y => (w y*g y) • H r y) fun y => (D.kernel hr' y).scale _).plus (hf.scale (-c))
  have hz: ∀ x, |((∑ y ∈ s, (w y*g y) • H r y) + (-c) • g) x| ≤ 2*ε:= by
    intro x
    have b:= hq (H r x * g) ε ((P.smooth hr' x).cont.mul hg) he.le (fun i j hij => by
      have ht: dist (x,i) (x,j) < δ:= by simpa [Prod.dist_eq] using hij.trans_le hd
      simpa only [Real.dist_eq,Pi.mul_apply] using (hu ht).le)
    have e:= hh x
    rw [m.H_same hr' x o] at e
    have eq: (∑ y ∈ s, (w y*g y) • H r y) x = ∑ y ∈ s, w y*(H r x*g) y:= by
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      exact Finset.sum_congr rfl fun y _ => by rw [Hsym r y x]; ring
    rw [Pi.add_apply,eq,Pi.smul_apply,smul_eq_mul]
    unfold c
    obtain ⟨e₁,e₂⟩:= abs_le.mp b
    obtain ⟨e₃,e₄⟩:= abs_le.mp e
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg,c]
    using hD.bound (by positivity: 0 ≤ 2*ε) hz z

set_option maxHeartbeats 900000 in
lemma D.exchange (m: Mean) (o: S) {f g u v: (S → ℝ)} (h: D f g) (k: D u v)
    (hg: Continuous g) (hv: Continuous v) :
    m.I (f*v-u*g) ≤ 0:= by
  by_contra! hn
  obtain ⟨a,ha,hg'⟩:= (isCompact_range hg).isBounded.exists_pos_norm_le
  obtain ⟨b,hb,hv'⟩:= (isCompact_range hv).isBounded.exists_pos_norm_le
  let ε:= m.I (f*v-u*g)/(a+b+2)
  have he: 0 < ε:= by unfold ε; positivity
  have hε: ε*(a+b+2) = m.I (f*v-u*g):= div_mul_cancel₀ _ (by positivity)
  have hh: Continuous (f*v-u*g):= by
    unfold D at h k
    exact (h.cont.mul hv).sub (k.cont.mul hg)
  obtain ⟨δ,hδ,hu⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hh) ε he
  obtain ⟨r,hr1,hr2,⟨d₁,h₁,p⟩,⟨d₂,h₂,q⟩⟩:=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 from
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)).and
      ((h.reg m o he).and (k.reg m o he)))).exists
  let d:= min δ (min d₁ d₂)
  obtain ⟨s,w,hw,hw1,hq⟩:= m.quad (by unfold d; positivity: 0 < d)
  specialize p d ((min_le_right _ _).trans (min_le_left _ _)) s w hq
  specialize q d ((min_le_right _ _).trans (min_le_right _ _)) s w hq
  let c:= m.I (H r o)
  have hc: 2 ≤ c:= (m.boundH hr1 hr2.le o).1
  have ht:= hq _ ε hh he.le (fun x y hxy => by
    simpa only [Real.dist_eq] using (hu (hxy.trans_le (show d ≤ δ from min_le_left _ _))).le)
  let R:= fun (g z: (S → ℝ)) => ∑ i ∈ s, w i*(∑ j ∈ s, w j*g j*Y r j i)*z i
  have hR: R g v = R v g:= by
    simp only [R,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Ysym r i j]
    ring
  have hi: c * ∑ i ∈ s, w i*(f*v-u*g) i ≤
      2*ε*(a+b) + R g v - R v g:= by
    unfold R
    rw [Finset.mul_sum,show 2*ε*(a+b) = ∑ i ∈ s, w i*(2*ε*(a+b)) by
      rw [← Finset.sum_mul,hw1,one_mul],← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e₁: |v i| ≤ b:= by simpa only [Real.norm_eq_abs] using hv' _ (Set.mem_range_self i)
    have e₂: |g i| ≤ a:= by simpa only [Real.norm_eq_abs] using hg' _ (Set.mem_range_self i)
    have b₁:= mul_le_mul (p i) e₁ (abs_nonneg _) (by positivity)
    have b₂:= mul_le_mul (q i) e₂ (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b₁ b₂
    simp only [Pi.sub_apply,Pi.mul_apply]
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp b₁).1 (hw i),
      mul_le_mul_of_nonneg_left (abs_le.mp b₂).2 (hw i)]
  rw [hR,add_sub_cancel_right] at hi
  have hs: 0 < ∑ i ∈ s, w i*(f*v-u*g) i:= by
    linarith only [hε,(abs_le.mp ht).2,he,mul_pos he ha,mul_pos he hb]
  linarith only [hi,mul_le_mul_of_nonneg_right hc hs.le,hε,(abs_le.mp ht).2,he]

lemma Mean.green (m: Mean) (o: S) {f g u v: (S → ℝ)} (h: L f g) (k: L u v) :
    m.I (f*v) = m.I (u*g):= by
  let a: (S → ℝ):= (15/4:ℝ) • f - g
  let b: (S → ℝ):= (15/4:ℝ) • u - v
  have ha: D f a:= by unfold D a; rwa [sub_sub_cancel]
  have hb: D u b:= by unfold D b; rwa [sub_sub_cancel]
  have hca: Continuous a:= (continuous_const.mul h.cont).sub h.cont'
  have hcb: Continuous b:= (continuous_const.mul k.cont).sub k.cont'
  have h₁:= ha.exchange m o hb hca hcb
  have h₂:= hb.exchange m o ha hcb hca
  rw [map_sub] at h₁ h₂
  have he: f*b-u*a = u*g-f*v:= by
    funext x
    simp only [a,b,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring
  have e:= congrArg m.I he
  rw [map_sub,map_sub] at e
  linarith

def gamma (g a: S → V) (x: S):= ∑ i, g x i * a x i

lemma gamma_cont {f g l φ b k} (h: J f g l) (q: J φ b k) :
    Continuous (gamma b g):=
  continuous_finsetSum (f:= fun i (x: S) => b x i * g x i) Finset.univ fun i _ =>
    (q.2.2.1 i).mul (h.2.2.1 i)

set_option maxHeartbeats 600000 in
lemma local_sq (p a X w Q G t: ℝ) (hp: 0 < p) (ht: 0 ≤ t)
    (ha: |a| ≤ 400*p) (hg: 0 ≤ G) (hq: Q^2 ≤ 121*p^2*G) :
    0 ≤ (p*X + w*a + 2*Q)*X - 11/2*t*p*w*X + 105/16*t^2*p*w^2 +
      (1000+11/4*t)*(p*(2*w*X+2*G)+w^2*a+4*w*Q) + 10000000*p*w^2:= by
  have hb: |a+2000*p| ≤ 2400*p:= by
    obtain ⟨lo,hi⟩:= abs_le.mp ha
    apply abs_le.mpr
    constructor <;> nlinarith
  let b:= a+2000*p
  have hs: b^2 ≤ (2400*p)^2:= sq_le_sq.mpr (hb.trans (le_abs_self _))
  have h₁:= sq_nonneg (p*X+2*b*w)
  have h₂:= sq_nonneg (p*X+4*Q)
  have h₃:= sq_nonneg (1000*p*w+Q)
  have h₄:= mul_le_mul_of_nonneg_right hs (sq_nonneg w)
  have h₅:= mul_le_mul_of_nonneg_right (abs_le.mp ha).1
    (show 0 ≤ p*w^2 by positivity)
  rw [← mul_le_mul_iff_right₀ hp, mul_zero]
  unfold b at h₁ h₄
  linarith only [h₁,h₂,h₃,h₄,h₅,hq,sq_nonneg (p*X),sq_nonneg (p*w),
    sq_nonneg (t*p*w),show 0 ≤ p^2*G by positivity,
    mul_nonneg ht (sq_nonneg (121*p*w+Q)),mul_le_mul_of_nonneg_left hq ht,
    mul_le_mul_of_nonneg_left h₅ ht,sq_nonneg ((t-150)*p*w),
    mul_nonneg ht (sq_nonneg (p*w))]

set_option maxHeartbeats 900000 in
lemma Mean.local_energy (m: Mean) (o: S) {w g l u b φ j k}
    (hw: J w g l) (hl: J l u b) (hφ: J φ j k)
    (t: ℝ) (ht: 0 < t)
    (hp: ∀ x, 0 < φ x) (ha: ∀ x, |t*k x| ≤ 400*φ x)
    (hg: ∀ x, t*gamma j j x ≤ 121*φ x^2)
    :
    0 ≤ t^2 * m.I (fun x => φ x*w x*(b x - 11/2*l x + 105/16*w x)) +
      10000000 * m.I (fun x => φ x*w x^2):= by
  let Z:= fun x => φ x * (2*w x*l x+2*gamma g g x) + w x^2*k x + 4*w x*gamma j g x
  have hZ: m.I Z = 0:= by
    have hh:= m.lap (hφ.times (hw.times hw))
    convert hh using 2
    funext x
    have he: (∑ i, j x i*(w x*g x i + w x*g x i)) = 2*w x*gamma j g x:= by
      unfold gamma
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Z,Pi.mul_apply,he]
    simp only [gamma]
    ring
  let U:= fun x => (φ x * l x + w x * k x + 2*gamma j g x)*l x
  let V₀:= fun x => φ x*w x*(b x - 11/2*l x + 105/16*w x)
  let R:= fun x => φ x*w x^2
  have hh: 0 ≤ m.I ((t^2) • (V₀ - φ*w*b + U) + ((1000+11/4*t)*t) • Z + (10000000:ℝ) • R):= by
    apply m.pos
    · have h₁:= hw.1
      have h₂:= hl.1
      have h₃:= hl.2.1
      have h₄:= hφ.1
      have h₅:= hφ.2.1
      have h₆:= gamma_cont hw hw
      have h₇:= gamma_cont hw hφ
      unfold V₀ U Z R
      fun_prop
    intro x
    have hgg: 0 ≤ gamma g g x:= Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hq: (t*gamma j g x)^2 ≤ 121*φ x^2*(t*gamma g g x):= by
      have hc: (gamma j g x)^2 ≤ gamma j j x * gamma g g x:= by
        simpa only [gamma, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq
          Finset.univ (j x) (g x)
      calc
        _ ≤ t^2 * (gamma j j x * gamma g g x):= by rw [mul_pow]; gcongr
        _ = (t*gamma j j x) * (t*gamma g g x):= by ring
        _ ≤ _:= mul_le_mul_of_nonneg_right (hg x) (by positivity)
    simp only [Pi.add_apply,Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,V₀,U,Z,R]
    linarith only [local_sq (φ x) (t*k x) (t*l x) (w x) (t*gamma j g x) (t*gamma g g x)
      t (hp x) ht.le (ha x) (by positivity) hq]
  have hgreen: m.I (φ*w*b) = m.I U:= by
    have e:= m.green o ⟨_,hφ.times hw⟩ ⟨_,hl⟩
    rw [mul_comm l] at e
    exact e
  simp only [map_add,map_smul,map_sub,smul_eq_mul,hZ,hgreen,sub_add_cancel,
    mul_zero, add_zero] at hh
  exact hh

lemma cap_le {r: ℝ} (hr: 0 < r) (y x: S) :
    cap r y x ≤ 2/r ∧ (x ≠ y → cap r y x ≤ (dist x y)⁻¹):= by
  set k:= K r y x
  have hk: 0 < k:= by unfold k K; positivity
  have hs: (r*k)^2 + (dist x y*k)^2 = 1:= by
    rw [mul_pow, mul_pow, ← add_mul]
    exact Ks (by positivity)
  have h: r*k ≤ 1:= by nlinarith [sq_nonneg (dist x y*k)]
  have hu: (r*k)^2 ≤ 1:= by linarith [sq_nonneg (dist x y*k)]
  have hv: (1+(r*k)^2/2+3*((r*k)^2)^2/8) ≤ 2:= by
    nlinarith [mul_nonneg (sq_nonneg (r*k)) (sub_nonneg.mpr hu)]
  constructor
  · rw [le_div_iff₀ hr]
    unfold cap
    change k*(1+(r*k)^2/2+3*((r*k)^2)^2/8)*r ≤ 2
    rw [mul_comm _ r, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (by linarith)
  intro hxy
  rw [← one_div, le_div_iff₀ (dist_pos.mpr hxy), mul_comm]
  let z:= (r*k)^2
  have hz: 0 ≤ z:= sq_nonneg _
  change dist x y * (k*(1+z/2+3*z^2/8)) ≤ 1
  rw [← mul_assoc, ← sq_le_sq₀ (by positivity) zero_le_one, mul_pow, one_pow,
    show (dist x y*k)^2 = 1 - z from eq_sub_of_add_eq' hs]
  have e: 0 ≤ z^3*(40+15*z+9*z^2):= by positivity
  linarith only [show (1-z)*(1+z/2+3*z^2/8)^2 = 1 - z^3*(40+15*z+9*z^2)/64 by ring, e]

def density (x: Fin n → S) (r: ℝ) (z: S):= ∑ j, H r (x j) z

def Window (x: Fin n → S) (h B: ℝ): Prop:=
  (∀ i, row x i (x i) ≤ (∑ j, cap h (x j) (x i)) + B/h) ∧
  (B^2*h ≤ 1 → ∀ z: S, (n:ℝ)/B ≤ density x (B*h) z ∧
    density x (B^2*h) z ≤ B*n)

lemma recover_sep {x: Fin n → S} {h B: ℝ} (hx: Best x)
    (hh: 0 < h) (hb: 10 ≤ B) (hw: Window x h B) (i j: Fin n) (hij: i ≠ j) :
    (B+4)⁻¹*h ≤ dist (x i) (x j):= by
  have ht:= hw.1 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
  let a:= fun k => (dist (x i) (x k))⁻¹ - cap h (x k) (x i)
  have hc (k: Fin n) (hk: k ∈ Finset.univ.erase i): 0 ≤ a k:=
    sub_nonneg.mpr ((cap_le hh _ _).2 (hx.1.ne (Finset.mem_erase.mp hk).1.symm))
  have hj:= Finset.single_le_sum hc (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
  unfold a at hj
  rw [Finset.sum_sub_distrib] at hj
  unfold row at ht
  have hq: (dist (x i) (x j))⁻¹ ≤ (B+4)/h:= by
    linarith only [ht,hj,(cap_le hh (x i) (x i)).1,(cap_le hh (x j) (x i)).1,
      show (B+4)/h = B/h + 2/h + 2/h by ring]
  rw [inv_mul_eq_div, div_le_iff₀ (by linarith: 0 < B+4), mul_comm]
  have hd: 0 < dist (x i) (x j):= dist_pos.mpr (hx.1.ne hij)
  rw [← one_div, div_le_div_iff₀ hd hh, one_mul] at hq
  exact hq

lemma recover_cover {x: Fin n → S} {h B: ℝ} (hn: 0 < n)
    (hh: 0 < h) (hb: 10 ≤ B) (hw: Window x h B) (z: S) :
    ∃ i, dist z (x i) ≤ 2*B^2*h:= by
  by_contra! hc
  have hp: 0 < B:= by linarith
  have h1: B^2*h ≤ 1:= by
    have hi:= hc ⟨0,hn⟩
    linarith [diam z (x ⟨0,hn⟩)]
  have h2: B*h ≤ 1:= by nlinarith [mul_nonneg (show 0 ≤ B^2-B by nlinarith) hh.le]
  obtain ⟨hm,hM⟩:= hw.2 h1 z
  have hu: B^6 * density x (B*h) z ≤ 8192 * density x (B^2*h) z:= by
    unfold density
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hki: K (B*h) (x i) z ≤ 2*K (B^2*h) (x i) z:= by
      have hdi: B^2*h ≤ dist z (x i):= by
        linarith [hc i, show 0 ≤ B^2*h by positivity]
      unfold K
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← sq_le_sq₀ (by positivity) (by positivity), mul_pow (2:ℝ),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_le_sq₀ (by positivity: 0 ≤ B^2*h) (dist_nonneg (x:= z) (y:= x i))
        |>.mpr hdi, sq_nonneg (B*h)]
    have hk: 0 ≤ K (B*h) (x i) z:= by unfold K; positivity
    calc
      _ ≤ B^6 * (400 * (B*h)^6 * K (B*h) (x i) z^11):=
        mul_le_mul_of_nonneg_left (H_bounds (by positivity) h2 _ _).2 (by positivity)
      _ ≤ B^6 * (400 * (B*h)^6 * (2*K (B^2*h) (x i) z)^11):= by gcongr
      _ = 8192 * (100 * (B^2*h)^6 * K (B^2*h) (x i) z^11):= by ring
      _ ≤ _:= mul_le_mul_of_nonneg_left (H_bounds (by positivity) h1 _ _).1 (by norm_num)
  have hq:= (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le 6)).trans
    (hu.trans (mul_le_mul_of_nonneg_left hM (by norm_num)))
  rw [← mul_div_assoc, div_le_iff₀ hp] at hq
  have h4: 8192 < B^4:= lt_of_lt_of_le (by norm_num: (8192:ℝ) < 10^4)
    (by gcongr)
  have hnp: 0 < (n:ℝ):= by exact_mod_cast hn
  linarith only [hq, mul_pos (sub_pos.mpr h4) (show 0 < B^2*n by positivity)]

def mesh (n: ℕ):= (n: ℝ) ^ (-(1:ℝ)/(5:ℕ))

lemma mesh_spec (hn: 0 < n): 0 < mesh n ∧ mesh n ≤ 1 ∧ (n:ℝ)*(mesh n)^5 = 1:= by
  have hn1: (1:ℝ) ≤ n:= by exact_mod_cast (show 1 ≤ n from hn)
  have hn': (0:ℝ) < n:= by exact_mod_cast hn
  unfold mesh
  refine ⟨Real.rpow_pos_of_pos hn' _,Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast hn'.le]
  rw [show -(1:ℝ)/(5:ℕ)*((5:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one,
    mul_inv_cancel₀ hn'.ne']

def Deviation (m: Mean) (x: Fin n → S) (h a D: ℝ): Prop:=
  (n:ℝ)/8 ≤ a ∧ a ≤ 4*n ∧
  (∀ i, ∃ s, 0 < s ∧ s ≤ h ∧ row x i (x i) ≤ a*m.I (cap s (x i)) + 1/h) ∧
  ∀ r, h ≤ r → r ≤ 1 → ∀ z: S, ∀ f g: (S → ℝ), P f g →
    (∀ w, |g w| ≤ 1000 * H r z w) → |(∑ i, f (x i)) - a*m.I f| ≤ D/h

lemma dev_cap {x: Fin n → S} {m: Mean} {h a D: ℝ} (hh: 0 < h) (h1: h ≤ 1)
    (h5: (n:ℝ)*h^5 = 1) (hd: Deviation m x h a D) (i: Fin n) :
    row x i (x i) ≤ (∑ j, cap h (x j) (x i)) + (D+41)/h:= by
  obtain ⟨ha,ha',hc,he⟩:= hd
  obtain ⟨s,hs,hs',hi⟩:= hc i
  have hb: ∀ w, |capRhs h (x i) w| ≤ 1000 * H h (x i) w:= by
    intro w
    have hk:= Kpos hh (x i) w
    have hp:= (show 0 ≤ 100*h^6*K h (x i) w^11 by positivity).trans (H_bounds hh h1 (x i) w).1
    exact (capRhs_bound hh h1 (x i) w).trans (mul_le_mul_of_nonneg_right (by norm_num) hp)
  have hq:= he h le_rfl h1 (x i) _ _ (P.capped hh (x i)) hb
  have hsym (j: Fin n): cap h (x i) (x j) = cap h (x j) (x i):= by
    simp only [cap,K,dist_comm (x i) (x j)]
  simp_rw [hsym] at hq
  have ha0: 0 ≤ a:= (by positivity: 0 ≤ (n:ℝ)/8).trans ha
  have ht: (n:ℝ)*h^4 = 1/h:= by
    rw [eq_div_iff hh.ne']
    linear_combination h5
  linarith only [hi,(abs_le.mp hq).1,
    mul_le_mul_of_nonneg_left (m.cap_all hs hs' (x i)) ha0,
    mul_le_mul_of_nonneg_right ha' (show 0 ≤ h^4 by positivity), ht,
    show (D+41)/h = D/h + 41*(1/h) by ring]

lemma dev_density {x: Fin n → S} {m: Mean} {h a D B r: ℝ}
    (hh: 0 < h) (h5: (n:ℝ)*h^5 = 1) (hd: Deviation m x h a D)
    (hB: 1000 ≤ B) (hD: D ≤ B) (hr: B*h ≤ r) (hr1: r ≤ 1) (z: S) :
    (n:ℝ)/B ≤ density x r z ∧ density x r z ≤ B*n:= by
  have hp: 0 < B:= by linarith
  have hh': h ≤ r:= (le_mul_of_one_le_left hh.le (show 1 ≤ B by linarith)).trans hr
  have hr':= hh.trans_le hh'
  obtain ⟨ha,ha',_,he⟩:= hd
  have hq:= he r hh' hr1 z _ _ (P.probe_test hr' z) (probeRhs_bound hr' hr1 z)
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, map_smul] at hq
  have hq': |(∑ i, probe r z (x i)) - a*m.I (probe r z)| ≤ (n:ℝ)/3200:= by
    rw [← mul_le_mul_iff_right₀ (show 0 < r^4 by positivity), ← abs_of_pos
      (show 0 < r^4 by positivity), ← abs_mul, abs_of_pos (show 0 < r^4 by positivity)]
    rw [mul_sub, mul_left_comm (r^4) a]
    refine hq.trans ?_
    rw [div_le_iff₀ hh]
    calc
      D ≤ B:= hD
      _ ≤ B^4/3200:= by
        have: (3200:ℝ) ≤ B^3:= by
          exact le_trans (by norm_num: (3200:ℝ) ≤ 1000^3) (by gcongr)
        linarith only [mul_le_mul_of_nonneg_left this hp.le]
      _ = (B*h)^4 * ((n:ℝ)/3200) * h:= by
        linear_combination -(B^4/3200) * h5
      _ ≤ _:= by gcongr
  have hlo: 100*(∑ i, probe r z (x i)) ≤ density x r z:= by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq: H r (x i) z = H r z (x i):= by
      simp only [H,K,dist_comm z (x i)]
    rw [heq]
    exact (probe_bounds hr' hr1 z (x i)).1
  have hhi: density x r z ≤ 400*(∑ i, probe r z (x i)):= by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq: H r (x i) z = H r z (x i):= by
      simp only [H,K,dist_comm z (x i)]
    rw [heq]
    exact (probe_bounds hr' hr1 z (x i)).2
  obtain ⟨hl,hu⟩:= m.probe_bound hr' hr1 z
  have hn: 0 ≤ (n:ℝ):= by positivity
  have ha0: 0 ≤ a:= by linarith
  obtain ⟨h₁,h₂⟩:= abs_le.mp hq'
  constructor
  · have h0: (n:ℝ)/B ≤ n/1000:= div_le_div_of_nonneg_left hn (by norm_num) hB
    linarith only [hn,h0,hlo,h₁,ha,mul_le_mul_of_nonneg_left hl ha0]
  · linarith only [hn,hhi,h₂,ha',mul_le_mul_of_nonneg_left hu ha0,
      mul_le_mul_of_nonneg_right hB hn]

lemma dev_window {x: Fin n → S} {m: Mean} {a D B: ℝ} (hn: 0 < n)
    (hB: 1000 ≤ B) (hD: D+41 ≤ B) (hd: Deviation m x (mesh n) a D) :
    Window x (mesh n) B:= by
  obtain ⟨hh,h1,h5⟩:= mesh_spec hn
  refine ⟨fun i => (dev_cap hh h1 h5 hd i).trans
    (add_le_add_right (div_le_div_of_nonneg_right hD hh.le) _), fun hr z => ?_⟩
  have hb: B*mesh n ≤ B^2*mesh n:=
    mul_le_mul_of_nonneg_right (by nlinarith: B ≤ B^2) hh.le
  have hd': D ≤ B:= by linarith
  exact ⟨(dev_density hh h5 hd hB hd' le_rfl (hb.trans hr) z).1,
    (dev_density hh h5 hd hB hd' hb hr z).2⟩

lemma Kscale {c r: ℝ} (hc: 1 ≤ c) (hr: 0 < r) (x y: S) :
    K r x y ≤ c*K (c*r) x y:= by
  have h0: 0 < c:= zero_lt_one.trans_le hc
  have e: (c * √(r^2+dist y x^2))^2 = c^2 * (r^2+dist y x^2):= by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold K
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    Real.sqrt_le_iff,e]
  have hq:= mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n:=2)) (sq_nonneg (dist y x))
  exact ⟨by positivity, by linarith only [hq]⟩

lemma Kmono {s t: ℝ} (hs: 0 < s) (hst: s ≤ t) (x y: S) :
    K t x y ≤ K s x y:= by
  have ht:= hs.trans_le hst
  unfold K
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (Real.sqrt_le_sqrt (by gcongr))

lemma cap_pair {s r: ℝ} (hs: 0 < s) (hr: s ≤ r) (z a b: S)
    (hab: dist b a ≤ 2*dist z a) :
    0 ≤ cap s a z - cap r a z ∧
    cap s a z - cap r a z ≤ 128*(cap s a b - cap r a b):= by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  have hd (x: S) (t: ℝ) (ht: t ∈ Set.Icc s r):= capDeriv a x (hs.trans_le ht.1)
  obtain ⟨u,hu,he⟩:= exists_hasDerivAt_eq_slope (fun t => cap t a z)
    (fun t => -15/8*t^5*K t a z^7) h
    (fun t ht => (hd z t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd z t (Set.Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  refine ⟨?_,?_⟩
  · have hp:= hs.trans hu.1
    have hk:= Kpos hp a z
    have hh:= sub_pos.mpr h
    linarith only [he,show 0 ≤ 15/8*u^5*K u a z^7*(r-s) by positivity]
  have hD (t: ℝ) (ht: t ∈ Set.Icc s r):= (hd z t ht).sub ((hd b t ht).const_mul 128)
  obtain ⟨v,hv,ev⟩:= exists_hasDerivAt_eq_slope (fun t => cap t a z-128*cap t a b)
    (fun t => -15/8*t^5*K t a z^7-128*(-15/8*t^5*K t a b^7)) h
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Set.Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at ev
  have hp:= hs.trans hv.1
  have hk: K v a z ≤ 2*K v a b:= by
    unfold K
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← sq_le_sq₀ (by positivity) (by positivity),mul_pow (2:ℝ),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [sq_le_sq₀ (dist_nonneg (x:=b) (y:=a))
      (show 0 ≤ 2*dist z a by positivity) |>.mpr hab]
  have hq:= pow_le_pow_left₀ (Kpos hp a z).le hk 7
  linarith only [ev,mul_le_mul_of_nonneg_left hq
    (show 0 ≤ v^5*(r-s) from mul_nonneg (by positivity) (sub_nonneg.mpr h.le))]

lemma Gder {s: ℝ} (hs: 0 < s) (x y: S) (b: ℝ) :
    HasDerivAt (fun t => (G t x y-b)/t^2) (2*(b-cap s x y)/s^3) s:= by
  have hd:= hasDerivAt_id' s
  have hk: HasDerivAt (fun u => K u x y) (-s*K s x y^3) s:= by
    have hh:= (hd.pow 2).add_const (dist y x^2)
    have hp: 0 < s^2 + dist y x^2:= by positivity
    convert (hh.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne' using 1
    · rfl
    simp only [K,Pi.pow_apply]
    ring
  have h:= hk.add (((hd.pow 2).div_const 4).mul (hk.pow 3))
  convert (h.sub_const b).div (hd.pow 2) (show s^2 ≠ 0 by positivity) using 1
  · rfl
  simp only [cap, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

lemma G_secant {s r: ℝ} (hs: 0 < s) (hr: s ≤ r) (x y: S) :
    (r^2-s^2)*cap r x y ≤ r^2*G s x y - s^2*G r x y ∧
    r^2*G s x y - s^2*G r x y ≤ (r^2-s^2)*cap s x y:= by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  have he (b: ℝ): ∃ t ∈ Set.Ioo s r, 2*(b-cap t x y)/t^3 =
      ((G r x y-b)/r^2-(G s x y-b)/s^2)/(r-s):=
    exists_hasDerivAt_eq_slope _ _ h
      (fun t ht => (Gder (hs.trans_le ht.1) x y b).continuousAt.continuousWithinAt)
      (fun t ht => Gder (hs.trans ht.1) x y b)
  have hp:= hs.trans h
  have hz:= sub_pos.mpr h
  constructor
  · obtain ⟨t,ht,e⟩:= he (cap r x y)
    have h0:= hs.trans ht.1
    have a:= (cap_pair h0 ht.2.le y x x (by rw [dist_self]; positivity)).1
    have he':= div_nonpos_of_nonpos_of_nonneg (show 2*(cap r x y-cap t x y) ≤ 0 by linarith)
      (show 0 ≤ t^3 by positivity)
    rw [e,div_le_iff₀ hz,zero_mul,sub_nonpos,div_le_div_iff₀
      (by positivity) (by positivity)] at he'
    linarith
  · obtain ⟨t,ht,e⟩:= he (cap s x y)
    have h0:= hs.trans ht.1
    have a:= (cap_pair hs ht.1.le y x x (by rw [dist_self]; positivity)).1
    have he':= div_nonneg (mul_nonneg (by norm_num: (0:ℝ) ≤ 2) a)
      (show 0 ≤ t^3 by positivity)
    rw [e,le_div_iff₀ hz,zero_mul,sub_nonneg,div_le_div_iff₀
      (by positivity) (by positivity)] at he'
    linarith

def Windows: Prop:= ∃ B: ℝ, 10 ≤ B ∧
  ∀ n: ℕ, 2 ≤ n → ∀ x: Fin n → S, Best x → Window x (mesh n) B

def UniformDeviation: Prop:= ∃ D: ℝ, ∀ n: ℕ, 2 ≤ n →
  ∀ x: Fin n → S, Best x → ∀ m: Mean,
  ∀ r, mesh n ≤ r → r ≤ 1 → ∀ z: S, ∀ f g: (S → ℝ), P f g →
    (∀ w, |g w| ≤ 1000 * H r z w) →
    |(∑ i, f (x i)) - mass m x (mesh n)*m.I f| ≤ D/mesh n

def response (m: Mean) (x: Fin n → S) (h r: ℝ) (z: S):=
  gap m x (mass m x h) (G r z)

section
variable {x: Fin n → S} (hx: Best x) (hn: 2 ≤ n)
  {h: ℝ} (hh: 0 < h) (hh1: h ≤ 1) (m: Mean)
include hx hn hh hh1

lemma resp_nonneg {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (z: S) :
    0 ≤ response m x h r z:= by
  refine gap_positive hx hn hh hh1 m (P.smooth hr z) fun y => ?_
  have:= Kpos hr z y
  exact (show 0 ≤ 100*r^6*K r z y^11 by positivity).trans (H_bounds hr hr1 z y).1

lemma resp_cap {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1) (z: S) :
    |gap m x (mass m x h) (cap r z)| ≤ 40*response m x h r z:= by
  have p:= (P.smooth hr z).scale 40
  have a:= gap_positive hx hn hh hh1 m (p.plus (P.capped hr z)) (fun y => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [(abs_le.mp (capRhs_bound hr hr1 z y)).1])
  have b:= gap_positive hx hn hh hh1 m (p.plus ((P.capped hr z).scale (-1))) (fun y => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [(abs_le.mp (capRhs_bound hr hr1 z y)).2])
  simp only [map_add,map_smul,smul_eq_mul] at a b
  unfold response
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma resp_step {r: ℝ} (hr: h ≤ r) (z: S) :
    response m x h h z ≤ h^2/r^2*response m x h r z +
      (1-h^2/r^2)*((∑ j,cap h z (x j)) - mass m x h*m.I (cap r z)):= by
  have hp:= hh.trans_le hr
  have a:= Finset.sum_le_sum (s:= Finset.univ) fun i _ => (G_secant hh hr z (x i)).2
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at a
  have cg (t: ℝ) (ht: 0 < t): Continuous (G t z):= by
    have:= kc ht z
    unfold G
    fun_prop
  have b: m.I ((r^2-h^2) • cap r z) ≤ m.I (r^2 • G h z - h^2 • G r z):=
    m.mono (continuous_const.mul (capCont hp z))
      ((continuous_const.mul (cg h hh)).sub (continuous_const.mul (cg r hp)))
      (fun y => (G_secant hh hr z y).1)
  simp only [map_smul,map_sub,smul_eq_mul] at b
  have ha: 0 ≤ mass m x h:= (show 0 ≤ (n:ℝ)/8 by positivity).trans (normalization hx hn hh hh1 m).1
  simp only [response,gap_eq]
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_left b ha]

lemma resp_cost {r: ℝ} (hr: h ≤ r) (z: S) (i: Fin n) :
    (∑ j,cap h (x i) (x j)) - mass m x h*m.I (cap r z) ≤ 3/h + 40*(n:ℝ)*r^4:= by
  have ht: (∑ j, cap h (x i) (x j)) ≤ 2/h+row x i (x i):= by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    apply add_le_add (cap_le hh _ _).1
    unfold row
    refine Finset.sum_le_sum fun j hj => ?_
    rw [dist_comm (x i)]
    exact (cap_le hh _ _).2 (hx.1.ne (Finset.mem_erase.mp hj).1)
  obtain ⟨a,b,c⟩:= normalization hx hn hh hh1 m
  obtain ⟨s,hs,hs1,hi⟩:= c i
  rw [m.radial_cap (hh.trans_le hr) z (x i)]
  have h0: 0 ≤ mass m x h:= (by positivity: 0 ≤ (n:ℝ)/8).trans a
  linarith only [ht,hi,mul_le_mul_of_nonneg_left (m.cap_all hs (hs1.trans hr) (x i)) h0,
    mul_le_mul_of_nonneg_right b (show 0 ≤ r^4 by positivity),show 3/h = 2/h+1/h by ring]

lemma resp_contact {r: ℝ} (hr: h ≤ r) (i: Fin n) :
    response m x h h (x i) ≤ h^2/r^2 * response m x h r (x i) + (3/h+40*(n:ℝ)*r^4):= by
  have hp:= hh.trans_le hr
  have h0: 0 ≤ 1-h^2/r^2:= sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by gcongr))
  exact (resp_step hx hn hh hh1 m hr (x i)).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (resp_cost hx hn hh hh1 m hr (x i) i) h0).trans
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))))

lemma resp_transfer {r W: ℝ} (hr: h ≤ r) (hr1: r ≤ 1)
    (hb: ∀ y, response m x h r y ≤ W) (z: S) :
    response m x h h z ≤ 6000*(1/h + (n:ℝ)*r^4 + W):= by
  have hp:= hh.trans_le hr
  obtain ⟨i,_,hi⟩:= Finset.exists_min_image Finset.univ (fun i => dist z (x i))
    (show (Finset.univ: Finset (Fin n)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have ht:= Finset.sum_le_sum (s:= Finset.univ) (fun j hj =>
    (cap_pair hh hr z (x j) (x i) (by
      have h0: dist z (x i) ≤ dist z (x j):= hi j hj
      linarith only [h0,dist_triangle (x i) z (x j),dist_comm z (x i)])).2)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at ht
  have sym (t: ℝ) (y: S) :
      (∑ j, cap t (x j) y) = ∑ j, cap t y (x j):= by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cap,K,dist_comm y (x j)]
  rw [sym h z,sym r z,sym h (x i),sym r (x i)] at ht
  have a:= (abs_le.mp (resp_cap hx hn hh hh1 m hp hr1 (x i))).1
  have b:= (abs_le.mp (resp_cap hx hn hh hh1 m hp hr1 z)).2
  rw [gap_eq,m.radial_cap hp (x i) z] at a
  rw [gap_eq] at b
  have hq: (∑ j, cap h z (x j)) - mass m x h*m.I (cap r z) ≤
      128*(3/h+40*(n:ℝ)*r^4+40*W)+40*W:= by
    linarith only [a,b,ht,hb z,hb (x i),resp_cost hx hn hh hh1 m hr z i]
  have h0: h^2/r^2 ≤ 1:= (div_le_one (by positivity)).mpr (by gcongr)
  have hw:= resp_nonneg hx hn hh hh1 m hp hr1 z
  have hw':= hw.trans (hb z)
  have ht':= (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h0)).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
  linarith only [resp_step hx hn hh hh1 m hr z, ht', mul_le_of_le_one_left hw h0, hb z, hw',
    show 0 ≤ 1/h by positivity,show 0 ≤ (n:ℝ)*r^4 by positivity,
    show 3/h = 3*(1/h) by ring]

end

lemma φpos {r: ℝ} (hr: 0 < r) (y x: S): 0 < probe r y x:=
  mul_pos (by positivity) (pow_pos (Kpos hr y x) 11)
lemma φc {r: ℝ} (hr: 0 < r) (y: S): Continuous (probe r y):=
  continuous_const.mul ((kc hr y).pow 11)
lemma φcmp {r s: ℝ} (hr: 0 < r) (hs: 0 < s) {x y z w: S}
    (h: r^2+dist w z^2 ≤ 9*(s^2+dist y x^2)) :
    r^6*probe s x y ≤ 177147*s^6*probe r z w:= by
  have hk: K s x y ≤ 3*K r z w:= by
    unfold K
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← sq_le_sq₀ (by positivity) (by positivity),mul_pow (3:ℝ),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith
  simp only [probe,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
  have:= Kpos hs x y
  apply le_trans (b:= r^6*(s^6*(3*K r z w)^11)) (by gcongr)
  exact le_of_eq (by ring)

lemma φnear {r: ℝ} (hr: 0 < r) {p x y: S} (h: dist x y ≤ r) :
    probe r p x ≤ 177147*probe r p y:= by
  have hh: r^2+dist y p^2 ≤ 9*(r^2+dist x p^2):= by
    have hd: dist y p ≤ r+dist x p:= by linarith [dist_triangle y x p,dist_comm y x]
    nlinarith [dist_nonneg (x:=y) (y:=p),sq_nonneg (r-dist x p)]
  rw [← mul_le_mul_iff_right₀ (show 0 < r^6 by positivity),mul_left_comm (r^6),← mul_assoc 177147]
  exact φcmp hr hr hh

lemma φlow {r s: ℝ} (hs: 0 < s) (hr: 16*s ≤ r) (hr1: r ≤ 1)
    (p i: S) (m: Mean) :
    probe r p i ≤ 177147 * m.I (probe r p * H s i):= by
  have h0: 0 < r:= by linarith
  have h1: s ≤ 1:= by linarith
  have h2:= hr.trans hr1
  let a:= probe r p i
  have hp: 0 < a:= φpos h0 p i
  have hc:= (P.smooth hs i).cont
  have ht: m.I (a • H s i) ≤ m.I ((177147:ℝ) • (probe r p*H s i) +
      (a/10) • H (16*s) i):= by
    refine m.mono (continuous_const.mul hc)
      ((continuous_const.mul ((φc h0 p).mul hc)).add (continuous_const.mul
        (P.smooth (by positivity) i).cont)) fun z => ?_
    simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
    have hn (t: ℝ) (ht: 0 < t) (ht1: t ≤ 1): 0 ≤ H t i z:=
      (mul_nonneg (by norm_num) (φpos ht i z).le).trans (probe_bounds ht ht1 i z).1
    have hq:= hn _ hs h1
    by_cases h: dist i z ≤ r
    · have H₁:= hn (16*s) (by positivity) h2
      exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right (φnear (p:=p) h0 h) hq).trans_eq
        (by ring)) (by positivity)
    have hd: (16*s)^2+dist z i^2 ≤ 9*(s^2+dist z i^2):= by
      rw [dist_comm z i]; nlinarith
    have hf:= φcmp (show 0 < 16*s by positivity) hs hd
    have he: H s i z ≤ H (16*s) i z/10:= by
      have h3: 16^6*probe s i z ≤ 177147*probe (16*s) i z:= by
        rw [← mul_le_mul_iff_right₀ (show 0 < s^6 by positivity)]
        linarith only [hf]
      linarith only [h3,(probe_bounds hs h1 i z).2, (probe_bounds (by positivity) h2 i z).1,
        φpos hs i z]
    have:= φpos h0 p z
    exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_left he hp.le).trans_eq
      (by ring))
  simp only [map_add,map_smul,smul_eq_mul] at ht
  change a ≤ _
  linarith only [ht,hp,mul_le_mul_of_nonneg_left (m.boundH hs h1 i).1 hp.le,
    mul_le_mul_of_nonneg_left (m.boundH (by positivity) h2 i).2 hp.le]

lemma φmass {r: ℝ} (hr: 0 < r) (p: S) (m: Mean) :
    m.I (probe r p) ≤ 1:= by
  by_cases h: r ≤ 1
  · linarith [(m.probe_bound hr h p).2]
  apply le_trans _ (m.const 1).le
  refine m.mono (φc hr p) continuous_const fun z => ?_
  have hk: K r p z ≤ r⁻¹:=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      ((Real.le_sqrt hr.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _)))
  have:= Kpos hr p z
  change r^6*K r p z^11 ≤ 1
  apply le_trans (b:=r^6*(r⁻¹)^11) (by gcongr)
  field_simp
  exact one_le_pow₀ (by linarith)

lemma φhi {r s: ℝ} (hs: 0 < s) (h: s ≤ r) (hs1: s ≤ 1) (p i: S) (m: Mean) :
    m.I (probe r p * H s i) ≤ 100000000*probe r p i:= by
  have hr:= hs.trans_le h
  let a:= probe r p i
  have hp: 0 < a:= φpos hr p i
  have hc:= (P.smooth hs i).cont
  have ht: m.I (probe r p * H s i) ≤
      m.I ((177147*a) • H s i + (70858800*a) • probe r p):= by
    refine m.mono ((φc hr p).mul hc)
      ((continuous_const.mul hc).add (continuous_const.mul (φc hr p))) fun z => ?_
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    have hz:= φpos hr p z
    have hq:= (mul_pos (by norm_num: (0:ℝ)<100) (φpos hs i z)).trans_le
      (probe_bounds hs hs1 i z).1
    by_cases he: dist i p ≤ r ∨ dist i p ≤ 2*dist z p
    · have hb: probe r p z ≤ 177147*a:= by
        have e: r^2+dist i p^2 ≤ 9*(r^2+dist z p^2):= by
          rcases he with he|he <;> nlinarith [dist_nonneg (x:=i) (y:=p)]
        rw [← mul_le_mul_iff_right₀ (show 0 < r^6 by positivity)]
        unfold a
        linarith only [φcmp hr hr e]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hb hq.le) (by positivity)
    push Not at he
    have e: r^2+dist i p^2 ≤ 9*(s^2+dist z i^2):= by
      have e1: dist i p ≤ 2*dist z i:= by linarith [he.2,dist_triangle i z p,dist_comm i z]
      nlinarith [he.1]
    have hh: probe s i z ≤ 177147*a:= by
      rw [← mul_le_mul_iff_right₀ (show 0 < r^6 by positivity)]
      have h6:= mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h 6) hp.le
      unfold a at *
      linarith only [φcmp hr hs e,h6]
    have hv:= mul_le_mul_of_nonneg_right ((probe_bounds hs hs1 i z).2.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num: (0:ℝ) ≤ 400))) hz.le
    exact le_add_of_nonneg_of_le (by positivity) (by linarith only [hv])
  simp only [map_add,map_smul,smul_eq_mul] at ht
  change _ ≤ 100000000*a
  linarith only [ht,hp,mul_le_mul_of_nonneg_left (φmass hr p m) hp.le,
    mul_le_mul_of_nonneg_left (m.boundH hs hs1 i).2 hp.le]

lemma respC {n: ℕ} (m: Mean) (x: Fin n → S) {h r: ℝ} (hr: 0 < r) :
    Continuous (response m x h r):= by
  let o: S:= ⟨e 0,by rw [mem_sphere_zero_iff_norm,e,EuclideanSpace.single,PiLp.norm_single,norm_one]⟩
  have he: response m x h r = fun z =>
      (∑ i, G r (x i) z) - mass m x h * (16/105*m.I (H r o)):= by
    funext z
    rw [response,gap_eq,m.H_same hr o z,m.applyP (P.smooth hr z)]
    have hs (i: Fin n): G r z (x i) = G r (x i) z:= by simp only [G,K,dist_comm z (x i)]
    simp_rw [hs]
    ring
  rw [he]
  refine (continuous_finsetSum (f:= fun i => G r (x i)) Finset.univ ?_).sub continuous_const
  intro i _
  have:= kc hr (x i)
  unfold G
  fun_prop

section
variable {x: Fin n → S} (hx: Best x) (hn: 2 ≤ n)
  {h: ℝ} (hh: 0 < h) (hh1: h ≤ 1) (m: Mean)
include hx hn hh hh1

set_option maxHeartbeats 900000 in
lemma spread {r: ℝ} (hr: 16*h ≤ r) (hr1: r ≤ 1) (p: S) :
    response m x h r p ≤ 10^8*m.I (probe r p * response m x h h):= by
  have h0: 0 < r:= by linarith
  let a:= mass m x h
  let A:= gap m x a
  let w:= response m x h h
  let φ:= probe r p
  have cp: Continuous φ:= φc h0 p
  have hp:= cp.mul (respC (h:= h) m x hh)
  have hct: Continuous (fun q: S × S => φ q.2 * H h q.1 q.2):= by
    unfold H K
    fun_prop (disch:= intros; positivity)
  change A (G r p) ≤ 10^8*m.I (φ*w)
  by_contra! he
  let e:= (A (G r p)-10^8*m.I (φ*w))/(10^8*(n+2:ℝ))
  have ee: 0 < e:= div_pos (sub_pos.mpr he) (by positivity)
  obtain ⟨d,hd,hu⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hct) e ee
  obtain ⟨b,hb,hb'⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) e ee
  obtain ⟨s,t,_,_,hq⟩:= m.quad (lt_min hd hb)
  let u:= fun y => t y*φ y
  let k:= ∑ y ∈ s, u y • G h y
  let l:= ∑ y ∈ s, u y • H h y
  have hl: P k l:= P.sum (s:= s) (f:= fun y => u y • G h y)
    (g:= fun y => u y • H h y) fun y => (P.smooth hh y).scale _
  have he':= gap_positive hx hn hh hh1 m
    (((hl.plus (P.constant e)).scale (10^8)).plus ((P.smooth h0 p).scale (-1)))
  have hnon: 0 ≤ A ((10^8:ℝ) • (k + (fun _ => e)) + (-1:ℝ) • G r p):= by
    apply he'
    intro z
    have hq':= hq (φ*H h z) e (cp.mul (P.smooth hh z).cont) ee.le (fun i j hij => by
      have ht: dist (z,i) (z,j) < d:= by
        simpa [Prod.dist_eq] using hij.trans_le (min_le_left d b)
      simpa only [Real.dist_eq,Pi.mul_apply] using (hu ht).le)
    have eq: l z = ∑ y ∈ s, t y*(φ*H h z) y:= by
      simp only [l,u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      exact Finset.sum_congr rfl fun y _ => by rw [Hsym h y z]; ring
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq]
    have hlo: probe r p z ≤ 177147*m.I (φ*H h z):= φlow hh hr hr1 p z m
    linarith only [(abs_le.mp hq').2,hlo,(probe_bounds h0 hr1 p z).2,ee,φpos h0 p z]
  have ht:= hq _ e hp ee.le (fun i j hij => by
    simpa only [Real.dist_eq] using (hb' (hij.trans_le (min_le_right d b))).le)
  have ek: A k = ∑ y ∈ s, t y*(φ*w) y:= by
    unfold k
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => by
      rw [map_smul,smul_eq_mul,Pi.mul_apply]
      exact mul_assoc _ _ _
  have ek': A (fun _ => e) ≤ n*e:= by
    change gap m x a _ ≤ _
    rw [gap_eq,m.const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_le_self _ (mul_nonneg (le_trans (by positivity) (normalization hx hn hh hh1 m).1) ee.le)
  simp only [map_add,map_smul,smul_eq_mul,ek] at hnon
  have E: e*(10^8*(n+2:ℝ)) = A (G r p)-10^8*m.I (φ*w):=
    div_mul_cancel₀ _ (by positivity)
  change |m.I (φ*w) - _| ≤ _ at ht
  linarith only [hnon,ek',E,ee,(abs_le.mp ht).1]

end

set_option maxHeartbeats 900000 in
lemma weight {r: ℝ} (hr: 0 < r) (p: S) :
    ∃ j k, J (probe r p) j k ∧ (∀ x, |r^2*k x| ≤ 400*probe r p x) ∧
    ∀ x, r^2*gamma j j x ≤ 121*probe r p x^2:= by
  refine ⟨_,_,(J.powK hr p 10).scale (r^6),?_,?_⟩
  · intro x
    have a:= Kpos hr p x
    have b: r^2*K r p x^2 ≤ 1:= by
      have e:= Ks (x:=x) (y:=p) (show 0 < r^2+dist x p^2 by positivity)
      nlinarith [sq_nonneg (dist x p*K r p x)]
    have hq: |⟪x.val,p.val⟫| ≤ 1:= by simpa [unit] using abs_real_inner_le_norm x.val p.val
    set q:= ⟪x.val,p.val⟫
    have c: K r p x^2 * (1-q^2) ≤ 1:= by
      have e:= Ks (x:=x) (y:=p) (show 0 < r^2+dist x p^2 by positivity)
      rw [dsq] at e
      change (r^2+(2-2*q))*K r p x^2 = 1 at e
      nlinarith [sq_nonneg ((1-q)*K r p x)]
    have hq':= sq_le_sq.mpr (hq.trans (le_abs_self 1))
    have e: Lj r ((10:ℕ)+1) (10+1) p x =
        K r p x^11*K r p x^2*(143*K r p x^2*(1-q^2)-55*q):= by
      have f:= Ks (x:=x) (y:=p) (show 0 < r^2+dist x p^2 by positivity)
      rw [dsq] at f
      simp only [Lj,Nat.cast_ofNat]
      unfold q
      linear_combination (33/4*K r p x^11 -
        143/4*(2+r^2+2*⟪x.val,p.val⟫)*K r p x^13)*f
    rw [Pi.smul_apply,smul_eq_mul,e,probe,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    have H: |143*K r p x^2*(1-q^2)-55*q| ≤ 400:= by
      obtain ⟨x₁,x₂⟩:= abs_le.mp hq
      have h0:= mul_nonneg (sq_nonneg (K r p x)) (show 0 ≤ 1-q^2 by linarith)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [abs_mul,abs_of_pos hr,abs_pow,abs_of_pos a]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul b H (abs_nonneg _) zero_le_one)
      (show 0 ≤ r^6*K r p x^11 by positivity)]
  · intro x
    have hp:= Kpos hr p x
    have hc: r^2 * ∑ i, kg r p x i^2 ≤ K r p x^2:= by
      have e:= Ks (x:=x) (y:=p) (show 0 < r^2+dist x p^2 by positivity)
      have f: r^2*K r p x^2 ≤ 1:= by nlinarith [sq_nonneg (dist x p*K r p x)]
      rw [dsq] at e
      simp only [kg,mul_pow,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,proj_sq,unit]
      have g: K r p x^2*(1-⟪x.val,p.val⟫^2) ≤ 1:= by
        nlinarith [sq_nonneg ((1-⟪x.val,p.val⟫)*K r p x)]
      have g':= mul_le_mul_of_nonneg_left g (show 0 ≤ r^2*K r p x^4 by positivity)
      linarith only [g',mul_le_mul_of_nonneg_left f (sq_nonneg (K r p x))]
    simp only [gamma,Pi.smul_apply,smul_eq_mul,probe,Pi.pow_apply,← sq,mul_pow,
      ← Finset.mul_sum,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 121*r^12*K r p x^20 by positivity)]

section
variable {x: Fin n → S} (hx: Best x) (hn: 2 ≤ n)
  {h: ℝ} (hh: 0 < h) (hh1: h ≤ 1) (m: Mean)
include hx hn hh hh1

set_option maxHeartbeats 800000 in
lemma energy_lb {L M: ℝ} (hL: 0 < L) (hM: ∀ z, response m x h h z ≤ M)
    (hm: 10^8*M ≤ n*L^4) (p: S) :
    (n:ℝ)/8*m.I (probe L p * response m x h h) ≤
    m.I (probe L p * response m x h h * density x h):= by
  let w:= response m x h h
  let φ:= probe L p
  let a:= mass m x h
  let b:= a*m.I (H h p)
  have ha:= (normalization hx hn hh hh1 m).1
  have hb: (n:ℝ)/4 ≤ b:= by
    unfold b a
    linarith only [mul_le_mul ha (m.boundH hh hh1 p).1 (by norm_num) ((show 0 ≤ (n:ℝ)/8 by positivity).trans ha)]
  have he: P w (density x h - fun _ => b):= by
    have hs:= (P.sum (s:=Finset.univ) (f:=fun i => G h (x i)) (g:=fun i => H h (x i))
      fun i => P.smooth hh (x i)).plus (P.constant (-a*m.I (G h p)))
    convert hs using 1
    · funext z
      have e: m.I (G h z) = m.I (G h p):= by
        have ht:= m.H_same hh z p
        rw [m.applyP (P.smooth hh z),m.applyP (P.smooth hh p)] at ht
        linarith
      have sy (i: Fin n): G h z (x i) = G h (x i) z:= by simp only [G,K,dist_comm z (x i)]
      simp only [w,response,gap_eq,e,sy,Pi.add_apply,Finset.sum_apply,a]
      ring
    · funext z
      simp only [density,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,b,m.applyP (P.smooth hh p)]
      ring
  obtain ⟨l,u,⟨g,hg⟩,⟨v,hv⟩,hd⟩:= he
  obtain ⟨j,k,hp,ha',hb'⟩:= weight hL p
  have ht:= m.local_energy p hg hv hp (L^2) (by positivity) (φpos hL p) ha' hb'
  have eq: (fun z => probe L p z*w z*(u z-11/2*l z+105/16*w z)) =
      φ*w*density x h - b • (φ*w):= by
    funext z
    rw [← hd z]
    simp only [φ,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq,map_sub,map_smul,smul_eq_mul] at ht
  have hu: m.I (fun z => probe L p z*w z^2) ≤ m.I (M • (φ*w)):= by
    refine m.mono (hp.1.mul (hg.1.pow 2)) (continuous_const.mul (hp.1.mul hg.1)) fun z => ?_
    have hw: 0 ≤ w z:= resp_nonneg hx hn hh hh1 m hh hh1 z
    change φ z*w z^2 ≤ M*(φ z*w z)
    have hq: 0 < φ z:= φpos hL p z
    linarith only [mul_le_mul_of_nonneg_left (hM z) (show 0 ≤ φ z*w z by positivity)]
  rw [map_smul,smul_eq_mul] at hu
  have hz: 0 ≤ m.I (φ*w):= m.pos (hp.1.mul hg.1) fun z =>
    mul_nonneg (φpos hL p z).le (resp_nonneg hx hn hh hh1 m hh hh1 z)
  change (n:ℝ)/8*m.I (φ*w) ≤ m.I (φ*w*density x h)
  rw [← mul_le_mul_iff_right₀ (show 0 < L^4 by positivity)]
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hm hz,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ L^4*m.I (φ*w) by positivity),
    show 0 ≤ (n:ℝ)*L^4*m.I (φ*w) by positivity]

lemma spread_le {r M: ℝ} (hM: ∀ z, response m x h h z ≤ M) (hr: 16*h ≤ r)
    (hr1: r ≤ 1) (p: S): response m x h r p ≤ 10^8*M:= by
  have h0: 0 < r:= by linarith
  have hm:= (resp_nonneg hx hn hh hh1 m hh hh1 p).trans (hM p)
  have he: m.I (probe r p * response m x h h) ≤ m.I (M • probe r p):= by
    refine m.mono ((φc h0 p).mul (respC m x hh)) (continuous_const.mul (φc h0 p)) fun z => ?_
    exact (mul_le_mul_of_nonneg_left (hM z) (φpos h0 p z).le).trans_eq (mul_comm _ _)
  rw [map_smul,smul_eq_mul] at he
  linarith only [spread hx hn hh hh1 m hr hr1 p,he,mul_le_mul_of_nonneg_left
    (φmass h0 p m) hm]

lemma density_weight {L M: ℝ} (hl: 16*h ≤ L) (hM: ∀ z, response m x h h z ≤ M)
    (hm: 10^11*M ≤ n*L^4) (p: S): ∑ i, probe L p (x i) ≤ 2*n:= by
  have h0: 0 < L:= by linarith
  by_cases he: L ≤ 1
  · have hd:= gap_positive hx hn hh hh1 m
      (((P.smooth h0 p).scale 1000).plus ((P.probe_test h0 p).scale (-1))) (fun y => by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        linarith only [(abs_le.mp (probeRhs_bound h0 he p y)).2])
    rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hd
    let a:= mass m x h
    change 0 ≤ 1000*response m x h L p + -1*(L^4*gap m x a (probe L p)) at hd
    rw [gap_eq] at hd
    have ha: a*m.I (probe L p) ≤ (n:ℝ):= by
      obtain ⟨a1,a2,_⟩:= normalization hx hn hh hh1 m
      obtain ⟨b1,b2⟩:= m.probe_bound h0 he p
      unfold a
      nlinarith [show 0 ≤ (n:ℝ) by positivity]
    rw [← mul_le_mul_iff_right₀ (show 0 < L^4 by positivity)]
    linarith only [hd,hm,spread_le hx hn hh hh1 m hM hl he p,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ L^4 by positivity)]
  have hu (i: Fin n): probe L p (x i) ≤ 2:= by
    have hk: K L p (x i) ≤ L⁻¹:= by
      unfold K
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        ((Real.le_sqrt h0.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _)))
    have:= Kpos h0 p (x i)
    change L^6*K L p (x i)^11 ≤ 2
    apply le_trans (b:=L^6*(L⁻¹)^11) (by gcongr)
    field_simp
    linarith [one_le_pow₀ (lt_of_not_ge he).le (n:=5)]
  simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
lemma small_product {M: ℝ} (hM: ∀ z, response m x h h z ≤ M)
    (hT: 10^12*h ≤ 1) (i z: S) (hi: 10000000000^28*response m x h h i ≤ M) :
    10^60*(response m x h h z * H h i z) ≤ M * H (10^12*h) i z:= by
  let t:= 10^12*h
  have ht: 0 < t:= by unfold t; positivity
  have hz:= resp_nonneg hx hn hh hh1 m hh hh1 z
  have hu:= (probe_bounds hh hh1 i z).2
  have hl:= (probe_bounds ht hT i z).1
  have hv:= φpos ht i z
  have hp:= hz.trans (hM z)
  by_cases hd: dist z i < t
  · have hc (y: S): H h z y ≤ 10^140 * H h i y:= by
      have he: K h z y ≤ (3*10^12)*K h i y:= by
        unfold K
        rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
          ← sq_le_sq₀ (by positivity) (by positivity),mul_pow (3*10^12:ℝ),
          Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        have hb: dist y i ≤ dist y z+10^12*h:= (dist_triangle _ _ _).trans
          (add_le_add le_rfl hd.le)
        linarith only [pow_le_pow_left₀ dist_nonneg hb 2,sq_nonneg (dist y z-10^12*h),sq_nonneg h,sq_nonneg (dist y z)]
      have e:= mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Kpos hh z y).le he 11)
        (show 0 ≤ h^6 by positivity)
      linarith only [e,(H_bounds hh hh1 z y).2,(H_bounds hh hh1 i y).1,
        show 0 < h^6*K h i y^11 from mul_pos (by positivity) (pow_pos (Kpos hh _ _) _)]
    have e:= gap_positive hx hn hh hh1 m
      (((P.smooth hh i).scale (10^140)).plus ((P.smooth hh z).scale (-1))) (fun y => by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        linarith [hc y])
    simp only [map_add,map_smul,smul_eq_mul] at e
    change 0 ≤ 10^140*response m x h h i + -1*response m x h h z at e
    have hk: K h i z ≤ 10^12*K t i z:=
      Kscale (by norm_num: 1 ≤ (10:ℝ)^12) hh i z
    have hq: H h i z ≤ 10^61*H t i z:= by
      simp only [probe,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,t] at hu hl hv
      unfold t at hk ⊢
      linarith only [hu,hl,hv,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Kpos hh i z).le hk 11) (show 0 ≤ h^6 by positivity)]
    change _ ≤ M * H t i z
    linarith only [mul_le_mul_of_nonneg_left hq hz,
      mul_le_mul_of_nonneg_right (show 10^121*response m x h h z ≤ M by
        have h1: response m x h h z ≤ 10^140*response m x h h i:= by linarith only [e]
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num: (0:ℝ) ≤ 10^121)).trans
          (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right
            (by norm_num: (10:ℝ)^121*10^140 ≤ 10000000000^28)
            (resp_nonneg hx hn hh hh1 m hh hh1 i)).trans hi))
        (show 0 ≤ H t i z by linarith only [hl,hv])]
  have hf:= φcmp ht hh (show t^2+dist z i^2 ≤ 9*(h^2+dist z i^2) by
    linarith only [pow_le_pow_left₀ ht.le (le_of_not_gt hd) 2,sq_nonneg h,sq_nonneg (dist z i)])
  have ht': 10^72*probe h i z ≤ 177147*probe t i z:= by
    rw [← mul_le_mul_iff_right₀ (show 0 < h^6 by positivity)]
    unfold t at *
    linarith only [hf]
  have hq: 10^60*H h i z ≤ H t i z:= by linarith only [hl,hu,hv,ht']
  change _ ≤ M*H t i z
  linarith only [mul_le_mul_of_nonneg_left hq hz,
    mul_le_mul_of_nonneg_right (hM z) (show 0 ≤ H t i z by linarith only [hl,hv])]

lemma energy_ub {L M: ℝ} (hM: ∀ z, response m x h h z ≤ M)
    (hT: 10^12*h ≤ 1) (hL: 10^12*h ≤ L) (hm: 10^11*M ≤ n*L^4)
    (hi: ∀ i, 10000000000^28*response m x h h (x i) ≤ M) (p: S) :
    10^60*m.I (probe L p * response m x h h * density x h) ≤ 10^9*M*n:= by
  let w:= response m x h h
  let q:= probe L p
  have hl: 0 < L:= by linarith
  have hp:= (resp_nonneg hx hn hh hh1 m hh hh1 p).trans (hM p)
  have e: probe L p * w * density x h = ∑ i, q*w*H h (x i):= by
    funext z
    simp only [Pi.mul_apply,Finset.sum_apply,density,Finset.mul_sum,q]
  rw [e,map_sum,Finset.mul_sum]
  have hb:= density_weight hx hn hh hh1 m (by linarith: 16*h ≤ L) hM hm p
  apply le_trans (b:=∑ i, M*(100000000*probe L p (x i)))
  · refine Finset.sum_le_sum fun i _ => ?_
    have ht:= φhi (by positivity) hL hT p (x i) m
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hp)
    rw [← smul_eq_mul,← map_smul,← smul_eq_mul M,← map_smul]
    have hc:= φc hl p
    refine m.mono (continuous_const.mul ((hc.mul (respC m x hh)).mul
      (P.smooth hh (x i)).cont)) (continuous_const.mul (hc.mul
        (P.smooth (by positivity) (x i)).cont)) fun z => ?_
    simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,q,w]
    linarith only [mul_le_mul_of_nonneg_left
      (small_product hx hn hh hh1 m hM hT (x i) z (hi i)) (φpos hl p z).le]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb hp,show 0 ≤ M*n by positivity]

end

def ResponseBound: Prop:= ∃ C: ℝ, ∀ n: ℕ, 2 ≤ n →
  ∀ x: Fin n → S, Best x → ∀ m: Mean, ∀ r, mesh n ≤ r → r ≤ 1 →
    ∀ z: S, response m x (mesh n) r z ≤ C / mesh n

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
lemma small_peak {x: Fin n → S} (hx: Best x) (hn: 2 ≤ n) (m: Mean)
    {h: ℝ} (hh: 0 < h) (hh1: h ≤ 1) (h5: (n:ℝ)*h^5 = 1) (z: S) :
    response m x h h z ≤ 10000000000^97/h:= by
  let w:= response m x h h
  obtain ⟨o,_,ho⟩:= isCompact_univ.exists_isMaxOn
    (show (Set.univ: Set S).Nonempty from ⟨z,Set.mem_univ z⟩)
    (respC (h:=h) m x hh).continuousOn
  let M:= w o
  have hM: ∀ y, response m x h h y ≤ M:= fun y => ho (Set.mem_univ y)
  apply (hM z).trans
  by_contra! hbig
  have hp: 0 < M:= lt_trans (by positivity) hbig
  have hN: 0 < (n:ℝ):= by exact_mod_cast (by omega: 0 < n)
  have e: (n:ℝ)*h^4 = 1/h:= by rw [eq_div_iff hh.ne']; linear_combination h5
  have eb: 10000000000^97*(1/h) < M:= by rwa [← mul_div_assoc,mul_one]
  have h₁ (p: S): response m x h 1 p ≤ 2*n:= by
    have ha:= (normalization hx hn hh hh1 m).1
    have hi:= (m.boundH zero_lt_one le_rfl p).1
    rw [m.applyP (P.smooth zero_lt_one p)] at hi
    rw [response,gap_eq]
    apply (sub_le_self _ (mul_nonneg ((show 0 ≤ (n:ℝ)/8 by positivity).trans ha)
      (show 0 ≤ m.I (G 1 p) by linarith only [hi]))).trans
    have h2 (i: Fin n): G 1 p (x i) ≤ 2:= by
      have hk: K 1 p (x i) ≤ 1:= by
        unfold K
        exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (dist (x i) p)]))
      have hf:= Kpos zero_lt_one p (x i)
      unfold G
      linarith [pow_le_pow_left₀ hf.le hk 3]
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h2 i)
  have hb: M ≤ 24000*n:= by
    have h4: h^4 ≤ 1:= pow_le_one₀ hh.le hh1
    have he:= resp_transfer hx hn hh hh1 m hh1 le_rfl h₁ o
    change M ≤ _ at he
    linarith only [he,e,mul_le_mul_of_nonneg_left h4 hN.le]
  let r:= √(√(M/(10^10*(n:ℝ))))
  have hr: 0 < r:= by unfold r; positivity
  have heq: M = 10^10*(n:ℝ)*r^4:= by
    unfold r
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hr1: r ≤ 1:= by
    by_contra! he
    linarith only [hb,heq,hN,mul_le_mul_of_nonneg_left (one_le_pow₀ he.le (n:=4)) hN.le]
  have hr2: 10000000000^24*h ≤ r:= by
    by_contra! ht
    linarith only [heq,e,eb,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht.le 4) hN.le]
  let L:= 10^6*r
  let R:= r/10^76
  have hR: 16*h ≤ R:= by unfold R; linarith
  have hR1: R ≤ 1:= by unfold R; linarith
  have hL: 10^12*h ≤ L:= by unfold L; linarith
  have hT: 10^12*h ≤ 1:= by linarith
  have hL': 0 < L:= by unfold L; positivity
  have hm: 10^11*M ≤ n*L^4:= by unfold L; linarith only [heq,hp]
  have hc (i: Fin n): 10000000000^28*w (x i) ≤ M:= by
    have hi:= resp_contact hx hn hh hh1 m (by linarith: h ≤ R) i
    have hu:= spread_le hx hn hh hh1 m hM hR hR1 (x i)
    have h0: 0 < R:= by unfold R; positivity
    have hq: h^2/R^2 ≤ 1/10000000000^32:= by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hj: 10^160*h ≤ R:= by unfold R; linarith
      linarith only [pow_le_pow_left₀ (by positivity) hj 2]
    have ht:= mul_le_mul ((le_div_iff₀ (by positivity)).mp hq) hu
      (resp_nonneg hx hn hh hh1 m h0 hR1 (x i)) zero_le_one
    have h4: 10000^76*(n:ℝ)*R^4 = n*r^4:= by unfold R; ring
    change 10000000000^28*response m x h h (x i) ≤ M
    linarith only [hi,ht,h4,heq,eb,hp,show 3/h = 3*(1/h) by ring]
  have hw (p: S): response m x h r p ≤ M/10000000000:= by
    have hu:= energy_ub hx hn hh hh1 m hM hT hL hm hc p
    have hl:= energy_lb hx hn hh hh1 m hL' hM (by linarith) p
    have ha: 10^49*m.I (probe L p * w) ≤ M:= by
      rw [← mul_le_mul_iff_right₀ hN]
      unfold w
      linarith only [hu,hl,mul_pos hp hN]
    have hφ: m.I (probe r p*w) ≤ m.I ((10^30:ℝ) • (probe L p*w)):= by
      have hcw:= respC (h:=h) m x hh
      refine m.mono ((φc hr p).mul hcw)
        (continuous_const.mul ((φc hL' p).mul hcw)) fun u => ?_
      have hk: K r p u ≤ 10^6*K L p u:=
        Kscale (by norm_num: 1 ≤ (10:ℝ)^6) hr p u
      have h0: 0 ≤ w u:= resp_nonneg hx hn hh hh1 m hh hh1 u
      change r^6*K r p u^11*w u ≤ 10^30*(L^6*K L p u^11*w u)
      apply le_trans (b:=r^6*(10^6*K L p u)^11*w u)
      · have:= Kpos hr p u
        gcongr
      unfold L
      exact le_of_eq (by ring)
    rw [map_smul,smul_eq_mul] at hφ
    unfold w at ha hφ
    linarith only [ha,hφ,hp,spread hx hn hh hh1 m (by linarith: 16*h ≤ r) hr1 p]
  have ht:= resp_transfer hx hn hh hh1 m (by linarith: h ≤ r) hr1 hw o
  change M ≤ _ at ht
  linarith only [ht,hp,heq,eb]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 600000 in
lemma bound: ResponseBound:= by
  refine ⟨(10^9*10000000000^97),fun n hn x hx m r hr hr1 z => ?_⟩
  obtain ⟨hh,h1,h5⟩:= mesh_spec (by omega: 0 < n)
  have hm:= small_peak hx hn m hh h1 h5
  by_cases hs: 16*mesh n ≤ r
  · have ht:= spread_le hx hn hh h1 m hm hs hr1 z
    rw [← mul_div_assoc] at ht
    exact ht.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)
  have hp:= hh.trans_le hr
  have he (y: S): H r z y ≤ 10^9*H (mesh n) z y:= by
    have ht:= mul_le_mul (pow_le_pow_left₀ hp.le (lt_of_not_ge hs).le 6)
      (pow_le_pow_left₀ (Kpos hp z y).le (Kmono hh hr z y) 11)
      (pow_nonneg (Kpos hp z y).le _) (by positivity)
    linarith only [ht,(H_bounds hp hr1 z y).2,(H_bounds hh h1 z y).1,
      show 0 < (mesh n)^6*K (mesh n) z y^11 from mul_pos (by positivity) (pow_pos (Kpos hh _ _) _)]
  have e:= gap_positive hx hn hh h1 m
    (((P.smooth hh z).scale (10^9)).plus ((P.smooth hp z).scale (-1))) (fun y => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [he y])
  simp only [map_add,map_smul,smul_eq_mul] at e
  change 0 ≤ 10^9*response m x (mesh n) (mesh n) z + -1*response m x (mesh n) r z at e
  apply le_trans (b:= 10^9*response m x (mesh n) (mesh n) z) (by linarith only [e])
  apply (mul_le_mul_of_nonneg_left (hm z) (by norm_num: (0:ℝ) ≤ 10^9)).trans
  rw [← mul_div_assoc]

lemma response_to_deviation (hs: ResponseBound): UniformDeviation:= by
  obtain ⟨C,hC⟩:= hs
  refine ⟨1000*C,fun n hn x hx m r hr hr1 z f g hp hg => ?_⟩
  obtain ⟨hh,hh1,_⟩:= mesh_spec (by omega: 0 < n)
  have h₀:= P.smooth (hh.trans_le hr) z
  let A:= gap m x (mass m x (mesh n))
  have hu:= gap_positive hx hn hh hh1 m
    ((h₀.scale 1000).plus (hp.scale (-1))) (fun w => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [(abs_le.mp (hg w)).2])
  have hl:= gap_positive hx hn hh hh1 m
    ((h₀.scale 1000).plus hp) (fun w => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [(abs_le.mp (hg w)).1])
  change 0 ≤ A ((1000:ℝ) • G r z + (-1:ℝ) • f) at hu
  change 0 ≤ A ((1000:ℝ) • G r z + f) at hl
  simp only [map_add,map_smul,smul_eq_mul] at hu hl
  have hq: A (G r z) ≤ C/mesh n:= hC n hn x hx m r hr hr1 z
  change |A f| ≤ _
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma deviation_to_windows (hd: UniformDeviation): Windows:= by
  obtain ⟨D,hD⟩:= hd
  let B:= max 1000 (D+41)
  have hB: 1000 ≤ B:= le_max_left _ _
  refine ⟨B,by linarith,fun n hn x hx => ?_⟩
  obtain ⟨m⟩:= mean_exists (x ⟨0,by omega⟩)
  obtain ⟨hh,hh1,_⟩:= mesh_spec (by omega: 0 < n)
  obtain ⟨h₁,h₂,h₃⟩:= normalization hx hn hh hh1 m
  exact dev_window (m:= m) (a:= mass m x (mesh n)) (by omega: 0 < n) hB
    (le_max_right _ _) ⟨h₁,h₂,h₃,hD n hn x hx m⟩

def point (v: Fin 6 → ℝ) (h: ∑ i, (v i)^2 = 1): S:=
  ⟨WithLp.toLp 2 v, by
    rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num: (0: ℝ) ≤ 1)]
    rw [one_pow]
    exact h⟩

lemma point_sq (x: S): ∑ i, (x.val i)^2 = 1:= by
  rw [← EuclideanSpace.real_norm_sq_eq, unit, one_pow]

lemma point_d (x y: S) :
    dist x y = √(∑ i, (x.val i-y.val i)^2):= by
  change dist x.val y.val = _
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

end Five

open Five

theorem Conjectures.EdgePublic.GeoFiveSphereWindow : (by
  classical
  exact (let d : ℕ := 5
let s : ℝ := 1

let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

(∀ i j, i ≠ j → c*h N ≤ chord (x i) (x j)) ∧
(∀ z, sphere z → ∃ i, chord z (x i) ≤ C*h N))) := by
  obtain ⟨B,hB,hw⟩ := deviation_to_windows (response_to_deviation bound)
  have hB' : 0 < B := by linarith
  refine ⟨(B+4)⁻¹, 2*B^2, by positivity, by positivity, ?_⟩
  intro n hn x hx
  let X : Fin n → S := fun i => point (x i) (hx.1.1 i)
  have hi : Function.Injective X := by
    intro i j he
    exact hx.1.2 (by norm_num) (show x i = x j from
      funext fun k => congrArg (fun p : S => p.val k) he)
  have hb : Best X := by
    refine ⟨hi,fun y hy => ?_⟩
    have ha := hx.2 (fun i k => (y i).val k) ⟨fun i => point_sq (y i), fun _ i j e => by
      apply hy
      exact Subtype.ext (by ext k; exact congrFun e k)⟩
    simp only [show (0 : ℝ) < 1 from zero_lt_one, ite_true, Real.rpow_neg_one] at ha
    unfold cost
    simp only [point_d]
    exact ha
  have hh : 0 < mesh n := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  constructor
  · intro i j hij
    have h := recover_sep hb hh hB (hw n hn X hb) i j hij
    rw [point_d] at h
    exact h
  · intro z hz
    obtain ⟨i,h⟩ := recover_cover (by omega : 0 < n) hh hB (hw n hn X hb) (point z hz)
    rw [point_d] at h
    exact ⟨i,h⟩

