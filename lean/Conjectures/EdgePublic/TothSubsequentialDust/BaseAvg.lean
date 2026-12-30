import Mathlib

open scoped BigOperators
open Filter

namespace TothSubDust

/-- Torus vertex set `(ZMod (l + 3))^d`. -/
abbrev X (d l : ℕ) := Fin d → ZMod (l + 3)

/-- Directed/undirected nearest-neighbor edge index set `X d l × Fin d`. -/
abbrev E (d l : ℕ) := X d l × Fin d

/-- Torus volume `(l + 3)^d`. -/
def V (d l : ℕ) : ℕ := (l + 3) ^ d

lemma neZero_side (l : ℕ) : NeZero (l + 3) := ⟨by omega⟩

lemma V_pos (d l : ℕ) : 0 < V d l := by
  unfold V; positivity

lemma card_X (d l : ℕ) : Fintype.card (X d l) = V d l := by
  have := neZero_side l
  simp [X, V, ZMod.card]

lemma card_E (d l : ℕ) : Fintype.card (E d l) = d * V d l := by
  rw [Fintype.card_prod, card_X, Fintype.card_fin, mul_comm]

/-- Edge tip along coordinate `e.2`. -/
def tip {d l : ℕ} (e : E d l) : X d l :=
  fun i => e.1 i + if i = e.2 then 1 else 0

lemma tip_eq_update {d l : ℕ} (e : E d l) :
    tip e = Function.update e.1 e.2 (e.1 e.2 + 1) := by
  ext i
  by_cases h : i = e.2
  · subst h; simp [tip]
  · simp [tip, h]

lemma tip_ne {d l : ℕ} (e : E d l) : tip e ≠ e.1 := by
  have : Fact (1 < l + 3) := ⟨by omega⟩
  intro h
  have h1 := congrFun h e.2
  simp only [tip, ite_true] at h1
  have h0 : (1 : ZMod (l + 3)) = 0 := by linear_combination h1
  have h2 : (1 : ZMod (l + 3)).val = (0 : ZMod (l + 3)).val := congrArg ZMod.val h0
  rw [ZMod.val_one, ZMod.val_zero] at h2
  omega

/-- Single nearest-neighbor transposition. -/
def step (d l : ℕ) (e : E d l) : Equiv.Perm (X d l) :=
  Equiv.swap e.1 (tip e)

/-- Product of transpositions in list order (exact match with frozen statement). -/
def net (d l n : ℕ) (e : Fin n → E d l) : Equiv.Perm (X d l) :=
  ((List.finRange n).map (fun i => step d l (e i))).prod

/-- Forward-time composition: `e 0` applied first, ..., `e (n-1)` applied last. -/
def netFwd (d l n : ℕ) (e : Fin n → E d l) : Equiv.Perm (X d l) :=
  net d l n (fun i => e i.rev)

lemma netFwd_zero (d l : ℕ) (e : Fin 0 → E d l) : netFwd d l 0 e = 1 := by
  simp [netFwd, net]

lemma list_reverse_finRange (k : ℕ) :
    (List.finRange k).reverse = (List.finRange k).map Fin.rev := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_reverse, List.length_finRange] at hi1
    rw [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
    ext
    simp [Fin.rev]; omega

lemma netFwd_append (d l n m : ℕ) (e₁ : Fin n → E d l) (e₂ : Fin m → E d l) :
    netFwd d l (n + m) (Fin.append e₁ e₂) = netFwd d l m e₂ * netFwd d l n e₁ := by
  have hrev (k : ℕ) (f : Fin k → E d l) :
      netFwd d l k f = (((List.finRange k).map (fun i => step d l (f i))).reverse).prod := by
    unfold netFwd net
    rw [← List.map_reverse, list_reverse_finRange, List.map_map]
    rfl
  rw [hrev, hrev, hrev, ← List.prod_append, ← List.reverse_append]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    rw [List.getElem_map, List.getElem_finRange]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa), List.getElem_map, List.getElem_finRange]
      simp [Fin.append, Fin.addCases, hi]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      simp [Fin.append, Fin.addCases, hi]

lemma netFwd_snoc (d l n : ℕ) (e : Fin (n + 1) → E d l) :
    netFwd d l (n + 1) e = step d l (e (Fin.last n)) * netFwd d l n (fun i => e i.castSucc) := by
  have he : e = Fin.append (fun i : Fin n => e i.castSucc) (fun _ : Fin 1 => e (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.append, Fin.addCases]
    · intro j; simp [Fin.append, Fin.addCases]
  conv_lhs => rw [he]
  rw [netFwd_append]
  simp [netFwd, net]

/-- Exact continuous-time interchange expectation from the frozen theorem. -/
noncomputable def avg (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) : ℝ :=
  Real.exp (-(d : ℝ) * (V d l : ℝ) * t) *
    ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e)

lemma summable_avg_terms (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    Summable fun n : ℕ => t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e) := by
  let M : ℝ := (Finset.univ : Finset (Equiv.Perm (X d l))).sup' Finset.univ_nonempty (fun σ => |f σ|)
  have hM : ∀ σ, |f σ| ≤ M := fun σ => Finset.le_sup' (fun τ => |f τ|) (Finset.mem_univ σ)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1)
  have hdom : Summable fun n : ℕ => M * ((|t| * (Fintype.card (E d l) : ℝ)) ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial _).mul_left M
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _)]
  have hsum : |∑ e : Fin n → E d l, f (net d l n e)| ≤ ((Fintype.card (E d l) : ℝ) ^ n) * M := by
    calc |∑ e : Fin n → E d l, f (net d l n e)|
        ≤ ∑ e : Fin n → E d l, |f (net d l n e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → E d l, M := Finset.sum_le_sum fun e _ => hM _
      _ = ((Fintype.card (E d l) : ℝ) ^ n) * M := by
          simp [Finset.sum_const, Fintype.card_fun]
  calc |t| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → E d l, f (net d l n e)|
      ≤ |t| ^ n / (n.factorial : ℝ) * (((Fintype.card (E d l) : ℝ) ^ n) * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M * ((|t| * (Fintype.card (E d l) : ℝ)) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow]; ring

lemma avg_eq_netFwd (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t f = Real.exp (-(d : ℝ) * (V d l : ℝ) * t) *
      ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (netFwd d l n e) := by
  unfold avg
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  exact (Equiv.sum_comp (Equiv.arrowCongr Fin.revPerm (Equiv.refl (E d l)))
    (fun e => f (net d l n e))).symm

lemma avg_const_one (d l : ℕ) (t : ℝ) : avg d l t (fun _ => 1) = 1 := by
  unfold avg
  have hsum : (∑' n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ _e : Fin n → E d l, (1 : ℝ)) =
      Real.exp ((d : ℝ) * (V d l : ℝ) * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_E,
      nsmul_eq_mul, mul_one]
    push_cast
    rw [mul_pow, mul_pow]
    ring
  rw [hsum, ← Real.exp_add]
  have : -(d : ℝ) * (V d l : ℝ) * t + (d : ℝ) * (V d l : ℝ) * t = 0 := by ring
  rw [this, Real.exp_zero]

lemma avg_nonneg {d l : ℕ} {t : ℝ} (ht : 0 ≤ t) {f : Equiv.Perm (X d l) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ avg d l t f := by
  unfold avg
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => ?_)
  exact mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun e _ => hf _)

lemma avg_mono {d l : ℕ} {t : ℝ} (ht : 0 ≤ t) {f g : Equiv.Perm (X d l) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    avg d l t f ≤ avg d l t g := by
  unfold avg
  refine mul_le_mul_of_nonneg_left
    ((summable_avg_terms d l t f).tsum_le_tsum (fun n => ?_) (summable_avg_terms d l t g))
    (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hfg _)
    (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))

lemma avg_const_mul (d l : ℕ) (t c : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => c * f σ) = c * avg d l t f := by
  unfold avg
  have h1 : (∑' n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, c * f (net d l n e)) =
      c * ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Finset.mul_sum]; ring
  rw [h1]; ring

lemma avg_add (d l : ℕ) (t : ℝ) (f g : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => f σ + g σ) = avg d l t f + avg d l t g := by
  unfold avg
  rw [← mul_add, ← (summable_avg_terms d l t f).tsum_add (summable_avg_terms d l t g)]
  congr 1
  refine tsum_congr fun n => ?_
  rw [Finset.sum_add_distrib, mul_add]

lemma avg_sum {ι : Type*} (s : Finset ι) (d l : ℕ) (t : ℝ) (f : ι → Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, avg d l t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [avg_add, ih]

/-- Cycle length of `x` under `σ`, matching the exact frozen definition. -/
def len (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) : ℕ :=
  ((List.range (V d l + 1)).filter (fun j => decide
    (0 < j ∧ Nat.iterate (σ : X d l → X d l) j x = x))).headD 0

/-- Orbit/cycle finset of `x` under `σ`. -/
noncomputable def cycleSet (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) : Finset (X d l) :=
  by classical exact Finset.univ.filter fun y => ∃ k ∈ Finset.range (V d l + 1), (σ : X d l → X d l)^[k] x = y

lemma exists_pos_iterate_eq (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    ∃ j, 0 < j ∧ j ≤ V d l ∧ (σ : X d l → X d l)^[j] x = x := by
  have hcard : Fintype.card (X d l) < Fintype.card (Fin (V d l + 1)) := by
    rw [card_X, Fintype.card_fin]; omega
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (V d l + 1) => (σ : X d l → X d l)^[k.val] x) hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hne.symm heq.symm (by omega)
  refine ⟨b.val - a.val, by omega, by omega, ?_⟩
  have hsub : (σ : X d l → X d l)^[a.val] ((σ : X d l → X d l)^[b.val - a.val] x) =
      (σ : X d l → X d l)^[a.val] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]
  exact σ.injective.iterate a.val hsub

lemma len_spec (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    0 < len d l σ x ∧ len d l σ x ≤ V d l ∧
    (σ : X d l → X d l)^[len d l σ x] x = x ∧
    ∀ j, 0 < j → j < len d l σ x → (σ : X d l → X d l)^[j] x ≠ x := by
  let p : ℕ → Bool := fun j => decide (0 < j ∧ (σ : X d l → X d l)^[j] x = x)
  let L : List ℕ := (List.range (V d l + 1)).filter p
  have hne : L ≠ [] := by
    obtain ⟨j, hj0, hjV, hjeq⟩ := exists_pos_iterate_eq d l σ x
    intro hempty
    have hmem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [p, hj0, hjeq]⟩
    rw [hempty] at hmem
    exact List.not_mem_nil hmem
  cases hL : L with
  | nil => exact (hne hL).elim
  | cons a tl =>
    have hlen : len d l σ x = a := by
      change L.headD 0 = a
      rw [hL]; rfl
    have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    have ha_filt := List.mem_filter.mp ha_mem
    have ha_lt : a < V d l + 1 := List.mem_range.mp ha_filt.1
    have ha_prop : 0 < a ∧ (σ : X d l → X d l)^[a] x = x := by simpa [p] using ha_filt.2
    refine ⟨by omega, by omega, by rw [hlen]; exact ha_prop.2, fun j hj0 hjlt hjeq => ?_⟩
    have hj_mem : j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [p, hj0, hjeq]⟩
    have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_range (n := V d l + 1)).filter p
    rw [hL] at hsorted hj_mem
    rcases List.mem_cons.mp hj_mem with rfl | htl
    · omega
    · have := (List.pairwise_cons.mp hsorted).1 j htl
      omega

lemma len_eq_cycleSet_card (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    len d l σ x = (cycleSet d l σ x).card := by
  classical
  obtain ⟨hpos, hleV, hret, hmin⟩ := len_spec d l σ x
  let k := len d l σ x
  have hmod (m : ℕ) : (σ : X d l → X d l)^[m] x = (σ : X d l → X d l)^[m % k] x := by
    have hmul (q : ℕ) : (σ : X d l → X d l)^[k * q] x = x := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hret, ih]
    conv_lhs => rw [← Nat.div_add_mod m k, Nat.add_comm]
    rw [Function.iterate_add_apply, hmul]
  have himg : cycleSet d l σ x = (Finset.range k).image (fun j => (σ : X d l → X d l)^[j] x) := by
    ext y
    simp only [cycleSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m, _, rfl⟩
      exact ⟨m % k, Nat.mod_lt m hpos, (hmod m).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
  rw [himg, Finset.card_image_of_injOn]
  · simp [k]
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    change (σ : X d l → X d l)^[a] x = (σ : X d l → X d l)^[b] x at hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (by omega)
    have h1 : (σ : X d l → X d l)^[a] ((σ : X d l → X d l)^[b - a] x) =
        (σ : X d l → X d l)^[a] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hab.symm]
    exact hmin (b - a) (by omega) (by omega) (σ.injective.iterate a h1)

lemma mem_cycleSet_iff_iterate (d l : ℕ) (σ : Equiv.Perm (X d l)) (x y : X d l) :
    y ∈ cycleSet d l σ x ↔ ∃ k : ℕ, (σ : X d l → X d l)^[k] x = y := by
  classical
  obtain ⟨hpos, hleV, hret, _⟩ := len_spec d l σ x
  constructor
  · intro hy
    simp only [cycleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨k, _, rfl⟩ := hy
    exact ⟨k, rfl⟩
  · rintro ⟨m, rfl⟩
    have hmul (q : ℕ) : (σ : X d l → X d l)^[len d l σ x * q] x = x := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hret, ih]
    simp only [cycleSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨m % len d l σ x, by have := Nat.mod_lt m hpos; omega, ?_⟩
    conv_rhs => rw [← Nat.div_add_mod m (len d l σ x), Nat.add_comm]
    rw [Function.iterate_add_apply, hmul]

lemma cycleSet_conj (d l : ℕ) (σ τ : Equiv.Perm (X d l)) (x : X d l) :
    cycleSet d l (τ * σ * τ⁻¹) (τ x) = (cycleSet d l σ x).image τ := by
  ext y
  rw [Finset.mem_image, mem_cycleSet_iff_iterate]
  have hiter (k : ℕ) (z : X d l) : ((τ * σ * τ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[k] (τ z) =
      τ ((σ : X d l → X d l)^[k] z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(σ : X d l → X d l)^[k] x, (mem_cycleSet_iff_iterate d l σ x _).mpr ⟨k, rfl⟩, ?_⟩
    rwa [hiter] at hk
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_cycleSet_iff_iterate d l σ x z).mp hz
    exact ⟨k, hiter k x⟩

/-- Soft-pin Bernoulli product weight on `X d l → Bool`. -/
def pinMass (d l : ℕ) (q : ℝ) (ω : X d l → Bool) : ℝ :=
  ∏ x : X d l, if ω x then q else 1 - q

/-- Vertices whose `σ`-cycle avoids all soft pins (`ω y = false` on the cycle). -/
noncomputable def avoidSet (d l : ℕ) (σ : Equiv.Perm (X d l)) (ω : X d l → Bool) : Finset (X d l) :=
  by classical exact Finset.univ.filter fun x => ∀ y ∈ cycleSet d l σ x, ω y = false

lemma pinMass_nonneg {d l : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : X d l → Bool) :
    0 ≤ pinMass d l q ω :=
  Finset.prod_nonneg fun x _ => by cases ω x <;> simp <;> linarith

lemma sum_pinMass (d l : ℕ) (q : ℝ) : (∑ ω : X d l → Bool, pinMass d l q ω) = 1 := by
  unfold pinMass
  rw [← Fintype.prod_sum (fun (_ : X d l) (b : Bool) => if b then q else 1 - q)]
  simp

lemma sum_pinMass_avoid_eq_pow (d l : ℕ) (σ : Equiv.Perm (X d l)) (q : ℝ) (x : X d l) :
    (∑ ω : X d l → Bool, if x ∈ avoidSet d l σ ω then pinMass d l q ω else 0) =
      (1 - q) ^ (len d l σ x) := by
  classical
  let C := cycleSet d l σ x
  let g : X d l → Bool → ℝ := fun y b =>
    if y ∈ C then (if b = false then 1 - q else 0) else (if b then q else 1 - q)
  have hpt (ω : X d l → Bool) :
      (if x ∈ avoidSet d l σ ω then pinMass d l q ω else 0) = ∏ y : X d l, g y (ω y) := by
    by_cases hx : x ∈ avoidSet d l σ ω
    · simp only [hx, ↓reduceIte]
      have hC : ∀ y ∈ C, ω y = false := by
        simpa [avoidSet, C] using hx
      refine Finset.prod_congr rfl fun y _ => ?_
      by_cases hy : y ∈ C
      · simp [g, hy, hC y hy]
      · simp [g, hy]
    · simp only [hx, ↓reduceIte]
      have hne : ∃ y ∈ C, ω y ≠ false := by
        simpa [avoidSet, C] using hx
      obtain ⟨y, hy, hyne⟩ := hne
      exact (Finset.prod_eq_zero (Finset.mem_univ y) (by simp [g, hy, hyne])).symm
  simp_rw [hpt]
  rw [← Fintype.prod_sum g, len_eq_cycleSet_card]
  have hfac (y : X d l) : (∑ b : Bool, g y b) = if y ∈ C then 1 - q else 1 := by
    by_cases hy : y ∈ C <;> simp [g, hy]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have hflt : Finset.univ.filter (fun y : X d l => y ∈ C) = C := by ext y; simp
  rw [hflt]

/-- Bernoulli + Jensen reduction from volume-scale dust moments to soft-pin multipoint avoidance. -/
lemma dust_moment_le_pin_avg {d l m : ℕ} {β k : ℝ} (_hm : 1 ≤ m) (hβ : 0 ≤ β) (hk : 0 < k)
    (hq_half : k / (V d l : ℝ) ≤ 1 / 2) :
    let q : ℝ := k / (V d l : ℝ)
    avg d l β (fun σ => ((∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)) ^ m) ≤
      (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) *
        ∑ t : Fin m → X d l, avg d l β (fun σ =>
          ∑ ω : X d l → Bool, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0) := by
  classical
  intro q
  have hVpos : (0 : ℝ) < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by linarith
  have hpt (σ : Equiv.Perm (X d l)) :
      ((∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)) ^ m ≤
        (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) *
          ∑ t : Fin m → X d l, ∑ ω : X d l → Bool,
            if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0 := by
    have hbern (x : X d l) :
        (if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) ≤
          2 * (1 - q) ^ (len d l σ x) := by
      split_ifs with hcond
      · have h1 : (len d l σ x : ℝ) * q ≤ 1 / 2 := by
          dsimp only [q]
          rw [mul_div_assoc', div_le_iff₀ hVpos]; linarith
        have h2 : 1 - (len d l σ x : ℝ) * q ≤ (1 - q) ^ (len d l σ x) := by
          have := one_add_mul_le_pow (a := -q) (by linarith) (len d l σ x)
          rw [show (1 : ℝ) + -q = 1 - q by ring] at this
          linarith
        linarith
      · positivity
    have hsum1 : (∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ) ≤
        2 * (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ))) := by
      have hA : (∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) ≤
          2 * ∑ x : X d l, (1 - q) ^ (len d l σ x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => hbern x
      have hB : (∑ x : X d l, (1 - q) ^ (len d l σ x)) =
          ∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card : ℝ) := by
        simp_rw [← sum_pinMass_avoid_eq_pow d l σ q]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        have hflt : Finset.univ.filter (fun x : X d l => x ∈ avoidSet d l σ ω) = avoidSet d l σ ω := by
          ext x; simp
        rw [hflt]
      calc (∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)
          ≤ (2 * ∑ x : X d l, (1 - q) ^ (len d l σ x)) / (V d l : ℝ) := div_le_div_of_nonneg_right hA hVpos.le
        _ = 2 * ((∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card : ℝ)) / (V d l : ℝ)) := by
            rw [hB]; ring
        _ = 2 * (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ))) := by
            rw [Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun ω _ => by ring
    have hjensen : (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ))) ^ m ≤
        ∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ)) ^ m := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ m) := convexOn_pow m
      simpa only [smul_eq_mul] using
        hconv.map_sum_le (t := Finset.univ) (w := pinMass d l q)
          (p := fun ω => ((avoidSet d l σ ω).card : ℝ) / (V d l : ℝ))
          (fun ω _ => pinMass_nonneg hq0 hq1 ω) (sum_pinMass d l q)
          (fun ω _ => div_nonneg (Nat.cast_nonneg _) hVpos.le)
    have hexpand : (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ)) ^ m) =
        (1 / (V d l : ℝ) ^ m) * ∑ t : Fin m → X d l, ∑ ω : X d l → Bool,
          if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hcard_pow : ((avoidSet d l σ ω).card : ℝ) ^ m =
          ∑ t : Fin m → X d l, if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hflt : (Finset.univ.filter (fun t : Fin m → X d l => ∀ i, t i ∈ avoidSet d l σ ω)).card =
            (avoidSet d l σ ω).card ^ m := by
          let e : {t : Fin m → X d l // ∀ i, t i ∈ avoidSet d l σ ω} ≃ (Fin m → avoidSet d l σ ω) :=
            Equiv.subtypePiEquivPi
          have h1 : (Finset.univ.filter (fun t : Fin m → X d l => ∀ i, t i ∈ avoidSet d l σ ω)).card =
              Fintype.card {t : Fin m → X d l // ∀ i, t i ∈ avoidSet d l σ ω} := by
            rw [Fintype.card_subtype]
          rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        exact_mod_cast hflt.symm
      rw [div_pow, show pinMass d l q ω * ((avoidSet d l σ ω).card ^ m / (V d l : ℝ) ^ m) =
        (1 / (V d l : ℝ) ^ m) * (pinMass d l q ω * ((avoidSet d l σ ω).card : ℝ) ^ m) by ring,
        hcard_pow, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    have hnn : 0 ≤ (∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ) := by
      refine div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) hVpos.le
    calc ((∑ x : X d l, if 2 * k * (len d l σ x : ℝ) ≤ (V d l : ℝ) then (1 : ℝ) else 0) / (V d l : ℝ)) ^ m
        ≤ (2 * (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ)))) ^ m :=
          pow_le_pow_left₀ hnn hsum1 m
      _ = (2 : ℝ) ^ m * (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ))) ^ m := by
          rw [mul_pow]
      _ ≤ (2 : ℝ) ^ m * (∑ ω : X d l → Bool, pinMass d l q ω * ((avoidSet d l σ ω).card / (V d l : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = (2 : ℝ) ^ m * (1 / (V d l : ℝ) ^ m) *
            ∑ t : Fin m → X d l, ∑ ω : X d l → Bool,
              if ∀ i : Fin m, t i ∈ avoidSet d l σ ω then pinMass d l q ω else 0 := by
          rw [hexpand]; ring
  refine (avg_mono hβ hpt).trans_eq ?_
  rw [avg_const_mul, avg_sum]

end TothSubDust
