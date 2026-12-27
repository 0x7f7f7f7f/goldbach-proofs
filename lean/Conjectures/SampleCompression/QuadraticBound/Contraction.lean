import Conjectures.SampleCompression.QuadraticBound.Score
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Contraction

open Finset Real SampleCompression.Score
open scoped Classical

variable {I J U V H X : Type*}

section Averaging

variable [Fintype U] [Fintype V]

def avg (p : Law U) (f : U → ℝ) : ℝ := ∑ u, p.prob u * f u

@[simp] theorem avg_const (p : Law U) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_add (p : Law U) (f g : U → ℝ) :
    avg p (fun u => f u + g u) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (p : Law U) (f g : U → ℝ) :
    avg p (fun u => f u - g u) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (p : Law U) (c : ℝ) (f : U → ℝ) :
    avg p (fun u => c * f u) = c * avg p f := by
  simp only [avg, mul_sum, mul_left_comm]

theorem avg_sum (p : Law U) (f : U → V → ℝ) :
    avg p (fun u => ∑ v, f u v) = ∑ v, avg p (fun u => f u v) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_comm (p : Law U) (q : Law V) (f : U → V → ℝ) :
    avg p (fun u => avg q (f u)) = avg q (fun v => avg p (fun u => f u v)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem avg_le_avg (p : Law U) {f g : U → ℝ} (h : ∀ u, f u ≤ g u) :
    avg p f ≤ avg p g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.nonneg u)

theorem avg_le (p : Law U) {f : U → ℝ} {b : ℝ} (h : ∀ u, f u ≤ b) : avg p f ≤ b :=
  (avg_le_avg p (g := fun _ => b) h).trans_eq (avg_const p b)

theorem le_avg (p : Law U) {f : U → ℝ} {b : ℝ} (h : ∀ u, b ≤ f u) : b ≤ avg p f :=
  (avg_const p b).symm.le.trans (avg_le_avg p (f := fun _ => b) h)

theorem exists_ge_avg (p : Law U) (f : U → ℝ) :
    ∃ u, 0 < p.prob u ∧ avg p f ≤ f u := by
  by_contra! h
  have hn : (∑ u, p.prob u) ≠ 0 := by rw [p.total]; exact one_ne_zero
  obtain ⟨u, hu, hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hp' := (p.nonneg u).lt_of_ne hp.symm
  have hlt : avg p f < avg p (fun _ => avg p f) := by
    refine sum_lt_sum ?_ ⟨u, hu, mul_lt_mul_of_pos_left (h u hp') hp'⟩
    intro v _
    rcases (p.nonneg v).eq_or_lt with hz | hv
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (h v hv).le hv.le
  simp at hlt

end Averaging

section SignMoments

private theorem diff_le {z : ℝ} (hz : 0 ≤ z) :
    exp z - exp (-z) ≤ z * (exp z + exp (-z)) := by
  let f := fun x : ℝ => x * (exp x + exp (-x)) - (exp x - exp (-x))
  have hf : ∀ x, HasDerivAt f (x * (exp x - exp (-x))) x := by
    intro x
    have hp := Real.hasDerivAt_exp x
    have hn := (hasDerivAt_id' x).neg.exp
    convert ((hasDerivAt_id' x).mul (hp.add hn)).sub (hp.sub hn) using 1
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  have mon : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    exact mul_nonneg hx' (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
  have h := mon (Set.self_mem_Ici) (Set.mem_Ici.mpr hz) hz
  simpa [f, sub_nonneg] using h

theorem sign_mgf {z : ℝ} (hz : 0 ≤ z) :
    (exp z + exp (-z)) / 2 ≤ exp (z ^ 2 / 2) := by
  let f := fun x : ℝ => (exp x + exp (-x)) * exp (-(x ^ 2 / 2))
  have hf : ∀ x, HasDerivAt f
      ((exp x - exp (-x) - x * (exp x + exp (-x))) * exp (-(x ^ 2 / 2))) x := by
    intro x
    have hp := Real.hasDerivAt_exp x
    have hn := (hasDerivAt_id' x).neg.exp
    have he := (((hasDerivAt_id' x).pow 2).div_const 2).neg.exp
    convert (hp.add hn).mul he using 1
    simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
  have mon : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) ?_
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (diff_le hx')) (exp_pos _).le
  have h := mon Set.self_mem_Ici (Set.mem_Ici.mpr hz) hz
  have h' : (exp z + exp (-z)) / exp (z ^ 2 / 2) ≤ 2 := by
    simpa [f, div_eq_mul_inv, ← Real.exp_neg, one_add_one_eq_two] using h
  linarith only [(div_le_iff₀ (exp_pos _)).mp h']

def coin : Law Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  total := by rw [Fintype.sum_bool]; norm_num

variable [Fintype J] [DecidableEq J]

theorem iid_coin_eq_fair : iid J coin = fair J := by
  have he : (iid J coin).prob = (fair J).prob := by
    funext s
    simp [iid, coin, prod_const, fair]
  generalize iid J coin = a at *
  generalize fair J = b at *
  cases a
  cases b
  congr

def bitScore (s o : Bool) : ℝ := if o then (if s then 1 else -1) else 0

def wordScore (s o : J → Bool) : ℝ := ∑ j, bitScore (s j) (o j)

omit [DecidableEq J] in
theorem word_range (s o : J → Bool) :
    -(Fintype.card J : ℝ) ≤ wordScore s o ∧ wordScore s o ≤ Fintype.card J := by
  have h₁ : (∑ _ : J, (-1 : ℝ)) ≤ wordScore s o := by
    refine sum_le_sum fun j _ => ?_
    cases o j <;> cases s j <;> norm_num [bitScore]
  have h₂ : wordScore s o ≤ ∑ _ : J, (1 : ℝ) := by
    refine sum_le_sum fun j _ => ?_
    cases o j <;> cases s j <;> norm_num [bitScore]
  simpa using And.intro h₁ h₂

private theorem one_bit {θ : ℝ} (ht : 0 ≤ θ) (o : Bool) :
    (∑ s, coin.prob s * exp (θ * bitScore s o)) ≤ exp (θ ^ 2 / 2) := by
  rw [Fintype.sum_bool]
  cases o
  · simp only [bitScore, Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero, coin]
    linarith only [Real.add_one_le_exp (θ ^ 2 / 2), sq_nonneg θ]
  · simp only [bitScore, Bool.false_eq_true, ↓reduceIte, coin, mul_one, mul_neg]
    linarith only [sign_mgf ht]

def wordExp (θ : ℝ) (o s : J → Bool) : ℝ := exp (θ * wordScore s o)

theorem word_mgf {θ : ℝ} (ht : 0 ≤ θ) (o : J → Bool) :
    avg (fair J) (wordExp θ o) ≤ exp (θ ^ 2 * Fintype.card J / 2) := by
  rw [← iid_coin_eq_fair]
  let F (j : J) (b : Bool) := coin.prob b * exp (θ * bitScore b (o j))
  calc
    _ = ∑ s : J → Bool, ∏ j, F j (s j) := by
      unfold avg
      refine sum_congr rfl fun s _ => ?_
      simp only [iid, wordExp, wordScore, mul_sum, exp_sum, F, prod_mul_distrib]
    _ = ∏ j, ∑ b, F j b := (Fintype.prod_sum F).symm
    _ ≤ ∏ _ : J, exp (θ ^ 2 / 2) := by
      refine prod_le_prod₀ (fun j _ => sum_nonneg fun b _ =>
        mul_nonneg (coin.nonneg b) (exp_pos _).le) (fun j _ => one_bit ht (o j))
    _ = _ := by
      rw [prod_const, card_univ, ← exp_nat_mul]
      congr 1
      ring

end SignMoments

section Variance

variable [Fintype U]

def variance (p : Law U) (f : U → ℝ) :=
  avg p (fun u => (f u - avg p f) ^ 2)

theorem variance_eq (p : Law U) (f : U → ℝ) :
    variance p f = avg p (fun u => f u ^ 2) - (avg p f) ^ 2 := by
  have expr : ∀ u, (f u - avg p f) ^ 2 =
      f u ^ 2 - (2 * avg p f) * f u + avg p f ^ 2 := fun _ => by ring
  simp only [variance, expr, avg_add, avg_sub, avg_mul, avg_const]
  ring

theorem variance_nonneg (p : Law U) (f : U → ℝ) : 0 ≤ variance p f :=
  le_avg p fun _ => sq_nonneg _

theorem avg_sq (p : Law U) (f : U → ℝ) :
    avg p f ^ 2 ≤ avg p (fun u => f u ^ 2) :=
  sub_nonneg.mp ((variance_eq p f) ▸ variance_nonneg p f)

theorem variance_unit (p : Law U) (f : U → ℝ) (h : ∀ u, f u ∈ Set.Icc (0 : ℝ) 1) :
    variance p f ≤ avg p f * (1 - avg p f) := by
  rw [variance_eq]
  have hle : avg p (fun u => f u ^ 2) ≤ avg p f := by
    refine avg_le_avg _ fun u => ?_
    rw [pow_two]
    exact mul_le_of_le_one_right (h u).1 (h u).2
  linarith only [hle]

theorem spread_eq (p : Law U) (f : U → ℝ) :
    avg p (fun u => f u * (1 - f u)) = avg p f * (1 - avg p f) - variance p f := by
  have e : ∀ u, f u * (1 - f u) = f u - f u ^ 2 := fun _ => by ring
  simp only [e, avg_sub, variance_eq]
  ring

private theorem half_pair (p : Law U) (f g : U → ℝ)
    (h : avg p (fun u => f u * g u) = avg p f * avg p g) :
    avg p (fun u => ((f u - avg p f + (g u - avg p g)) / 2) ^ 2) =
      (variance p f + variance p g) / 4 := by
  have expr : ∀ u, ((f u - avg p f + (g u - avg p g)) / 2) ^ 2 =
      (1 / 4) * ((f u - avg p f) ^ 2 + (g u - avg p g) ^ 2 +
        2 * (f u * g u - avg p g * f u - avg p f * g u + avg p f * avg p g)) :=
    fun _ => by ring
  simp only [expr, avg_mul, avg_add, avg_sub, avg_const, h, variance]
  ring

end Variance

section Masks

variable [Fintype I] [DecidableEq I] [Fintype U]

def flip (b : I → Bool) (i : I) : Bool := !b i

theorem fair_flip (f : (I → Bool) → ℝ) :
    avg (fair I) (fun b => f (flip b)) = avg (fair I) f := by
  let e : (I → Bool) ≃ (I → Bool) :=
    ⟨flip, flip, fun b => by funext i; simp [flip], fun b => by funext i; simp [flip]⟩
  exact e.sum_comp (fun b => (fair I).prob b * f b)

def maskMean (f : (I → Bool) → U → ℝ) (u : U) := avg (fair I) (fun b => f b u)

theorem avg_maskMean (p : Law U) (f : (I → Bool) → U → ℝ) :
    avg p (maskMean f) = avg (fair I) (fun b => avg p (f b)) :=
  (avg_comm (fair I) p f).symm

theorem mask_variance (p : Law U) (f : (I → Bool) → U → ℝ)
    (h : ∀ b, avg p (fun u => f b u * f (flip b) u) =
      avg p (f b) * avg p (f (flip b))) :
    variance p (maskMean f) ≤ (1 / 2) * avg (fair I) (fun b => variance p (f b)) := by
  let d := fun b u => f b u - avg p (f b)
  let e := fun b u => (d b u + d (flip b) u) / 2
  have he : ∀ u, avg (fair I) (fun b => e b u) = maskMean f u - avg p (maskMean f) := by
    intro u
    have hl : ∀ b, e b u = (1 / 2) * (d b u + d (flip b) u) := fun _ => by
      unfold e
      ring
    simp only [hl, avg_mul, avg_add]
    rw [fair_flip (fun b => d b u), avg_maskMean]
    dsimp only [d, maskMean]
    rw [avg_sub]
    ring
  calc
    _ ≤ avg p (fun u => avg (fair I) (fun b => e b u ^ 2)) := by
      refine avg_le_avg _ fun u => ?_
      rw [← he]
      exact avg_sq _ (fun b => e b u)
    _ = avg (fair I) (fun b => avg p (fun u => e b u ^ 2)) := avg_comm _ _ _
    _ = avg (fair I) (fun b => (1 / 4) *
          (variance p (f b) + variance p (f (flip b)))) := by
      have hh : ∀ b, avg p (fun u => e b u ^ 2) =
          (1 / 4) * (variance p (f b) + variance p (f (flip b))) := by
        intro b
        exact (half_pair p _ _ (h b)).trans (by ring)
      simp only [hh]
    _ = _ := by
      rw [avg_mul, avg_add, fair_flip (fun b => variance p (f b))]
      ring

theorem mask_spread (p : Law U) (f : (I → Bool) → U → ℝ)
    (hf : ∀ b u, f b u ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ b, avg p (fun u => f b u * f (flip b) u) =
      avg p (f b) * avg p (f (flip b))) :
    avg p (maskMean f) * (1 - avg p (maskMean f)) / 2 ≤
      avg p (fun u => maskMean f u * (1 - maskMean f u)) := by
  have hv := mask_variance p f h
  have hle := avg_le_avg (fair I) (fun b => variance_unit p (f b) (hf b))
  rw [spread_eq _ (fun b => avg p (f b)), ← avg_maskMean] at hle
  rw [spread_eq]
  linarith only [hv, hle, variance_nonneg (fair I) (fun b => avg p (f b))]

end Masks

section Product

variable [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

def productLaw (p : ∀ i, Law (A i)) : Law (∀ i, A i) where
  prob a := ∏ i, (p i).prob (a i)
  nonneg a := prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i x => (p i).prob x)]
    simp only [Law.total, prod_const_one]

def splice (b : I → Bool) (u v : ∀ i, A i) (i : I) : A i := if b i then u i else v i

def exchange (b : I → Bool) : ((∀ i, A i) × (∀ i, A i)) ≃ ((∀ i, A i) × (∀ i, A i)) where
  toFun w := (splice b w.1 w.2, splice b w.2 w.1)
  invFun w := (splice b w.1 w.2, splice b w.2 w.1)
  left_inv w := by
    apply Prod.ext <;> funext i <;> cases he : b i <;> simp [splice, he]
  right_inv w := by
    apply Prod.ext <;> funext i <;> cases he : b i <;> simp [splice, he]

theorem splice_prob (p : ∀ i, Law (A i)) (b : I → Bool) (u v : ∀ i, A i) :
    (productLaw p).prob (splice b u v) * (productLaw p).prob (splice b v u) =
      (productLaw p).prob u * (productLaw p).prob v := by
  simp only [productLaw, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases he : b i <;> simp [splice, he, mul_comm]

theorem independent_masks (p : ∀ i, Law (A i)) (b : I → Bool)
    (f g : (∀ i, A i) → ℝ)
    (hf : ∀ u v, (∀ i, b i = true → u i = v i) → f u = f v)
    (hg : ∀ u v, (∀ i, (flip b) i = true → u i = v i) → g u = g v) :
    avg (productLaw p) (fun u => f u * g u) =
      avg (productLaw p) f * avg (productLaw p) g := by
  let P := productLaw p
  let F := fun w : (∀ i, A i) × (∀ i, A i) =>
    P.prob w.1 * P.prob w.2 * (f w.1 * g w.1)
  calc
    _ = ∑ w, F w := by
      rw [Fintype.sum_prod_type]
      unfold avg
      refine sum_congr rfl fun u _ => ?_
      have h : ∀ v, F (u, v) = P.prob v * (P.prob u * (f u * g u)) := fun v => by
        unfold F
        ring
      simp only [h, ← sum_mul, P.total, one_mul]
      rfl
    _ = ∑ w, F (exchange b w) := (Equiv.sum_comp (exchange b) F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, avg, avg, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      have hfu := hf (splice b u v) u (fun i hi => by simp [splice, hi])
      have hgv := hg (splice b u v) v (fun i hi => by
        have hi' : b i = false := by simpa [flip] using hi
        simp [splice, hi'])
      dsimp only [F, P, exchange, Equiv.coe_fn_mk]
      rw [splice_prob, hfu, hgv]
      ring

def RespectsMask (f : (I → Bool) → (∀ i, A i) → ℝ) : Prop :=
  ∀ b u v, (∀ i, b i = true → u i = v i) → f b u = f b v

theorem product_variance (p : ∀ i, Law (A i)) (f : (I → Bool) → (∀ i, A i) → ℝ)
    (hdep : RespectsMask f) :
    variance (productLaw p) (maskMean f) ≤
      (1 / 2) * avg (fair I) (fun b => variance (productLaw p) (f b)) :=
  mask_variance _ _ (fun b => independent_masks p b _ _ (hdep b) (hdep (flip b)))

theorem product_erasure (p : ∀ i, Law (A i)) (f : (I → Bool) → (∀ i, A i) → ℝ)
    (hdep : RespectsMask f) (hf : ∀ b u, f b u ∈ Set.Icc (0 : ℝ) 1) :
    let t := maskMean f
    let m := avg (productLaw p) t
    m * (1 - m) / 2 ≤ avg (productLaw p) (fun u => t u * (1 - t u)) :=
  mask_spread _ _ hf (fun b => independent_masks p b _ _ (hdep b) (hdep (flip b)))

end Product

section ErasedPrices

variable [Fintype I] [DecidableEq I] [Fintype V]
variable {A B : I → Type*} [∀ i, Fintype (A i)]

def erased (Y : ∀ i, A i → V → B i) (b : I → Bool) (u : ∀ i, A i) (v : V)
    (i : I) : Option (B i) :=
  if b i then some (Y i (u i) v) else none

def price (ν : Law V) (Y : ∀ i, A i → V → B i)
    (cost : V → (∀ i, Option (B i)) → ℝ) (b : I → Bool) (u : ∀ i, A i) : ℝ :=
  avg ν (fun v => cost v (erased Y b u v))

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem price_respects (ν : Law V) (Y : ∀ i, A i → V → B i)
    (cost : V → (∀ i, Option (B i)) → ℝ) : RespectsMask (price ν Y cost) := by
  intro b u w h
  have he : ∀ v, erased Y b u v = erased Y b w v := by
    intro v
    funext i
    cases hb : b i
    · simp [erased, hb]
    · simp [erased, hb, h i hb]
  simp only [price, he]

theorem erased_variance (p : ∀ i, Law (A i)) (ν : Law V) (Y : ∀ i, A i → V → B i)
    (cost : V → (∀ i, Option (B i)) → ℝ) :
    let t := maskMean (price ν Y cost)
    let m := avg (productLaw p) t
    variance (productLaw p) t ≤ (1 / 2) *
      (avg (fair I) (fun b => avg (productLaw p) (fun u =>
        avg ν (fun v => (cost v (erased Y b u v)) ^ 2))) - m ^ 2) := by
  let P := productLaw p
  let F := price ν Y cost
  refine (product_variance p F (price_respects ν Y cost)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have aux : ∀ b, avg P (fun u => F b u ^ 2) ≤
      avg P (fun u => avg ν (fun v => (cost v (erased Y b u v)) ^ 2)) :=
    fun b => avg_le_avg P (fun u => avg_sq ν (fun v => cost v (erased Y b u v)))
  simp only [variance_eq, avg_sub, avg_maskMean]
  exact sub_le_sub (avg_le_avg _ aux) (avg_sq _ (fun b => avg P (F b)))

theorem erased_price (p : ∀ i, Law (A i)) (ν : Law V) (Y : ∀ i, A i → V → B i)
    (cost : V → (∀ i, Option (B i)) → ℝ)
    (hc : ∀ v y, cost v y ∈ Set.Icc (0 : ℝ) 1) :
    let t := maskMean (price ν Y cost)
    let m := avg (productLaw p) t
    m * (1 - m) / 2 ≤ avg (productLaw p) (fun u => t u * (1 - t u)) := by
  refine product_erasure p _ (price_respects ν Y cost) ?_
  intro b u
  exact ⟨le_avg ν (fun v => (hc v (erased Y b u v)).1),
    avg_le ν (fun v => (hc v (erased Y b u v)).2)⟩

end ErasedPrices

section Reweight

variable [Fintype V]

def Retains (ν β : Law V) (ρ δ : ℝ) : Prop :=
  ∃ loss : V → ℝ, (∀ v, 0 ≤ loss v) ∧ (∑ v, loss v) ≤ δ ∧
    ∀ v, ρ * (β.prob v - loss v) ≤ ν.prob v

theorem retained_average {ν β : Law V} {ρ δ : ℝ} (hr : 0 ≤ ρ)
    (h : Retains ν β ρ δ) (f : V → ℝ) (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1) :
    ρ * (avg β f - δ) ≤ avg ν f ∧ ρ * (1 - avg β f - δ) ≤ 1 - avg ν f := by
  obtain ⟨loss, hnn, hδ, hdom⟩ := h
  have hl : ∀ g : V → ℝ, (∀ v, g v ∈ Set.Icc (0 : ℝ) 1) →
      ρ * (avg β g - δ) ≤ avg ν g := by
    intro g hg
    have h₁ := sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_right (hdom v) (hg v).1
    simp only [mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib] at h₁
    have h₂ := sum_le_sum (s := univ) fun v _ =>
      mul_le_of_le_one_right (hnn v) (hg v).2
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (h₂.trans hδ) _) hr).trans h₁
  refine ⟨hl f hf, ?_⟩
  have h₂ := hl (fun v => 1 - f v) (fun v => ⟨sub_nonneg.mpr (hf v).2,
    sub_le_self _ (hf v).1⟩)
  simpa only [avg_sub, avg_const] using h₂

variable [Fintype I] [DecidableEq I]
variable {A B : I → Type*} [∀ i, Fintype (A i)]

theorem retained_price (p : ∀ i, Law (A i)) {ν β : Law V} {ρ δ γ : ℝ}
    (hr : 0 ≤ ρ) (h : Retains ν β ρ δ) (Y : ∀ i, A i → V → B i)
    (cost : V → (∀ i, Option (B i)) → ℝ)
    (hc : ∀ v y, cost v y ∈ Set.Icc (0 : ℝ) 1)
    (hm : avg (productLaw p) (maskMean (price β Y cost)) ∈ Set.Icc (δ + γ) (1 - δ - γ)) :
    let t := maskMean (price ν Y cost)
    ρ * γ / 4 ≤ avg (productLaw p) (fun u => t u * (1 - t u)) := by
  let P := productLaw p
  let m := avg P (maskMean (price ν Y cost))
  let n := avg P (maskMean (price β Y cost))
  have hcmp : ∀ u b, ρ * (price β Y cost b u - δ) ≤ price ν Y cost b u ∧
      ρ * (1 - price β Y cost b u - δ) ≤ 1 - price ν Y cost b u :=
    fun u b => retained_average hr h (fun v => cost v (erased Y b u v)) (fun v => hc v _)
  have h₁ : ρ * (n - δ) ≤ m := by
    have hi := avg_le_avg P fun u => avg_le_avg (fair I) fun b => (hcmp u b).1
    simp only [avg_mul, avg_sub, avg_const] at hi
    exact hi
  have h₂ : ρ * (1 - n - δ) ≤ 1 - m := by
    have hi := avg_le_avg P fun u => avg_le_avg (fair I) fun b => (hcmp u b).2
    simp only [avg_mul, avg_sub, avg_const] at hi
    exact hi
  have h₃ : ρ * γ ≤ m :=
    (mul_le_mul_of_nonneg_left (show γ ≤ n - δ by
      unfold n P
      linarith only [hm.1]) hr).trans h₁
  have h₄ : ρ * γ ≤ 1 - m :=
    (mul_le_mul_of_nonneg_left (show γ ≤ 1 - n - δ by
      unfold n P
      linarith only [hm.2]) hr).trans h₂
  have hnn : 0 ≤ m := le_avg P fun u => le_avg (fair I) fun b =>
    le_avg ν fun v => (hc v (erased Y b u v)).1
  have hle : m ≤ 1 := avg_le P fun u => avg_le (fair I) fun b =>
    avg_le ν fun v => (hc v (erased Y b u v)).2
  have h₅ : ρ * γ ≤ m * (1 - m) * 2 := by
    linarith only [mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hle),
      mul_le_mul_of_nonneg_right h₄ hnn]
  exact (show ρ * γ / 4 ≤ m * (1 - m) / 2 by linarith only [h₅]).trans
    (erased_price p ν Y cost hc)

theorem good_overlap [Fintype U] (q : Law U) (good : Finset U) (s : U → ℝ)
    (p : ∀ i, Law (A i)) (ν : U → Law V) (β : Law V) (ρ δ γ s₀ : ℝ)
    (hr : 0 ≤ ρ) (hg : 0 ≤ γ) (hs : ∀ u, 0 ≤ s u)
    (hgood : ∀ u ∈ good, s₀ ≤ s u ∧ Retains (ν u) β ρ δ)
    (Y : ∀ i, A i → V → B i) (cost : V → (∀ i, Option (B i)) → ℝ)
    (hc : ∀ v y, cost v y ∈ Set.Icc (0 : ℝ) 1)
    (hm : avg (productLaw p) (maskMean (price β Y cost)) ∈ Set.Icc (δ + γ) (1 - δ - γ)) :
    let t := fun u => maskMean (price (ν u) Y cost)
    (∑ u ∈ good, q.prob u) * (s₀ * (ρ * γ / 4)) ≤
      avg q (fun u => s u * avg (productLaw p) (fun a => t u a * (1 - t u a))) := by
  intro t
  let H := fun u => avg (productLaw p) (fun a => t u a * (1 - t u a))
  have hnn : ∀ u, 0 ≤ H u := by
    intro u
    refine le_avg (productLaw p) fun a => mul_nonneg ?_ (sub_nonneg.mpr ?_)
    · exact le_avg (fair I) fun b => le_avg (ν u) fun v => (hc v (erased Y b a v)).1
    · exact avg_le (fair I) fun b => avg_le (ν u) fun v => (hc v (erased Y b a v)).2
  rw [sum_mul]
  calc
    _ ≤ ∑ u ∈ good, q.prob u * (s u * H u) := by
      refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (q.nonneg u)
      obtain ⟨hs₀, hν⟩ := hgood u hu
      exact mul_le_mul hs₀ (retained_price p hr hν Y cost hc hm) (by positivity) (hs u)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ good) (fun u _ _ =>
      mul_nonneg (q.nonneg u) (mul_nonneg (hs u) (hnn u)))

end Reweight

section SecondMoments

variable [Fintype I] [DecidableEq I] [Fintype U]

theorem iid_pair (p : Law U) (i j : I) (hij : i ≠ j) (f g : U → ℝ) :
    avg (iid I p) (fun s => f (s i) * g (s j)) = avg p f * avg p g := by
  have h := independent_masks (A := fun _ : I => U) (fun _ => p)
    (fun k => decide (i = k)) (fun s => f (s i)) (fun s => g (s j))
    (fun _ _ he => congrArg f (he i (by simp)))
    (fun _ _ he => congrArg g (he j (by simp [flip, hij])))
  refine h.trans ?_
  change avg (iid I p) (fun s => f (s i)) * avg (iid I p) (fun s => g (s j)) = _
  exact congrArg₂ (· * ·) (iid_single p i f) (iid_single p j g)

theorem iid_variance (p : Law U) (w : I → ℝ) (f : U → ℝ) (hf : avg p f = 0) :
    avg (iid I p) (fun s => (∑ i, w i * f (s i)) ^ 2) =
      ∑ i, w i ^ 2 * avg p (fun x => f x ^ 2) := by
  simp only [pow_two, sum_mul_sum]
  rw [avg_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_sum, sum_eq_single i]
  · have h : ∀ s : I → U, w i * f (s i) * (w i * f (s i)) =
        w i * w i * (f (s i) * f (s i)) := fun s => by ring
    simp only [h, avg_mul]
    exact congrArg (w i * w i * ·) (iid_single p i (fun x => f x * f x))
  · intro j _ hj
    have h : ∀ s : I → U, w i * f (s i) * (w j * f (s j)) =
        w i * w j * (f (s i) * f (s j)) := fun s => by ring
    simp only [h, avg_mul, iid_pair p i j hj.symm f f, hf, mul_zero]
  · exact fun hi => (hi (mem_univ i)).elim

omit [DecidableEq I] in
theorem small_squares (p : Law (Option I)) {D : ℝ} (hd : 0 < D)
    (hsmall : ∀ i, p.prob (some i) ≤ 1 / D) :
    (∑ i, p.prob (some i) ^ 2) ≤ 1 / D := by
  have ht := p.total
  rw [Fintype.sum_option] at ht
  have h : (∑ i, p.prob (some i)) ≤ 1 := by linarith only [ht, p.nonneg none]
  calc
    _ ≤ ∑ i, p.prob (some i) * (1 / D) := by
      refine sum_le_sum fun i _ => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hsmall i) (p.nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) h

theorem centered_variance (p : Law U) (a : Law (Option I)) {D B : ℝ}
    (hd : 0 < D) (hsmall : ∀ i, a.prob (some i) ≤ 1 / D)
    (f : U → ℝ) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ B) :
    avg (iid I p) (fun s => (∑ i, a.prob (some i) * (f (s i) - avg p f)) ^ 2) ≤
      B ^ 2 / D := by
  let g := fun u => f u - avg p f
  have hg : avg p g = 0 := by simp only [g, avg_sub, avg_const, sub_self]
  have hsq : avg p (fun u => g u ^ 2) ≤ B ^ 2 := by
    rw [show avg p (fun u => g u ^ 2) = variance p f from rfl, variance_eq]
    apply le_trans (sub_le_self _ (sq_nonneg _))
    exact avg_le p (fun x => pow_le_pow_left₀ (hf x) (hb x) 2)
  rw [iid_variance p (fun i => a.prob (some i)) g hg, ← sum_mul]
  have hnn : 0 ≤ avg p (fun x => g x ^ 2) := le_avg p fun _ => sq_nonneg _
  have h := mul_le_mul (small_squares a hd hsmall) hsq hnn (by positivity)
  exact h.trans_eq (by ring)

end SecondMoments

section Partitions

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

def signedScore (s : I → J → Bool) (i : Option I) (o : J → Bool) : ℝ :=
  match i with
  | none => 0
  | some k => wordScore (s k) o

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem signed_range (s : I → J → Bool) (i : Option I) (o : J → Bool) :
    -(Fintype.card J : ℝ) ≤ signedScore s i o ∧ signedScore s i o ≤ Fintype.card J := by
  cases i with
  | none => simp [signedScore]
  | some j => exact word_range _ _

def deviation (a : Law (Option I)) (θ : ℝ) (s : I → J → Bool) (o : J → Bool) : ℝ :=
  ∑ i, a.prob (some i) * (wordExp θ o (s i) - avg (fair J) (wordExp θ o))

theorem deviation_sq (a : Law (Option I)) {D θ : ℝ} (hd : 0 < D)
    (hsmall : ∀ i, a.prob (some i) ≤ 1 / D) (ht : 0 ≤ θ) (o : J → Bool) :
    avg (iid I (fair J)) (fun s => deviation a θ s o ^ 2) ≤
      exp (θ * Fintype.card J) ^ 2 / D := by
  exact centered_variance _ _ hd hsmall (wordExp θ o) (fun _ => (exp_pos _).le)
    (fun v => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (word_range v o).2 ht))

omit [DecidableEq I] in
theorem partition_upper (a : Law (Option I)) (μ : Joint (Option I) X)
    (ha : ∀ i, prior μ i = a.prob i) {θ : ℝ} (ht : 0 ≤ θ)
    (s : I → J → Bool) (o : J → Bool) :
    partitionZ μ (signedScore s) θ o ≤
      exp (θ ^ 2 * Fintype.card J / 2) + deviation a θ s o := by
  let M := exp (θ ^ 2 * Fintype.card J / 2)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hm := word_mgf ht o
  have ha₀ := a.total
  rw [Fintype.sum_option] at ha₀
  have ha₁ : 0 ≤ ∑ i, a.prob (some i) := sum_nonneg fun _ _ => a.nonneg _
  have hmass : a.prob none + (∑ i, a.prob (some i)) * avg (fair J) (wordExp θ o) ≤ M := by
    have h1 := mul_le_mul_of_nonneg_left hM (a.nonneg none)
    have h2 := mul_le_mul_of_nonneg_left hm ha₁
    have h3 := congrArg (· * M) ha₀
    unfold M at *
    linarith only [h1, h2, h3]
  unfold partitionZ deviation
  rw [Fintype.sum_option]
  simp only [ha, signedScore, mul_zero, exp_zero, mul_one, mul_sub, sum_sub_distrib]
  rw [← sum_mul]
  unfold M wordExp at hmass
  unfold wordExp
  linarith only [hmass]

def penalty (a : Law (Option I)) (θ : ℝ) (s : I → J → Bool) : ℝ :=
  θ ^ 2 * Fintype.card J / 2 + (1 / 2) * (1 + ∑ o, deviation a θ s o ^ 2)

omit [DecidableEq I] in
theorem adaptive_partition (a : Law (Option I)) (μ : Joint (Option I) X)
    (ha : ∀ i, prior μ i = a.prob i) {θ : ℝ} (ht : 0 ≤ θ)
    (s : I → J → Bool) (o : J → Bool) :
    log (partitionZ μ (signedScore s) θ o) ≤ penalty a θ s := by
  let z := partitionZ μ (signedScore s) θ o
  let B := θ ^ 2 * Fintype.card J / 2
  let r := (1 / 2 : ℝ) * (1 + ∑ w, deviation a θ s w ^ 2)
  have hz : 0 < z := partitionZ_pos ..
  have hB : 1 ≤ exp B := Real.one_le_exp (by unfold B; positivity)
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : deviation a θ s o ≤ r := by
    have hsub : deviation a θ s o ^ 2 ≤ ∑ w, deviation a θ s w ^ 2 :=
      single_le_sum (f := fun w => deviation a θ s w ^ 2) (fun w _ => sq_nonneg _) (mem_univ o)
    unfold r
    linarith only [hsub, sq_nonneg (deviation a θ s o - 1)]
  have hu : z ≤ exp B + deviation a θ s o := partition_upper a μ ha ht s o
  have hdiv : z / exp B ≤ 1 + r := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [hu, hd, mul_le_mul_of_nonneg_left hB hr]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hz (exp_pos B))
  rw [Real.log_div hz.ne' (exp_pos B).ne', Real.log_exp] at hlog
  change log z ≤ B + r
  linarith only [hdiv, hlog]

private theorem count_budget {k : ℕ} {D θ : ℝ} (hd : 0 < D)
    (hk : 10 * (k : ℝ) ≤ log D) (ht : θ ≤ 1) :
    (2 : ℝ) ^ k * (exp (θ * k) ^ 2 / D) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  rw [← mul_div_assoc, div_le_iff₀ hd, one_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 k)
    (sq_nonneg _)).trans ?_
  rw [← exp_nat_mul, pow_two, ← Real.exp_add, ← Real.exp_add]
  refine le_trans (exp_le_exp.mpr ?_) (Real.exp_log hd).le
  linarith only [hk, hn, mul_le_mul_of_nonneg_right ht hn]

theorem penalty_bound (a : Law (Option I)) {D θ : ℝ} (hd : 0 < D)
    (hsmall : ∀ i, a.prob (some i) ≤ 1 / D)
    (hk : 10 * (Fintype.card J : ℝ) ≤ log D) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    avg (iid I (fair J)) (penalty a θ) ≤ θ ^ 2 * Fintype.card J / 2 + 1 := by
  have hs : (∑ o, avg (iid I (fair J)) (fun s => deviation a θ s o ^ 2)) ≤ 1 := by
    refine (sum_le_sum (s := univ) fun o _ => deviation_sq a hd hsmall ht o).trans ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact count_budget hd hk ht'
  unfold penalty
  rw [avg_add, avg_const, avg_mul, avg_add, avg_const, avg_sum]
  linarith only [hs]

omit [DecidableEq I] in
theorem pointwise_tilt (a : Law (Option I)) (μ : Joint (Option I) X)
    (ha : ∀ i, prior μ i = a.prob i) {θ : ℝ} (ht : 0 ≤ θ)
    (s : I → J → Bool) (ω : X → J → Bool) :
    θ * mean μ (fun i x => signedScore s i (ω x)) - penalty a θ s ≤
      mean μ (tilted μ (signedScore s) ω θ) := by
  rw [mean_tilted]
  apply sub_le_sub_left
  have h : (∑ x, traceMass μ x * log (partitionZ μ (signedScore s) θ (ω x))) ≤
      (∑ x, traceMass μ x * penalty a θ s) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (adaptive_partition a μ ha ht s (ω x)) (traceMass_nonneg μ x)
  apply h.trans
  rw [← sum_mul, show ∑ x, traceMass μ x = 1 from μ.total, one_mul]

theorem random_sign_tilt (a : Law (Option I)) (μ : (I → J → Bool) → Joint (Option I) X)
    (ω : (I → J → Bool) → X → J → Bool)
    (ha : ∀ s i, prior (μ s) i = a.prob i) {θ D : ℝ}
    (hd : 0 < D) (hsmall : ∀ i, a.prob (some i) ≤ 1 / D)
    (hk : 10 * (Fintype.card J : ℝ) ≤ log D) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    θ * avg (iid I (fair J)) (fun s => mean (μ s) (fun i x => signedScore s i (ω s x))) -
      (θ ^ 2 * Fintype.card J / 2 + 1) ≤
      avg (iid I (fair J)) (fun s => mean (μ s) (tilted (μ s) (signedScore s) (ω s) θ)) := by
  have h := avg_le_avg (iid I (fair J)) fun s => pointwise_tilt a (μ s) (ha s) ht s (ω s)
  rw [avg_sub, avg_mul] at h
  exact (sub_le_sub_left (penalty_bound a hd hsmall hk ht ht') _).trans h

omit [DecidableEq I] [DecidableEq J] in
theorem tilt_cap (μ : Joint (Option I) X) (s : I → J → Bool)
    (ω : X → J → Bool) {θ : ℝ} (ht : 0 ≤ θ) :
    mean μ (tilted μ (signedScore s) ω θ) ≤ 2 * θ * Fintype.card J := by
  let k := (Fintype.card J : ℝ)
  have hl : ∀ o, exp (θ * (-k)) ≤ partitionZ μ (signedScore s) θ o := by
    intro o
    have hh := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (signed_range s i o).1 ht)) (prior_nonneg μ i)
    rw [← sum_mul, prior_total, one_mul] at hh
    exact hh
  have hu : ∀ i x, tilted μ (signedScore s) ω θ i x ≤ 2 * θ * k := by
    intro i x
    have h := Real.log_le_log (exp_pos _) (hl (ω x))
    rw [Real.log_exp] at h
    have h' : θ * signedScore s i (ω x) ≤ θ * k :=
      mul_le_mul_of_nonneg_left (signed_range s i (ω x)).2 ht
    unfold tilted
    linarith only [h, h']
  unfold mean
  apply (sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hu i x) (μ.nonneg i x)).trans
  simp only [← sum_mul, μ.total, one_mul, k, le_refl]

end Partitions

section Selection

variable [Fintype U] [Fintype V]

theorem select_short (p : Law U) (t : Law V) (F L : U → V → ℝ) {θ k B : ℝ}
    (hθ : 0 < θ) (hB : 0 < B) (hk : 4 ≤ θ ^ 2 * k)
    (hcap : ∀ u v, F u v ≤ 2 * θ * k) (hL : ∀ u v, 0 ≤ L u v)
    (hmean : θ ^ 2 * k / 2 - 1 ≤ avg p (fun u => avg t (F u)))
    (hlen : avg p (fun u => avg t (L u)) ≤ B) :
    ∃ u v, 0 < p.prob u ∧ 0 < t.prob v ∧ L u v ≤ 16 * B / θ ∧ θ ^ 2 * k / 8 ≤ F u v := by
  let gap := fun u v => (8 * B) * F u v - (θ ^ 2 * k) * L u v
  have hk' : 0 < θ ^ 2 * k := by linarith only [hk]
  have hg : B * (θ ^ 2 * k) ≤ avg p (fun u => avg t (gap u)) := by
    simp only [gap, avg_sub, avg_mul]
    linarith only [mul_le_mul_of_nonneg_left hmean hB.le,
      mul_le_mul_of_nonneg_left hlen hk'.le, mul_le_mul_of_nonneg_left hk hB.le]
  obtain ⟨u, hu, hu'⟩ := exists_ge_avg p (fun u => avg t (gap u))
  obtain ⟨v, hv, hv'⟩ := exists_ge_avg t (gap u)
  have h := hg.trans (hu'.trans hv')
  unfold gap at h
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rw [le_div_iff₀ hθ]
    have h₁ : 0 < θ * k := by
      rw [pow_two, mul_assoc] at hk'
      exact pos_of_mul_pos_right hk' hθ.le
    apply le_of_mul_le_mul_left _ h₁
    linarith only [h, mul_pos hB hk', mul_le_mul_of_nonneg_left (hcap u v) hB.le]
  · apply le_of_mul_le_mul_left _ hB
    linarith only [h, mul_nonneg hk'.le (hL u v)]

end Selection

section Designs

variable [Fintype H] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype U]

def raw (q : Law H) (μ : H → Joint (Option I) X) (ω : H → X → J → Bool)
    (s : I → J → Bool) : ℝ :=
  condMean q μ (fun h i x => signedScore s i (ω h x))

def achieved (q : Law H) (μ : H → Joint (Option I) X) (ω : H → X → J → Bool)
    (s : I → J → Bool) (θ : ℝ) : ℝ :=
  condMean q μ (fun h => tilted (μ h) (signedScore s) (ω h) θ)

omit [DecidableEq I] [DecidableEq J] in
theorem achieved_cap (q : Law H) (μ : H → Joint (Option I) X) (ω : H → X → J → Bool)
    (s : I → J → Bool) {θ : ℝ} (ht : 0 ≤ θ) :
    achieved q μ ω s θ ≤ 2 * θ * Fintype.card J :=
  avg_le q (f := fun h => mean (μ h) (tilted (μ h) (signedScore s) (ω h) θ))
    fun h => tilt_cap (μ h) s (ω h) ht

theorem row_tilt (q : Law H) (a : H → Law (Option I))
    (μ : (I → J → Bool) → H → Joint (Option I) X)
    (ω : (I → J → Bool) → H → X → J → Bool)
    (ha : ∀ s h i, prior (μ s h) i = (a h).prob i) {θ D : ℝ}
    (hd : 0 < D) (hsmall : ∀ h i, (a h).prob (some i) ≤ 1 / D)
    (hk : 10 * (Fintype.card J : ℝ) ≤ log D) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    θ * avg (iid I (fair J)) (fun s => raw q (μ s) (ω s) s) -
      (θ ^ 2 * Fintype.card J / 2 + 1) ≤
      avg (iid I (fair J)) (fun s => achieved q (μ s) (ω s) s θ) := by
  have h := avg_le_avg q fun h =>
    random_sign_tilt (a h) (fun s => μ s h) (fun s => ω s h)
      (fun s => ha s h) hd (hsmall h) hk ht ht'
  rw [avg_sub, avg_mul, avg_const, avg_comm q, avg_comm q] at h
  exact h

theorem short_design (p : Law U) (q : Law H)
    (a : U → H → Law (Option I))
    (μ : U → (I → J → Bool) → H → Joint (Option I) X)
    (ω : U → (I → J → Bool) → H → X → J → Bool)
    (L : U → (I → J → Bool) → ℝ) (θ B : ℝ) (D : ℕ)
    (hprior : ∀ u s h i, prior (μ u s h) i = (a u h).prob i)
    (hsmall : ∀ u h i, (a u h).prob (some i) ≤ 1 / (D : ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hB : 0 < B)
    (hD : 20 ≤ log D) (hk : Fintype.card J = ⌊log (D : ℝ) / 10⌋₊)
    (hlarge : 4 ≤ θ ^ 2 * Fintype.card J)
    (hL : ∀ u s, 0 ≤ L u s)
    (hlen : avg p (fun u => avg (iid I (fair J)) (L u)) ≤ B)
    (hraw : θ * Fintype.card J ≤ avg p (fun u => avg (iid I (fair J))
      (fun s => raw q (μ u s) (ω u s) s))) :
    ∃ u s, 0 < p.prob u ∧ 0 < (iid I (fair J)).prob s ∧ L u s ≤ 16 * B / θ ∧
      θ ^ 2 * Fintype.card J / 8 ≤ achieved q (μ u s) (ω u s) s θ ∧
      θ ^ 2 / 160 * log D ≤ condInformation q (μ u s) ∧
      θ ^ 2 / 160 * log D ≤ condEntropy q (μ u s) := by
  have hd : 0 < (D : ℝ) := by
    have hp : 0 < log (D : ℝ) := by linarith only [hD]
    refine (Nat.cast_nonneg D).lt_of_ne (fun hz => ?_)
    rw [← hz, Real.log_zero] at hp
    exact (lt_irrefl _ hp)
  have htest : 10 * (Fintype.card J : ℝ) ≤ log D := by
    rw [hk]
    have hnn : 0 ≤ log (D : ℝ) / 10 := by linarith only [hD]
    linarith only [Nat.floor_le hnn]
  let F := fun u s => achieved q (μ u s) (ω u s) s θ
  have htilt := avg_le_avg p fun u =>
    row_tilt q (a u) (μ u) (ω u) (hprior u) hd (hsmall u) htest hθ.le hθ'
  rw [avg_sub, avg_mul, avg_const] at htilt
  have hmean : θ ^ 2 * Fintype.card J / 2 - 1 ≤
      avg p (fun u => avg (iid I (fair J)) (F u)) := by
    unfold F
    linarith only [htilt, mul_le_mul_of_nonneg_left hraw hθ.le]
  obtain ⟨u, s, hu, hs, hl, hf⟩ := select_short p (iid I (fair J)) F L hθ hB hlarge
    (fun u s => achieved_cap q (μ u s) (ω u s) s hθ.le) hL hmean hlen
  refine ⟨u, s, hu, hs, hl, hf, ?_⟩
  rw [hk] at hf
  exact final_design q (μ u s) (fun _ => signedScore s) (ω u s) θ D hD hf

end Designs

end SampleCompression.Contraction
