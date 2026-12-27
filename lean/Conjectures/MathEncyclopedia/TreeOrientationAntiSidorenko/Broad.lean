import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BernsteinCert
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Frame
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential

section
noncomputable section
namespace Arbor.Wide

open BernsteinCert

def GoodK (m : ℕ) (k : ℝ) : Prop := 3 ≤ m ∧ 4/3+1/((m:ℝ)-1) ≤ k

theorem GoodK.lower {m : ℕ} {k : ℝ} (g : GoodK m k) : 4/3 ≤ k := by
  have hm : 3 ≤ (m:ℝ) := by exact_mod_cast g.1
  exact le_trans (le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))) g.2

def base (m : ℕ) (x : ℝ) := x^m * Real.exp (((m:ℝ)-1)*(1-x))
def shifted (m : ℕ) (x b : ℝ) :=
  (x-b)^m * Real.exp (((m:ℝ)-1)*(1-x)+3*(m:ℝ)*b/4)
def plane (x y k : ℝ) := x+y+(x-1+k*y)^2/(4*k)

private theorem quad_nonneg {a b c : ℝ} (ha : 0 < a) (hd : b^2 ≤ 4*a*c) (y : ℝ) :
    0 ≤ a*y^2+b*y+c := by
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [hd, sq_nonneg (2*a*y+b)]

theorem majorize {f x k : ℝ} (hk : 0 < k) (hf : 0 ≤ f)
    (hu : f < 3*k/4)
    (hd : (x-1)^2*f ≤ k*(3*k-3-f)*(x-f)) (y : ℝ) :
    f * Real.exp (y-y^2/6) ≤ plane x y k := by
  refine (mul_le_mul_of_nonneg_left (exp_quadratic _) hf).trans ?_
  let a := k/4-f/3
  let b := (x+1)/2-f
  let c := (x-1)^2/(4*k)+x-f
  have ha : 0 < a := by dsimp [a]; linarith
  have hbc : b^2 ≤ 4*a*c := by
    dsimp [a,b,c]
    field_simp
    linarith only [hd]
  have h := quad_nonneg ha hbc y
  have e : plane x y k - f*(1+y+y^2/3) = a*y^2+b*y+c := by
    dsimp [plane,a,b,c]
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ h : 0 ≤ plane x y k - f*(1+y+y^2/3))

private theorem key_exp {x : ℝ} (hx : 0 ≤ x) :
    x*(1+(x-1)^2/3) ≤ Real.exp (x-1) := by
  rcases le_total x 1 with h|h
  · have hp : 0 ≤ (x-1)/3+1 := by linarith
    have he := pow_le_pow_left₀ hp (Real.add_one_le_exp ((x-1)/3)) 3
    rw [← Real.exp_nat_mul, show ((3 : ℕ):ℝ) * ((x-1)/3) = x-1 by push_cast; ring] at he
    linarith only [he, pow_nonneg (sub_nonneg.mpr h) 3]
  · have he := exp_ge_D4 (sub_nonneg.mpr h)
    linarith only [he, sq_nonneg ((x-1)*(x-3))]

theorem base_gain (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    base (n+1) x * (1+(n:ℝ)*((x-1)^2/3)) ≤ x := by
  have hb := one_add_mul_le_pow (a := (x-1)^2/3) (by nlinarith [sq_nonneg (x-1)]) n
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ x*(1+(x-1)^2/3)) (key_exp hx) n
  rw [mul_pow, ← Real.exp_nat_mul] at he
  have hh := (mul_le_mul_of_nonneg_left hb (pow_nonneg hx n)).trans he
  have h := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ x*Real.exp ((n:ℝ)*(1-x)) by positivity)
  rw [mul_assoc x _ (Real.exp _),
    ← Real.exp_add, show (n:ℝ)*(1-x)+n*(x-1)=0 by ring, Real.exp_zero, mul_one] at h
  unfold base
  push_cast
  rw [add_sub_cancel_right, pow_succ]
  linarith only [h]

theorem exp_tangent (x t : ℝ) (ht : 0 < t) : x ≤ t*Real.exp (x/t-1) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/t-1)) ht.le
  rwa [sub_add_cancel, mul_div_cancel₀ _ ht.ne'] at h

private theorem egain (n : ℝ) (hn : 2 ≤ n) :
    1+1/n ≤ Real.exp (1/n - 1/(2*n*(n+1))) := by
  have hp : 0 < n := by linarith
  have h : 0 ≤ 1/n - 1/(2*n*(n+1)) := by field_simp; linarith
  refine le_trans ?_ (exp_ge_D2 h)
  field_simp
  linarith

private theorem ecap (n : ℝ) (hn : 2 ≤ n) :
    Real.exp (1/(2*n)) ≤ 1+2/(3*n) := by
  have hp : 0 < n := by linarith
  have ht : 1/(2*n)<1 := by field_simp; linarith
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) ht).trans ?_
  apply (div_le_iff₀ (by linarith)).mpr
  field_simp
  linarith

theorem base_cap (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    base (n+1) x ≤ 1+2/(3*(n:ℝ)) := by
  have hr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let t : ℝ := 1+1/(n:ℝ)
  let v : ℝ := 1/(n:ℝ)-1/(2*(n:ℝ)*(n+1))
  have ht : 0 < t := by unfold t; positivity
  have ha : x ≤ Real.exp (v + (x/t-1)) := by
    rw [Real.exp_add]
    exact (exp_tangent x t ht).trans (mul_le_mul_of_nonneg_right (egain _ hr) (Real.exp_pos _).le)
  have hh := pow_le_pow_left₀ hx ha (n+1)
  unfold base
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine le_trans ?_ (ecap n hr)
  apply Real.exp_le_exp.mpr
  dsimp [v,t]
  push_cast
  field_simp
  linarith

private theorem base_det {N k f x : ℝ} (hn : 2 ≤ N) (hk : 4/3+1/N ≤ k)
    (hf : 0 ≤ f) (hc : f ≤ 1+2/(3*N))
    (hx : f*(1+N*((x-1)^2/3)) ≤ x) :
    f < 3*k/4 ∧ (x-1)^2*f ≤ k*(3*k-3-f)*(x-f) := by
  have hn' : 0 < N := by linarith
  have e : 2/(3*N)=(2/3)*(1/N) := by field_simp
  rw [e] at hc
  have ht : 0 < 1/N := by positivity
  have ha : f*(N*((x-1)^2/3)) ≤ x-f := by linarith only [hx]
  have hb : 3/N ≤ k*(3*k-3-f) := by
    have h := mul_le_mul (show 4/3 ≤ k by linarith)
      (show 9/4*(1/N) ≤ 3*k-3-f by linarith) (by positivity) (by linarith)
    exact le_trans (le_of_eq (by ring)) h
  refine ⟨by linarith, ?_⟩
  have ht' := mul_le_mul hb ha (by positivity) (by linarith [show 0 < 3/N by positivity])
  exact le_trans (le_of_eq (by field_simp)) ht'

theorem base_majorize {m : ℕ} {k x : ℝ} (g : GoodK m k) (hx : 0 ≤ x) (y : ℝ) :
    base m x * Real.exp (y-y^2/6) ≤ plane x y k := by
  cases m with
  | zero => exact False.elim (by have := g.1; omega)
  | succ n =>
    have hn : 2 ≤ n := by have := g.1; omega
    have hk := g.2
    push_cast at hk
    rw [add_sub_cancel_right] at hk
    have h0 : 0 ≤ base (n+1) x := by unfold base; positivity
    obtain ⟨h1,h2⟩ := base_det (by exact_mod_cast hn) hk h0 (base_cap _ hn hx) (base_gain _ hx)
    exact majorize (by linarith [g.lower]) h0 h1 h2 y

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide
open BernsteinCert

private theorem shift_small {m : ℕ} {x b : ℝ} (h0 : 0 ≤ b)
    (h1 : b ≤ x) (h2 : x ≤ 4/3) : shifted m x b ≤ base m x := by
  have p : x-b ≤ x*Real.exp (-(3/4)*b) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (h0.trans h1))
    linarith only [mul_le_mul_of_nonneg_right h2 h0]
  unfold shifted base
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr h1) p m)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem shift_mono {m : ℕ} {x b : ℝ} (hm : 4 ≤ m)
    (h0 : 0 ≤ b) (h1 : b ≤ x) : shifted m x b ≤ base m (x-b) := by
  have h : (4:ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right h h0])) (pow_nonneg (sub_nonneg.mpr h1) _)

theorem base_le {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) : base m x ≤ x := by
  cases m with
  | zero => omega
  | succ n =>
    refine le_trans ?_ (base_gain n hx)
    exact le_mul_of_one_le_right (by unfold base; positivity)
      (by have : 0 ≤ (n:ℝ)*((x-1)^2/3) := by positivity
          linarith)

private theorem plane_mono {x y k b : ℝ} (hk : 4/3 ≤ k)
    (hb : 0 ≤ b) (hx : b ≤ x) (hy : -(5/4) ≤ y) :
    plane (x-b) y k ≤ plane x y k := by
  have hp : 0 < k := by linarith
  have h : 0 ≤ 4*k+2*x-2+2*k*y-b := by
    linarith only [mul_le_mul_of_nonneg_left hy hp.le, hk, hb, hx]
  unfold plane
  field_simp
  linarith only [mul_nonneg hb h]

private theorem plane_lb {x y k : ℝ} (hk : 4/3 ≤ k) (hx : 0 ≤ x) :
    x/4 ≤ plane x y k := by
  have hp : 0 < k := by linarith
  unfold plane
  field_simp
  linarith only [sq_nonneg (1+x+k*y), mul_le_mul_of_nonneg_right hk hx]

private theorem exp_tail {y : ℝ} (hy : y ≤ -(5/4)) :
    Real.exp (y-y^2/6) ≤ 1/4 := by
  have he : y-y^2/6 ≤ -(3/2) := by nlinarith only [hy]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [exp_ge_D3 (x:=3/2) (by norm_num)]

private theorem shift_ge4 {m : ℕ} {k x b : ℝ} (g : GoodK m k) (hm : 4 ≤ m)
    (h0 : 0 ≤ b) (h1 : b ≤ x) (y : ℝ) :
    shifted m x b * Real.exp (y-y^2/6) ≤ plane x y k := by
  refine (mul_le_mul_of_nonneg_right (shift_mono hm h0 h1) (Real.exp_pos _).le).trans ?_
  rcases le_total (-(5/4):ℝ) y with h|h
  · exact (base_majorize g (sub_nonneg.mpr h1) y).trans (plane_mono g.lower h0 h1 h)
  · refine le_trans ?_ (plane_lb g.lower (h0.trans h1))
    have hv := base_le (m:=m) (by omega) (sub_nonneg.mpr h1)
    have ht := mul_le_mul (hv.trans (sub_le_self _ h0)) (exp_tail h)
      (Real.exp_pos _).le (h0.trans h1)
    linarith only [ht]

private theorem tangent3 {t x b c : ℝ} (ht : 0 < t) (hb : b ≤ x)
    (hc : 3*((x-b)/t-1)+2*(1-x)+9*b/4 ≤ -c) :
    shifted 3 x b ≤ t^3 / Real.exp c := by
  unfold shifted
  push_cast
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hb) (exp_tangent (x-b) t ht) 3)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, div_eq_mul_inv (t^3) (Real.exp c), ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  push_cast
  linarith only [hc]

private theorem cap_small {x b : ℝ} (hb : b ≤ x) (hx : x ≤ 3/2) :
    shifted 3 x b ≤ 127/100 := by
  refine (tangent3 (t:=4/3) (c:=5/8) (by norm_num) hb (by linarith)).trans ?_
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith only [exp_ge_D4 (x:=5/8) (by norm_num)]

private theorem cap_large {x b : ℝ} (hb : b ≤ x) (hx : b ≤ 2-x) :
    shifted 3 x b ≤ 4/3 := by
  refine (tangent3 (t:=24/17) (c:=3/4) (by norm_num) hb (by linarith)).trans ?_
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith only [exp_ge_D4 (x:=3/4) (by norm_num)]

private theorem from_cap3 {k x b t : ℝ} (hk : 11/6 ≤ k) (ht : 0 ≤ t) (hu : t ≤ 4/3)
    (h : shifted 3 x b ≤ t) (hx : 4/3 ≤ x)
    (hd : (x-1)^2*t ≤ (11/6)*(5/2-t)*(x-t)) (y : ℝ) :
    shifted 3 x b * Real.exp (y-y^2/6) ≤ plane x y k := by
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  apply majorize (by linarith) ht (by linarith) _ y
  exact hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hk (by linarith) (by linarith) (by linarith)) (by linarith))

theorem shift_majorize {m : ℕ} {k x b : ℝ} (g : GoodK m k)
    (h0 : 0 ≤ b) (h1 : b ≤ x) (h2 : b ≤ 2-x) (y : ℝ) :
    shifted m x b * Real.exp (y-y^2/6) ≤ plane x y k := by
  rcases le_total x (4/3:ℝ) with hx|hx
  · exact (mul_le_mul_of_nonneg_right (shift_small h0 h1 hx) (Real.exp_pos _).le).trans
      (base_majorize g (h0.trans h1) y)
  rcases g.1.eq_or_lt with hm|hm
  · subst m
    have hk := g.2
    norm_num at hk
    rcases le_total x (3/2:ℝ) with he|he
    · refine from_cap3 hk (by norm_num) (by norm_num) (cap_small h1 he) hx ?_ y
      nlinarith only [hx,he]
    · refine from_cap3 hk (by norm_num) (by norm_num) (cap_large h1 h2) hx ?_ y
      nlinarith only [he,show x ≤ 2 by linarith]
  exact shift_ge4 g (by omega) h0 h1 y

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

def err (a k x y : ℝ) : ℝ :=
  (1-Real.exp (-a)) * (x-1)^2 / 4 + Real.exp (-a) * (y+a)^2 / (4*k)

def cost (m : ℕ) (b l u : ℝ) : ℝ :=
  b + (m:ℝ) * max l 0 / 4 + u/6

theorem err_nn {a k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (x y : ℝ) :
    0 ≤ err a k x y := by
  have hh := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  unfold err
  positivity

private theorem discount_plane {a : ℝ} (ha : 0 ≤ a) (x y k : ℝ) :
    Real.exp (-a) * plane (1+x+a) y k ≤ 1+(x+y)+err a k (x+y) (x+k*y) := by
  have he : Real.exp (-a) * (1+a) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, add_comm]
    exact Real.add_one_le_exp _
  have hp := mul_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))) (sq_nonneg (x+y+1))
  unfold plane err
  rw [show 1+x+a-1+k*y=x+k*y+a by ring, mul_add, ← mul_div_assoc]
  linarith only [he,hp]

private theorem lift_major {v x y b a g u : ℝ} {m : ℕ} {k : ℝ}
    (hv : 0 ≤ v) (hu : y^2 ≤ u)
    (hm : v^m * Real.exp g * Real.exp (y-y^2/6) ≤ plane x y k) :
    v^m * Real.exp (b-a+g+y) ≤
      Real.exp (b+u/6) * (Real.exp (-a)*plane x y k) := by
  have h := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-a)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos (b+u/6)).le)
  rw [mul_assoc (v^m), ← Real.exp_add, mul_left_comm (Real.exp (-a)) (v^m),
    ← Real.exp_add, mul_left_comm (Real.exp (b+u/6)) (v^m), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu])) (pow_nonneg hv m)

theorem point {m : ℕ} {k t y l b u : ℝ} (g : GoodK m k)
    (ht : |t| ≤ 1-l) (hy : y^2 ≤ u) :
    (1+t-l)^m * Real.exp (b+(t+y)-(m:ℝ)*(t-l)) ≤
    Real.exp (cost m b l u) * (1+(t+y)+err (max (-l) 0) k (t+y) (t+k*y)) := by
  have h0 : 0 ≤ 1+t-l := by linarith only [(abs_le.mp ht).1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (discount_plane (le_max_right (-l) 0) t y k) (Real.exp_pos _).le)
  unfold cost
  rcases le_total 0 l with hl|hl
  · rw [max_eq_left hl,max_eq_right (neg_nonpos.mpr hl),add_zero]
    have hm := shift_majorize (x:=1+t) g hl (by linarith) (by linarith only [(abs_le.mp ht).2]) y
    unfold shifted at hm
    have h := lift_major (b:=b+(m:ℝ)*l/4) (a:=0) h0 hy hm
    convert h using 3
    ring
  · rw [max_eq_right hl,max_eq_left (neg_nonneg.mpr hl),mul_zero,zero_div,add_zero]
    have hx : 0 ≤ 1+t + -l := by linarith
    have hm := base_majorize g hx y
    unfold base at hm
    have h := lift_major (b:=b) (a:=-l) hx hy hm
    rw [sub_eq_add_neg t l]
    convert h using 3; ring

variable {n m : ℕ} {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)}

theorem chart_bound (d t : Fin n → Bool) (c : Fin n → Chart) (p : Entry)
    (M L ω : Fin n → ℝ) (h : ∀ i, Duo sp (c i) (M i) (L i))
    (hω : ∀ i, 0 ≤ ω i) (hs : ∑ i, ω i = 1)
    (hw : ∀ i, (m:ℝ)*ω i ≤ 1) {k : ℝ} (g : GoodK m k)
    (x : W) {T Y U : ℝ}
    (hT : ∑ i, ω i * (c i).outFun sp (d i) (t i) x = T)
    (hY : ∑ i, (c i).outFun sp (d i) (t i) x = T+Y)
    (hU : Y^2 ≤ U) :
    msg (skew A) (Chart.node n d t c p).signed x ≤
      Real.exp (cost m (∑ i, (M i-L i)) (∑ i, ω i*L i) U) *
      (1+(T+Y)+err (max (-(∑ i, ω i*L i)) 0) k (T+Y) (T+k*Y)) := by
  let D := fun i => (c i).outFun sp (d i) (t i) x
  have hout (i : Fin n) := (h i).out (d i) (t i) x
  have he (i : Fin n) : |D i| ≤ 1-L i := (hout i).2.2
  have hp (i : Fin n) : 0 ≤ 1+D i-L i := by linarith only [(abs_le.mp (he i)).1]
  have hh := retain_exp_prod m D L M ω hp hω hs hw
  have hsum := weighted_abs D L ω he hω hs
  unfold D at hh hsum
  rw [hT,hY] at hh
  rw [hT] at hsum
  rw [Chart.input_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => (hout i).1) (fun i _ => (hout i).2.1)).trans ?_
  exact hh.trans (point g hsum hU)

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

def credit (I : (ℝ → ℝ) → ℝ) (a k : ℝ) (R S P Q : ℝ → ℝ) : ℝ :=
  I S - (1-Real.exp (-a)) * (I S + 1/2 + I (fun z => R z ^ 2 + z * S z ^ 2)/2)
    - Real.exp (-a) * (I (fun z => P z ^ 2 + z * Q z ^ 2) + a^2 - 2*a*I Q) / (2*k)

def liftFun (R Y : ℝ → ℝ) (k : ℝ) : ℝ → ℝ := fun z => R z + (k-1)*Y z

def pay (I : (ℝ → ℝ) → ℝ) (l k : ℝ) (R S Yr Yi : ℝ → ℝ) : ℝ :=
  credit I (max (-l) 0) k R S (liftFun R Yr k) (liftFun S Yi k)

def rise (I : (ℝ → ℝ) → ℝ) (Yr Yi : ℝ → ℝ) : ℝ :=
  I (fun z => Yr z^2 / z + Yi z^2)

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A))

private theorem avg_add_sq (g : W → ℝ) (a : ℝ) :
    avg (fun x => (g x+a)^2) = avg (fun x => g x^2) + a^2 + 2*a*avg g := by
  have he : (fun x => (g x+a)^2) = fun x => g x^2+a^2+(2*a)*g x :=
    funext fun _ => by ring
  rw [he,spe_avg_add,spe_avg_add,spe_avg_smul,spe_avg_const]

theorem credit_eq (a k : ℝ) (R S P Q : ℝ → ℝ) :
    credit sp.moment a k R S P Q =
    -avg (sp.pair R S) - 2*avg (fun x => err a k (sp.pair R S x) (sp.pair P Q x)) := by
  have h1 := avg_add_sq (sp.pair R S) (-1)
  rw [sp.sq_pair, sp.avg_pair] at h1
  have h2 := avg_add_sq (sp.pair P Q) a
  rw [sp.sq_pair, sp.avg_pair] at h2
  simp only [credit, err, sp.avg_pair, spe_avg_add, div_eq_mul_inv, spe_avg_mul, spe_avg_smul,
    sub_eq_add_neg, h1, h2]
  ring

theorem credit_le (a k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (R S P Q : ℝ → ℝ) :
    credit sp.moment a k R S P Q ≤ sp.moment S := by
  rw [credit_eq, sp.avg_pair, neg_neg]
  exact sub_le_self _ (mul_nonneg (by norm_num) (spe_avg_nn fun _ => err_nn ha hk _ _))

theorem pay_le (l k : ℝ) (hk : 0 < k) (R S Yr Yi : ℝ → ℝ) :
    pay sp.moment l k R S Yr Yi ≤ sp.moment S :=
  credit_le sp _ k (le_max_right _ _) hk R S _ _

omit [Nonempty W] in
theorem pay_opposite (l k : ℝ) (R S Yr Yi : ℝ → ℝ) :
    pay sp.opposite.moment l k R S Yr Yi = pay sp.moment l k R S Yr Yi := by
  simp only [pay, credit, sp.opposite_moment]

omit [Nonempty W] in
theorem rise_opposite (Yr Yi : ℝ → ℝ) :
    rise sp.opposite.moment Yr Yi = rise sp.moment Yr Yi :=
  sp.opposite_moment _

omit [Nonempty W] in
theorem pair_lift (R S Yr Yi : ℝ → ℝ) (k : ℝ) (x : W) :
    sp.pair (liftFun R Yr k) (liftFun S Yi k) x =
      sp.pair R S x+(k-1)*sp.pair Yr Yi x := by
  unfold liftFun
  rw [sp.pair_add,sp.pair_smul]
  rfl

theorem propagate {f : W → ℝ} {m : ℕ} {b l k : ℝ}
    {R S Yr Yi : ℝ → ℝ} (hk : 0 < k)
    (hf : ∀ x, f x ≤ Real.exp (cost m b l (rise sp.moment Yr Yi)) *
      (1 + sp.pair R S x + err (max (-l) 0) k (sp.pair R S x)
        (sp.pair R S x+(k-1)*sp.pair Yr Yi x))) :
    Bound A f (cost m b l (rise sp.moment Yr Yi)) (sp.pair R S)
      (pay sp.moment l k R S Yr Yi) := by
  unfold pay
  rw [credit_eq]
  apply affine_bound (fun _ => err_nn (le_max_right _ _) hk _ _)
  intro x
  rw [pair_lift]
  exact hf x

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

variable {n m : ℕ} {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}

def posIndices (d : Fin n → Bool) := Finset.univ.filter (fun i => d i = true)
def negIndices (d : Fin n → Bool) := Finset.univ.filter (fun i => d i = false)
def weight (m : ℕ) (d : Fin n → Bool) (i : Fin n) : ℝ := if d i then 1/(m:ℝ) else 0

def center (ω f : Fin n → ℝ) := ∑ i, ω i * f i
def meanR (ω : Fin n → ℝ) (c : Fin n → Chart) (d : Fin n → Bool) (z : ℝ) :=
  center ω (fun i => (c i).entry.first (d i) z)
def meanI (ω : Fin n → ℝ) (c : Fin n → Chart) (t : Fin n → Bool) (z : ℝ) :=
  center ω (fun i => (c i).entry.second (t i) z)

def yr (m : ℕ) (c : Fin n → Chart) (d : Fin n → Bool) (v : Entry) (z : ℝ) :=
  v.a z - meanR (weight m d) c d z
def yi (m : ℕ) (c : Fin n → Chart) (d t : Fin n → Bool) (v : Entry) (z : ℝ) :=
  v.b z - meanI (weight m d) c t z

def expense (I : (ℝ → ℝ) → ℝ) (m : ℕ) (d t : Fin n → Bool)
    (c : Fin n → Chart) (v : Entry) (M L : Fin n → ℝ) :=
  cost m (∑ i, (M i-L i)) (center (weight m d) L) (rise I (yr m c d v) (yi m c d t v))

def rebate (I : (ℝ → ℝ) → ℝ) (m : ℕ) (k : ℝ) (d t : Fin n → Bool)
    (c : Fin n → Chart) (v : Entry) (L : Fin n → ℝ) :=
  pay I (center (weight m d) L) k v.a v.b (yr m c d v) (yi m c d t v)

theorem weight_nonneg (m : ℕ) (d : Fin n → Bool) (i : Fin n) :
    0 ≤ weight m d i := by
  unfold weight
  split <;> positivity

theorem weight_cap (hm : 0 < m) (d : Fin n → Bool) (i : Fin n) :
    (m:ℝ) * weight m d i ≤ 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold weight
  split
  · rw [mul_one_div_cancel hp.ne']
  simp

theorem center_eq (d : Fin n → Bool) (m : ℕ) (f : Fin n → ℝ) :
    center (weight m d) f = 1/(m:ℝ) * ∑ i ∈ posIndices d, f i := by
  unfold center weight posIndices
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem weight_sum (hm : 0 < m) (h : (posIndices d).card = m) :
    ∑ i, weight m d i = 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  simpa [center,h, mul_comm, hp.ne'] using center_eq d m (fun _ => 1)

theorem yr_zero (hm : 0 < m) (h : (posIndices d).card = m)
    (ha : v.a 0 = 1) (c : Fin n → Chart) : yr m c d v 0 = 0 := by
  unfold yr meanR
  rw [ha, center_eq]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : ∑ i ∈ posIndices d, (c i).entry.first (d i) 0 = ∑ _i ∈ posIndices d, (1:ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have ht : d i = true := (Finset.mem_filter.mp hi).2
    simp [Entry.first, bandSign, ht]
  simp [he, h, hp.ne']

omit [Nonempty W] in
theorem mean_pair (sp : SpeSplit A (bias A)) (ω : Fin n → ℝ) (d t : Fin n → Bool)
    (c : Fin n → Chart) (x : W) :
    ∑ i, ω i * (c i).outFun sp (d i) (t i) x =
    sp.pair (meanR ω c d) (meanI ω c t) x := by
  unfold meanR meanI center
  rw [sp.pair_sum (fun i z => ω i * (c i).entry.first (d i) z)
    (fun i z => ω i * (c i).entry.second (t i) z)]
  simp only [Finset.sum_apply, sp.pair_smul, Pi.smul_apply, smul_eq_mul, Chart.outFun]

theorem node_bound (M L : Fin n → ℝ) {k : ℝ} (g : GoodK m k)
    (h : ∀ i, Duo sp (c i) (M i) (L i))
    (hc : (posIndices d).card = m)
    (ha : v.a = Chart.row c d) (hb : v.b = Chart.col c t) (h0 : v.a 0 = 1) :
    Bound A (msg (skew A) (Chart.node n d t c v).signed)
      (expense sp.moment m d t c v M L) (sp.pair v.a v.b)
      (rebate sp.moment m k d t c v L) := by
  have hm : 0 < m := by have := g.1; omega
  apply propagate sp (by linarith only [g.lower] : 0 < k)
  intro x
  let ω := weight m d
  let T := sp.pair (meanR ω c d) (meanI ω c t) x
  let Y := sp.pair (yr m c d v) (yi m c d t v) x
  have hs : sp.pair v.a v.b x = T+Y := by
    have hsub : Y = sp.pair v.a v.b x - T :=
      congrFun (sp.pair_sub v.a v.b (meanR ω c d) (meanI ω c t)) x
    linarith only [hsub]
  have he : ∑ i, (c i).outFun sp (d i) (t i) x = T+Y := by
    rw [← hs, Chart.outFun_sum, ha, hb]
  have hu := sp.point_sq_pair (yr m c d v) (yi m c d t v) (yr_zero hm hc h0 c) x
  rw [hs, show T+Y+(k-1)*Y = T+k*Y by ring]
  exact chart_bound d t c v M L ω h (weight_nonneg m d) (weight_sum hm hc)
    (weight_cap hm d) g x (mean_pair sp ω d t c x) he hu

theorem node_duo (M L : Fin n → ℝ) {k : ℝ} (g : GoodK m k)
    (h : ∀ i, Duo sp (c i) (M i) (L i))
    (hc : (posIndices d).card = m)
    (ha : v.a = Chart.row c d) (hb : v.b = Chart.col c t) (h0 : v.a 0 = 1) :
    Duo sp (Chart.node n d t c v)
      (expense sp.moment m d t c v M L)
      (rebate sp.moment m k d t c v L) ∧
      rebate sp.moment m k d t c v L ≤ sp.moment v.b := by
  refine ⟨⟨node_bound M L g h hc ha hb h0,?_⟩, pay_le sp _ _ (by linarith only [g.lower]) _ _ _ _⟩
  have ht := node_bound M L g (fun i => (h i).swap) hc ha hb h0
  simp only [expense, rebate, rise_opposite, pay_opposite] at ht
  exact ht

omit [Nonempty W] in
theorem combine {m l l' : ℝ} {p : Chart} (h : Duo sp p m l) (h' : Duo sp p m l') :
    Duo sp p m (max l l') := by
  rcases le_total l l' with ht|ht
  · rwa [max_eq_right ht]
  rwa [max_eq_left ht]

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

def freeCost (θ : ℝ) := 3*(39/20-61/100*θ)-θ/3

def vPart (θ k z B P Q : ℝ) :=
  θ/(2*k) * (P^2+z*Q^2) - θ*B

def uPart (θ z A B N : ℝ) :=
  θ/2*(A^2+z*B^2) + θ*(max (-B) 0+3/10*N^2)

def joint (θ a k z A B P Q : ℝ) :=
  Real.exp (-a) * vPart θ k z B P Q +
  (1-Real.exp (-a)) * (θ/2*(A^2+z*B^2)) - θ*(a*Real.exp (-a)/k*Q)

theorem exp_bridge {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ 1-Real.exp (-a) ∧ a*Real.exp (-a) ≤ 1-Real.exp (-a) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)),?_⟩
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith only [h]

theorem exp_rebate {a : ℝ} (ha : 0 ≤ a) :
    (1-Real.exp (-a)) + a^2*Real.exp (-a)/3 ≤ a := by
  have h01 : 0 ≤ a/3 := by positivity
  have h02 : 0 ≤ 2*a/3 := by positivity
  have h1 := (exp_bridge h01).2
  have h2 := (exp_bridge h02).2
  have h3 : Real.exp (-a) ≤ Real.exp (-(a/3)) := Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-a) ≤ Real.exp (-(2*a/3)) := Real.exp_le_exp.mpr (by linarith)
  have hh : 1-Real.exp (-a) ≤ a/3*(1+Real.exp (-(a/3))+Real.exp (-(2*a/3))) := by
    have h := Real.add_one_le_exp (-(a/3))
    have h0 : 1-Real.exp (-(a/3)) ≤ a/3 := by linarith only [h]
    have hv := mul_le_mul_of_nonneg_right h0
      (show 0 ≤ 1+Real.exp (-(a/3))+Real.exp (-(2*a/3)) by positivity)
    rw [sub_mul, mul_add (Real.exp _), mul_add (Real.exp _),
      ← Real.exp_add, ← Real.exp_add, show -(a/3)+ -(a/3)= -(2*a/3) by ring,
      show -(a/3)+ -(2*a/3)= -a by ring] at hv
    linarith only [hv]
  have h5 : a*Real.exp (-a) ≤ 2-Real.exp (-(a/3))-Real.exp (-(2*a/3)) := by
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 ha,mul_le_mul_of_nonneg_left h4 ha]
  linarith only [hh,mul_le_mul_of_nonneg_left h5 ha]

theorem const_rebate {θ a k : ℝ} (ha : 0 ≤ a) (hθ : θ ≤ 33/20) (hk : 4/3 ≤ k) :
    (1-Real.exp (-a))*(39/20)+θ*Real.exp (-a)*a^2/(2*k) ≤ 39/20*a := by
  have hp : 0 < k := by linarith
  have ht : θ/(2*k) ≤ 13/20 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*k)]
    linarith
  have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ a^2*Real.exp (-a) by positivity)
  rw [show θ*Real.exp (-a)*a^2/(2*k)=θ/(2*k)*(a^2*Real.exp (-a)) by ring]
  linarith only [exp_rebate ha,h]

theorem young_N (N : ℝ) : 5/8*|N| ≤ 3/10*N^2 + 33/100 := by
  rcases le_total 0 N with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (N - 25/24)]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (N + 25/24)]

theorem cross_B {a k κ : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (h0 : 0 ≤ κ) (h1 : κ ≤ k) (B : ℝ) :
    -(a*Real.exp (-a)/k * (κ*B)) ≤ (1-Real.exp (-a))*max (-B) 0 := by
  have hv : 0 ≤ a*Real.exp (-a)/k := by positivity
  have h := (mul_le_mul_of_nonneg_left h1 hv).trans_eq (div_mul_cancel₀ _ hk.ne')
  have h' := h.trans (exp_bridge ha).2
  rw [← mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hv h0) |>.trans
    (mul_le_mul_of_nonneg_right h' (le_max_right _ _))

theorem cross_N {a k j : ℝ} (ha : 0 ≤ a) (hk : 4/3 ≤ k) (hu : k ≤ 8/3)
    (hj : (k-1)*|j| ≤ k/3) (N : ℝ) :
    -(a*Real.exp (-a)/k * ((k-1)*(N+j))) ≤
      (1-Real.exp (-a)) * (3/10*N^2+33/100+1/3) := by
  have hp : 0 < k := by linarith
  have ht : 0 ≤ k-1 := by linarith
  have hw : 0 ≤ a*Real.exp (-a)/k := by positivity
  have h1 : -((k-1)*(N+j)) ≤ k*(3/10*N^2+33/100+1/3) := by
    have hm : k-1 ≤ k*(5/8) := by linarith
    linarith only [hj,mul_le_mul_of_nonneg_left (neg_le_abs j) ht,
      mul_le_mul_of_nonneg_left (neg_le_abs N) ht,
      mul_le_mul_of_nonneg_right hm (abs_nonneg N),mul_le_mul_of_nonneg_left (young_N N) hp.le]
  rw [← mul_neg]
  refine (mul_le_mul_of_nonneg_left h1 hw).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_right (exp_bridge ha).2 (by positivity)

theorem cross {θ a k κ B N j Q : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ θ) (hk : 4/3 ≤ k)
    (hu : k ≤ 8/3) (h0 : 0 ≤ κ) (h1 : κ ≤ k)
    (hj : (k-1)*|j| ≤ k/3) (hQ : Q=κ*B+(k-1)*(N+j)) :
    -θ*(a*Real.exp (-a)/k*Q) ≤
      (1-Real.exp (-a))*(θ*(max (-B) 0+3/10*N^2+33/100+1/3)) := by
  rw [hQ]
  linarith only [mul_le_mul_of_nonneg_left (cross_B ha (by linarith) h0 h1 B) ht,
    mul_le_mul_of_nonneg_left (cross_N ha hk hu hj N) ht]

theorem join_ends {θ a k κ z A B P Q N j x r : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ θ) (hk : 4/3 ≤ k)
    (hu : k ≤ 8/3) (h0 : 0 ≤ κ) (h1 : κ ≤ k)
    (hj : (k-1)*|j| ≤ k/3) (hQ : Q=κ*B+(k-1)*(N+j))
    (hv : vPart θ k z B P Q+x ≤ r)
    (hw : uPart θ z A B N+x ≤ r+freeCost θ) :
    joint θ a k z A B P Q + x ≤ r + (1-Real.exp (-a))*(3*(39/20-θ/2)) := by
  have hx := cross ha ht hk hu h0 h1 hj hQ
  unfold joint
  unfold uPart freeCost at hw
  linarith only [hx,mul_le_mul_of_nonneg_left hv (Real.exp_pos (-a)).le,
    mul_le_mul_of_nonneg_left hw (exp_bridge ha).1]

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A))

def liftPay (θ a k : ℝ) (R S P Q : ℝ → ℝ) (z : ℝ) :=
  joint θ a k z (R z) (S z) (P z) (Q z)

theorem credit_identity (θ a k : ℝ) (R S P Q : ℝ → ℝ) :
    -θ*credit sp.moment a k R S P Q =
    sp.moment (liftPay θ a k R S P Q) + (1-Real.exp (-a))*(θ/2) +
    θ*Real.exp (-a)*a^2/(2*k) := by
  unfold liftPay joint vPart credit
  simp only [sp.moment_sub, sp.moment_add, sp.moment_smul]
  ring

def spend (f Yr Yi : ℝ → ℝ) (z : ℝ) := f z + (1/6) * (Yr z ^ 2 / z + Yi z ^ 2)

theorem spend_eq (f Yr Yi : ℝ → ℝ) :
    sp.moment (spend f Yr Yi) = sp.moment f + rise sp.moment Yr Yi/6 := by
  unfold spend rise
  rw [sp.moment_add,sp.moment_smul]
  ring

theorem cost_step [Nonempty W] {θ a k : ℝ} (ha : 0 ≤ a) (ht : θ ≤ 33/20)
    (hk : 4/3 ≤ k) {R S P Q X Z : ℝ → ℝ}
    (h : ∀ z, 0 < z → z ≤ Fund.q →
      joint θ a k z (R z) (S z) (P z) (Q z) + X z ≤
        Z z + (1-Real.exp (-a))*(3*(39/20-θ/2))) :
    -θ*credit sp.moment a k R S P Q + sp.moment X ≤ sp.moment Z + 39/20*a := by
  let c := (1-Real.exp (-a))*(3*(39/20-θ/2))
  have hm := Fund.moment_mono_pos (f:=fun z => liftPay θ a k R S P Q z + X z)
    (g:=fun z => Z z + c) sp h
  rw [sp.moment_add,sp.moment_add,sp.moment_const] at hm
  have hc : 0 ≤ c :=
    mul_nonneg (exp_bridge ha).1 (mul_nonneg (by norm_num) (by linarith))
  have hb : dot (bias A) (bias A) ≤ 1/3 := by
    rw [dot_self]
    exact skew_bias_sq_le A
  have hw := mul_le_mul_of_nonneg_left hb hc
  dsimp only [c] at hm hw
  rw [credit_identity]
  linarith only [hm,hw,const_rebate ha ht hk]

def budgetV (θ k : ℝ) (R S Yr Yi : ℝ → ℝ) (z : ℝ) :=
  vPart θ k z (S z) (liftFun R Yr k z) (liftFun S Yi k z)

def budgetU (θ : ℝ) (R S N : ℝ → ℝ) (z : ℝ) :=
  uPart θ z (R z) (S z) (N z)

theorem finish_bill [Nonempty W] {m : ℕ} {b l θ k κ j cap : ℝ}
    {R S Yr Yi N f funding input : ℝ → ℝ}
    (ht : 0 ≤ θ) (hh : θ ≤ 33/20) (hk : 4/3 ≤ k) (hu : k ≤ 8/3)
    (h0 : 0 ≤ κ) (h1 : κ ≤ k) (hj : (k-1)*|j| ≤ k/3)
    (hQ : ∀ z, liftFun S Yi k z=κ*S z+(k-1)*(N z+j))
    (hv : ∀ z, 0 < z → z ≤ Fund.q →
      budgetV θ k R S Yr Yi z + spend f Yr Yi z ≤ funding z + input z)
    (hw : ∀ z, 0 < z → z ≤ Fund.q →
      budgetU θ R S N z + spend f Yr Yi z ≤ funding z + input z + freeCost θ)
    (hcap : b + (m:ℝ)*max l 0/4 + sp.moment input + 39/20*max (-l) 0 ≤ cap) :
    Pay sp (cost m b l (rise sp.moment Yr Yi))
      (pay sp.moment l k R S Yr Yi) (cap + sp.moment funding) θ f := by
  let a := max (-l) 0
  have hy := cost_step sp (a:=a) (le_max_right _ _) hh hk (R:=R) (S:=S)
    (P:=liftFun R Yr k) (Q:=liftFun S Yi k) (X:=spend f Yr Yi)
    (Z:=fun z => funding z + input z)
    (fun z hz hq => join_ends (le_max_right _ _) ht hk hu h0 h1 hj (hQ z)
      (hv z hz hq) (hw z hz hq))
  rw [spend_eq,sp.moment_add funding] at hy
  unfold Pay cost pay
  dsimp only [a] at hy
  linarith only [hy,hcap]

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

def negFee (v : Entry) (z : ℝ) := 49/200 * max 0 (v.e z)
def oneTier (θ j : ℝ) : Prop := θ = 1 ∧ j = 9/20
def req (v : Entry) (s : Bool) : Menu :=
  if s then standardMenu v plainTiers (fun _ => 0)
  else standardMenu v oneTier (negFee v)

def toll (v : Entry) (s : Bool) (z : ℝ) :=
  if s then 9/40*v.x z + 7/25*v.e z^2
  else 3/10*v.x z + 7/25*v.e z^2 + 9/20*v.J z + negFee v z

variable {n m : ℕ} {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {d t : Fin n → Bool} {c : Fin n → Chart}

def due (c : Fin n → Chart) (d : Fin n → Bool) (z : ℝ) :=
  ∑ i, toll (c i).entry (d i) z

def covers (sp : SpeSplit A (bias A)) (v : Entry) (s : Bool)
    (M L cap : ℝ) : Prop :=
  ∀ b : ℝ, (b = 1/4 ∨ b = -(13/20)) →
    M-L+sp.moment (toll v s)+(if s then b*L else 0) ≤ cap

theorem extract_input {s : Bool} {p : Chart} {cap : ℝ}
    (hp : Chart.cond p.entry) (h : Offers sp p cap (req p.entry s)) :
    ∃ M L, Duo sp p M L ∧ covers sp p.entry s M L cap := by
  cases s with
  | false =>
    change Offers sp p cap (standardMenu p.entry oneTier (negFee p.entry)) at h
    obtain ⟨M,L,hd,_,hb⟩ := h.to_rates
    refine ⟨M,L,hd,?_⟩
    intro b _
    have hc := hb 1 (9/20) ⟨rfl,rfl⟩
    have he : toll p.entry false = fun z =>
        rates p.entry 1 (9/20) z + negFee p.entry z := by
      funext z
      simp only [toll,rates,Bool.false_eq_true,↓reduceIte]
      ring
    rw [he]
    simpa only [Pay, one_mul, Bool.false_eq_true,↓reduceIte, add_zero] using hc
  | true =>
    change Offers sp p cap (standardMenu p.entry plainTiers (fun _ => 0)) at h
    obtain ⟨M,L,hd,_,hb⟩ := h.to_rates
    refine ⟨M,L,hd,?_⟩
    rintro b (rfl|rfl)
    · have hc := hb (3/4) 0 ⟨Or.inl rfl,rfl⟩
      have he : toll p.entry true = fun z => rates p.entry (3/4) 0 z + 0 := by
        funext z
        simp only [toll,rates,↓reduceIte]
        ring
      rw [he,ite_eq_left rfl]
      unfold Pay at hc
      linarith only [hc]
    · have hc := hb (33/20) 0 ⟨Or.inr rfl,rfl⟩
      have he : sp.moment (toll p.entry true) ≤
          sp.moment (fun z => rates p.entry (33/20) 0 z + 0) := by
        refine Fund.moment_mono_pos sp ?_
        intro z hz hq
        have hx : 0 ≤ p.entry.x z := (Budget.line_range hp.2 ⟨hz.le,hq⟩).1
        simp only [toll,rates,↓reduceIte]
        linarith only [hx]
      rw [ite_eq_left rfl]
      unfold Pay at hc
      linarith only [hc,he]

theorem pos_sum_eq (d : Fin n → Bool) (L : Fin n → ℝ) (hm : 0 < m) :
    ∑ i ∈ posIndices d, L i = (m:ℝ) * center (weight m d) L := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [center_eq, ← mul_assoc, mul_one_div_cancel hp.ne',one_mul]

theorem cover_sum {M L cap : Fin n → ℝ} (hm : 0 < m)
    (h : ∀ i, covers sp (c i).entry (d i) (M i) (L i) (cap i))
    (b : ℝ) (hb : b = 1/4 ∨ b = -(13/20)) :
    (∑ i, (M i-L i)) + sp.moment (due c d) +
      b*((m:ℝ)*center (weight m d) L) ≤ ∑ i, cap i := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i b hb)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.mul_sum] at hh
  rw [← pos_sum_eq d L hm]
  unfold due
  rw [sp.moment_sum (fun i => toll (c i).entry (d i))]
  exact hh

theorem input_cover {M L cap : Fin n → ℝ} (hm : 3 ≤ m)
    (h : ∀ i, covers sp (c i).entry (d i) (M i) (L i) (cap i)) :
    (∑ i, (M i-L i)) + (m:ℝ)*max (center (weight m d) L) 0/4 +
      sp.moment (due c d) + 39/20*max (-center (weight m d) L) 0 ≤ ∑ i, cap i := by
  have hp : 0 < m := by omega
  rcases le_total 0 (center (weight m d) L) with hl|hl
  · rw [max_eq_left hl,max_eq_right (neg_nonpos.mpr hl)]
    linarith only [cover_sum hp h (1/4) (Or.inl rfl)]
  · rw [max_eq_right hl,max_eq_left (neg_nonneg.mpr hl)]
    have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith only [cover_sum hp h (-(13/20)) (Or.inr rfl),
      mul_le_mul_of_nonpos_right hm' hl]

theorem take_input (cap : Fin n → ℝ) (hm : 3 ≤ m)
    (hc : ∀ i, Chart.cond (c i).entry)
    (h : ∀ i, Offers sp (c i) (cap i) (req (c i).entry (d i))) :
    ∃ M L : Fin n → ℝ, (∀ i, Duo sp (c i) (M i) (L i)) ∧
      (∑ i, (M i-L i)) + (m:ℝ)*max (center (weight m d) L) 0/4 +
      sp.moment (due c d) + 39/20*max (-center (weight m d) L) 0 ≤ ∑ i, cap i := by
  choose M L hm' hq using fun i => extract_input (hc i) (h i)
  exact ⟨M,L,hm',input_cover hm hq⟩

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree Finset

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}

def kappa (m : ℕ) (k : ℝ) := 1+(1-1/(m:ℝ))*(k-1)
def hRow (m : ℕ) (c : Fin n → Chart) (d : Fin n → Bool) (z : ℝ) :=
  1/(m:ℝ)*∑ i ∈ negIndices d, (c i).entry.b z

def nCol (m : ℕ) (c : Fin n → Chart) (d t : Fin n → Bool) (z : ℝ) :=
  1/(m:ℝ)*∑ i ∈ negIndices d, bandSign (t i) * ((c i).entry.a z-(c i).entry.a 0)

def jCol (m : ℕ) (c : Fin n → Chart) (d t : Fin n → Bool) :=
  1/(m:ℝ)*∑ i ∈ negIndices d, bandSign (t i) * (c i).entry.a 0

theorem split_sum (d : Fin n → Bool) (f : Fin n → ℝ) :
    ∑ i, f i = ∑ i ∈ posIndices d, f i + ∑ i ∈ negIndices d, f i := by
  unfold posIndices negIndices
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases d i <;> simp

theorem signed_sum (d : Fin n → Bool) (f : Fin n → ℝ) :
    ∑ i, bandSign (d i) * f i = ∑ i ∈ posIndices d, f i - ∑ i ∈ negIndices d, f i := by
  unfold posIndices negIndices
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases d i <;> simp [bandSign]

theorem row_sum (ha : v.a = Chart.row c d) (h0 : v.a 0 = 1) (z : ℝ) :
    v.a z-1 = -z*((∑ i ∈ posIndices d, (c i).entry.b z) -
        ∑ i ∈ negIndices d, (c i).entry.b z) := by
  have hs : ∑ i, bandSign (d i)=1 := by
    simpa only [ha, Chart.row, zero_mul, sub_zero, mul_one] using h0
  rw [← signed_sum d (fun i => (c i).entry.b z),ha, Chart.row]
  simp_rw [mul_sub,mul_one,mul_left_comm (bandSign _) z]
  rw [sum_sub_distrib,← Finset.mul_sum,hs]
  ring

theorem yr_eq (hm : 0 < m) (hc : (posIndices d).card = m)
    (ha : v.a = Chart.row c d) (h0 : v.a 0 = 1) (z : ℝ) :
    yr m c d v z=(1-1/(m:ℝ))*(v.a z-1) + z*hRow m c d z := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : ∑ i ∈ posIndices d, (c i).entry.first (d i) z =
      (m:ℝ)-z*∑ i ∈ posIndices d, (c i).entry.b z := by
    have he : ∑ i ∈ posIndices d, (c i).entry.first (d i) z =
        ∑ i ∈ posIndices d, (1-z*(c i).entry.b z) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : d i = true := (mem_filter.mp hi).2
      simp only [Entry.first, hi', bandSign, ↓reduceIte, one_mul]
    rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,mul_one,← Finset.mul_sum]
  unfold yr meanR hRow
  rw [center_eq,hs]
  field_simp
  linarith only [row_sum ha h0 z]

theorem yi_eq (m : ℕ) (d : Fin n → Bool) (hb : v.b = Chart.col c t) (z : ℝ) :
    yi m c d t v z=(1-1/(m:ℝ))*v.b z+(nCol m c d t z+jCol m c d t) := by
  have hs : v.b z = (∑ i ∈ posIndices d, (c i).entry.second (t i) z) +
      ∑ i ∈ negIndices d, (c i).entry.second (t i) z := by
    rw [hb,Chart.col]
    exact split_sum d _
  have hn : nCol m c d t z+jCol m c d t =
      1/(m:ℝ)*∑ i ∈ negIndices d, (c i).entry.second (t i) z := by
    unfold nCol jCol Entry.second
    simp only [mul_sub, sum_sub_distrib]
    ring
  unfold yi meanI
  rw [center_eq,hn,hs]
  ring

theorem qi_eq (m : ℕ) (k : ℝ) (d : Fin n → Bool) (hb : v.b = Chart.col c t) (z : ℝ) :
    liftFun v.b (yi m c d t v) k z =
      kappa m k*v.b z+(k-1)*(nCol m c d t z+jCol m c d t) := by
  rw [liftFun,yi_eq m d hb]
  unfold kappa
  ring

theorem kappa_range {k : ℝ} (hk : GoodK m k) :
    0 ≤ kappa m k ∧ kappa m k ≤ k := by
  have hm : 3 ≤ (m:ℝ) := by exact_mod_cast hk.1
  have hw : 1/(m:ℝ) ≤ 1 := (div_le_one (by linarith : 0 < (m:ℝ))).mpr (by linarith)
  have h0 : 0 ≤ 1/(m:ℝ) := by positivity
  have hp := hk.lower
  unfold kappa
  constructor
  · exact add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hw) (by linarith))
  · linarith only [mul_nonneg h0 (show 0 ≤ k-1 by linarith)]

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

variable {n m : ℕ} {W : Type*} [Fintype W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}

def endFee (v : Entry) (θ J z : ℝ) :=
  rates v θ J z + (20/9*J)*extraPay v z

theorem tier_bounds {θ J : ℝ} (h : strongTiers θ J) :
    0 ≤ θ ∧ θ ≤ 33/20 ∧ 0 ≤ J := by
  rcases h with ⟨h|h,rfl⟩|⟨h|h,rfl⟩ <;> rw [h] <;> norm_num

theorem fee_extra (v : Entry) {z : ℝ} (hu : z ≤ Fund.q) :
    outNeg v z ≤ extraPay v z := by
  have he : 0 ≤ wStar z := by
    unfold wStar
    exact le_min (le_max_left _ _) (by unfold Fund.q at hu; linarith)
  unfold extraPay
  refine le_add_of_nonneg_right ?_
  split
  · exact mul_nonneg he (abs_nonneg _)
  exact le_rfl

theorem fee_nonneg (v : Entry) {z : ℝ} (hu : z ≤ Fund.q) :
    0 ≤ extraPay v z := by
  refine le_trans ?_ (fee_extra v hu)
  unfold outNeg
  positivity

theorem fee_menus {p : Chart} {a b cap : ℝ} (hd : Duo sp p a b)
    (hb : b ≤ sp.moment p.entry.b)
    (hp : ∀ θ J, strongTiers θ J → Pay sp a b cap θ (endFee p.entry θ J)) :
    ∀ menu, OddMenus p.entry menu → Offers sp p cap menu := by
  rintro _ (rfl|rfl|rfl)
  · refine Offers.of_rates hd hb ?_
    intro θ J ht
    apply (hp θ J ht).weaken
    intro z _ hu
    unfold endFee
    exact add_le_add le_rfl (mul_nonneg (mul_nonneg (by norm_num) (tier_bounds ht).2.2)
      (fee_nonneg p.entry hu))
  · refine Offers.of_rates hd hb ?_
    rintro θ _ ⟨ht,rfl⟩
    apply (hp θ (9/20) (Or.inr ⟨ht,rfl⟩)).weaken
    intro z _ hu
    unfold endFee
    rw [show (20:ℝ)/9*(9/20)=1 by norm_num,one_mul]
    exact add_le_add le_rfl (fee_extra p.entry hu)
  · refine Offers.of_rates hd hb ?_
    rintro _ _ ⟨rfl,rfl⟩
    have h := hp 1 (9/20) (Or.inr ⟨Or.inr rfl,rfl⟩)
    apply h.weaken
    intro z _ _
    rw [endFee,show (20:ℝ)/9*(9/20)=1 by norm_num,one_mul]

structure TwoEnds (m : ℕ) (d t : Fin n → Bool) (c : Fin n → Chart)
    (v : Entry) (funding : ℝ → ℝ) (θ J k : ℝ) : Prop where
  good : GoodK m k
  small : k ≤ 8/3
  imbalance : (k-1)*|jCol m c d t| ≤ k/3
  main : ∀ z, 0 < z → z ≤ Fund.q →
    budgetV θ k v.a v.b (yr m c d v) (yi m c d t v) z +
      spend (endFee v θ J) (yr m c d v) (yi m c d t v) z ≤ funding z + due c d z
  aux : ∀ z, 0 < z → z ≤ Fund.q →
    budgetU θ v.a v.b (nCol m c d t) z +
      spend (endFee v θ J) (yr m c d v) (yi m c d t v) z ≤ funding z + due c d z + freeCost θ

theorem TwoEnds.give [Nonempty W] {θ J k : ℝ} {funding : ℝ → ℝ}
    (h : TwoEnds m d t c v funding θ J k)
    (ht : strongTiers θ J) (hb : v.b = Chart.col c t)
    (M L : Fin n → ℝ) {cap : ℝ}
    (hcap : (∑ i, (M i-L i)) + (m:ℝ)*max (center (weight m d) L) 0/4 +
      sp.moment (due c d) + 39/20*max (-center (weight m d) L) 0 ≤ cap) :
    Pay sp (expense sp.moment m d t c v M L) (rebate sp.moment m k d t c v L)
      (cap+sp.moment funding) θ (endFee v θ J) := by
  obtain ⟨h0,h1,_⟩ := tier_bounds ht
  obtain ⟨hκ,hκ'⟩ := kappa_range h.good
  exact finish_bill sp h0 h1 h.good.lower h.small hκ hκ' h.imbalance
    (qi_eq m k d hb) h.main h.aux hcap

theorem pay_shrink {a b b' cap θ : ℝ} {f : ℝ → ℝ}
    (h : Pay sp a b cap θ f) (ht : 0 ≤ θ) (hl : b ≤ b') :
    Pay sp a b' cap θ f := by
  unfold Pay at *
  linarith only [h,mul_le_mul_of_nonneg_left hl ht]

theorem offer [Nonempty W] (cap : Fin n → ℝ) (funding : ℝ → ℝ)
    (hval : (Chart.node n d t c v).ValidTree)
    (hc : (posIndices d).card = m) (h0 : v.a 0 = 1)
    (hin : ∀ i, Offers sp (c i) (cap i) (req (c i).entry (d i)))
    (k k' : ℝ) (hg : GoodK m k) (hg' : GoodK m k')
    (he : ∀ θ J, strongTiers θ J →
      TwoEnds m d t c v funding θ J k ∨ TwoEnds m d t c v funding θ J k') :
    ∀ menu, OddMenus v menu → Offers sp (Chart.node n d t c v)
      ((∑ i, cap i)+sp.moment funding) menu := by
  rw [Chart.ValidTree] at hval
  obtain ⟨M,L,hd,hc'⟩ := take_input cap hg.1 (fun i => (hval.1 i).cond_at) hin
  have ha := hval.2.2.1
  have hb := hval.2.2.2
  obtain ⟨hd0,hb0⟩ := node_duo M L hg hd hc ha hb h0
  obtain ⟨hd1,hb1⟩ := node_duo M L hg' hd hc ha hb h0
  apply fee_menus (combine hd0 hd1) (max_le hb0 hb1)
  intro θ J ht
  rcases he θ J ht with h|h
  · exact pay_shrink (h.give ht hb M L hc') (tier_bounds ht).1 (le_max_left _ _)
  · exact pay_shrink (h.give ht hb M L hc') (tier_bounds ht).1 (le_max_right _ _)

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

variable {n : ℕ}

def livePos (c : Fin n → Chart) (d : Fin n → Bool) :=
  posIndices d ∩ Shape.live (fun i => (c i).shape)

def liveNeg (c : Fin n → Chart) (d : Fin n → Bool) :=
  negIndices d ∩ Shape.live (fun i => (c i).shape)

def Cases (m P N : ℕ) (j : ℝ) : Prop :=
  (m=3 ∧ ((P=2 ∧ N=1 ∧ |j| ≤ 1/3) ∨
    (P=3 ∧ N=1 ∧ |j| ≤ 2/3) ∨
    (P=2 ∧ N=2 ∧ |j| ≤ 2/3) ∨
    (P=3 ∧ N=2 ∧ |j| ≤ 2/3))) ∨
  (4 ≤ m ∧ P ≤ m ∧ N ≤ m-1 ∧ 2*m-3 ≤ P+N ∧ |j| ≤ 1-1/(m:ℝ))

structure Config (m : ℕ) (d t : Fin n → Bool) (c : Fin n → Chart)
    (v : Entry) (χ ω : ℝ) : Prop where
  valid : (Chart.node n d t c v).ValidTree
  one : v.a 0 = 1
  positive : (posIndices d).card = m
  χ0 : 1 ≤ χ
  ω0 : 20/9 ≤ ω
  dead : ∀ i, ¬ (c i).shape.Active →
    (c i).entry.b = (fun _ => 0) ∧ (c i).entry.a = (fun _ => (c i).entry.a 0)
  count : (∑ i, (c i).act) =
    ((livePos c d).card:ℝ) + ((liveNeg c d).card:ℝ)
  shape : Cases m (livePos c d).card (liveNeg c d).card (jCol m c d t)

universe u
def Reduction : Prop :=
  ∀ {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry} {χ ω : ℝ},
    Config m d t c v χ ω →
    ∀ {W : Type u} [Fintype W] [Nonempty W] {A : W → W → Prop}
      (sp : SpeSplit A (bias A)) (cap : Fin n → ℝ),
    (∀ i, Offers sp (c i) (cap i) (req (c i).entry (d i))) →
    ∀ menu, OddMenus v menu → Offers sp (Chart.node n d t c v)
        ((∑ i, cap i)+sp.moment ((Chart.node n d t c v).charge χ ω)) menu

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

def blend (a b t : ℝ) := (1-t)*a+t*b
def Line (f : ℝ → ℝ) : Prop := ∀ a b t, f (blend a b t) = blend (f a) (f b) t
def Bow (f : ℝ → ℝ) : Prop :=
  ∀ a b t, 0 ≤ t → t ≤ 1 → f (blend a b t) ≤ blend (f a) (f b) t

variable {f g : ℝ → ℝ} {a b t c : ℝ}

theorem line_var : Line (fun x => x) := fun _ _ _ => rfl
theorem line_const (a : ℝ) : Line (fun _ => a) := by
  intro x y t
  unfold blend
  ring

theorem Line.add (hf : Line f) (hg : Line g) : Line (fun x => f x + g x) := by
  intro x y t
  dsimp only
  rw [hf x y, hg x y]
  unfold blend
  ring

theorem Line.sub (hf : Line f) (hg : Line g) : Line (fun x => f x - g x) := by
  intro x y t
  dsimp only
  rw [hf x y,hg x y]
  unfold blend
  ring

theorem Line.scale (c : ℝ) (hf : Line f) : Line (fun x => c * f x) := by
  intro x y t
  dsimp only
  rw [hf x y]
  unfold blend
  ring

theorem Line.mult (c : ℝ) (hf : Line f) : Line (fun x => f x * c) := by
  simpa only [mul_comm c] using hf.scale c

theorem Line.bow (hf : Line f) : Bow f :=
  fun a b t _ _ => le_of_eq (hf a b t)

theorem blend_le {x y : ℝ} (h0 : 0 ≤ t) (hu : t ≤ 1)
    (ha : x ≤ a) (hb : y ≤ b) :
    blend x y t ≤ blend a b t := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hb h0)

theorem blend_sq (a b : ℝ) (h0 : 0 ≤ t) (hu : t ≤ 1) :
    (blend a b t)^2 ≤ blend (a^2) (b^2) t := by
  unfold blend
  linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]

theorem Line.sq (hf : Line f) : Bow (fun x => (f x)^2) := by
  intro a b t ht hu
  dsimp only
  rw [hf a b]
  exact blend_sq _ _ ht hu

theorem Line.mul_var (hf : Line f) (hm : Monotone f) : Bow (fun x => f x * x) := by
  intro a b t ht hu
  have h : 0 ≤ (f b - f a)*(b-a) := by
    rcases le_total a b with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)
  dsimp only
  rw [hf a b]
  unfold blend
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) h]

theorem Bow.add (hf : Bow f) (hg : Bow g) : Bow (fun x => f x + g x) := by
  intro a b t h0 hu
  refine (add_le_add (hf a b t h0 hu) (hg a b t h0 hu)).trans_eq ?_
  unfold blend
  ring

theorem Bow.sub (hf : Bow f) (hg : Line g) : Bow (fun x => f x - g x) := by
  intro a b t h0 hu
  dsimp only
  rw [hg a b]
  refine (sub_le_sub (hf a b t h0 hu) le_rfl).trans_eq ?_
  unfold blend
  ring

theorem Bow.sup (hf : Bow f) (hg : Bow g) : Bow (fun x => max (f x) (g x)) := by
  intro a b t h0 hu
  exact max_le ((hf a b t h0 hu).trans (blend_le h0 hu (le_max_left _ _) (le_max_left _ _)))
    ((hg a b t h0 hu).trans (blend_le h0 hu (le_max_right _ _) (le_max_right _ _)))

theorem Bow.scale (hc : 0 ≤ c) (hf : Bow f) : Bow (fun x => c * f x) := by
  intro a b t h0 hu
  refine (mul_le_mul_of_nonneg_left (hf a b t h0 hu) hc).trans_eq ?_
  unfold blend
  ring

theorem Bow.div (hc : 0 ≤ c) (hf : Bow f) : Bow (fun x => f x / c) := by
  intro a b t h0 hu
  refine (div_le_div_of_nonneg_right (hf a b t h0 hu) hc).trans_eq ?_
  unfold blend
  ring

theorem Bow.sq (hf : Bow f) (hn : ∀ x, 0 ≤ f x) : Bow (fun x => (f x)^2) := by
  intro a b t h0 hu
  exact (pow_le_pow_left₀ (hn _) (hf a b t h0 hu) 2).trans (blend_sq _ _ h0 hu)

theorem Bow.pos_sq (hf : Bow f) : Bow (fun x => (max 0 (f x))^2) :=
  (((line_const 0).bow.sup hf).sq fun _ => le_max_left _ _)

theorem Bow.ends {x : ℝ} (hf : Bow f) (ha : a ≤ x) (hb : x ≤ b) :
    f x ≤ max (f a) (f b) := by
  rcases eq_or_lt_of_le (ha.trans hb) with he|he
  · rw [show x = a by linarith]
    exact le_max_left _ _
  let t := (x-a)/(b-a)
  have hp := sub_pos.mpr he
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hp.le
  have hu : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hx : blend a b t = x := by unfold blend t; field_simp; ring
  have h := hf a b t h0 hu
  rw [hx] at h
  exact (h.trans (blend_le h0 hu (le_max_left _ (f b)) (le_max_right (f a) _))).trans_eq
    ((line_const _ a b t).symm)

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

theorem sq_cost {k : ℝ} (hk : 0 < k) (x y : ℝ) :
    y*x - k*x^2 ≤ y^2/(4*k) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*k)).mpr
  linarith only [sq_nonneg (2*k*x-y)]

theorem sq_pos_cost {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (y : ℝ) :
    y*x - k*x^2 ≤ (max 0 y)^2/(4*k) := by
  refine le_trans ?_ (sq_cost hk x (max 0 y))
  exact sub_le_sub (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) le_rfl

structure Imag where
  p : ℝ
  y : ℝ
  t : ℝ
  θ : ℝ
  h : ℝ
  η : ℝ
  r : ℝ
  K : ℝ

namespace Imag

variable (i : Imag)

structure Ok : Prop where
  p0 : 0 ≤ i.p
  y0 : 0 ≤ i.y
  k : i.p < i.K
  hu : i.h ≤ 2
  r0 : 1/2 ≤ i.r
  r1 : i.r ≤ 1

def pos (x : ℝ) :=
  i.p*x^2 + (2*i.y+3/10*i.θ-i.h)*x +
    (max 0 (2*i.p*x+2*i.y-i.h-i.η))^2 / (4*(i.K-i.p))
def mid (x : ℝ) :=
  (2*i.r-1)*i.p*x^2 + (2*i.r*i.y+3/10*i.θ-i.r*i.h-(1-i.r)/2)*x
def neg (x : ℝ) :=
  (3/10*i.θ-1/2-3/2*i.r)*x +
    (max 0 (i.θ+2*i.y-2-2*i.K*x))^2 / (4*(i.K-i.p))
def upper (x : ℝ) :=
  i.t + max (max (i.pos x) (i.mid x)) (i.neg x)

def actual (x B : ℝ) :=
  i.p*B^2 + 2*i.y*|B| + i.t - i.h*B + (i.θ-i.h)*max (-B) 0 + 3/10*i.θ*x -
    (i.K*(B-x)^2+1/2*|B-x| + 3/2*max 0 (i.r*x-B)-(1/2-i.η)*max 0 (B-x))

theorem pos_le (x : ℝ) : i.t+i.pos x ≤ i.upper x := add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))

theorem mid_le (x : ℝ) : i.t+i.mid x ≤ i.upper x := add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))

theorem neg_le (x : ℝ) : i.t+i.neg x ≤ i.upper x := add_le_add le_rfl (le_max_right _ _)

variable {i} {x B : ℝ}

theorem Ok.positive (hi : i.Ok) (hx : 0 ≤ x) (he : x ≤ B) :
    i.actual x B ≤ i.upper x := by
  apply le_trans _ (i.pos_le x)
  have hb := hx.trans he
  have ht := sub_nonneg.mpr he
  have hy := sq_pos_cost (sub_pos.mpr hi.k) ht (2*i.p*x+2*i.y-i.h-i.η)
  unfold actual pos
  rw [abs_of_nonneg hb, max_eq_right (neg_nonpos.mpr hb),
    abs_of_nonneg ht, max_eq_right ht]
  linarith only [hy,le_max_left (0:ℝ) (i.r*x-B)]

theorem Ok.negative (hi : i.Ok) (hx : 0 ≤ x) (hb : B ≤ 0) :
    i.actual x B ≤ i.upper x := by
  apply le_trans _ (i.neg_le x)
  have ht := sub_nonpos.mpr (hb.trans hx)
  have hy := sq_pos_cost (sub_pos.mpr hi.k) (neg_nonneg.mpr hb)
    (i.θ+2*i.y-2-2*i.K*x)
  unfold actual neg
  rw [abs_of_nonpos hb, max_eq_left (neg_nonneg.mpr hb),
    abs_of_nonpos ht, max_eq_left ht]
  linarith only [hy, le_max_right (0:ℝ) (i.r*x-B),
    mul_nonneg (hi.p0.trans hi.k.le) (sq_nonneg x)]

theorem Ok.middle (hi : i.Ok) (hx : 0 ≤ x) (hb : 0 ≤ B) (he : B ≤ x) :
    i.actual x B ≤ i.upper x := by
  have ht := sub_nonpos.mpr he
  have hy := mul_nonneg (sub_nonneg.mpr hi.k.le) (sq_nonneg (B-x))
  unfold actual
  rw [abs_of_nonneg hb, max_eq_right (neg_nonpos.mpr hb),
    abs_of_nonpos ht, max_eq_left ht]
  let a := i.h - 2*i.p*x - 2*i.y - 1/2
  rcases le_total a 0 with ha|ha
  · apply le_trans _ (i.pos_le x)
    have hq := div_nonneg (sq_nonneg (max 0 (2*i.p*x+2*i.y-i.h-i.η)))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr hi.k.le))
    have hw := mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr he)
    unfold pos
    dsimp only [a] at hw
    linarith only [hy,hw,hq,le_max_left (0:ℝ) (i.r*x-B)]
  · apply le_trans _ (i.mid_le x)
    have hu : a ≤ 3/2 := by
      unfold a
      linarith only [hi.hu,hi.y0,mul_nonneg hi.p0 hx]
    have hv : x-B ≤ (1-i.r)*x + max 0 (i.r*x-B) := by
      linarith only [le_max_right (0:ℝ) (i.r*x-B)]
    have hw := mul_le_mul_of_nonneg_left hv ha
    have hs := mul_le_mul_of_nonneg_right hu (le_max_left (0:ℝ) (i.r*x-B))
    unfold mid
    dsimp only [a] at hw hs
    linarith only [hy,hw,hs]

theorem Ok.bound (hi : i.Ok) (hx : 0 ≤ x) (B : ℝ) :
    i.actual x B ≤ i.upper x := by
  rcases le_total B 0 with h|h
  · exact hi.negative hx h
  rcases le_total B x with he|he
  · exact hi.middle hx h he
  exact hi.positive hx he

theorem Ok.convex (hi : i.Ok) : Bow i.upper := by
  have hd : 0 ≤ 4*(i.K-i.p) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hi.k.le)
  have hp : Bow i.pos :=
    ((line_var.sq.scale hi.p0).add (line_var.scale _).bow).add
      ((((((line_var.scale _).add (line_const _)).sub (line_const _)).sub
        (line_const _)).bow.pos_sq).div hd)
  have hm : 0 ≤ (2*i.r-1)*i.p := mul_nonneg (by linarith only [hi.r0]) hi.p0
  have hq : Bow i.mid := (line_var.sq.scale hm).add (line_var.scale _).bow
  have hn : Bow i.neg :=
    (line_var.scale _).bow.add (((line_const _).sub (line_var.scale _)).bow.pos_sq.div hd)
  exact (line_const _).bow.add ((hp.sup hq).sup hn)

theorem Ok.ends (hi : i.Ok) {a b : ℝ} {f : ℝ → ℝ} (hf : Line f)
    (hx : 0 ≤ x) (h1 : a ≤ x) (h2 : x ≤ b) (B : ℝ) :
    i.actual x B - f x ≤ max (i.upper a - f a) (i.upper b - f b) :=
  (sub_le_sub (hi.bound hx B) le_rfl).trans ((hi.convex.sub hf).ends h1 h2)

end Imag
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  v : ℝ
  u : ℝ
  j : ℝ

namespace Quad
variable (r : Quad)

def residue := 1 - r.u*r.v
def det := r.residue - r.c*r.v
def weight := 1/r.v
def P := r.a + r.b^2*r.v/r.det
def Q := r.residue*r.b*r.j/r.det
def T := r.residue*r.c*r.j^2/r.det

def actual (B N j : ℝ) :=
  r.a*B^2+2*r.b*B*(N+j)+r.c*(N+j)^2 + r.u*N^2

structure Ok : Prop where
  a0 : 0 ≤ r.a
  b0 : 0 ≤ r.b
  c0 : 0 ≤ r.c
  v0 : 0 < r.v
  j0 : 0 ≤ r.j
  det0 : 0 < r.det

variable {r}
theorem Ok.P0 (hr : r.Ok) : 0 ≤ r.P := add_nonneg hr.a0 (div_nonneg (mul_nonneg (sq_nonneg _) hr.v0.le) hr.det0.le)

theorem Ok.res (hr : r.Ok) : 0 ≤ r.residue := by
  have h := hr.det0
  rw [det] at h
  linarith only [h,mul_nonneg hr.c0 hr.v0.le]

theorem Ok.Q0 (hr : r.Ok) : 0 ≤ r.Q :=
  div_nonneg (mul_nonneg (mul_nonneg hr.res hr.b0) hr.j0) hr.det0.le

theorem Ok.gap (hr : r.Ok) : 0 < r.weight-r.u-r.c := by
  have hv := hr.v0
  have hd := hr.det0
  unfold det residue at hd
  unfold weight
  field_simp
  linarith only [hd]

theorem Ok.loss (hr : r.Ok) (Y N : ℝ) :
    2*Y*N-(r.weight-r.u-r.c)*N^2 ≤ Y^2*r.v/r.det := by
  refine (sq_cost hr.gap N (2*Y)).trans_eq ?_
  have hv := hr.v0
  have hd := hr.det0
  have he : r.weight-r.u-r.c=r.det/r.v := by
    unfold weight det residue
    field_simp
  rw [he]
  field_simp
  ring

theorem Ok.complete (hr : r.Ok) (B N j : ℝ) :
    r.actual B N j - r.weight*N^2 ≤
      r.P*B^2+(r.residue/r.det)*(2*r.b*B*j+r.c*j^2) := by
  have he : r.P*B^2+(r.residue/r.det)*(2*r.b*B*j+r.c*j^2) =
      r.a*B^2 + 2*r.b*B*j+r.c*j^2 + (r.b*B+r.c*j)^2*r.v/r.det := by
    have hd := hr.det0
    unfold P
    field_simp
    unfold det
    ring
  rw [he]
  unfold actual
  linarith only [hr.loss (r.b*B+r.c*j) N]

theorem Ok.reduce (hr : r.Ok) {j : ℝ} (hj : |j| ≤ r.j) (B N : ℝ) :
    r.actual B N j ≤ r.weight*N^2 + (r.P*B^2+2*r.Q*|B|+r.T) := by
  have h1 : B*j ≤ |B| *r.j := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hj (abs_nonneg B)
  have h2 : j^2 ≤ r.j^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg j) hj 2
  have h3 : 2*r.b*B*j+r.c*j^2 ≤ 2*r.b*|B| *r.j+r.c*r.j^2 := by
    linarith only [mul_le_mul_of_nonneg_left h1 hr.b0,mul_le_mul_of_nonneg_left h2 hr.c0]
  have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg hr.res hr.det0.le)
  have h5 := hr.complete B N j
  have h6 : r.residue/r.det*(2*r.b*|B| *r.j+r.c*r.j^2)=2*r.Q*|B|+r.T := by
    unfold Q T
    ring
  linarith only [h4,h5,h6]

def imag (q : Quad) (θ h η r K : ℝ) : Imag :=
  ⟨q.P,q.Q,q.T,θ,h,η,r,K⟩

theorem Ok.imag {r₀ : Quad} {h r K : ℝ} (hr : r₀.Ok) (θ η : ℝ)
    (hh : h ≤ 2) (h0 : 1/2 ≤ r) (h1 : r ≤ 1) (hp : r₀.P < K) :
    (r₀.imag θ h η r K).Ok := ⟨hr.P0,hr.Q0,hp,hh,h0,h1⟩

end Quad
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

structure RealRow where
  z : ℝ
  w : ℝ
  π : ℝ
  ν : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  p : ℝ
  i : ℝ
  K : ℝ

namespace RealRow

variable (r : RealRow)

def delta := r.K-r.a
def tau := r.w*r.ν*(r.z*r.c+r.b^2/r.delta)
def eta := 7/25-r.tau

def L0 (X : ℝ) := r.e + r.b*X
def M0 (X : ℝ) := (r.e+r.w*r.p)+(r.b+r.w*r.c)*X
def L1 := 2*(r.z*r.a)-r.e
def M1 := 2*(r.z*r.a+r.w*r.b)-(r.e+r.w*r.p)

def above (X : ℝ) :=
  (max 0 (max (r.z*(r.L0 X-Fund.c r.z)) (r.z*(r.L1-Fund.c r.z))))^2 / (7/25)
def below (X : ℝ) :=
  (max 0 (max (r.z*(r.M0 X-Fund.c r.z) - 49/400) (r.z*(r.M1-Fund.c r.z))))^2 / r.eta

def bar := 1-(1-2*r.w)*(r.z/Fund.q)
def high :=
  max 0 (4*r.z*(r.z*r.a)*(r.bar-r.w)-(9/40+2*r.z*r.e)*r.bar)
def low (X : ℝ) :=
  (9/40+2*r.z*r.L0 X)*(1-r.z/Fund.q)

def limit (X T : ℝ) :=
  r.w*(r.i+2*(r.z*r.p)*X + r.z*r.c*X^2) - 21/40*X +
  max r.high (r.low X*T) + r.π*r.above X+r.ν*r.below X

def cap :=
  max (max (r.limit 0 0) (r.limit ((1-2*r.z)*r.ν) r.ν)) (r.limit r.ν r.ν)

structure Ok : Prop where
  z0 : 0 < r.z
  z1 : r.z ≤ Fund.q
  w0 : 0 < r.w
  w1 : r.w ≤ 1/3
  p0 : 0 ≤ r.π
  n0 : 0 ≤ r.ν
  a0 : 0 ≤ r.a
  b0 : 0 ≤ r.b
  c0 : 0 ≤ r.c
  e0 : 0 ≤ r.e
  de : 0 < r.delta
  et : 0 < r.eta

variable {r} {f : ℝ → ℝ}

theorem line_L0 (r : RealRow) (hf : Line f) :
    Line (fun x => r.L0 (f x)) := (line_const _).add (hf.scale _)

theorem line_M0 (r : RealRow) (hf : Line f) :
    Line (fun x => r.M0 (f x)) := (line_const _).add (hf.scale _)

theorem line_low (r : RealRow) (hf : Line f) :
    Line (fun x => r.low (f x)) :=
  ((line_const _).add ((line_L0 r hf).scale _)).mult _

theorem bow_above (r : RealRow) (hf : Line f) : Bow (fun x => r.above (f x)) := by
  have h1 : Line (fun x => r.z*(r.L0 (f x)-Fund.c r.z)) :=
    ((line_L0 r hf).sub (line_const _)).scale _
  exact (h1.bow.sup (line_const _).bow).pos_sq.div (by norm_num : (0:ℝ) ≤ 7/25)

theorem Ok.bow_below (hr : r.Ok) (hf : Line f) : Bow (fun x => r.below (f x)) := by
  have h1 : Line (fun x => r.z*(r.M0 (f x)-Fund.c r.z)-49/400) :=
    (((line_M0 r hf).sub (line_const _)).scale _).sub (line_const _)
  exact (h1.bow.sup (line_const _).bow).pos_sq.div hr.et.le

theorem Ok.bow_limit (hr : r.Ok) {g : ℝ → ℝ} (hf : Line f)
    (hg : Bow (fun x => r.low (f x)*g x)) :
    Bow (fun x => r.limit (f x) (g x)) := by
  have ht : Bow (fun x => r.i+2*(r.z*r.p)*f x+r.z*r.c*(f x)^2) :=
    ((line_const _).add (hf.scale _)).bow.add (hf.sq.scale (mul_nonneg hr.z0.le hr.c0))
  have hs := ht.scale hr.w0.le
  exact ((((hs.sub (hf.scale (21/40))).add ((line_const _).bow.sup hg)).add
    ((bow_above r hf).scale hr.p0)).add ((hr.bow_below hf).scale hr.n0))

theorem Ok.low_mono (hr : r.Ok) (hf : Monotone f) : Monotone (fun x => r.low (f x)) := by
  intro x y h
  have hz := sub_nonneg.mpr ((div_le_one Fund.q_pos).mpr hr.z1)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf h) hr.b0))
      (mul_nonneg (by norm_num) hr.z0.le))) hz

theorem Ok.up_limit (hr : r.Ok) {T : ℝ} (ht : T ≤ r.ν) :
    r.limit r.ν T ≤ r.limit r.ν r.ν := by
  have hz := sub_nonneg.mpr ((div_le_one Fund.q_pos).mpr hr.z1)
  have hn : 0 ≤ r.low r.ν := by
    have ht := hr.z0
    have hl : 0 ≤ r.L0 r.ν := add_nonneg hr.e0 (mul_nonneg hr.b0 hr.n0)
    exact mul_nonneg (by positivity) hz
  exact add_le_add (add_le_add (add_le_add le_rfl
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left ht hn))) le_rfl) le_rfl

theorem Ok.triangle (hr : r.Ok) {T X : ℝ} (ht0 : 0 ≤ T) (ht : T ≤ r.ν)
    (hx0 : (1-2*r.z)*T ≤ X) (hx : X ≤ r.ν) : r.limit X T ≤ r.cap := by
  have h : Bow (fun x => r.limit x T) :=
    hr.bow_limit line_var (((line_low r line_var).mult T).bow)
  have hz : 0 ≤ 1-2*r.z := by
    have hv := hr.z1
    unfold Fund.q at hv
    linarith
  let f := fun t => (1-2*r.z)*t
  have hf : Line f := line_var.scale _
  have hm : Monotone f := fun _ _ he => mul_le_mul_of_nonneg_left he hz
  have hh : Bow (fun t => r.limit (f t) t) :=
    hr.bow_limit hf ((line_low r hf).mul_var (hr.low_mono hm))
  refine (h.ends hx0 hx).trans (max_le ?_ ((hr.up_limit ht).trans (le_max_right _ _)))
  have hb := hh.ends ht0 ht
  unfold f at hb
  rw [mul_zero] at hb
  exact hb.trans (le_max_left _ _)

end RealRow
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

private theorem upper_chord {D Q B w : ℝ}
    (hd : D ≤ 2) (hq : 0 ≤ Q) (hw : 0 ≤ w)
    (hb : 2*w ≤ B) (hQ : w*Q ≤ B) :
    B*(2*D*Q-D^2) ≤ 4*(B-w)*Q := by
  have hp : 0 ≤ 2*B-w*(2+D) := by linarith only [hb,mul_le_mul_of_nonneg_left hd hw]
  have h1 := mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg D)
  have h2 := mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hd)) hp
  linarith only [h1,h2]

private theorem chord_cost {D Q B w α b : ℝ}
    (hd : D ≤ 2) (hq : 0 ≤ Q) (hw : 0 < w)
    (hb : 2*w ≤ B) (hQ : w*Q ≤ B) (ha : 0 ≤ α) :
    w*(α*(2*D*Q-D^2)-b*Q) ≤ max 0 (4*α*(B-w)-b*B) := by
  let Z := max 0 (4*α*(B-w)-b*B)
  have h0 : 0 ≤ Z := le_max_left _ _
  have h1 : 4*α*(B-w)-b*B ≤ Z := le_max_right _ _
  apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
  have h2 := mul_le_mul_of_nonneg_left (upper_chord hd hq hw.le hb hQ)
    (mul_nonneg hw.le ha)
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw.le hq)
  have h4 := mul_le_mul_of_nonneg_right hQ h0
  change _ ≤ B*Z
  linarith only [h2,h3,h4]

namespace RealRow

variable (r : RealRow)

def drift (D X Q : ℝ) :=
  r.w*(r.z*(r.z*r.a)*(2*D*Q-D^2) - (9/40+2*r.z*r.L0 X)*Q)

def L (D X : ℝ) := r.L0 X-r.z*r.a*D
def M (D X : ℝ) := r.M0 X-(r.z*r.a+r.w*r.b)*D

variable {r} {D X Q T : ℝ}

theorem Ok.bar_lower (hr : r.Ok) : 2*r.w ≤ r.bar := by
  have ha : 0 ≤ 1-2*r.w := by linarith only [hr.w1]
  have hb := (div_le_one Fund.q_pos).mpr hr.z1
  unfold bar
  linarith only [mul_le_mul_of_nonneg_left hb ha]

theorem Ok.pos_shift (hr : r.Ok) (hx : 0 ≤ X)
    (hd : D ≤ 2) (hq : 0 ≤ Q) (hQ : r.w*Q ≤ r.bar) :
    r.drift D X Q ≤ r.high := by
  have ht := chord_cost (α:=r.z*(r.z*r.a)) (b:=9/40+2*r.z*r.e) hd hq hr.w0
    hr.bar_lower hQ (mul_nonneg hr.z0.le (mul_nonneg hr.z0.le hr.a0))
  unfold drift L0 high
  refine le_trans ?_ (ht.trans_eq (by ring_nf))
  linarith only [mul_nonneg (mul_nonneg hr.w0.le hr.z0.le)
    (mul_nonneg (mul_nonneg hr.b0 hx) hq)]

theorem Ok.neg_shift (hr : r.Ok) (hx : 0 ≤ X)
    (hd : 0 ≤ D) (hq : Q ≤ 0) (hQ : -(r.w*Q) ≤ (1-r.z/Fund.q)*T) :
    r.drift D X Q ≤ r.low X*T := by
  have hb : 0 ≤ 9/40+2*r.z*r.L0 X := add_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) hr.z0.le) (add_nonneg hr.e0 (mul_nonneg hr.b0 hx)))
  have ha : 2*D*Q-D^2 ≤ 0 := sub_nonpos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hd) hq).trans (sq_nonneg D))
  have hu := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hr.w0.le (mul_nonneg hr.z0.le (mul_nonneg hr.z0.le hr.a0))) ha
  unfold drift low
  linarith only [hu,mul_le_mul_of_nonneg_left hQ hb]

theorem Ok.shift (hr : r.Ok) (hx : 0 ≤ X) (h0 : 0 ≤ D) (hd : D ≤ 2)
    (ha : -(r.w*Q) ≤ (1-r.z/Fund.q)*T) (hb : r.w*Q ≤ r.bar) :
    r.drift D X Q ≤ max r.high (r.low X*T) := by
  rcases le_total 0 Q with h|h
  · exact (hr.pos_shift hx hd h hb).trans (le_max_left _ _)
  exact (hr.neg_shift hx h0 h ha).trans (le_max_right _ _)

theorem Ok.L_bounds (hr : r.Ok) (hx : 0 ≤ X) (h0 : 0 ≤ D) (hd : D ≤ 2) :
    -r.L1 ≤ r.L D X ∧ r.L D X ≤ r.L0 X := by
  have h := mul_nonneg hr.z0.le hr.a0
  unfold L L0 L1
  constructor
  · linarith only [mul_nonneg hr.b0 hx,mul_le_mul_of_nonneg_left hd h]
  · linarith only [mul_nonneg h h0]

theorem Ok.M_bounds (hr : r.Ok) (hx : 0 ≤ X) (h0 : 0 ≤ D) (hd : D ≤ 2) :
    -r.M1 ≤ r.M D X ∧ r.M D X ≤ r.M0 X := by
  have h := add_nonneg (mul_nonneg hr.z0.le hr.a0) (mul_nonneg hr.w0.le hr.b0)
  unfold M M0 M1
  constructor
  · linarith only [mul_nonneg (add_nonneg hr.b0 (mul_nonneg hr.w0.le hr.c0)) hx,
      mul_le_mul_of_nonneg_left hd h]
  · linarith only [mul_nonneg h h0]

end RealRow
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

private theorem comp_err {A d m : ℝ} (hd : 0 < d) (e : ℝ)
    (ha : A ≤ m) (hu : 0 ≤ e) :
    2*A*e ≤ d*e^2+m^2/d := by
  have h := sq_cost hd e (2*m)
  rw [show (2*m)^2/(4*d)=m^2/d by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_right ha hu]

namespace RealRow
variable (r : RealRow)

def fee (e : ℝ) := 7/25*e^2 + 2*Fund.c r.z*r.z*|e|
def more (e : ℝ) := r.fee e + 49/200 * max 0 e

variable {r} {D X : ℝ}

theorem above_nn (r : RealRow) (X : ℝ) : 0 ≤ r.above X :=
  div_nonneg (sq_nonneg _) (by norm_num)

theorem Ok.below_nn (hr : r.Ok) (X : ℝ) : 0 ≤ r.below X :=
  div_nonneg (sq_nonneg _) hr.et.le

theorem Ok.posErr (hr : r.Ok) (hx : 0 ≤ X) (h0 : 0 ≤ D) (hd : D ≤ 2) (e : ℝ) :
    -(2*r.z*r.L D X*e) ≤ r.fee e + r.above X := by
  let m := max 0 (max (r.z*(r.L0 X-Fund.c r.z)) (r.z*(r.L1-Fund.c r.z)))
  have hp : (0:ℝ) < 7/25 := by norm_num
  obtain ⟨hlo,hhi⟩ := hr.L_bounds hx h0 hd
  change _ ≤ r.fee e + m^2/(7/25)
  unfold fee
  rcases le_total 0 e with h|h
  · rw [abs_of_nonneg h]
    have hc : r.z*(-r.L D X-Fund.c r.z) ≤ m := by
      apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _)
        : r.z*(r.L1-Fund.c r.z) ≤ m)
      exact mul_le_mul_of_nonneg_left (by linarith only [hlo]) hr.z0.le
    linarith only [comp_err hp e hc h]
  · rw [abs_of_nonpos h]
    have hc : r.z*(r.L D X-Fund.c r.z) ≤ m :=
      (mul_le_mul_of_nonneg_left (sub_le_sub hhi le_rfl) hr.z0.le).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    linarith only [comp_err hp (-e) hc (neg_nonneg.mpr h)]

theorem Ok.negErr (hr : r.Ok) (hx : 0 ≤ X) (h0 : 0 ≤ D) (hd : D ≤ 2) (e : ℝ) :
    2*r.z*r.M D X*e + r.tau*e^2 ≤ r.more e + r.below X := by
  let m := max 0 (max (r.z*(r.M0 X-Fund.c r.z)-49/400) (r.z*(r.M1-Fund.c r.z)))
  obtain ⟨hlo,hhi⟩ := hr.M_bounds hx h0 hd
  change _ ≤ r.more e + m^2/r.eta
  unfold more fee
  rcases le_total 0 e with h|h
  · rw [abs_of_nonneg h,max_eq_right h]
    have hc : r.z*(r.M D X-Fund.c r.z)-49/400 ≤ m :=
      (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub hhi le_rfl) hr.z0.le) le_rfl).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hv := comp_err hr.et e hc h
    unfold eta at hv ⊢
    linarith only [hv]
  · rw [abs_of_nonpos h,max_eq_left h]
    have hc : r.z*(-r.M D X-Fund.c r.z) ≤ m := by
      apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _)
        : r.z*(r.M1-Fund.c r.z) ≤ m)
      exact mul_le_mul_of_nonneg_left (by linarith only [hlo]) hr.z0.le
    have hv := comp_err hr.et (-e) hc (neg_nonneg.mpr h)
    unfold eta at hv ⊢
    linarith only [hv]

theorem Ok.energy (hr : r.Ok) {E H : ℝ} (he : E^2 ≤ r.w*r.ν*H) (F : ℝ) :
    2*r.b*F*E + r.z*r.c*E^2 - r.delta*F^2 ≤ r.tau*H := by
  have h1 := sq_cost hr.de F (2*r.b*E)
  rw [show (2*r.b*E)^2/(4*r.delta) = (r.b^2/r.delta)*E^2 by ring] at h1
  have hp := add_nonneg (mul_nonneg hr.z0.le hr.c0) (div_nonneg (sq_nonneg r.b) hr.de.le)
  unfold tau
  linarith only [h1,mul_le_mul_of_nonneg_left he hp]

end RealRow
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide.RealRow

variable (r : RealRow)

def actual (R H : ℝ) :=
  r.a*R^2+2*r.b*R*H+r.z*r.c*H^2+2*r.e*R+2*r.z*r.p*H+r.i

def cash (D X F Q P N : ℝ) :=
  r.actual (F-r.z*D) (X+r.w*N) - r.K*F^2 - 9/40*Q -
    (2*r.b*F*(r.w*N) + r.z*r.c*(r.w*N)^2 - r.delta*F^2) -
    (-(2*r.z*r.L D X*P) + 2*r.z*r.M D X*N)

theorem cash_eq (D X F Q P N : ℝ) (he : F=r.z*(D-Q)-r.z*(P-N)) :
    r.w*r.cash D X F Q P N =
    r.w*(r.i+2*(r.z*r.p)*X + r.z*r.c*X^2)+r.drift D X Q := by
  subst F
  unfold cash actual delta L M drift L0 M0
  ring

structure Data where
  D : ℝ
  F : ℝ
  X : ℝ
  T : ℝ
  Q : ℝ
  P : ℝ
  N : ℝ
  Ns : ℝ
  price : ℝ

structure Fits (d : Data) : Prop where
  d0 : 0 ≤ d.D
  d1 : d.D ≤ 2
  x0 : 0 ≤ d.X
  xt : (1-2*r.z)*d.T ≤ d.X
  x1 : d.X ≤ r.ν
  t0 : 0 ≤ d.T
  t1 : d.T ≤ r.ν
  q0 : -(r.w*d.Q) ≤ (1-r.z/Fund.q)*d.T
  q1 : r.w*d.Q ≤ r.bar
  form : d.F=r.z*(d.D-d.Q)-r.z*(d.P-d.N)
  cs : (r.w*d.N)^2 ≤ r.w*r.ν*d.Ns
  child : r.w*(-(2*r.z*r.L d.D d.X*d.P) + 2*r.z*r.M d.D d.X*d.N+r.tau*d.Ns) ≤
    r.w*d.price + r.π*r.above d.X+r.ν*r.below d.X

def net (d : Data) :=
  r.w*(r.actual (d.F-r.z*d.D) (d.X+r.w*d.N) - r.K*d.F^2 - 9/40*d.Q - d.price) -
    21/40*d.X

variable {r} {d : Data}

theorem Fits.bound (h : r.Fits d) (hr : r.Ok) :
    r.net d ≤ r.cap := by
  have hx := hr.shift h.x0 h.d0 h.d1 h.q0 h.q1
  have he := mul_le_mul_of_nonneg_left (hr.energy h.cs d.F) hr.w0.le
  have hm := r.cash_eq d.D d.X d.F d.Q d.P d.N h.form
  unfold cash at hm
  apply le_trans _ (hr.triangle h.t0 h.t1 h.xt h.x1)
  unfold net limit
  linarith only [hm,hx,he,h.child]

end Arbor.Wide.RealRow
end
end

section
noncomputable section
namespace Arbor.Wide
open GlobalTree

structure Param where
  z : ℝ
  w : ℝ
  ν : ℝ
  π : ℝ
  leaves : ℝ
  j : ℝ
  k : ℝ
  θ : ℝ
  δ : ℝ
  high : Bool
  aux : Bool

namespace Param

variable (p : Param)

def l := 1-p.w
def rho := if p.high then (18:ℝ)/25 else 1/2
def lo := if p.high then 1-2*p.z else 0
def hi := if p.high then 1 else p.z
def baseK := if p.aux then 1 else p.k
def liftK := if p.aux then 0 else p.k-1
def arrow := 1+p.l*p.liftK
def part := p.θ/(2*p.baseK)
def J := 9/20*p.δ
def weight := p.w*p.ν/(9/20)
def mulA := p.part*p.arrow^2
def mulB := p.l/6+p.part*p.z*p.arrow*p.liftK
def mulC := 1/6+p.part*p.z*p.liftK^2

def real : RealRow :=
  ⟨p.z,p.w,p.π,p.ν,p.l^2/(6*p.z)+p.mulA+p.J,p.mulB,p.mulC,p.part*p.arrow,
    p.part*p.liftK,p.part,20/9*Fund.K p.z-2/5*p.δ⟩
def quad : Quad :=
  ⟨p.l^2/6+p.z*p.mulA,p.mulB,p.mulC,p.weight,if p.aux then 3/10*p.θ else 0,p.j⟩
def h := if p.aux then 0 else p.θ
def imag : Imag :=
  p.quad.imag p.θ p.h (1/2-49/200*p.δ) p.rho (Fund.K p.z-7/25)
def ret := if p.aux then freeCost p.θ else 0

def bonus (x : ℝ) :=
  if p.high then max 0 (-Fund.aval p.z)+11/1000+
    (1-p.δ)*(BridgeLemmas.rho0 p.z-9/10*p.z^2)*(1-x)
  else Fund.C p.z-BridgeLemmas.rho0 p.z*x

def imCap :=
  max (p.imag.upper p.lo - p.bonus p.lo) (p.imag.upper p.hi-p.bonus p.hi)
def total := p.real.cap+p.w*(p.imCap-p.ret)-p.leaves*Fund.C p.z

structure Cert : Prop where
  main : p.real.Ok
  qual : p.quad.Ok
  pSmall : p.quad.P < Fund.K p.z-7/25
  θ1 : p.θ ≤ 2
  neg : p.total ≤ 0

theorem line_bonus : Line p.bonus := by
  unfold bonus
  cases h : p.high
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact (line_const _).sub (line_var.scale _)
  · simp only [↓reduceIte]
    exact (line_const _).add (((line_const _).sub line_var).scale _)

variable {p}

theorem Cert.ok_imag (hc : p.Cert) : p.imag.Ok := by
  apply hc.qual.imag
  · unfold h
    split
    · norm_num
    exact hc.θ1
  · unfold rho
    split <;> norm_num
  · unfold rho
    split <;> norm_num
  exact hc.pSmall

theorem Cert.imBound (hc : p.Cert) {x : ℝ} (h1 : p.lo ≤ x) (h2 : x ≤ p.hi) (B : ℝ) :
    p.imag.actual x B ≤ p.imCap + p.bonus x := by
  have h0 : 0 ≤ p.lo := by
    have hu : p.z ≤ 49/120 := hc.main.z1
    unfold lo
    split <;> linarith
  exact sub_le_iff_le_add.mp (hc.ok_imag.ends p.line_bonus (h0.trans h1) h1 h2 B)

theorem Cert.pair_bound (hc : p.Cert) (d : RealRow.Data) (hd : p.real.Fits d)
    {x : ℝ} (h1 : p.lo ≤ x) (h2 : x ≤ p.hi) (B : ℝ) :
    p.real.net d+p.w*(p.imag.actual x B-p.bonus x-p.ret) ≤ p.leaves*Fund.C p.z := by
  have hw : 0 < p.w := hc.main.w0
  have ht := hc.neg
  unfold total at ht
  linarith only [hd.bound hc.main,ht,mul_le_mul_of_nonneg_left (hc.imBound h1 h2 B) hw.le]

end Param
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide.Param

variable (p : Param)

def linear (B : ℝ) :=
  -p.h*B + (p.θ-p.h)*max (-B) 0

def factor (R B H N j : ℝ) :=
  p.part*((1+p.arrow*R+p.liftK*p.z*H)^2+p.z*(p.arrow*B+p.liftK*(N+j))^2) +
  p.linear B + p.quad.u*N^2

def raw (R B H N j : ℝ) :=
  1/6*((p.l*R+p.z*H)^2/p.z+(p.l*B+(N+j))^2) + p.factor R B H N j + p.J*R^2

def parentCost (x B F : ℝ) :=
  3/10*p.θ*x + 7/25*(B-x)^2+
    p.δ*(49/200*max 0 (B-x)+2/5*F^2)

def parentBank (x B F : ℝ) :=
  Fund.K p.z * ((B-x)^2+20/9*F^2) + 1/2*|B-x| +
    3/2*max 0 (p.rho*x-B) + p.bonus x

theorem re_expand (R H : ℝ) (hz : 0 < p.z) :
    1/6*((p.l*R+p.z*H)^2/p.z) + p.part*(1+p.arrow*R+p.liftK*p.z*H)^2 + p.J*R^2 =
    p.real.actual R H := by
  unfold RealRow.actual
  simp only [real,mulA,mulB,mulC]
  field_simp
  ring

theorem im_expand (B N j : ℝ) :
    1/6*(p.l*B+(N+j))^2 + p.part*p.z*(p.arrow*B+p.liftK*(N+j))^2 +
    p.quad.u*N^2 = p.quad.actual B N j := by
  unfold Quad.actual
  simp only [quad,mulA,mulB,mulC]
  ring

theorem raw_eq (R B H N j : ℝ) (hz : 0 < p.z) :
    p.raw R B H N j =
      p.real.actual R H + p.quad.actual B N j + p.linear B := by
  unfold raw factor
  linarith only [p.re_expand R H hz,p.im_expand B N j]

theorem im_eq (x B F : ℝ) :
    p.quad.P*B^2+2*p.quad.Q*|B|+p.quad.T+p.linear B +
      p.parentCost x B F - p.parentBank x B F =
      p.imag.actual x B - p.bonus x - p.real.K*F^2 := by
  simp only [imag,Quad.imag,Imag.actual,linear,parentCost,parentBank,real]
  ring

variable {p}

theorem Cert.point {d : RealRow.Data} (hc : p.Cert) (hd : p.real.Fits d)
    {x j : ℝ} (h1 : p.lo ≤ x) (h2 : x ≤ p.hi) (hj : |j| ≤ p.j)
    (B N : ℝ) :
    p.w*(p.raw (d.F-p.z*d.D) B (d.X+p.w*d.N) N j + p.parentCost x B d.F) ≤
    p.w*(p.parentBank x B d.F + p.quad.weight*N^2 + p.ret +
      d.price + 9/40*d.Q) + 21/40*d.X + p.leaves*Fund.C p.z := by
  have h := hc.pair_bound d hd h1 h2 B
  have hr : p.real.z=p.z := rfl
  have hw : p.real.w=p.w := rfl
  have hp : 0 ≤ p.w := hc.main.w0.le
  unfold RealRow.net at h
  rw [hr,hw] at h
  rw [raw_eq _ _ _ _ _ _ hc.main.z0]
  have he := hc.qual.reduce hj B N
  linarith only [h,mul_le_mul_of_nonneg_left he hp,
    congrArg (fun t => p.w*t) (p.im_eq x B d.F)]

theorem Cert.total_point {d : RealRow.Data} (hc : p.Cert) (hd : p.real.Fits d)
    {x j N n S Y : ℝ} (h1 : p.lo ≤ x) (h2 : x ≤ p.hi) (hj : |j| ≤ p.j)
    (hN : N^2 ≤ p.w*p.ν*S) (hX : d.X=p.w*Y) (hn : p.leaves ≤ p.w*(n-2)) (B : ℝ) :
    p.raw (d.F-p.z*d.D) B (d.X+p.w*d.N) N j + p.parentCost x B d.F ≤
    p.parentBank x B d.F + (n-2)*Fund.C p.z +
    (d.price + 9/40*d.Q + 21/40*Y + 9/20*S) + p.ret := by
  have hw : 0 < p.w := hc.main.w0
  have hv : 0 < p.quad.v := hc.qual.v0
  have hgt : p.quad.weight*N^2 ≤ 9/20*S := by
    unfold Quad.weight
    rw [one_div, inv_mul_le_iff₀ hv]
    rw [show p.quad.v=p.w*p.ν/(9/20) by rfl]
    linarith only [hN]
  have hz : 0 < p.z := hc.main.z0
  have hp := hc.point hd h1 h2 hj B N
  have hq : 0 ≤ Fund.C p.z := le_trans (by norm_num) (Fund.C_lower hz.le)
  apply le_of_mul_le_mul_left _ hw
  rw [hX] at hp ⊢
  linarith only [hp,mul_le_mul_of_nonneg_left hgt hw.le,mul_le_mul_of_nonneg_right hn hq]

end Arbor.Wide.Param
end
end

section
noncomputable section
namespace Arbor.Wide

open Finset GlobalTree

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}
  {χ ω w ν z : ℝ}

def posTot (c : Fin n → Chart) (d : Fin n → Bool) (f : Entry → ℝ) :=
  ∑ i ∈ posIndices d, f (c i).entry
def negTot (c : Fin n → Chart) (d : Fin n → Bool) (f : Entry → ℝ) :=
  ∑ i ∈ negIndices d, f (c i).entry
def gap (c : Fin n → Chart) (d : Fin n → Bool) (f : Entry → ℝ) :=
  posTot c d f - negTot c d f

theorem live_remove {a : Finset (Fin n)} {f : Fin n → ℝ}
    (hf : ∀ i, ¬(c i).shape.Active → f i = 0) :
    ∑ i ∈ a ∩ Shape.live (fun i => (c i).shape), f i = ∑ i ∈ a, f i := by
  classical
  apply sum_subset inter_subset_left
  intro i hi hi'
  exact hf i (fun hx => hi' (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))

theorem live_square (hw : 0 < w) (hν : w*((liveNeg c d).card:ℝ) ≤ ν)
    {f : Fin n → ℝ} (hf : ∀ i, ¬(c i).shape.Active → f i = 0) :
    (w*∑ i ∈ negIndices d, f i)^2 ≤ w*ν*(∑ i ∈ negIndices d, f i^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (liveNeg c d) (fun _ => (1:ℝ)) f
  have ha : (∑ i ∈ negIndices d, f i)^2 ≤ (liveNeg c d).card*(∑ i ∈ negIndices d, f i^2) := by
    have h0 : ∀ i, ¬(c i).shape.Active → f i^2=0 := by
      intro i hi
      simp [hf i hi]
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
      liveNeg,live_remove hf,live_remove h0] using h
  have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg w)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν hw.le)
    (show 0 ≤ ∑ i ∈ negIndices d, f i^2 from sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hb,hc]

theorem live_top (hw : 0 < w) (hν : w*((liveNeg c d).card:ℝ) ≤ ν)
    {f : Entry → ℝ} (hf : ∀ i, ¬(c i).shape.Active → f (c i).entry = 0)
    (hu : ∀ i, f (c i).entry ≤ 1) :
    w*negTot c d f ≤ ν := by
  have hh := sum_le_sum (s:=liveNeg c d) (fun i _ => hu i)
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  have he : ∑ i ∈ liveNeg c d, f (c i).entry = negTot c d f :=
    live_remove (c:=c) (f:=fun i => f (c i).entry) hf
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_left hh hw.le).trans hν

namespace Config

variable (h : Config m d t c v χ ω)
include h

theorem cv : Chart.cond v := by
  have hv := h.valid
  rw [Chart.ValidTree] at hv
  exact hv.2.1

theorem ci (i : Fin n) : Chart.cond (c i).entry := by
  have hv := h.valid
  rw [Chart.ValidTree] at hv
  exact (hv.1 i).cond_at

theorem row : v.a = Chart.row c d := by
  have hv := h.valid
  rw [Chart.ValidTree] at hv
  exact hv.2.2.1

theorem col : v.b = Chart.col c t := by
  have hv := h.valid
  rw [Chart.ValidTree] at hv
  exact hv.2.2.2

theorem xzero (z : ℝ) (i : Fin n) (hi : ¬ (c i).shape.Active) :
    (c i).entry.x z = 0 := by
  simp [Entry.x,Jet.line,Jet.slope,(h.dead i hi).1]

theorem ezero (z : ℝ) (i : Fin n) (hi : ¬ (c i).shape.Active) :
    (c i).entry.e z = 0 := by
  rw [Entry.e,h.xzero z i hi,(h.dead i hi).1]
  exact sub_self _

theorem neg_sq (hw : 0 < w) (hν : w*((liveNeg c d).card:ℝ) ≤ ν) (z : ℝ) :
    (w*negTot c d (fun v => v.e z))^2 ≤ w*ν*negTot c d (fun v => v.e z^2) :=
  live_square (f:=fun i => (c i).entry.e z) hw hν (h.ezero z)

theorem aux_sq (hw : 0 < 1/(m:ℝ))
    (hν : 1/(m:ℝ)*((liveNeg c d).card:ℝ) ≤ ν) (z : ℝ) :
    nCol m c d t z ^2 ≤ (1/(m:ℝ))*ν*negTot c d (fun v => v.J z) := by
  let f := fun i => bandSign (t i)*((c i).entry.a z-(c i).entry.a 0)
  have hf (i : Fin n) (hi : ¬ (c i).shape.Active) : f i = 0 := by
    dsimp [f]
    rw [(h.dead i hi).2]
    simp
  have hs (i : Fin n) : (c i).entry.J z = f i^2 := by
    simp only [f, Entry.J, mul_pow]
    cases ht : t i <;> norm_num [bandSign]
  unfold negTot
  simp_rw [hs]
  exact live_square hw hν hf

theorem D_bounds : 0 ≤ -Jet.slope v.a ∧ -Jet.slope v.a ≤ 2 := by
  have hl := h.cv.1.slope_lower
  have hu := h.cv.1.slope_upper
  rw [h.one] at hl hu
  constructor <;> linarith only [hl,hu]

theorem F_eq (z : ℝ) : v.F z - z*(-Jet.slope v.a) = v.a z-1 := by
  rw [Entry.F, Jet.line, h.one]
  ring

theorem F_desc (z : ℝ) :
    v.F z = z*(-Jet.slope v.a-gap c d (fun v => v.x z)) -
      z*(posTot c d (fun v => v.e z)-negTot c d (fun v => v.e z)) := by
  have he : gap c d (fun v => v.x z) +
      (posTot c d (fun v => v.e z)-negTot c d (fun v => v.e z)) =
      gap c d (fun v => v.b z) := by
    simp only [gap,posTot,negTot,Entry.e,sum_sub_distrib]
    ring
  have hh : v.a z-1 = -z*gap c d (fun v => v.b z) := row_sum h.row h.one z
  rw [← he] at hh
  linarith only [h.F_eq z,hh]

end Config
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open Finset GlobalTree

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}
    {χ ω w ν z : ℝ}

theorem x_mixed (v : Entry) (z : ℝ) :
    v.x z = (1-z/Fund.q)*v.b 0+(z/Fund.q)*v.b Fund.q := by
  change v.b 0 + z*((v.b Fund.q-v.b 0)/Fund.q) = _
  ring

theorem gap_x (c : Fin n → Chart) (d : Fin n → Bool) (z : ℝ) :
    gap c d (fun v => v.x z) = (1-z/Fund.q)*gap c d (fun v => v.b 0) +
      (z/Fund.q)*gap c d (fun v => v.b Fund.q) := by
  simp only [gap,posTot,negTot,x_mixed,sum_add_distrib,← Finset.mul_sum]
  ring

namespace Config

variable (h : Config m d t c v χ ω)
include h

theorem b0 (i : Fin n) : 0 ≤ (c i).entry.b 0 ∧ (c i).entry.b 0 ≤ 1 := by
  rcases (h.ci i).2.2.1 with hb|hb <;> rw [hb] <;> norm_num

theorem x0 (i : Fin n) (hz : 0 ≤ z) (hu : z ≤ Fund.q) :
    0 ≤ (c i).entry.x z ∧ (c i).entry.x z ≤ 1 :=
  Budget.line_range (h.ci i).2 ⟨hz,hu⟩

theorem gap_q : gap c d (fun v => v.b Fund.q) = -Jet.slope v.a := by
  have hh : v.a Fund.q-1 = -Fund.q*gap c d (fun v => v.b Fund.q) :=
    row_sum h.row h.one Fund.q
  have ha : Jet.slope v.a = (v.a Fund.q-1)/Fund.q := by
    rw [Jet.slope,h.one]
    rfl
  rw [ha,eq_neg_iff_add_eq_zero]
  have hp := Fund.q_pos
  field_simp
  linarith only [hh]

theorem pos0 :
    0 ≤ posTot c d (fun v => v.b 0) ∧ posTot c d (fun v => v.b 0) ≤ m := by
  unfold posTot
  refine ⟨sum_nonneg (fun i _ => (h.b0 i).1),?_⟩
  have hl := sum_le_sum (s:=posIndices d) (fun i _ => (h.b0 i).2)
  simpa only [sum_const, nsmul_eq_mul, mul_one, h.positive] using hl

theorem neg0 : 0 ≤ negTot c d (fun v => v.b 0) :=
  sum_nonneg fun i _ => (h.b0 i).1

theorem gap_bounds (hm : 0 < (m:ℝ)) (hw : w=1/(m:ℝ))
    (hz : 0 < z) (hu : z ≤ Fund.q) :
    -(w*gap c d (fun v => v.x z)) ≤ (1-z/Fund.q)*(w*negTot c d (fun v => v.b 0)) ∧
    w*gap c d (fun v => v.x z) ≤ 1-(1-2*w)*(z/Fund.q) := by
  have hw0 : 0 < w := by rw [hw]; positivity
  have he : w*(m:ℝ)=1 := by rw [hw,one_div,inv_mul_cancel₀ hm.ne']
  have hc := sub_nonneg.mpr ((div_le_one Fund.q_pos).mpr hu)
  have hn := div_nonneg hz.le Fund.q_pos.le
  rw [gap_x, h.gap_q]
  have h1 : w*gap c d (fun v => v.b 0) ≤ 1 := by
    unfold gap
    linarith only [he,mul_le_mul_of_nonneg_left h.pos0.2 hw0.le,mul_nonneg hw0.le h.neg0]
  have h2 : 0 ≤ w*gap c d (fun v => v.b 0) + w*negTot c d (fun v => v.b 0) := by
    unfold gap
    linarith only [mul_nonneg hw0.le h.pos0.1]
  constructor
  · linarith only [mul_nonneg hc h2, mul_nonneg (mul_nonneg hw0.le hn) h.D_bounds.1]
  · linarith only [mul_le_mul_of_nonneg_left h1 hc,
      mul_le_mul_of_nonneg_left h.D_bounds.2 (mul_nonneg hw0.le hn)]

theorem data_x (hw : 0 < w) (hν : w*((liveNeg c d).card:ℝ) ≤ ν)
    (hz : 0 < z) (hu : z ≤ Fund.q) :
    0 ≤ w*negTot c d (fun v => v.x z) ∧
    (1-2*z)*(w*negTot c d (fun v => v.b 0)) ≤ w*negTot c d (fun v => v.x z) ∧
    w*negTot c d (fun v => v.x z) ≤ ν ∧
    0 ≤ w*negTot c d (fun v => v.b 0) ∧ w*negTot c d (fun v => v.b 0) ≤ ν := by
  refine ⟨mul_nonneg hw.le (sum_nonneg (fun i _ => (h.x0 i hz.le hu).1)),?_,
    live_top hw hν (h.xzero z) (fun i => (h.x0 i hz.le hu).2),
    mul_nonneg hw.le h.neg0, live_top hw hν ?_ (fun i => (h.b0 i).2)⟩
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hw.le
    unfold negTot
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold Entry.x Jet.line
    linarith only [mul_le_mul_of_nonneg_left (h.ci i).2.slope_lower hz.le]
  · intro i hi
    rw [(h.dead i hi).1]

end Config
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open Finset GlobalTree

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}
    {χ ω w π ν z : ℝ} {r : RealRow}

theorem sum_live_bound (s : Finset (Fin n)) {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hcard : w*((s ∩ Shape.live (fun i => (c i).shape)).card:ℝ) ≤ ν)
    (hf : f 0 = 0) (h0 : ∀ i, ¬(c i).shape.Active → (c i).entry.e z = 0)
    (he : ∀ x, f x ≤ a) :
    w*(∑ i ∈ s, f ((c i).entry.e z)) ≤ ν*a := by
  let S := s ∩ Shape.live (fun i => (c i).shape)
  have hl : ∑ i ∈ S, f ((c i).entry.e z) = ∑ i ∈ s, f ((c i).entry.e z) := by
    refine live_remove (c:=c) ?_
    intro i h
    rw [h0 i h,hf]
  have hu := sum_le_sum (s:=S) (fun i _ => he ((c i).entry.e z))
  rw [sum_const,nsmul_eq_mul,hl] at hu
  refine (mul_le_mul_of_nonneg_left hu hw).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard ha

def dataset (r : RealRow) (c : Fin n → Chart) (d : Fin n → Bool) (v : Entry) : RealRow.Data :=
  ⟨-Jet.slope v.a,v.F r.z,r.w*negTot c d (fun i => i.x r.z),
    r.w*negTot c d (fun i => i.b 0),gap c d (fun i => i.x r.z),
    posTot c d (fun i => i.e r.z), negTot c d (fun i => i.e r.z),
    negTot c d (fun i => i.e r.z^2),
    posTot c d (fun i => r.fee (i.e r.z))+negTot c d (fun i => r.more (i.e r.z))⟩

namespace Config

variable (h : Config m d t c v χ ω)
include h

theorem pos_err (hr : r.Ok) {X : ℝ} (hx : 0 ≤ X)
    (hp : r.w*((livePos c d).card:ℝ) ≤ r.π) :
    r.w*(-(2*r.z*r.L (-Jet.slope v.a) X*posTot c d (fun i => i.e r.z)) -
      posTot c d (fun i => r.fee (i.e r.z))) ≤ r.π*r.above X := by
  let f := fun e => -(2*r.z*r.L (-Jet.slope v.a) X*e)-r.fee e
  have hf : f 0 = 0 := by simp [f,RealRow.fee]
  have hu (e : ℝ) : f e ≤ r.above X := by
    dsimp only [f]
    linarith only [hr.posErr hx h.D_bounds.1 h.D_bounds.2 e]
  have hh := sum_live_bound _ (r.above_nn X) hr.w0.le hp hf (h.ezero r.z) hu
  simpa only [f,sum_sub_distrib,sum_neg_distrib,← Finset.mul_sum,posTot] using hh

theorem neg_err (hr : r.Ok) {X : ℝ} (hx : 0 ≤ X)
    (hp : r.w*((liveNeg c d).card:ℝ) ≤ r.ν) :
    r.w*(2*r.z*r.M (-Jet.slope v.a) X*negTot c d (fun i => i.e r.z) +
      r.tau*negTot c d (fun i => i.e r.z^2) -
      negTot c d (fun i => r.more (i.e r.z))) ≤ r.ν*r.below X := by
  let f := fun e => 2*r.z*r.M (-Jet.slope v.a) X*e+r.tau*e^2-r.more e
  have hf : f 0 = 0 := by simp [f,RealRow.more,RealRow.fee]
  have hu (e : ℝ) : f e ≤ r.below X := by
    dsimp only [f]
    linarith only [hr.negErr hx h.D_bounds.1 h.D_bounds.2 e]
  have hh := sum_live_bound _ (hr.below_nn X) hr.w0.le hp hf (h.ezero r.z) hu
  simpa only [f,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,negTot] using hh

theorem fit (hm : 0 < (m:ℝ)) (hr : r.Ok) (hw : r.w=1/(m:ℝ))
    (hp : r.w*((livePos c d).card:ℝ) ≤ r.π)
    (hn : r.w*((liveNeg c d).card:ℝ) ≤ r.ν) :
    r.Fits (dataset r c d v) := by
  obtain ⟨hx,ht,hu,ha,hb⟩ := h.data_x hr.w0 hn hr.z0 hr.z1
  obtain ⟨h1,h2⟩ := h.gap_bounds hm hw hr.z0 hr.z1
  refine ⟨h.D_bounds.1,h.D_bounds.2,hx,ht,hu,ha,hb,h1,h2,h.F_desc r.z,
    h.neg_sq hr.w0 hn r.z,?_⟩
  dsimp only [dataset]
  linarith only [h.pos_err hr hx hp, h.neg_err hr hx hn]

end Config
end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open Finset GlobalTree
open scoped Classical

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}
    {χ ω w ν z : ℝ} {r : RealRow} {p : Param}

def driftFee (v : Entry) (z : ℝ) := if v.b 0 = 1 then wStar z * |v.d| else 0
def actCount (c : Fin n → Chart) := ∑ i, (c i).act

theorem wStar_bound (hz : 0 < z) (hu : z ≤ Fund.q) : wStar z ≤ Fund.bval z := by
  have hb : 0 ≤ Fund.bval z := by
    unfold Fund.bval BridgeLemmas.rho0
    apply mul_nonneg hz.le
    apply sub_nonneg.mpr
    unfold Fund.q at hu
    refine le_min ?_ (le_min ?_ ?_) <;> nlinarith only [hz,hu]
  apply (min_le_left _ _).trans
  exact max_le hb (sub_le_self _ (div_nonneg (le_max_left _ _) (by norm_num)))

def agrees (p : Param) (v : Entry) : Prop :=
  (p.high = false ∧ v.b 0 = 0) ∨ (p.high = true ∧ v.b 0 = 1)

theorem agrees.domain (h : agrees p v) (hv : Chart.cond v)
    (hz : 0 < p.z) : p.lo ≤ v.x p.z ∧ v.x p.z ≤ p.hi := by
  have hl := hv.2.slope_lower
  have hu := hv.2.slope_upper
  unfold Param.lo Param.hi Entry.x Jet.line
  rcases h with ⟨h,hb⟩|⟨h,hb⟩ <;>
    simp only [h,hb,Bool.false_eq_true,↓reduceIte] at hl hu ⊢ <;>
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hz.le,
      mul_le_mul_of_nonneg_left hu hz.le]

theorem agrees.bank (h : agrees p v) (hv : Chart.cond v)
    (hz : 0 < p.z) (hu : p.z ≤ Fund.q) (hd : 0 ≤ p.δ) :
    p.parentBank (v.x p.z) (v.b p.z) (v.F p.z) + p.δ*driftFee v p.z ≤
    v.M p.z + Fund.C p.z + Fund.K p.z*(v.e p.z^2+20/9*v.F p.z^2) := by
  have he : v.b p.z=v.x p.z+v.e p.z := by unfold Entry.e;ring
  unfold Param.parentBank Entry.M driftFee
  rw [show v.b p.z-v.x p.z=v.e p.z from rfl]
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [hb,Fund.M_low]
    simp only [Param.rho, Param.bonus, ha,Bool.false_eq_true,↓reduceIte,zero_ne_one,
      Fund.templ]
    rw [he,show 1/2*v.x p.z=v.x p.z/2 by ring]
    linarith only [mul_nonneg (sq_nonneg p.z) (sq_nonneg (v.x p.z))]
  · have hvd : v.d ≤ 0 := by
      have ht := hv.2.slope_upper
      rw [hb] at ht
      unfold Entry.d
      linarith
    have hx : v.x p.z=1-p.z*(-v.d) := by
      change v.b 0+p.z*v.d=_
      rw [hb]
      ring
    have hh := Fund.M_high p.z (-v.d) (v.e p.z)
    rw [← hx] at hh
    rw [hb,hh,ite_eq_left rfl,abs_of_nonpos hvd]
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (wStar_bound hz hu) (neg_nonneg.mpr hvd)) hd
    simp only [Param.rho,Param.bonus,ha,↓reduceIte]
    rw [he,hx]
    unfold Fund.bval at hl ⊢
    linarith only [hl,mul_nonneg (pow_nonneg hz.le 4) (sq_nonneg (-v.d))]

theorem child_split (d : Fin n → Bool) (c : Fin n → Chart) (r : RealRow) :
    (∑ i, 2*Fund.c r.z*r.z*|(c i).entry.e r.z|) + due c d r.z =
    posTot c d (fun i => r.fee (i.e r.z))+negTot c d (fun i => r.more (i.e r.z))+
      9/40*gap c d (fun i => i.x r.z) + 21/40*negTot c d (fun i => i.x r.z) +
      9/20*negTot c d (fun i => i.J r.z) := by
  have hh : due c d r.z =
      (∑ i ∈ posIndices d, toll (c i).entry true r.z)+
      ∑ i ∈ negIndices d, toll (c i).entry false r.z := by
    rw [due,split_sum d]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    · refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
  rw [hh,split_sum d]
  simp only [toll,Bool.false_eq_true,↓reduceIte,posTot,negTot,gap,RealRow.more,RealRow.fee,
    negFee,sum_add_distrib,← Finset.mul_sum]
  ring

theorem Config.fund (h : Config m d t c v χ ω) (hp : agrees p v) (hc : p.Cert)
    (hd : 0 ≤ p.δ) :
    p.parentBank (v.x p.z) (v.b p.z) (v.F p.z) + (actCount c-2)*Fund.C p.z +
      ((dataset p.real c d v).price + 9/40*(dataset p.real c d v).Q +
      21/40*negTot c d (fun i => i.x p.z) + 9/20*negTot c d (fun i => i.J p.z)) +
      p.δ*driftFee v p.z ≤
    (Chart.node n d t c v).charge χ ω p.z + due c d p.z := by
  have hz : 0 < p.z := hc.main.z0
  have hu : p.z ≤ Fund.q := hc.main.z1
  have ha : (Chart.node n d t c v).act ≤ 1 := by
    unfold Chart.act
    split <;> norm_num
  have hb := hp.bank h.cv hz hu hd
  have hcost := child_split d c p.real
  rw [show p.real.z=p.z by rfl] at hcost
  have hsum : (∑ i, 2*Fund.c p.z*p.z*|(c i).entry.e p.z|) ≤ ∑ i, (c i).entry.G p.z := by
    refine sum_le_sum fun i _ => ?_
    exact le_add_of_nonneg_right (mul_nonneg (Fund.eps_nonneg hu) (h.b0 i).1)
  have ht := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ Fund.C p.z by linarith only [Fund.C_lower hz.le])
  have hv1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.χ0
    (sq_nonneg (v.e p.z))) (Fund.K_pos hz.le).le
  have hv2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.ω0
    (sq_nonneg (v.F p.z))) (Fund.K_pos hz.le).le
  rw [Chart.charge]
  dsimp only [dataset,actCount]
  rw [show p.real.z=p.z by rfl]
  linarith only [hb,hcost,hsum,ht,hv1,hv2]

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide
open Finset GlobalTree

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}
    {χ ω : ℝ} {p : Param}

def rateAt (p : Param) (c : Fin n → Chart) (d t : Fin n → Bool) (v : Entry)
    (m : ℕ) :=
  p.raw (v.a p.z-1) (v.b p.z) (hRow m c d p.z)
    (nCol m c d t p.z) (jCol m c d t) +
    p.parentCost (v.x p.z) (v.b p.z) (v.F p.z) + p.δ*driftFee v p.z

structure Loading (p : Param) (m : ℕ) (d t : Fin n → Bool) (c : Fin n → Chart)
    (v : Entry) : Prop where
  hm : 3 ≤ m
  hw : p.w=1/(m:ℝ)
  hp : p.w*((livePos c d).card:ℝ) ≤ p.π
  hn : p.w*((liveNeg c d).card:ℝ) ≤ p.ν
  hl : p.leaves ≤ p.w*(actCount c-2)
  hj : |jCol m c d t| ≤ p.j
  hd : 0 ≤ p.δ
  ha : agrees p v

theorem Config.rate (h : Config m d t c v χ ω) (hl : Loading p m d t c v) (hc : p.Cert) :
    rateAt p c d t v m ≤ (Chart.node n d t c v).charge χ ω p.z +
      due c d p.z + p.ret := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := hl.hm;omega)
  have hfit := h.fit hm hc.main hl.hw hl.hp hl.hn
  have hz : 0 < p.z := hc.main.z0
  obtain ⟨h1,h2⟩ := hl.ha.domain h.cv hz
  have hw : 0 < 1/(m:ℝ) := by positivity
  have haux := h.aux_sq hw (hl.hw ▸ hl.hn : (1/(m:ℝ))*((liveNeg c d).card:ℝ) ≤ p.ν) p.z
  rw [← hl.hw] at haux
  have ht := hc.total_point hfit h1 h2 hl.hj haux
    (show (dataset p.real c d v).X = p.w*negTot c d (fun i => i.x p.z) from rfl)
    hl.hl (v.b p.z)
  have hR : (dataset p.real c d v).F-p.z*(dataset p.real c d v).D = v.a p.z-1 :=
    h.F_eq p.z
  have hH : (dataset p.real c d v).X+p.w*(dataset p.real c d v).N = hRow m c d p.z := by
    change p.w*negTot c d (fun i => i.x p.z)+p.w*negTot c d (fun i => i.e p.z) = _
    simp only [hl.hw,negTot,hRow,Entry.e,sum_sub_distrib]
    ring
  rw [hR,hH,show (dataset p.real c d v).F = v.F p.z from rfl] at ht
  have hf := h.fund hl.ha hc hl.hd
  unfold rateAt
  change _ + p.parentCost (v.x p.z) (v.b p.z) (v.F p.z) ≤ _ at ht
  exact (add_le_add_left ht _).trans (by linarith only [hf])

theorem factorV {A B H N j : ℝ} (hm : p.aux=false) :
    p.factor (A-1) B H N j =
      vPart p.θ p.k p.z B (A+(p.k-1)*(p.l*(A-1)+p.z*H))
        (B+(p.k-1)*(p.l*B+(N+j))) := by
  simp only [Param.factor,Param.part,Param.baseK,Param.liftK,Param.arrow,
    Param.linear,Param.h,Param.quad,hm,Bool.false_eq_true,↓reduceIte,vPart]
  ring

theorem factorU {A B H N j : ℝ} (hm : p.aux=true) :
    p.factor (A-1) B H N j = uPart p.θ p.z A B N := by
  simp only [Param.factor,Param.part,Param.baseK,Param.liftK,Param.arrow,
    Param.linear,Param.h,Param.quad,hm,↓reduceIte,uPart]
  ring

theorem rate_identity (p : Param) (m : ℕ) (d t : Fin n → Bool) (c : Fin n → Chart) (v : Entry)
    (hv : v.a 0 = 1)
    (hr : yr m c d v p.z = p.l*(v.a p.z-1) + p.z*hRow m c d p.z)
    (hi : yi m c d t v p.z = p.l*v.b p.z+(nCol m c d t p.z+jCol m c d t)) :
    rateAt p c d t v m =
      p.factor (v.a p.z-1) (v.b p.z) (hRow m c d p.z) (nCol m c d t p.z) (jCol m c d t) +
      spend (endFee v p.θ p.J) (yr m c d v) (yi m c d t v) p.z := by
  unfold rateAt Param.raw spend
  rw [hr,hi]
  unfold Param.parentCost endFee rates Entry.J
  unfold extraPay outNeg driftFee Param.J
  rw [hv]
  unfold Entry.e
  ring

theorem Config.rate_local (h : Config m d t c v χ ω)
    (hl : Loading p m d t c v) (hc : p.Cert) :
    (if p.aux then budgetU p.θ v.a v.b (nCol m c d t) p.z else
      budgetV p.θ p.k v.a v.b (yr m c d v) (yi m c d t v) p.z) +
      spend (endFee v p.θ p.J) (yr m c d v) (yi m c d t v) p.z ≤
      (Chart.node n d t c v).charge χ ω p.z+due c d p.z+p.ret := by
  have hm : 0 < m := by have := hl.hm;omega
  have hr : yr m c d v p.z=p.l*(v.a p.z-1)+p.z*hRow m c d p.z := by
    rw [yr_eq hm h.positive h.row h.one,Param.l,hl.hw]
  have hi : yi m c d t v p.z=p.l*v.b p.z+(nCol m c d t p.z+jCol m c d t) := by
    rw [yi_eq m d h.col,Param.l,hl.hw]
  have ht := h.rate hl hc
  rw [rate_identity _ _ _ _ _ _ h.one hr hi] at ht
  cases hu : p.aux
  · rw [factorV hu] at ht
    simpa only [Bool.false_eq_true,↓reduceIte,budgetV,liftFun,hr,hi] using ht
  · rw [factorU hu] at ht
    exact ht

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

inductive Family where
  | tri
  | lone
  | dual
  | full
  | many

inductive Level where
  | half
  | quarter
  | single
  | top

def Level.theta : Level → ℝ
  | .half => 1/2
  | .quarter => 3/4
  | .single => 1
  | .top => 33/20

def Level.tag : Level → ℝ
  | .half | .top => 0
  | .quarter | .single => 1

def Family.domain (w : ℝ) : Family → Prop
  | .many => 0 < w ∧ w ≤ 1/4
  | _ => w = 1/3

def Family.neg (w : ℝ) : Family → ℝ
  | .tri | .lone => w
  | .dual | .full => 2*w
  | .many => 1-w

def Family.pos (w : ℝ) : Family → ℝ
  | .tri | .dual => 2*w
  | .lone | .full => 3*w
  | .many => 1

def Family.spare (w : ℝ) : Family → ℝ
  | .tri => w
  | .lone | .dual => 2*w
  | .full => 3*w
  | .many => 2-5*w

def Family.bound (w : ℝ) : Family → ℝ
  | .tri => 1/3
  | .many => 1-w
  | _ => 2/3

def baseK (w : ℝ) := 4/3+w/(1-w)

def Family.alt (w : ℝ) : Family → ℝ
  | .tri => 8/3
  | .many => baseK w
  | _ => 2

def knob (a b : ℝ) (high : Bool) : Level → ℝ
  | .top => if high then a else b
  | _ => a

def Family.atK (g : Family) (t : Level) (high : Bool) (w : ℝ) :=
  knob (baseK w) (g.alt w) high t

def make (g : Family) (s : Level) (hi aux : Bool) (w z : ℝ) : Param :=
  ⟨z,w,g.neg w,g.pos w,g.spare w,g.bound w,g.atK s hi w,s.theta,s.tag,hi,aux⟩

def Tables : Prop :=
  ∀ (g : Family) (s : Level) (hi aux : Bool) (w z : ℝ), g.domain w →
    0 < z → z ≤ Fund.q → (make g s hi aux w z).Cert

structure Aligned (g : Family) (m P N : ℕ) (j : ℝ) : Prop where
  m3 : 3 ≤ m
  domain : g.domain (1/(m:ℝ))
  pos : 1/(m:ℝ)*P ≤ g.pos (1/m)
  neg : 1/(m:ℝ)*N ≤ g.neg (1/m)
  spare : g.spare (1/m) ≤ 1/(m:ℝ)*((P:ℝ)+N-2)
  limit : |j| ≤ g.bound (1/m)

theorem aligned_m {m P N : ℕ} {j : ℝ} (hm : 4 ≤ m) (hp : P ≤ m)
    (hn : N ≤ m-1) (hl : 2*m-3 ≤ P+N) (hj : |j| ≤ 1-1/(m:ℝ)) :
    Aligned .many m P N j := by
  have hm' : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 : 0 < (m:ℝ) := by linarith
  have hp' : (P:ℝ) ≤ m := by exact_mod_cast hp
  have hn' : (N:ℝ)+1 ≤ m := by exact_mod_cast (show N+1 ≤ m by omega)
  have hl' : 2*(m:ℝ) ≤ P+N+3 := by exact_mod_cast (show 2*m ≤ P+N+3 by omega)
  refine ⟨by omega, ⟨by positivity,?_⟩,?_,?_,?_,hj⟩
  all_goals
    try simp only [Family.pos, Family.neg, Family.spare]
    field_simp
    linarith

theorem cases_aligned {m P N : ℕ} {j : ℝ} (h : Cases m P N j) :
    ∃ g, Aligned g m P N j := by
  rcases h with ⟨rfl, h⟩|⟨hm,hp,hn,hl,hj⟩
  · rcases h with ⟨rfl,rfl,hj⟩|⟨rfl,rfl,hj⟩|⟨rfl,rfl,hj⟩|⟨rfl,rfl,hj⟩
    · refine ⟨.tri, le_rfl,?_,?_,?_,?_,hj⟩ <;>
        norm_num [Family.domain,Family.pos,Family.neg,Family.spare]
    · refine ⟨.lone, le_rfl,?_,?_,?_,?_,hj⟩ <;>
        norm_num [Family.domain,Family.pos,Family.neg,Family.spare]
    · refine ⟨.dual, le_rfl,?_,?_,?_,?_,hj⟩ <;>
        norm_num [Family.domain,Family.pos,Family.neg,Family.spare]
    · refine ⟨.full, le_rfl,?_,?_,?_,?_,hj⟩ <;>
        norm_num [Family.domain,Family.pos,Family.neg,Family.spare]
  exact ⟨.many,aligned_m hm hp hn hl hj⟩

theorem kernel_k {m : ℕ} (hm : 3 ≤ m) : GoodK m (baseK (1/m)) := by
  have hh : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 : 0 < (m:ℝ) := by linarith
  have h1 : 0 < (m:ℝ)-1 := by linarith
  have h2 : 0 < 1-1/(m:ℝ) := by field_simp; linarith
  refine ⟨hm,le_of_eq ?_⟩
  unfold baseK
  field_simp

theorem alternate_k {m : ℕ} (g : Family) (hm : 3 ≤ m) : GoodK m (g.alt (1/m)) := by
  have hh : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h1 : 0 < (m:ℝ)-1 := by linarith
  have h2 : 1/((m:ℝ)-1) ≤ 1/2 := by field_simp; linarith
  cases g with
  | many => exact kernel_k hm
  | _ =>
    refine ⟨hm,?_⟩
    simp only [Family.alt]
    linarith

theorem baseK_bound {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1/4) :
    baseK w ≤ 8/3 ∧ (baseK w-1)*(1-w) ≤ baseK w/3 := by
  have ht : 0 < 1-w := by linarith
  unfold baseK
  constructor
  · field_simp
    linarith
  · field_simp
    nlinarith only [h0,h1,sq_nonneg (w-1/3)]

theorem Family.ready {g : Family} {w : ℝ} (hw : g.domain w) (s : Level) (hi : Bool) :
    g.atK s hi w ≤ 8/3 ∧ (g.atK s hi w-1)*g.bound w ≤ g.atK s hi w/3 := by
  have ht : g.atK s hi w=baseK w ∨ g.atK s hi w=g.alt w := by
    cases s <;> cases hi <;> simp [Family.atK,knob]
  rcases ht with he|he <;> rw [he]
  · cases g with
    | many => exact baseK_bound hw.1 hw.2
    | _ =>
      simp only [Family.domain] at hw
      norm_num [Family.bound,hw,baseK]
  · cases g with
    | many => exact baseK_bound hw.1 hw.2
    | _ => norm_num [Family.bound,Family.alt]

end Arbor.Wide
end
end

section
noncomputable section
namespace Arbor.Wide

open GlobalTree

variable {n m : ℕ} {d t : Fin n → Bool} {c : Fin n → Chart} {v : Entry}
    {χ ω : ℝ} {g : Family} {hi : Bool}

def kind (hi : Bool) (v : Entry) : Prop :=
  (hi=false ∧ v.b 0=0) ∨ (hi=true ∧ v.b 0=1)

theorem kind_exists (h : Chart.cond v) : ∃ hi, kind hi v := by
  rcases h.2.2.1 with hb|hb
  · exact ⟨false,Or.inl ⟨rfl,hb⟩⟩
  · exact ⟨true,Or.inr ⟨rfl,hb⟩⟩

def suited (g : Family) (m : ℕ) (c : Fin n → Chart) (d t : Fin n → Bool) :=
  Aligned g m (livePos c d).card (liveNeg c d).card (jCol m c d t)

theorem Config.load (h : Config m d t c v χ ω) (hh : kind hi v)
    (hg : suited g m c d t) (s : Level) (u : Bool) (z : ℝ) :
    Loading (make g s hi u (1/m) z) m d t c v := by
  refine ⟨hg.m3,rfl,hg.pos,hg.neg,?_,hg.limit,?_,hh⟩
  · unfold actCount
    rw [h.count]
    exact hg.spare
  · change 0 ≤ s.tag
    cases s <;> norm_num [Level.tag]

theorem choice (g : Family) (s : Level) (hi : Bool) (w : ℝ) :
    g.atK s hi w=baseK w ∨ g.atK s hi w=g.alt w := by
  cases s <;> cases hi <;> simp [Family.atK,knob]

theorem Config.ends (h : Config m d t c v χ ω) (htab : Tables) (hh : kind hi v)
    (hg : suited g m c d t) (s : Level) :
    TwoEnds m d t c v ((Chart.node n d t c v).charge χ ω)
      s.theta (9/20*s.tag) (g.atK s hi (1/m)) := by
  have hk : GoodK m (g.atK s hi (1/m)) := by
    rcases choice g s hi (1/m) with he|he <;> rw [he]
    · exact kernel_k hg.m3
    · exact alternate_k g hg.m3
  obtain ⟨hs,hj⟩ := Family.ready hg.domain s hi
  refine ⟨hk,hs,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hg.limit (by linarith only [hk.lower])).trans hj
  · intro z hz hu
    have hr := h.rate_local (h.load hh hg s false z) (htab g s hi false _ z hg.domain hz hu)
    simpa only [make,Param.ret,Param.J,Bool.false_eq_true,↓reduceIte,add_zero] using hr
  · intro z hz hu
    have hr := h.rate_local (h.load hh hg s true z) (htab g s hi true _ z hg.domain hz hu)
    simpa only [make,Param.ret,Param.J,↓reduceIte] using hr

theorem level_of_tier {θ J : ℝ} (h : strongTiers θ J) :
    ∃ s : Level, θ=s.theta ∧ J=9/20*s.tag := by
  rcases h with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
  · exact ⟨.half,rfl,by norm_num [Level.tag]⟩
  · exact ⟨.top,rfl,by norm_num [Level.tag]⟩
  · exact ⟨.quarter,rfl,by norm_num [Level.tag]⟩
  · exact ⟨.single,rfl,by norm_num [Level.tag]⟩

universe u

theorem reduce (htab : Tables) : Reduction.{u} := by
  intro n m d t c v χ ω h W _ _ A sp cap hin
  obtain ⟨g,hg⟩ := cases_aligned h.shape
  obtain ⟨hi,hh⟩ := kind_exists h.cv
  refine offer cap _ h.valid h.positive h.one hin _ _ (kernel_k hg.m3) (alternate_k g hg.m3) ?_
  intro θ J ht
  obtain ⟨s,rfl,rfl⟩ := level_of_tier ht
  have hc := h.ends htab hh (g:=g) hg s
  rcases choice g s hi (1/m) with he|he
  · exact Or.inl (he ▸ hc)
  · exact Or.inr (he ▸ hc)

end Arbor.Wide
end
end
