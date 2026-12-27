import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Frame

section
noncomputable section
namespace Arbor.EvenRow

open Fund

def outM (I : (ℝ → ℝ) → ℝ) (cost : ℝ) (v : Entry) : ℝ :=
  cost + I (fun z => (v.a z)^2 / z + (v.b z)^2) / 6

def outL (I : (ℝ → ℝ) → ℝ) (v : Entry) : ℝ :=
  I v.b - 2/3 * I (fun z => (v.a z)^2 + z * (v.b z)^2)

def rowFee (θ z A B : ℝ) : ℝ :=
  c z * A^2 / z - (4/3 - 2*θ/3) * A^2 - θ*B + (1/6 + 2*θ*z/3)*B^2

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}

theorem outL_le (sp : SpeSplit A (bias A)) (v : Entry) :
    outL sp.moment v ≤ sp.moment v.b := by
  apply sub_le_self
  refine mul_nonneg (by norm_num) (sp.moment_nonneg ?_)
  intro z hz
  exact add_nonneg (sq_nonneg _) (mul_nonneg hz.1 (sq_nonneg _))

theorem out_charge (sp : SpeSplit A (bias A)) (v : Entry) (h : v.a 0 = 0)
    (cost θ : ℝ) :
    outM sp.moment cost v - θ * outL sp.moment v =
      cost + sp.moment (fun z => rowFee θ z (v.a z) (v.b z)) := by
  have hf : (fun z => rowFee θ z (v.a z) (v.b z)) =
      (fun z => ((v.a z)^2 / z + (v.b z)^2) / 6 -
        θ * (v.b z - (2/3)*((v.a z)^2 + z*(v.b z)^2))) := by
    funext z
    unfold rowFee c
    by_cases hz : z = 0
    · simp only [hz,h]; ring
    field_simp
    ring
  rw [hf,sp.moment_sub,sp.moment_div,sp.moment_smul,sp.moment_sub,sp.moment_smul]
  unfold outM outL
  ring

variable {n : ℕ} {m l : Fin n → ℝ} {k : Fin n → Chart}

theorem input_exp (h : ∀ i, Duo sp (k i) (m i) (l i))
    (s t : Fin n → Bool) (v : Entry)
    (hA : v.a = Chart.row k s) (hB : v.b = Chart.col k t) (x : W) :
    msg (skew A) (Chart.node n s t k v).signed x ≤
      Real.exp ((∑ i, (m i - l i)) + sp.pair v.a v.b x) := by
  rw [Chart.input_prod, hA,hB,← Chart.outFun_sum,← Finset.sum_add_distrib,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => ((h i).out _ _ _).1) ?_
  intro i _
  refine ((h i).out _ _ _).2.1.trans ?_
  rw [show m i - l i + (k i).outFun sp (s i) (t i) x =
      m i + ((k i).outFun sp (s i) (t i) x - l i) by ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [Real.add_one_le_exp ((k i).outFun sp (s i) (t i) x - l i)]

theorem transfer [Nonempty W] (h : ∀ i, Duo sp (k i) (m i) (l i))
    (s t : Fin n → Bool) (v : Entry)
    (hA : v.a = Chart.row k s) (hB : v.b = Chart.col k t) (ha : v.a 0 = 0) :
    Duo sp (.node n s t k v) (outM sp.moment (∑ i, (m i - l i)) v)
      (outL sp.moment v) := by
  constructor
  · exact sp.transfer_even v.a v.b ha (input_exp h s t v hA hB)
  have hr := sp.opposite.transfer_even v.a v.b ha
    (input_exp (fun i => (h i).swap) s t v hA hB)
  simp only [sp.opposite_moment] at hr
  exact hr

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund

theorem range_line {v : Entry} (hv : Chart.Inside v.b (v.b 0) v.j)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    0 ≤ v.x z ∧ v.x z ≤ 1 ∧ (v.b 0 = 0 ∨ v.b 0 = 1) := by
  have h0 : 0 ≤ v.b 0 := by rcases hv.2.1 with h|h <;> linarith
  have h1 : v.b 0 ≤ 1 := by rcases hv.2.1 with h|h <;> linarith
  have hq : q ≤ 1/2 := by norm_num [q]
  unfold Entry.x Jet.line
  refine ⟨?_, ?_,hv.2.1⟩
  · linarith only [mul_le_mul_of_nonneg_left hv.slope_lower hz,
      mul_nonneg h0 (sub_nonneg.mpr (hu.trans hq))]
  · linarith only [mul_le_mul_of_nonneg_left hv.slope_upper hz,
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hu.trans q_lt.le))]

private theorem term_abs {v : Entry} (hv : Chart.Inside v.b (v.b 0) v.j)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    |v.b q - 2*v.b z| ≤ v.b q + 4*q*(1-z/q)*v.b 0 + 2*|v.e z| := by
  have h0 : 0 ≤ v.b 0 := by rcases hv.2.1 with h|h <;> linarith
  have hx := (range_line hv hz hu).1
  have hE : v.b q = v.b 0 + q * Jet.slope v.b := by
    unfold Jet.slope
    change v.b q = v.b 0 + q * ((v.b q - v.b 0) / q)
    rw [mul_div_cancel₀ _ q_pos.ne']
    ring
  have hQ : q*(1-z/q) = q-z := by have := q_pos; field_simp
  have hd : v.x z - v.b q ≤ 2*(q-z)*v.b 0 := by
    unfold Entry.x Jet.line
    linarith only [hE, mul_le_mul_of_nonneg_left hv.slope_lower (sub_nonneg.mpr hu)]
  rw [show 4*q*(1-z/q) = 4*(q-z) by linarith only [hQ]]
  unfold Entry.e
  rw [abs_le]
  constructor
  · linarith only [hd, le_abs_self (v.b z - v.x z)]
  · linarith only [hx, neg_le_abs (v.b z - v.x z), mul_nonneg (sub_nonneg.mpr hu) h0]

theorem edge_charge {v : Entry} (hv : Chart.Inside v.b (v.b 0) v.j)
    {z D : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (s : Bool) :
    c z*z*D * (bandSign s * (v.b q - 2*v.b z)) ≤
      (3/10)*v.x z + v.G z := by
  have hb : 0 ≤ v.b 0 := by rcases hv.2.1 with h|h <;> linarith
  have hX : 0 ≤ v.b q := hv.2.2.1
  have hzq : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).mpr hu)
  have hc := c_pos hz
  have ht : v.x z = (z/q)*v.b q + (1-z/q)*v.b 0 := by
    unfold Entry.x Jet.line Jet.slope
    change v.b 0 + z * ((v.b q - v.b 0) / q) = _
    ring
  have h1 : c z * z ≤ 3/10 * (z/q) := by
    rw [← mul_div_assoc, le_div_iff₀ q_pos]
    linarith only [mul_le_mul_of_nonneg_right (cq_le hu) hz]
  have h2 := mul_le_mul_of_nonneg_right
    (le_max_right (0:ℝ) (4*q*c z*z-3/10)) (mul_nonneg hzq hb)
  calc
    _ ≤ c z*z*D * |bandSign s * (v.b q - 2*v.b z)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ c z*z * |v.b q - 2*v.b z| := by
      rw [abs_mul,abs_bandSign,one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hD1)
        (abs_nonneg _)
    _ ≤ c z*z * (v.b q + 4*q*(1-z/q)*v.b 0 + 2*|v.e z|) :=
      mul_le_mul_of_nonneg_left (term_abs hv hz hu) (by positivity)
    _ ≤ _ := by
      rw [ht,Entry.G,G,eps]
      linarith only [mul_le_mul_of_nonneg_right h1 hX,h2]

variable {n : ℕ} {s t : Fin n → Bool} {k : Fin n → Chart} {v : Entry}

theorem signed (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    c z * v.a z ^ 2 / z ≤ 2 * K z * v.F z ^ 2 +
       ∑ i, ((3/10)*(k i).entry.x z + (k i).entry.G z) := by
  let D := Jet.slope v.a
  have he : v.a z = -z * ∑ i, bandSign (s i) * (k i).entry.b z := by
    have ha0 := ha
    rw [hv.2.2.1,Chart.row] at ha0 ⊢
    simp only [zero_mul,sub_zero,mul_one] at ha0
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,ha0,zero_sub]
    rw [neg_mul,Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
  have hD : 0 ≤ D := by
    have h := hv.2.1.1.slope_lower
    rw [ha] at h
    simpa using h
  have hD1 : D ≤ 1 := by simpa [ha] using hv.2.1.1.slope_upper
  have hdq : ∑ i, bandSign (s i) * (k i).entry.b q = -D := by
    unfold D
    rw [hv.2.2.1,Chart.slope_row,neg_neg]; rfl
  have hF : v.F z = v.a z - z*D := by rw [Entry.F,Jet.line,ha,zero_add]
  have hec (i : Fin n) : Chart.Inside (k i).entry.b ((k i).entry.b 0) (k i).entry.j := by
    have ht := hv.1 i
    cases h : k i with
    | node _ _ _ _ _ => rw [h] at ht; exact ht.2.1.2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    edge_charge (hec i) hz.le hu hD hD1 (s i))
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← Finset.mul_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hdq]
  have hscale : ∑ i, bandSign (s i) * (2 * (k i).entry.b z) =
      2 * ∑ i, bandSign (s i) * (k i).entry.b z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hscale]
  have hk : c z * v.F z ^ 2 / z ≤ 2 * K z * v.F z ^ 2 := by
    have ht := mul_le_mul_of_nonneg_right (K_c hz) (sq_nonneg (v.F z))
    rw [div_mul_eq_mul_div] at ht
    field_simp at ht ⊢
    linarith
  refine le_trans (le_of_eq ?_) (add_le_add hk le_rfl)
  rw [hF,he]
  field_simp
  ring

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund BridgeLemmas

theorem rho_up (z : ℝ) : rho0 z ≤ (1-z)/3 :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem rho_cap (z : ℝ) : rho0 z ≤ 13/50 := min_le_left _ _

theorem k_slack {z : ℝ} (hz : 0 < z) : c z + 7/25 ≤ K z := by
  have h := K_bridge hz
  have h1 : 9294/10000 + 39/10 * max 0 (z - 3171/10000) ≤ K z :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) h
  unfold c
  rcases le_total z (3171/10000) with h2|h2
  · linarith only [h2,K_lower hz]
  · linarith only [h2,h1,le_max_right (0:ℝ) (z-3171/10000)]

theorem k_strong {z : ℝ} (hz : 0 < z) : c z + 2*z^2 ≤ K z := by
  rcases le_total z (8/25) with h|h
  · unfold c
    nlinarith only [K_lower hz,h, mul_nonneg (sub_nonneg.mpr h) hz.le]
  · have h1 := K_kr z
    unfold kr at h1
    unfold c
    split at h1 <;> nlinarith only [h1,h,mul_nonneg (sub_nonneg.mpr h) hz.le]

theorem b_row {z b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (e H J t p r₀ : ℝ) (hh : H ≤ 2)
    (hJ : 0 ≤ J) (hk : J+p ≤ K z)
    (ht : rho0 z + t + (J - 9/20*z^2)*x ≤ H)
    (hs : rho0 z + t ≤ H/2 + 1/4)
    (hl : 2*J*x - H + r₀ ≤ 1/2) :
    J*(x+e)^2 - H*(x+e) + t*x + p*e^2 + r₀*max 0 e ≤ M z b x e + K z * e^2 := by
  let U := max 0 (r b*x - (x+e))
  have hU : 0 ≤ U := le_max_left _ _
  have hM : -rho0 z * x + 9/20*z^2*x^2 + 1/2*|e| + 3/2*U ≤ M z b x e := by
    unfold M templ U
    have hT : 0 ≤ T z := le_trans (by norm_num) (T_lower _)
    linarith only [mul_nonneg hT hb]
  refine le_trans ?_ (add_le_add hM le_rfl)
  have hconst := mul_le_mul_of_nonneg_right ht hx
  have hee := mul_le_mul_of_nonneg_right hk (sq_nonneg e)
  rcases le_total 0 e with he|he
  · rw [abs_of_nonneg he, max_eq_right he]
    linarith only [hconst, hee, mul_le_mul_of_nonneg_right hl he,hU]
  rw [abs_of_nonpos he,max_eq_left he,mul_zero]
  rcases le_total (H-2*J*x) (1/2) with h|h
  · linarith only [hconst,hee,hU,mul_le_mul_of_nonneg_right h (neg_nonneg.mpr he)]
  have hu : -e ≤ x/2 + U := by
    have hu' : r b*x - (x+e) ≤ U := le_max_right _ _
    unfold r at hu'
    linarith only [hu',mul_nonneg hb hx]
  have hmul := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)
  have htop : H-2*J*x-1/2 ≤ 3/2 := by linarith only [hh,mul_nonneg hJ hx]
  linarith only [hee,hmul,mul_le_mul_of_nonneg_right htop hU,
    mul_le_mul_of_nonneg_right hs hx, mul_nonneg (sq_nonneg z) (sq_nonneg x)]

theorem ordinary {z b x : ℝ} (hz : 0 < z) (hu : z ≤ q) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (e θ : ℝ) (ht : 3/4 ≤ θ) (ht2 : θ ≤ 2) :
    (1/6 + 2*θ*z/3)*(x+e)^2 - θ*(x+e) + (3/10*θ)*x + 7/25*e^2 +
      1/2 * max 0 e ≤ M z b x e + K z * e^2 := by
  have hq : z ≤ 49/120 := hu
  have hθ : 0 ≤ θ := by linarith
  have hj : 0 ≤ (1/6 + 2*θ*z/3) := by positivity
  apply b_row hb hx e θ _ _ _ _ ht2 hj
  · have hk := k_slack hz
    unfold c at hk
    linarith only [hk,mul_le_mul_of_nonneg_right ht2 hz.le]
  · have hp : 0 ≤ (1/6 + 2*θ*z/3) - 9/20*z^2 := by
      nlinarith only [hz,hq,mul_nonneg hθ hz.le,mul_nonneg hz.le (sub_nonneg.mpr hq)]
    have hv : 0 ≤ (θ-3/4) * (7/10-2*z/3) :=
      mul_nonneg (by linarith only [ht]) (by linarith only [hq])
    linarith only [rho_up z, mul_le_of_le_one_right hp hx1, hv, sq_nonneg (z-5/27)]
  · linarith only [rho_cap z,ht]
  · have hv : 0 ≤ (θ-3/4) * (1-4*z/3) :=
      mul_nonneg (by linarith only [ht]) (by linarith only [hq])
    linarith only [mul_le_of_le_one_right hj hx1,hv,hq]

theorem weak_half {z b x : ℝ} (hz : 0 < z) (hu : z ≤ q) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (e : ℝ) :
    (1/6+z/3)*(x+e)^2 - 1/2*(x+e) + (9/20*z^2)*x + 7/25*e^2 +
      0 * max 0 e ≤ M z b x e + K z * e^2 := by
  have hq : z ≤ 49/120 := hu
  have hj : 0 ≤ (1/6 + z/3) := by positivity
  apply b_row hb hx e (1/2) _ _ _ _ (by norm_num) hj
  · have hk := k_slack hz
    unfold c at hk
    linarith
  · have hp : 0 ≤ 1/6 + z/3 - 9/20*z^2 := by
      nlinarith only [hz,mul_nonneg hz.le (sub_nonneg.mpr hq)]
    linarith only [rho_up z, mul_le_of_le_one_right hp hx1]
  · linarith only [rho_cap z, hz,hq,mul_nonneg hz.le (sub_nonneg.mpr hq)]
  · linarith only [mul_le_of_le_one_right hj hx1,hq]

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund BridgeLemmas

theorem u_half {z b x : ℝ} (hz : 0 < z) (hu : z ≤ q) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (e : ℝ) :
    (1/6+z/3)*(x+e)^2 - 1/2*(x+e) + 9/20*z^2*(x+e)^2 ≤ M z b x e + K z * e^2 := by
  have hq : z ≤ 49/120 := hu
  have hj : 0 ≤ (1/6 + z/3 + 9/20*z^2) := by positivity
  let J := 1/6 + z/3 + 9/20*z^2
  have hc : J ≤ 2/5 := by
    unfold J
    nlinarith only [hz,hq,mul_nonneg hz.le (sub_nonneg.mpr hq)]
  refine le_trans (le_of_eq ?_) (b_row hb hx e (1/2) J 0 0 0 (by norm_num) hj ?_ ?_ ?_ ?_)
  · unfold J; ring
  · linarith only [hc,K_lower hz]
  · have h : 0 ≤ 1/6+z/3 := by positivity
    unfold J
    linarith only [rho_up z, mul_le_of_le_one_right h hx1]
  · linarith only [rho_cap z]
  · unfold J; linarith only [mul_le_of_le_one_right hj hx1,(show 1/6+z/3+9/20*z^2 ≤ 2/5 from hc)]

theorem u_two {z b x : ℝ} (hz : 0 < z) (hu : z ≤ q) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (e : ℝ) :
    c z*(x+e)^2 - 2*(x+e) + 19/20*z^2*(x+e)^2 ≤ M z b x e + K z * e^2 := by
  have hq : z ≤ 49/120 := hu
  let J := c z + 19/20*z^2
  have hj : 0 ≤ J := by unfold J c; positivity
  have hc : J ≤ 1 := by
    unfold J c
    nlinarith only [hz,hq,mul_nonneg hz.le (sub_nonneg.mpr hq)]
  refine le_trans (le_of_eq ?_) (b_row hb hx e 2 J 0 0 0 le_rfl hj ?_ ?_ ?_ ?_)
  · unfold J; ring
  · unfold J; linarith only [k_strong hz,sq_nonneg z]
  · linarith only [mul_le_of_le_one_right hj hx1, hc,rho_cap z,mul_nonneg (sq_nonneg z) hx]
  · linarith only [rho_cap z]
  · linarith only [mul_le_of_le_one_right hj hx1,hc]

def rpH (α z : ℝ) : ℝ := 1+25*α*z/21
def rpJ (α δ z : ℝ) : ℝ := 1/6+5*z/6 + (625*α/252+9/20*δ)*z^2

private theorem rp_linear {z α δ : ℝ} (hz : 0 < z) (hu : z ≤ q)
    (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (hp : α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) :
    2 * rpJ α δ z - rpH α z ≤ 3/5 := by
  have hq : z ≤ 49/120 := hu
  have hs : z^2 ≤ (49/120)*z := by nlinarith only [hz,hq]
  have he : (2*(625*α/252+9/20*δ))*z^2 ≤ 2*(625*α/252+9/20*δ)*(49/120*z) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  unfold rpJ rpH
  rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · linarith only [he,hq,mul_le_mul_of_nonneg_right h₁ hz.le,
      mul_le_mul_of_nonneg_right h₂ hz.le]
  · rw [h₂] at he ⊢
    linarith only [he,hq,mul_le_mul_of_nonneg_right h₁ hz.le]

private theorem rp_cost {z α δ : ℝ} (hz : 0 < z)
    (hp : α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) :
    rpJ α δ z + 1/50 ≤ K z := by
  have hc : 625*α/252+9/20*δ ≤ 625/126-4/5 := by
    rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  have h₀ := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
  unfold rpJ
  rcases le_total z (1/5) with h|h
  · linarith only [K_lower hz, h₀, h, mul_nonneg hz.le (sub_nonneg.mpr h)]
  have hh : 1/6 + 5/6*z + 625/126*z^2 ≤ K z := by
    refine le_trans ?_ (K_kr _)
    unfold kr
    split <;> linarith
  linarith only [hh,h₀,sq_nonneg (z-1/5),h]

private theorem rp_gap {z α δ : ℝ} (hz : 0 < z) (hu : z ≤ q) (ha : 0 ≤ α)
    (hd : δ ≤ 1) : rpJ α δ z + 77/200 ≤ rpH α z := by
  have hq : z ≤ 49/120 := hu
  have h1 : 0 ≤ (25/21-625/252*z)*(α*z) := mul_nonneg (by linarith) (by positivity)
  unfold rpJ rpH
  linarith only [h1, hq, mul_le_mul_of_nonneg_right hd (sq_nonneg z),
    mul_nonneg hz.le (sub_nonneg.mpr hq)]

theorem rp_bound {z b x α δ : ℝ} (hz : 0 < z) (hu : z ≤ q) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (e : ℝ) (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (hp : α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) :
    -rpH α z * (x+e) + rpJ α δ z*(x+e)^2 ≤ M z b x e + K z * e^2 := by
  have hq : z ≤ 49/120 := hu
  have hj : 0 ≤ rpJ α δ z := by unfold rpJ; positivity
  have h1 : 1 ≤ rpH α z := by unfold rpH; linarith only [mul_nonneg ha hz.le]
  have h2 : rpH α z ≤ 2 := by
    have ht : α ≤ 33/20 := by rcases hp with ⟨h,_⟩|⟨h,_⟩ <;> linarith
    unfold rpH
    linarith only [hq,mul_le_mul_of_nonneg_right ht hz.le]
  have hu1 : δ ≤ 1 := by rcases hp with ⟨_,h⟩|⟨_,h⟩ <;> linarith
  refine le_trans ?_ (b_row hb hx e (rpH α z) (rpJ α δ z) (1/8) (1/50) (-(x/10))
    h2 hj (rp_cost hz hp) ?_ ?_ ?_)
  · rcases le_total 0 e with h|h
    · rw [max_eq_right h]
      linarith only [sq_nonneg (5*x-2*e),mul_nonneg hx (sub_nonneg.mpr hx1)]
    · rw [max_eq_left h]
      linarith only [hx,sq_nonneg e]
  · linarith only [rho_cap z, rp_gap hz hu ha hu1, mul_le_of_le_one_right hj hx1,
      mul_nonneg (sq_nonneg z) hx]
  · linarith only [rho_cap z,h1]
  · linarith only [mul_le_mul_of_nonneg_right (rp_linear hz hu ha hd hp) hx,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hx1),hx1]

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund GlobalTree

def childCenter : Chart → ℝ → ℝ
  | .node _ _ _ k _ => fun z => ∑ i, 3/10 * (k i).entry.x z

def raw (p : Chart) (χ ω θ z : ℝ) : ℝ :=
  p.charge χ ω z + childCenter p z - rowFee θ z (p.entry.a z) (p.entry.b z)

def Fits (p : Chart) (χ ω : ℝ) (menu : Menu) : Prop :=
  (∀ m l, menu.keep m l) ∧
    ∀ θ f, menu.tier θ f → ∀ z, 0 < z → z ≤ q → f z ≤ raw p χ ω θ z

def universal (p : Chart) (χ ω : ℝ) : Menu :=
  ⟨fun θ f => ∀ z, 0 < z → z ≤ q → f z ≤ raw p χ ω θ z, fun _ _ => True⟩

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {n : ℕ} {s t : Fin n → Bool} {k : Fin n → Chart} {v : Entry}
  {χ ω : ℝ} {cap : Fin n → ℝ}

theorem offers [Nonempty W] (hA : v.a = Chart.row k s)
    (hB : v.b = Chart.col k t) (ha : v.a 0 = 0)
    (hk : ∀ i, Offers sp (k i) (cap i) (centerMenu (k i)))
    {menu : Menu} (hm : Fits (.node n s t k v) χ ω menu) :
    Offers sp (.node n s t k v)
      ((∑ i, cap i) + sp.moment ((Chart.node n s t k v).charge χ ω)) menu := by
  choose m l hd _ hp using fun i => (hk i).center
  let cost := ∑ i, (m i - l i)
  let p := Chart.node n s t k v
  have hc : cost + sp.moment (childCenter p) ≤ ∑ i, cap i := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
    rw [Finset.sum_add_distrib] at hs
    unfold p
    rw [childCenter, sp.moment_sum (fun i z => 3/10*(k i).entry.x z)]
    exact hs
  refine ⟨_, _,transfer hd s t v hA hB ha, outL_le sp v,hm.1 _ _,?_⟩
  intro θ f htf
  have hw : sp.moment f ≤ sp.moment (raw p χ ω θ) :=
    moment_mono_pos sp (hm.2 θ f htf)
  change sp.moment f ≤ sp.moment (fun z => p.charge χ ω z + childCenter p z -
    rowFee θ z (v.a z) (v.b z)) at hw
  rw [sp.moment_sub, sp.moment_add] at hw
  unfold Pay
  rw [out_charge sp v ha]
  change cost + _ + _ ≤ _ + sp.moment (p.charge χ ω)
  linarith only [hc,hw]

theorem full [Nonempty W] (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (hk : ∀ i, Offers sp (k i) (cap i) (centerMenu (k i))) (χ ω : ℝ) :
    Offers sp (.node n s t k v)
      ((∑ i, cap i) + sp.moment ((Chart.node n s t k v).charge χ ω))
      (universal (.node n s t k v) χ ω) :=
  offers hv.2.2.1 hv.2.2.2 ha hk ⟨fun _ _ => True.intro,fun _ _ h => h⟩

theorem take_raw {p : Chart} {c0 : ℝ} (h : Offers sp p c0 (universal p χ ω)) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      ∀ θ : ℝ, Pay sp m l c0 θ (raw p χ ω θ) := by
  obtain ⟨m,l,hd,hl,_,hp⟩ := h
  exact ⟨m,l,hd,hl,fun θ => hp θ _ (fun _ _ _ => le_rfl)⟩

def yieldAt (v : Entry) (χ ω θ z : ℝ) : ℝ :=
  v.M z + K z * (χ * v.e z ^ 2 + (ω-2) * v.F z ^ 2) +
    (4/3-2*θ/3) * (v.a z)^2 + θ*v.b z - (1/6 + 2*θ*z/3)*(v.b z)^2

def surplus : Chart → ℝ → ℝ
  | .node n s t k v => fun z =>
    C z * ((∑ i, (k i).act) - (Chart.node n s t k v).act)

theorem signed_yield (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (χ ω θ : ℝ) {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    yieldAt v χ ω θ z + surplus (.node n s t k v) z ≤
    raw (.node n s t k v) χ ω θ z := by
  unfold raw yieldAt
  rw [Chart.charge, childCenter, Chart.entry, surplus, rowFee]
  have hh := signed hv ha hz hu
  rw [Finset.sum_add_distrib] at hh
  linarith only [hh]

theorem standard_yield (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (hact : (Chart.node n s t k v).act ≤ ∑ i, (k i).act)
    (χ ω θ : ℝ) {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    yieldAt v χ ω θ z ≤ raw (.node n s t k v) χ ω θ z := by
  refine le_trans (le_add_of_nonneg_right ?_) (signed_yield hv ha χ ω θ hz hu)
  rw [surplus]
  exact mul_nonneg (le_trans (by norm_num) (C_lower hz.le)) (sub_nonneg.mpr hact)

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund GlobalTree

def normal (v : Entry) (θ z : ℝ) : ℝ :=
  rates v θ (4/3-2*θ/3) z + 1/2 * max 0 (v.e z) + 2/5 * (v.F z)^2

def half (v : Entry) (z : ℝ) : ℝ :=
  9/20*z^2*v.x z + (v.a z)^2 + 7/25 * (v.e z)^2 + 2/5 * (v.F z)^2

def parentU (v : Entry) (κ z : ℝ) : ℝ := κ * z^2 * (v.b z)^2

def parentR (v : Entry) (α δ z : ℝ) : ℝ :=
  (z*(v.b z)^2+(v.a z)^2)/6 + α/7*((1-25*z*v.b z/6)^2-1) +
    9/20*δ*z^2*(v.b z)^2 + (v.a z)^2/2

variable {χ ω z : ℝ} {v : Entry}

theorem row_budget_weak (hz : 0 < z) (hχ : 1 ≤ χ) (hω : 2 ≤ ω)
    (v : Entry) :
    K z * v.e z ^ 2 ≤ K z * (χ*v.e z ^ 2 + (ω-2)*v.F z ^ 2) := by
  apply mul_le_mul_of_nonneg_left _ (K_pos hz.le).le
  linarith only [mul_le_mul_of_nonneg_right hχ (sq_nonneg (v.e z)),
    mul_nonneg (sub_nonneg.mpr hω) (sq_nonneg (v.F z))]

theorem row_budget (hz : 0 < z) (hχ : 1 ≤ χ) (hω : 5/2 ≤ ω)
    (v : Entry) :
    K z * v.e z ^ 2 + 2/5*v.F z ^ 2 ≤ K z * (χ*v.e z ^ 2 + (ω-2)*v.F z ^ 2) := by
  have hh : 2/5 ≤ K z * (ω-2) := by
    nlinarith only [hω, K_lower hz]
  have hk := K_pos hz.le
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (v.F z)),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ (sq_nonneg (v.e z))) hk.le]

theorem line_ok (h : Chart.cond v) (hz : 0 < z) (hu : z ≤ q) :
    0 ≤ v.b 0 ∧ 0 ≤ v.x z ∧ v.x z ≤ 1 ∧ v.x z + v.e z = v.b z := by
  obtain ⟨hl,hr,hb⟩ := range_line h.2 hz.le hu
  exact ⟨by rcases hb with h|h <;> linarith,hl,hr,by unfold Entry.e; ring⟩

theorem normal_yield (h : Chart.cond v) (ha : v.a 0 = 0) (hz : 0 < z) (hu : z ≤ q)
    (hχ : 1 ≤ χ) (hω : 5/2 ≤ ω) {θ : ℝ} (ht : 3/4 ≤ θ) (ht2 : θ ≤ 2) :
    normal v θ z ≤ yieldAt v χ ω θ z := by
  obtain ⟨hb,hx,hx1,he⟩ := line_ok h hz hu
  have hm := ordinary hz hu hb hx hx1 (v.e z) θ ht ht2
  rw [he] at hm
  unfold yieldAt normal rates Entry.M Entry.J
  rw [ha, sub_zero]
  linarith only [hm, row_budget hz hχ hω v]

theorem half_yield (h : Chart.cond v) (hz : 0 < z) (hu : z ≤ q)
    (hχ : 1 ≤ χ) (hω : 5/2 ≤ ω) :
    half v z ≤ yieldAt v χ ω (1/2) z := by
  obtain ⟨hb,hx,hx1,he⟩ := line_ok h hz hu
  have hm := weak_half hz hu hb hx hx1 (v.e z)
  rw [he] at hm
  unfold yieldAt half Entry.M
  linarith only [hm, row_budget hz hχ hω v]

theorem u_half_yield (h : Chart.cond v) (hz : 0 < z) (hu : z ≤ q)
    (hχ : 1 ≤ χ) (hω : 2 ≤ ω) :
    parentU v (9/20) z ≤ yieldAt v χ ω (1/2) z := by
  obtain ⟨hb,hx,hx1,he⟩ := line_ok h hz hu
  have hm := u_half hz hu hb hx hx1 (v.e z)
  rw [he] at hm
  unfold yieldAt parentU Entry.M
  linarith only [hm, row_budget_weak hz hχ hω v,sq_nonneg (v.a z)]

theorem u_two_yield (h : Chart.cond v) (hz : 0 < z) (hu : z ≤ q)
    (hχ : 1 ≤ χ) (hω : 2 ≤ ω) :
    parentU v (19/20) z ≤ yieldAt v χ ω 2 z := by
  obtain ⟨hb,hx,hx1,he⟩ := line_ok h hz hu
  have hm := u_two hz hu hb hx hx1 (v.e z)
  rw [he] at hm
  unfold c at hm
  unfold yieldAt parentU Entry.M
  linarith only [hm,row_budget_weak hz hχ hω v]

theorem r_yield (h : Chart.cond v) (hz : 0 < z) (hu : z ≤ q)
    (hχ : 1 ≤ χ) (hω : 2 ≤ ω) {α δ : ℝ} (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (hp : α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) :
    parentR v α δ z ≤ yieldAt v χ ω 1 z := by
  obtain ⟨hb,hx,hx1,he⟩ := line_ok h hz hu
  have hm := rp_bound hz hu hb hx hx1 (v.e z) ha hd hp
  rw [he] at hm
  unfold rpH rpJ at hm
  unfold yieldAt parentR Entry.M
  linarith only [hm,row_budget_weak hz hχ hω v]

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open GlobalTree

def posHalf (v : Entry) (z : ℝ) : ℝ :=
  BridgeLemmas.cWLeafE z * v.x z + (11/30)*v.J z

def posHigh (v : Entry) (z : ℝ) : ℝ :=
  21/50 * v.x z + (11/30)*v.J z

def positive (v : Entry) : Menu :=
  ⟨fun θ f => (θ=1/2 ∧ f=posHalf v) ∨ (θ=29/20 ∧ f=posHigh v), fun _ _ => True⟩

def matchTiers (θ j : ℝ) : Prop := (θ = 3/4 ∨ θ = 1) ∧ j = 2/3

def matchNegative (v : Entry) : Menu := standardMenu v matchTiers (outNeg v)

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
    {p : Chart} {cap : ℝ}

theorem take_positive (h : Offers sp p cap (positive p.entry)) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      Pay sp m l cap (1/2) (posHalf p.entry) ∧ Pay sp m l cap (29/20) (posHigh p.entry) := by
  obtain ⟨m,l,hd,hl,_,hp⟩ := h
  exact ⟨m,l,hd,hl,hp _ _ (Or.inl ⟨rfl,rfl⟩),hp _ _ (Or.inr ⟨rfl,rfl⟩)⟩

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund GlobalTree BridgeLemmas

def small (v : Entry) (z : ℝ) : ℝ :=
  max 0 (9/20*z^2-301/50000) * v.x z + (v.a z)^2 +
    7/25*(v.e z)^2 + 2/5*(v.F z)^2

def Flexible (v : Entry) (menu : Menu) : Prop :=
  (∀ m l, menu.keep m l) ∧ ∀ θ f, menu.tier θ f →
    (θ = 1/2 ∧ ∀ z, 0 < z → z ≤ q → f z ≤ small v z) ∨
    (3/4 ≤ θ ∧ θ ≤ 2 ∧ ∀ z, 0 < z → z ≤ q → f z ≤ normal v θ z)

def uMenu (v : Entry) : Menu :=
  ⟨fun θ f => (θ=1/2 ∧ f=parentU v (9/20)) ∨ (θ=2 ∧ f=parentU v (19/20)), fun _ _ => True⟩

def rMenu (v : Entry) : Menu :=
  ⟨fun θ f => θ = 1 ∧ ∃ α δ, 0 ≤ α ∧ 0 ≤ δ ∧
      (α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) ∧ f = parentR v α δ, fun _ _ => True⟩

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {cap : ℝ} {v : Entry} {χ ω : ℝ} {menu : Menu}

theorem take_u (h : Offers sp p cap (uMenu p.entry)) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      Pay sp m l cap (1/2) (parentU p.entry (9/20)) ∧
      Pay sp m l cap 2 (parentU p.entry (19/20)) := by
  obtain ⟨m,l,hd,hl,_,hp⟩ := h
  exact ⟨m,l,hd,hl,hp _ _ (Or.inl ⟨rfl,rfl⟩),hp _ _ (Or.inr ⟨rfl,rfl⟩)⟩

theorem take_r (h : Offers sp p cap (rMenu p.entry)) :
    ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      ∀ α δ : ℝ, 0 ≤ α → 0 ≤ δ → (α ≤ 1 ∧ δ ≤ 1 ∨ α ≤ 33/20 ∧ δ = 0) →
        Pay sp m l cap 1 (parentR p.entry α δ) := by
  obtain ⟨m,l,hd,hl,_,hp⟩ := h
  exact ⟨m,l,hd,hl,fun α δ ha hd' hq => hp 1 _ ⟨rfl,α,δ,ha,hd',hq,rfl⟩⟩

theorem small_le (hv : Chart.cond v) {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    small v z ≤ half v z := by
  have h := (line_ok hv hz hu).2.1
  have hs : max 0 (9/20*z^2-301/50000) ≤ 9/20*z^2 :=
    max_le (by positivity) (by linarith)
  unfold small half
  linarith only [mul_le_mul_of_nonneg_right hs h]

theorem rates_le_normal (v : Entry) {j θ : ℝ} (hj : j ≤ 4/3-2*θ/3) (z : ℝ) :
    rates v θ j z + outNeg v z ≤ normal v θ z := by
  have hn : 0 ≤ v.J z := sq_nonneg _
  unfold normal rates outNeg
  linarith only [mul_le_mul_of_nonneg_right hj hn,le_max_left 0 (v.e z)]

theorem flex_center (p : Chart) : Flexible p.entry (centerMenu p) := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  right
  refine ⟨by norm_num, by norm_num, fun z _ _ => ?_⟩
  unfold normal rates Entry.J
  linarith only [sq_nonneg (p.entry.a z-p.entry.a 0),sq_nonneg (p.entry.e z),
    le_max_left 0 (p.entry.e z),sq_nonneg (p.entry.F z)]

theorem flex_root (hv : Chart.cond v) : Flexible v rootMenu := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  rintro _ _ ⟨rfl,rfl⟩
  right
  refine ⟨by norm_num, by norm_num, fun z hz hu => ?_⟩
  have h := (line_ok hv hz hu).2.1
  unfold normal rates Entry.J
  linarith only [h,sq_nonneg (v.a z-v.a 0),sq_nonneg (v.e z),le_max_left 0 (v.e z),
    sq_nonneg (v.F z)]

theorem flex_positive (hv : Chart.cond v) (ha : v.a 0 = 0) :
    Flexible v (positive v) := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · left
    refine ⟨rfl,fun z hz hu => ?_⟩
    have hh : cWLeafE z ≤ max 0 (9/20*z^2-301/50000) :=
      max_le_max le_rfl (by linarith)
    have h := (line_ok hv hz hu).2.1
    unfold posHalf small Entry.J
    rw [ha,sub_zero]
    linarith only [mul_le_mul_of_nonneg_right hh h, sq_nonneg (v.a z),
      sq_nonneg (v.e z), sq_nonneg (v.F z)]
  · right
    refine ⟨by norm_num, by norm_num, fun z hz hu => ?_⟩
    have h := (line_ok hv hz hu).2.1
    unfold posHigh normal rates
    linarith only [h,sq_nonneg (v.e z),sq_nonneg (v.F z), le_max_left 0 (v.e z)]

theorem flex_standard (v : Entry) {tiers : ℝ → ℝ → Prop} {extra : ℝ → ℝ}
    (ht : ∀ θ j, tiers θ j → 3/4 ≤ θ ∧ θ ≤ 2 ∧ j ≤ 4/3-2*θ/3)
    (he : ∀ z, 0 < z → z ≤ q → extra z ≤ outNeg v z) :
    Flexible v (standardMenu v tiers extra) := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  rintro θ _ ⟨j,hj,rfl⟩
  obtain ⟨h1,h2,h3⟩ := ht θ j hj
  exact Or.inr ⟨h1,h2,fun z hz hu =>
    (add_le_add le_rfl (he z hz hu)).trans (rates_le_normal v h3 z)⟩

theorem flex_plain (v : Entry) : Flexible v (standardMenu v plainTiers (fun _ => 0)) := by
  refine flex_standard _ ?_ ?_
  · rintro _ _ ⟨rfl|rfl,rfl⟩ <;> norm_num
  · intro z _ _
    unfold outNeg
    linarith only [le_max_left 0 (v.e z),sq_nonneg (v.F z)]

theorem flex_negative (v : Entry) :
    Flexible v (standardMenu v negativeTiers (outNeg v)) := by
  refine flex_standard _ ?_ (fun _ _ _ => le_rfl)
  rintro _ _ ⟨rfl|rfl,rfl⟩ <;> norm_num

theorem flex_match (v : Entry) : Flexible v (matchNegative v) := by
  refine flex_standard _ ?_ (fun _ _ _ => le_rfl)
  rintro _ _ ⟨rfl|rfl,rfl⟩ <;> norm_num

variable {n : ℕ} {s t : Fin n → Bool} {k : Fin n → Chart}

theorem Flexible.fits (hm : Flexible v menu)
    (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (hact : (Chart.node n s t k v).act ≤ ∑ i, (k i).act)
    (hχ : 1 ≤ χ) (hω : 5/2 ≤ ω) :
    Fits (.node n s t k v) χ ω menu := by
  refine ⟨hm.1, fun θ f hf z hz hu => ?_⟩
  apply le_trans _ (standard_yield hv ha hact χ ω θ hz hu)
  rcases hm.2 θ f hf with ⟨rfl,h⟩|⟨h1,h2,h⟩
  · exact (h z hz hu).trans ((small_le hv.2.1 hz hu).trans (half_yield hv.2.1 hz hu hχ hω))
  · exact (h z hz hu).trans (normal_yield hv.2.1 ha hz hu hχ hω h1 h2)

theorem fits_u (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (hact : (Chart.node n s t k v).act ≤ ∑ i, (k i).act)
    (hχ : 1 ≤ χ) (hω : 2 ≤ ω) :
    Fits (.node n s t k v) χ ω (uMenu v) := by
  refine ⟨fun _ _ => True.intro, fun θ f hf z hz hu => ?_⟩
  apply le_trans _ (standard_yield hv ha hact χ ω θ hz hu)
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact u_half_yield hv.2.1 hz hu hχ hω
  · exact u_two_yield hv.2.1 hz hu hχ hω

theorem fits_r (hv : (Chart.node n s t k v).ValidTree) (ha : v.a 0 = 0)
    (hact : (Chart.node n s t k v).act ≤ ∑ i, (k i).act)
    (hχ : 1 ≤ χ) (hω : 2 ≤ ω) :
    Fits (.node n s t k v) χ ω (rMenu v) := by
  refine ⟨fun _ _ => True.intro, fun θ f hf z hz hu => ?_⟩
  apply le_trans _ (standard_yield hv ha hact χ ω θ hz hu)
  obtain ⟨rfl, α, δ, hα,hδ,hq,rfl⟩ := hf
  exact r_yield hv.2.1 hz hu hχ hω hα hδ hq

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.GlobalTree

open Chart

universe v

def NoLive : Chart → Prop
  | .node _ _ _ c _ => ∀ i, ¬(c i).shape.Active

def LiveLeaf (p : Chart) : Prop := p.shape.Active ∧ NoLive p

inductive Ask (p : Chart) (ω : ℝ) (I : (ℝ → ℝ) → ℝ) : Menu → Prop
  | center : Ask p ω I (centerMenu p)
  | dead : ¬p.shape.Active → Ask p ω I deadMenu
  | high : p.entry.a 0 = 1 → LiveLeaf p → Ask p ω I (highLeaf I)
  | even : p.entry.a 0 = 0 → LiveLeaf p → Ask p ω I (evenLeaf I)
  | plain : Ask p ω I (standardMenu p.entry plainTiers (fun _ => 0))
  | minus : Ask p ω I (minusMenu p.entry)
  | plus : p.entry.a 0 = 1 → ¬LiveLeaf p → Ask p ω I (plusMenu p.entry)
  | extra : p.entry.a 0 = 1 → Ask p ω I (extraMenu p.entry)
  | flex {menu} : p.entry.a 0 = 0 → EvenRow.Flexible p.entry menu → Ask p ω I menu
  | raw {menu} : p.entry.a 0 = 0 → p.shape.Active → ¬LiveLeaf p →
      EvenRow.Fits p 1 ω menu → Ask p ω I menu

def request : Request := Ask

def plan := OrientSign.managed request

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {p : Chart} {ω cap : ℝ}

namespace Serves

theorem center (h : Serves request sp p ω cap) :
    Offers sp p cap (centerMenu p) := h _ Ask.center

theorem dead (h : Serves request sp p ω cap) (hn : ¬p.shape.Active) :
    Offers sp p cap deadMenu := h _ (Ask.dead hn)

theorem high (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 1) (hl : LiveLeaf p) :
    Offers sp p cap (highLeaf sp.moment) := h _ (Ask.high ha hl)

theorem even (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 0) (hl : LiveLeaf p) :
    Offers sp p cap (evenLeaf sp.moment) := h _ (Ask.even ha hl)

theorem plain (h : Serves request sp p ω cap) :
    Offers sp p cap (standardMenu p.entry plainTiers (fun _ => 0)) := h _ Ask.plain

theorem minus (h : Serves request sp p ω cap) :
    Offers sp p cap (minusMenu p.entry) := h _ Ask.minus

theorem plus (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 1) (hn : ¬LiveLeaf p) :
    Offers sp p cap (plusMenu p.entry) := h _ (Ask.plus ha hn)

theorem extra (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 1) :
    Offers sp p cap (extraMenu p.entry) := h _ (Ask.extra ha)

theorem flex (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 0) {menu : Menu}
    (hf : EvenRow.Flexible p.entry menu) : Offers sp p cap menu :=
  h _ (Ask.flex ha hf)

theorem positive (h : Serves request sp p ω cap) (hp : p.ValidTree) (ha : p.entry.a 0 = 0) :
    Offers sp p cap (EvenRow.positive p.entry) :=
  h.flex ha (EvenRow.flex_positive hp.cond_at ha)

theorem raw (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 0) (hp : p.shape.Active)
    (hn : ¬LiveLeaf p) {menu : Menu} (hf : EvenRow.Fits p 1 ω menu) :
    Offers sp p cap menu := h _ (Ask.raw ha hp hn hf)

theorem universal (h : Serves request sp p ω cap) (ha : p.entry.a 0 = 0)
    (hp : p.shape.Active) (hn : ¬LiveLeaf p) :
    Offers sp p cap (EvenRow.universal p 1 ω) :=
  h.raw ha hp hn ⟨fun _ _ => True.intro,fun _ _ h => h⟩

theorem of_odd (ha : p.entry.a 0 = 1) (hp : p.shape.Active) (hn : ¬LiveLeaf p)
    (pos : Offers sp p cap (plusMenu p.entry)) (neg : Offers sp p cap (minusMenu p.entry))
    (extra : Offers sp p cap (extraMenu p.entry)) :
    Serves request sp p ω cap := by
  intro menu h
  change Ask p ω sp.moment menu at h
  cases h with
  | center => exact pos.plus_center
  | dead hh => exact (hh hp).elim
  | high _ hl | even _ hl => exact (hn hl).elim
  | plain => exact pos.plus_plain
  | minus => exact neg
  | plus => exact pos
  | extra => exact extra
  | flex h0 | raw h0 => exact (zero_ne_one (h0.symm.trans ha)).elim

theorem of_low (ha : p.entry.a 0 = 1) (hb : p.entry.b 0 = 0)
    (hp : p.shape.Active) (hn : ¬LiveLeaf p)
    (pos : Offers sp p cap (plusMenu p.entry)) (neg : Offers sp p cap (minusMenu p.entry)) :
    Serves request sp p ω cap :=
  of_odd ha hp hn pos neg (neg.minus_low hb)

end Serves

theorem root : AtRoot.{v} plan := by
  intro r hl _ _ W _ _ A sp cap h
  change Serves request sp (r.kids 0) (r.ω 0) cap at h
  exact h.center.center_root (hl.seed.tree (0 : Fin 1))

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.EvenRow

variable {W : Type*} [Fintype W] [Nonempty W]

def slack : ℝ := Real.sqrt (5/4)-1
def leafCoef : ℝ := 2-Real.sqrt (5/4)

theorem slack_pos : 0 < slack := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5/4 by norm_num)
  have h' := Real.sqrt_nonneg (5/4)
  unfold slack
  nlinarith

theorem slack_identity : 4*slack*(2+slack) = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5/4 by norm_num)
  unfold slack
  linarith

theorem leaf_le : leafCoef ≤ 1 := by
  have h := slack_pos
  unfold slack at h
  unfold leafCoef
  linarith

theorem leaf_gt : 88196/100000 < leafCoef := by
  unfold leafCoef
  linarith only [BridgeLemmas.lamE_half_eq,BridgeLemmas.lamE_half_gt]

omit [Nonempty W] in
theorem cross_abs (A : W → W → Prop) (f g : W → ℝ) (u : ℝ) (hu : |u| ≤ 1) :
    u * dot f (act (skew A) g) ≤ avg (fun x => |f x|) * avg (fun x => |g x|) := by
  unfold dot act
  rw [← spe_avg_smul, ← spe_avg_mul]
  apply spe_avg_mono
  intro x
  rw [← mul_assoc, ← spe_avg_smul, ← spe_avg_smul]
  apply spe_avg_mono
  intro y
  refine le_trans (le_abs_self _) ?_
  simp only [abs_mul]
  have hb := mul_le_of_le_one_left (abs_nonneg (f x)) hu
  have hc := mul_le_of_le_one_left (abs_nonneg (g y)) (skew_abs_le A x y)
  exact mul_le_mul hb hc (by positivity) (by positivity)

theorem weighted_sum_sq (f g : W → ℝ) (hd : ∀ x, f x * g x = 0) (a : ℝ) :
    (a * avg (fun x => |f x|) + avg (fun x => |g x|))^2 ≤ a^2 * dot f f + dot g g := by
  let h := fun x => a * |f x| + |g x|
  have he (x : W) : h x ^ 2 = a^2 * (f x)^2 + (g x)^2 := by
    have h₀ : |f x| * |g x| = 0 := by rw [← abs_mul,hd x,abs_zero]
    unfold h
    rw [add_sq, mul_pow, sq_abs,sq_abs]
    linarith only [congrArg (fun r => 2*a*r) h₀]
  have hcs := dot_cauchy h (fun _ => 1)
  rw [dot_one,dot_self,dot_self] at hcs
  simp only [he,one_pow,spe_avg_const,mul_one,spe_avg_add,spe_avg_smul] at hcs
  rw [dot_self,dot_self,← spe_avg_smul,← spe_avg_add]
  exact hcs

theorem weighted_cross (f g : W → ℝ) (hd : ∀ x, f x * g x = 0) :
    2 * (avg (fun x => |f x|) * avg (fun x => |g x|)) ≤
      (2+slack) * dot f f + slack * dot g g := by
  let a := 2*(2+slack)
  have ha : 0 < a := by unfold a; have := slack_pos; positivity
  have hh := weighted_sum_sq f g hd a
  have mul : 2*a*slack=1 := by unfold a; linarith only [slack_identity]
  apply (mul_le_mul_iff_right₀ (show 0 < 2*a by positivity)).mp
  have he : a^2 = 2*a*(2+slack) := by unfold a; ring
  linarith only [hh,sq_nonneg (a*avg (fun x => |f x|) - avg (fun x => |g x|)),
    congrArg (fun r => r * dot g g) mul,congrArg (fun r => r * dot f f) he]

theorem positive_part (A : W → W → Prop) (h : W → ℝ) (u : ℝ) (hu : |u| ≤ 1) :
    2 * avg (fun x => max 0 (u*h x * act (skew A) h x - (h x)^2)) ≤ slack * dot h h := by
  let R := fun x => u*h x * act (skew A) h x - (h x)^2
  let f := fun x => if 0 < R x then h x else 0
  let g := fun x => h x - f x
  have hd (x : W) : f x * g x = 0 := by
    unfold g f; split <;> ring
  have he (x : W) : max 0 (R x) = u * (f x * act (skew A) h x) - (f x)^2 := by
    unfold f
    split
    · next hpos => rw [max_eq_right hpos.le]; unfold R; ring
    · next hn => rw [max_eq_left (not_lt.mp hn)]; ring
  have hh : dot h h = dot f f + dot g g := by
    rw [dot_self,dot_self,dot_self,← spe_avg_add]
    apply spe_avg_congr
    intro x
    have hfg : h x = f x + g x := by unfold g; ring
    rw [hfg]
    linarith only [hd x]
  have hk : dot f (act (skew A) g) = dot f (act (skew A) h) := by
    have hadd : act (skew A) g =
        fun x => act (skew A) h x - act (skew A) f x :=
      funext fun x => act_sub _ _ _ x
    rw [hadd, dot_sub_right, dot_act_self_zero, sub_zero]
  have hfg := (mul_le_mul_of_nonneg_left (cross_abs A f g u hu) (show (0:ℝ) ≤ 2 by norm_num)).trans
    (weighted_cross f g hd)
  rw [hk] at hfg
  change 2 * avg (fun x => max 0 (R x)) ≤ _
  rw [spe_avg_congr he,spe_avg_sub,spe_avg_smul,← dot_self,hh]
  unfold dot at hfg ⊢
  linarith only [hfg]

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open GlobalTree

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)}

def leafL (I : (ℝ → ℝ) → ℝ) : ℝ := leafCoef * I (fun _ => 1)

omit [Nonempty W] in
theorem pair_K (sp : SpeSplit A (bias A)) :
    sp.pair (fun _ => 0) (fun _ => 1) = act (skew A) (bias A) := by
  rw [SpeSplit.pair,sp.mix_zero,sp.mix_one,zero_add]

theorem leaf_bound (sp : SpeSplit A (bias A)) (f : W → ℝ)
    (u : ℝ) (hu : |u| = 1)
    (hf : ∀ x, f x ≤ (1 + u*bias A x) *
      (1 + act (skew A) (bias A) x - u*bias A x)) :
    Bound A f 0 (sp.pair (fun _ => 0) (fun _ => 1)) (leafL sp.moment) := by
  let h := bias A
  let d := act (skew A) h
  let E := fun x => max 0 (u*h x*d x - (h x)^2)
  have hu2 : u^2 = 1 := by rw [← sq_abs,hu,one_pow]
  have hh (x : W) : f x ≤ Real.exp 0 * (1 + sp.pair (fun _ => 0) (fun _ => 1) x + E x) := by
    rw [Real.exp_zero,one_mul,pair_K]
    refine (hf x).trans ?_
    have ht : u*h x*d x - (h x)^2 ≤ E x := le_max_right _ _
    change (1 + u*h x)*(1 + d x - u*h x) ≤ 1 + d x + E x
    linarith only [ht,congrArg (fun a => a * (h x)^2) hu2]
  apply bound_weaken (affine_bound (fun _ => le_max_left _ _) hh)
  have hs : 2 * avg E ≤ slack * dot (bias A) (bias A) :=
    positive_part A h u hu.le
  rw [sp.avg_pair,neg_neg,leafL,sp.moment_one]
  have hc : leafCoef + slack = 1 := by unfold leafCoef slack; ring
  linarith only [hs,congrArg (fun a => a * dot (bias A) (bias A)) hc]

omit [Nonempty W] in
theorem smallInput (p : Chart) (ha : p.entry.a = (fun _ => 0))
    (hb : p.entry.b = (fun _ => 0)) (s t : Bool) (x : W) :
    p.outFun sp s t x = bandSign s * bias A x := by
  have hh : sp.pair (fun _ => bandSign s * (1:ℝ)) (fun _ => bandSign s * (0:ℝ)) =
      bandSign s • bias A := by rw [sp.pair_smul,sp.pair_one_zero]
  unfold Chart.outFun Entry.first Entry.second
  simp only [ha,hb,mul_zero,sub_zero,mul_one] at hh ⊢
  rw [hh]; rfl

private theorem leafAB (a b u r h : ℝ) (ha : a = u*h) (hs : a+b = r)
    (f g : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf1 : f ≤ 1+a) (hg1 : g ≤ 1+b) :
    f*g ≤ (1 + u*h) * (1+r-u*h) := by
  refine mul_le_mul ?_ ?_ hg (by linarith)
  · linarith
  · linarith

theorem from_two {s t : Fin 2 → Bool} {k : Fin 2 → Chart} {v : Entry}
    (hv : (Chart.node 2 s t k v).ValidTree)
    (hA : v.a = fun _ => 0) (hB : v.b = fun _ => 1)
    (j : Fin 2) (ha : (k j).entry.a = (fun _ => 0)) (hb : (k j).entry.b = (fun _ => 0))
    (hp : ∀ i, Duo sp (k i) 0 0) :
    Bound A (msg (skew A) (Chart.node 2 s t k v).signed) 0
      (sp.pair v.a v.b) (leafL sp.moment) := by
  rw [hA,hB]
  apply leaf_bound sp _ (bandSign (s j)) (abs_bandSign _)
  intro x
  have hu (i : Fin 2) := ((hp i).out (s i) (t i) x).2.1
  simp only [Real.exp_zero, one_mul, sub_zero] at hu
  have hn (i : Fin 2) := ((hp i).out (s i) (t i) x).1
  have hj := smallInput (sp:=sp) (k j) ha hb (s j) (t j) x
  have hsum := Chart.outFun_sum (sp:=sp) s t k x
  rw [Fin.sum_univ_two, ← hv.2.2.1, ← hv.2.2.2, hA, hB, pair_K] at hsum
  rw [Chart.input_prod,Fin.prod_univ_two]
  fin_cases j
  · exact leafAB _ _ _ _ _ hj hsum _ _ (hn 0) (hn 1) (hu 0) (hu 1)
  · rw [mul_comm]
    rw [add_comm] at hsum
    exact leafAB _ _ _ _ _ hj hsum _ _ (hn 1) (hn 0) (hu 1) (hu 0)

theorem duo_leaf {s t : Fin 2 → Bool} {k : Fin 2 → Chart} {v : Entry}
    (hv : (Chart.node 2 s t k v).ValidTree)
    (hA : v.a = fun _ => 0) (hB : v.b = fun _ => 1)
    (j : Fin 2) (ha : (k j).entry.a = (fun _ => 0)) (hb : (k j).entry.b = (fun _ => 0))
    (hp : ∀ i, Duo sp (k i) 0 0) :
    Duo sp (.node 2 s t k v) 0 (leafL sp.moment) := by
  refine ⟨from_two hv hA hB j ha hb hp,?_⟩
  have h := from_two hv hA hB j ha hb (fun i => (hp i).swap)
  rw [leafL, sp.opposite_moment] at h
  exact h

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow

open Fund GlobalTree BridgeLemmas

theorem small_leaf {z : ℝ} (_hz : 0 < z) :
    max 0 (9/20*z^2-301/50000) ≤ leafCap z + 1/2 * leafCoef := by
  unfold leafCap muStar
  have hs := leaf_gt
  split_ifs with h1 h2
  · apply max_le <;> linarith only [hs,sq_nonneg z]
  · apply max_le <;> linarith only [hs,sq_nonneg z]
  · have h2' : 1/5 ≤ z := not_lt.mp h2
    apply max_le <;> linarith only [hs,sq_nonneg (z-1/5),h2']

theorem normal_leaf {z θ : ℝ} (hz : 0 < z) (hu : z ≤ q) (ht : 3/4 ≤ θ) :
    3/10*θ ≤ leafCap z + θ * leafCoef := by
  have hh : leafCoef = 2 - Real.sqrt 5 / 2 := by
    unfold leafCoef
    linarith only [lamE_half_eq]
  unfold leafCap
  rw [hh]
  linarith only [active_leafE_excess_ge_3_4 ht hz.le hu]

theorem leaf_data {v : Entry} (ha : v.a = fun _ => 0) (hb : v.b = fun _ => 1) (z : ℝ) :
    v.x z = 1 ∧ v.e z = 0 ∧ v.F z = 0 ∧ v.J z = 0 ∧
    v.M z - C z = leafCap z := by
  have hx : v.x z = 1 := by simp [Entry.x,Jet.line,Jet.slope,hb]
  have he : v.e z = 0 := by rw [Entry.e,hx,hb,sub_self]
  refine ⟨hx,he,by simp [Entry.F,Jet.line,Jet.slope,ha], by simp [Entry.J,ha], ?_⟩
  rw [Entry.M,hx,he,hb]
  exact M_leaf _

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {cap : ℝ} {menu : Menu}

theorem Flexible.of_leaf (hf : Flexible p.entry menu)
    (hA : p.entry.a = fun _ => 0) (hB : p.entry.b = fun _ => 1)
    (h : Offers sp p cap (evenLeaf sp.moment)) :
    Offers sp p cap menu := by
  have hd : Duo sp p 0 (leafL sp.moment) ∧ sp.moment leafCap ≤ cap :=
    Offers.live h
  have hl : leafL sp.moment ≤ sp.moment p.entry.b := by
    rw [hB,leafL]
    exact mul_le_of_le_one_left (sp.moment_nonneg fun _ _ => zero_le_one) leaf_le
  refine ⟨0,leafL sp.moment,hd.1,hl,hf.1 _ _,fun θ f ht => ?_⟩
  have hpt : sp.moment f ≤ sp.moment (fun z => leafCap z + θ * leafCoef * 1) := by
    refine moment_mono_pos sp (fun z hz hu => ?_)
    obtain ⟨hx,he,hF,hJ,_⟩ := leaf_data hA hB z
    rcases hf.2 θ f ht with ⟨rfl,hf⟩|⟨ht1,_,hf⟩
    · apply le_trans (hf z hz hu)
      simp only [small,hx,hA,he,hF,show (0:ℝ)^2=0 by norm_num,mul_one,mul_zero,add_zero]
      exact small_leaf hz
    · apply le_trans (hf z hz hu)
      simp only [normal,rates,hx,hJ,he,hF,max_self,show (0:ℝ)^2=0 by norm_num,mul_one,mul_zero,add_zero]
      exact normal_leaf hz hu ht1
  rw [sp.moment_add,sp.moment_smul] at hpt
  unfold Pay leafL
  linarith only [hpt,hd.2]

variable {n : ℕ} {s t : Fin n → Bool} {k : Fin n → Chart} {v : Entry}

theorem G_nonneg {v : Entry} (hv : Chart.cond v) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    0 ≤ v.G z := by
  have hb : 0 ≤ v.b 0 := by rcases hv.2.2.1 with h|h <;> linarith
  have hc := c_pos hz
  have hε := eps_nonneg hu
  unfold Entry.G G
  positivity

theorem leaf_charge (hA : v.a = fun _ => 0) (hB : v.b = fun _ => 1)
    (hv : (Chart.node n s t k v).ValidTree) (χ ω : ℝ) {z : ℝ} (hz : 0 < z) (hu : z ≤ q) :
    leafCap z ≤ (Chart.node n s t k v).charge χ ω z := by
  obtain ⟨_,he,hF,_,hM⟩ := leaf_data hA hB z
  have hg : 0 ≤ ∑ i, (k i).entry.G z :=
    Finset.sum_nonneg fun i _ => G_nonneg (hv.1 i).cond_at hz.le hu
  have hact : 0 ≤ ∑ i, (k i).act := Finset.sum_nonneg fun i _ => by
    unfold Chart.act; split <;> norm_num
  have hs : (Chart.node n s t k v).act ≤ 1 := by unfold Chart.act; split <;> norm_num
  have hc : 0 ≤ C z := le_trans (by norm_num) (C_lower hz.le)
  rw [Chart.charge,he,hF]
  linarith only [hM,hg,mul_le_mul_of_nonneg_left hs hc,mul_nonneg hc hact]

theorem leaf_offer [Nonempty W] {s t : Fin 2 → Bool} {k : Fin 2 → Chart}
    (hv : (Chart.node 2 s t k v).ValidTree)
    (hA : v.a = fun _ => 0) (hB : v.b = fun _ => 1)
    (j : Fin 2) (ha : (k j).entry.a = (fun _ => 0)) (hb : (k j).entry.b = (fun _ => 0))
    {cap : Fin 2 → ℝ} (hk : ∀ i, Offers sp (k i) (cap i) deadMenu) (χ ω : ℝ) :
    Offers sp (.node 2 s t k v)
      ((∑ i, cap i) + sp.moment ((Chart.node 2 s t k v).charge χ ω)) (evenLeaf sp.moment) := by
  refine Offers.of_live (duo_leaf hv hA hB j ha hb (fun i => (hk i).dead.1)) ?_ ?_
  · change leafL sp.moment ≤ sp.moment v.b
    rw [hB,leafL]
    exact mul_le_of_le_one_left (sp.moment_nonneg fun _ _ => zero_le_one) leaf_le
  · exact le_trans (moment_mono_pos sp (fun _ hz hu => leaf_charge hA hB hv χ ω hz hu))
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (hk i).dead.2))

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open Fund GlobalTree Chart Finset

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ}

theorem no_active_raw {x : Stage} (hs : Seed x) (h : ¬x.shape.Active)
    (s : Fin x.n → Bool) (z : ℝ) : x.raw s z = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hc : ¬(x.kid j).shape.Active := fun m => h (Shape.active_node.mpr (Or.inr ⟨j,m⟩))
  rw [(hs.zero j hc).1,mul_zero]

theorem no_active_kids (r : Frame n)
    (hl : (Shape.live (fun i => (r.x i).shape)).card = 0) (i : Fin n) :
    ¬(r.x i).shape.Active := by
  intro h
  have hi : i ∈ Shape.live (fun i => (r.x i).shape) := Shape.mem_live.mpr h
  rw [Finset.card_eq_zero.mp hl] at hi
  exact Finset.notMem_empty _ hi

theorem leaf_entries (hr : r.Legal) (hs : Seal r.stage d g ω) (he : Even n)
    (ha : r.stage.shape.Active) (hl : (Shape.live (fun i => (r.x i).shape)).card = 0) :
    (r.tree d g).entry.a = (fun _ => 0) ∧ (r.tree d g).entry.b = (fun _ => 1) := by
  have hi := no_active_kids r hl
  have hodd : Odd (∑ i, (r.x i).shape.arity) := by
    rw [r.shape,Shape.active_node] at ha
    exact ha.resolve_right fun ⟨i,h⟩ => hi i h
  have htag : r.tag = 1 := by
    simp only [Stage.shape,Shape.arity_node] at hodd
    simp only [Frame.tag,Fintype.card_fin,grandBit,ite_eq_left hodd]
  have heq : grandBit r.stage.n = 0 :=
    ite_eq_right (Nat.not_odd_iff_even.mpr he)
  constructor
  · change Chart.row r.stage.kid d = _
    rw [r.stage.row_raw d hs.count,heq]
    funext z
    have ht : r.stage.raw d z = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [(hr.seed.zero j (hi j)).1,mul_zero]
    rw [ht,mul_zero,sub_zero]
  · change r.stage.b = _
    rw [hr.col_eq,htag]
    funext z
    have ht : Stage.sums r.x r.s r.t z = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [no_active_raw (hr.children j) (hi j),mul_zero]
    rw [ht,mul_zero,sub_zero]

theorem leaf_structure (hr : r.Legal) (he : Even n)
    (ha : r.stage.shape.Active) (hl : (Shape.live (fun i => (r.x i).shape)).card = 0) :
    n = 2 ∧ ∃ j, (r.kids j).entry.a = (fun _ => 0) ∧ (r.kids j).entry.b = (fun _ => 0) := by
  have hp := hr.pruned
  rw [r.shape] at hp ha
  have h2 : n = 2 ∧ (Shape.tips (fun i => (r.x i).shape)).card = 1 := by
    obtain ⟨_,h,_⟩ := hp.active_leaf ha hl
    exact h.resolve_left fun ⟨h1,_⟩ => by rw [h1] at he; norm_num at he
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by rw [h2.2]; norm_num :
    0 < (Shape.tips (fun i => (r.x i).shape)).card)
  have hs : (r.x j).shape = Shape.tip := Shape.mem_tips.mp hj
  have hn : (r.x j).n = 0 := by simpa [Stage.shape,Shape.tip] using congrArg Shape.arity hs
  have hni := no_active_kids r hl j
  refine ⟨h2.1,j,?_,((hr.children j).dead hni).1⟩
  change Chart.row (r.x j).kid (r.s j) = _
  rw [(r.x j).row_raw _ (hr.seals j).count]
  funext z
  rw [no_active_raw (hr.children j) hni, mul_zero, sub_zero,hn]
  norm_num [grandBit]

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
    {cap : Fin n → ℝ}

theorem frame_leaf_offer (hr : r.Legal) (hs : Seal r.stage d g ω) (he : Even n)
    (ha : r.stage.shape.Active) (hl : (Shape.live (fun i => (r.x i).shape)).card = 0)
    (hk : ∀ i, Offers sp (r.kids i) (cap i) deadMenu) :
    Offers sp (r.tree d g) ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω))
      (evenLeaf sp.moment) := by
  obtain ⟨hA,hB⟩ := leaf_entries hr hs he ha hl
  obtain ⟨hn,j,hj,hb⟩ := leaf_structure hr he ha hl
  subst n
  have hv : (r.tree d g).ValidTree := hr.seed.close_valid hs.inside
  exact leaf_offer (v := (r.tree d g).entry) (t := r.t) (s := d) (k := r.kids)
    hv hA hB j hj hb hk r.χ ω

theorem frame_leaf_flex (hr : r.Legal) (hs : Seal r.stage d g ω) (he : Even n)
    (ha : r.stage.shape.Active) (hl : (Shape.live (fun i => (r.x i).shape)).card = 0)
    (hk : ∀ i, Offers sp (r.kids i) (cap i) deadMenu)
    {menu : Menu} (hm : Flexible (r.tree d g).entry menu) :
    Offers sp (r.tree d g) ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) menu := by
  obtain ⟨hA,hB⟩ := leaf_entries hr hs he ha hl
  exact hm.of_leaf hA hB (frame_leaf_offer hr hs he ha hl hk)

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.EvenRow
open GlobalTree Fund

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ}
    {cap : Fin n → ℝ}

theorem raw_mono (p : Chart) {χ₁ χ₂ ω₁ ω₂ : ℝ} (hc : χ₁ ≤ χ₂) (hw : ω₁ ≤ ω₂)
    (θ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    raw p χ₁ ω₁ θ z ≤ raw p χ₂ ω₂ θ z := by
  cases p with
  | node n s t k v =>
    unfold raw
    rw [Chart.charge,Chart.charge]
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg (v.e z)))
        (mul_le_mul_of_nonneg_right hw (sq_nonneg (v.F z)))) (K_pos hz).le
    linarith only [hh]

theorem Fits.mono {p : Chart} {menu : Menu} {χ₁ χ₂ ω₁ ω₂ : ℝ} (h : EvenRow.Fits p χ₁ ω₁ menu)
    (hc : χ₁ ≤ χ₂) (hw : ω₁ ≤ ω₂) : EvenRow.Fits p χ₂ ω₂ menu :=
  ⟨h.1,fun θ f hf z hz hu => (h.2 θ f hf z hz hu).trans (raw_mono p hc hw θ hz.le)⟩

theorem act_le_sum {s t : Fin n → Bool} {k : Fin n → Chart} {v : Entry}
    (ha : (Chart.node n s t k v).shape.Active)
    (hn : ¬LiveLeaf (Chart.node n s t k v)) :
    (Chart.node n s t k v).act ≤ ∑ i, (k i).act := by
  have hj : ∃ i, (k i).shape.Active := by
    by_contra! h
    exact hn ⟨ha,h⟩
  obtain ⟨j,hj⟩ := hj
  have hn (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ (k i).act := by
    unfold Chart.act; split <;> norm_num
  rw [Chart.act, ite_eq_left ha]
  refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ j))
  rw [Chart.act,ite_eq_left hj]

theorem frame_offers (_hr : r.Legal) (hs : Seal r.stage d g ω) (he : Even n)
    (hc : 1 ≤ r.χ)
    (hk : ∀ i, Offers sp (r.kids i) (cap i) (centerMenu (r.kids i)))
    {menu : Menu} (hm : EvenRow.Fits (r.tree d g) 1 ω menu) :
    Offers sp (r.tree d g) ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) menu := by
  have ha : (r.tree d g).entry.a 0 = 0 :=
    hs.inside.1.trans (ite_eq_right (Nat.not_odd_iff_even.mpr he))
  exact offers (v := (r.tree d g).entry) (s := d) (t := r.t) (k := r.kids)
    rfl rfl ha hk (hm.mono hc le_rfl)

theorem frame_serves (hr : r.Legal) (hf : GlobalTree.Fits plan r)
    (hs : Seal r.stage d g ω) (hp : plan.permit r.stage d ω)
    (he : Even n) (ha : r.stage.shape.Active)
    (hk : ∀ i, Serves request sp (r.kids i) (r.ω i) (cap i)) :
    Serves request sp (r.tree d g) ω ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  let p := r.tree d g
  let K₀ := (∑ i, cap i) + sp.moment (p.charge r.χ ω)
  have hA : p.entry.a 0 = 0 :=
    hs.inside.1.trans (ite_eq_right (Nat.not_odd_iff_even.mpr he))
  have hact : p.shape.Active := ha
  have hv : p.ValidTree := hr.seed.close_valid hs.inside
  have hc : 1 ≤ r.χ := (show OrientSign.Rule r from hf.row).basic
  have hw : 5/2 ≤ ω := (show OrientSign.Permit r.stage d ω from hp).even he
  have hraw (menu : Menu) (hm : EvenRow.Fits p 1 ω menu) : Offers sp p K₀ menu :=
    frame_offers hr hs he hc (fun i => (hk i).center) hm
  have hlive (hl : LiveLeaf p) : Offers sp p K₀ (evenLeaf sp.moment) := by
    have hnone : ∀ i, ¬ (r.x i).shape.Active := hl.2
    have hcard : (Shape.live (fun i => (r.x i).shape)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_of_forall_notMem (fun i h => hnone i (Shape.mem_live.mp h))
    exact frame_leaf_offer hr hs he ha hcard (fun i => (hk i).dead (hnone i))
  have hflex (menu : Menu) (hm : Flexible p.entry menu) : Offers sp p K₀ menu := by
    by_cases hl : LiveLeaf p
    · have hnone : ∀ i, ¬ (r.x i).shape.Active := hl.2
      have hcard : (Shape.live (fun i => (r.x i).shape)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        exact Finset.eq_empty_of_forall_notMem (fun i h => hnone i (Shape.mem_live.mp h))
      obtain ⟨h1,h2⟩ := leaf_entries hr hs he ha hcard
      exact hm.of_leaf h1 h2 (hlive hl)
    · apply hraw
      have ht : (Chart.node n d r.t r.kids p.entry).ValidTree := hv
      exact hm.fits ht hA (act_le_sum hact hl) le_rfl hw
  intro menu h
  change Ask p ω sp.moment menu at h
  cases h with
  | center => exact hflex _ (flex_center p)
  | dead hn => exact (hn hact).elim
  | high h1 | plus h1 | extra h1 => exact (zero_ne_one (hA.symm.trans h1)).elim
  | even _ hl => exact hlive hl
  | plain => exact hflex _ (flex_plain _)
  | minus => exact hflex _ (flex_negative _)
  | flex _ hf => exact hflex _ hf
  | raw _ _ _ hf => exact hraw _ hf

end Arbor.EvenRow
end
end

section
noncomputable section
namespace Arbor.GlobalTree
open Finset

variable {p : Chart}

theorem tip_data (hp : p.ValidTree) (ht : p.shape = Shape.tip) :
    p.entry.a = (fun _ => 0) ∧ p.entry.b = (fun _ => 0) := by
  cases p with
  | node n s t c v =>
    have hn : n = 0 := congrArg Shape.arity ht
    subst n
    change v.a = _ ∧ v.b = _
    rw [hp.2.2.1,hp.2.2.2]
    constructor <;> funext z <;> simp [Chart.row,Chart.col]

theorem one_data (hp : p.ValidTree) (ht : p.shape = Shape.tip.single) :
    p.entry.a = (fun _ => 1) ∧ p.entry.b = (fun _ => 0) := by
  cases p with
  | node n s t c v =>
    have hn : n = 1 := congrArg Shape.arity ht
    subst n
    rw [Chart.shape,Shape.single] at ht
    have hc : (c 0).shape = Shape.tip := congrFun (eq_of_heq (Shape.node.inj ht).2) 0
    obtain ⟨ha,hb⟩ := tip_data (hp.1 0) hc
    have h0 : v.a 0 = 0 ∨ v.a 0 = 1 := hp.2.1.1.2.1
    rw [hp.2.2.1] at h0
    change v.a = _ ∧ v.b = _
    rw [hp.2.2.1,hp.2.2.2]
    constructor
    · funext z
      cases hd : s 0
      · norm_num [Chart.row,hd,bandSign] at h0
      · simp [Chart.row,hb,hd,bandSign]
    · funext z
      simp [Chart.col,ha]

theorem dead_data (hp : p.ValidTree) (hpr : p.shape.Pruned) (hn : ¬p.shape.Active) :
    p.entry.a = (fun _ => p.entry.a 0) ∧ p.entry.b = (fun _ => 0) := by
  rcases hpr.inactive hn with ht|ho
  · obtain ⟨h1,h2⟩ := tip_data hp ht
    exact ⟨by rw [h1],h2⟩
  obtain ⟨h1,h2⟩ := one_data hp ho
  exact ⟨by rw [h1],h2⟩

theorem live_data (hp : p.ValidTree) (hpr : p.shape.Pruned) (hl : LiveLeaf p) :
    p.entry.a = (fun _ => p.entry.a 0) ∧ p.entry.b = (fun _ => 1) := by
  cases p with
  | node n s t c v =>
    change (Shape.node n (fun i => (c i).shape)).Pruned at hpr
    have hnone : ∀ i, ¬ (c i).shape.Active := hl.2
    have hB (i : Fin n) : (c i).entry.b = fun _ => 0 :=
      (dead_data (hp.1 i) (hpr.child i) (hnone i)).2
    have hcard : (Shape.live (fun i => (c i).shape)).card = 0 :=
      card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi => hnone i (Shape.mem_live.mp hi))
    obtain ⟨_,_,j,hj,hrest⟩ := hpr.active_leaf hl.1 hcard
    have hc : v.b = fun _ => bandSign (t j) := by
      rw [hp.2.2.2]
      funext z
      unfold Chart.col
      rw [sum_eq_single j]
      · rw [(one_data (hp.1 j) hj).1,mul_one]
      · intro i _ hi
        rw [(tip_data (hp.1 i) (hrest i hi)).1,mul_zero]
      · exact fun hx => (hx (mem_univ _)).elim
    have hp0 : v.b 0 = 0 ∨ v.b 0 = 1 := hp.2.1.2.2.1
    rw [hc] at hp0
    change v.a = (fun _ => v.a 0) ∧ v.b = _
    refine ⟨?_,?_⟩
    · rw [hp.2.2.1]
      funext z
      simp [Chart.row,hB]
    rw [hc]
    cases ht : t j
    · norm_num [bandSign,ht] at hp0
    · rfl

theorem live_high_data (hp : p.ValidTree) (hpr : p.shape.Pruned)
    (ha : p.entry.a 0 = 1) (hl : LiveLeaf p) :
    p.entry.a = (fun _ => 1) ∧ p.entry.b = (fun _ => 1) := by
  obtain ⟨h1,h2⟩ := live_data hp hpr hl
  rw [ha] at h1
  exact ⟨h1,h2⟩

theorem not_leaf_of_some {n : ℕ} {r : Frame n} (d : Fin n → Bool) (g : ℝ)
    (hl : 0 < (Shape.live (OrientSign.nodes r.x)).card) : ¬LiveLeaf (r.tree d g) := by
  obtain ⟨i,h⟩ := card_pos.mp hl
  intro hh
  exact hh.2 i (Shape.mem_live.mp h)

theorem Frame.Legal.kid_leaf {n : ℕ} {r : Frame n} (h : r.Legal)
    (i : Fin n) (ha : (r.kids i).entry.a 0 = 1) (hl : LiveLeaf (r.kids i)) :
    (r.kids i).entry.a = (fun _ => 1) ∧ (r.kids i).entry.b = (fun _ => 1) :=
  live_high_data (h.seed.tree i) (h.children i).pruned ha hl

theorem Frame.Legal.high_iff {n : ℕ} {r : Frame n} (hr : r.Legal) :
    r.stage.b 0 = 1 ↔ Odd (Shape.high (OrientSign.nodes r.x)).card := by
  rw [hr.tag_eq, Shape.high, ← odd_sum_iff_odd_card_odd]
  simp only [Frame.tag, Fintype.card_fin, OrientSign.nodes, Chart.Stage.shape, Shape.arity_node]
  unfold grandBit
  split <;> simp_all only [zero_ne_one]

end Arbor.GlobalTree
end
end
