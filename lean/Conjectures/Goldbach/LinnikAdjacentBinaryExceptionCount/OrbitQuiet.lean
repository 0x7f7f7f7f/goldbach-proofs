import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchFrontInput

/-! The constant mode after simultaneous shearing of the two packets. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

variable {t : Stage} {X A ρ Z Y B ε : ℝ} {k : ℕ} {g : Rule}
    {i : TripleKey} {q : Duo} {a b D : ℕ} {v : Rack} {u : Rig} {j : ℝ}
    {F : Spread} {W : Node} {f : Signal} {z : ℂ}

def quietFee (Y : ℝ) := 1536*Y^21*Rig.voicePrice Y

theorem fee_quiet : Fee quietFee :=
  ((fee_const (by norm_num : (1:ℝ) ≤ 1536)).mul (fee_id.pow 21)).mul Rig.fee_voice

def quietNorm (u : Rig) (v : Rack) (j : ℝ) (z : ℂ) :=
  ‖z‖ * (u.A^7*(u.L*(24*u.A^3*u.W*v.H*v.U^2/v.J * (u.loom v j).price u.A))/v.r^2)

lemma quiet_scale {r C M : ℝ} (hf : Seed f) (hn : Tone 0 f)
    (hs : Shell f r C M) (z : ℂ) :
    Seed (z • f) ∧ Tone 0 (z • f) ∧ Shell (z • f) r C (‖z‖*M) := by
  refine ⟨hf.smul z,?_,hs.scale,hs.width,mul_nonneg (norm_nonneg _) hs.amp,?_⟩
  · intro y x
    rw [period_smul,period_smul,hn y x]
    ring
  intro x hx
  rw [period_smul] at hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hs.bound x (fun he => hx (by rw [he,mul_zero]))
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
  rw [period_smul,norm_mul]
  exact mul_le_mul_of_nonneg_left h₆ (norm_nonneg _)

lemma quiet_support {S : ℕ} (r : u.Ready X Y)
    (e : v.Access X u.W u.cut Y Y) (hz : v.Cusp S D)
    (hf : Woven u.k (u.R+1) F) (hj : |j| = 1) (z : ℂ) :
    Seed (z • u.quietAt v j F D) ∧ Tone 0 (z • u.quietAt v j F D) ∧
      Shell (z • u.quietAt v j F D) v.r u.R (quietNorm u v j z) := by
  have h := r.fine e j
  have hM : 0 ≤ 24*u.A^3*u.W*v.H*v.U^2/v.J := by
    have ha := r.rule.large
    have hw := r.early
    have hh := e.good.hp
    have hJ := e.good.jp
    positivity
  obtain ⟨hs,hn,hk⟩ := h.quiet (α := v.actual (u.loom v j) D)
    (r.fabric e.good hz hj hf) (fun _ hb => e.good.zero h hb D) hM
  exact quiet_scale hs hn hk z

lemma quiet_shrink {S : ℕ} (e : v.Access X u.W u.cut Y Y) (hz : v.Cusp S D) :
    v.r/Real.sqrt D ≤ v.r := by
  have hd := Real.sqrt_le_sqrt (show (1:ℝ) ≤ D by exact_mod_cast hz.positive)
  rw [Real.sqrt_one] at hd
  exact div_le_self (e.good.rp hz.price).le hd

lemma quiet_span {S : ℕ} (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (e : v.Access X u.W u.cut Y Y) (hz : v.Cusp S D) :
    2*u.R^2*t.r*(v.r/Real.sqrt D) ≤ X^100 := by
  have hx := r.large_one
  have hx₀ := zero_lt_one.trans_le hx
  have hr : v.r ≤ X^10 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [e.good.rr hz.price]
    exact e.scale.trans (le_self_pow₀ (one_le_pow₀ hx) (by norm_num))
  have ht' := (ht.crude_front_scale r.large).1
  have hv := (quiet_shrink e hz).trans hr
  have hu := r.radius.trans r.slow
  have hc : 2 ≤ X := by linarith [r.large]
  have hu₀ := r.high
  have hr₀ := e.good.rp hz.price
  have hp := ht.rp
  calc
    _ ≤ X*X^2*X^20*X^10 := by gcongr
    _ = X^33 := by ring
    _ ≤ X^100 := pow_le_pow_right₀ hx (by decide)

lemma quiet_ratio {S : ℕ} (e : v.Access X u.W u.cut Y Y) (hz : v.Cusp S D)
    (hu : v.U = t.U) (hv : v.B = t.B) :
    t.U/(v.J*v.r*t.s) ≤ 2 := by
  have h₁ := Real.sqrt_le_sqrt (show (1:ℝ) ≤ D by exact_mod_cast hz.positive)
  rw [Real.sqrt_one] at h₁
  have h₂ : 1 ≤ (v.q:ℝ) := by exact_mod_cast e.good.q
  have hl : 1 ≤ lengthAt D v.q := one_le_mul_of_one_le_of_one_le h₁ h₂
  have h₃ := e.good.jp
  have h₄ := e.good.rp hz.price
  have h₅ := e.good.sp
  have hs : v.s = t.s := by rw [Rack.s,hu,hv,s]
  rw [← hu,← hs]
  exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left e.good.up.le hl)
    (by positivity)).trans (hz.dilation_range e.good).2

lemma quiet_weight {S : ℕ} (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (e : v.Access X u.W u.cut Y Y) (hz : v.Cusp S D)
    (hu : v.U = t.U) (hv : v.B = t.B) (hh : v.H ≤ t.H)
    (hZ : ‖z‖ ≤ t.B/(t.H*t.s)) (j : ℝ) :
    quietNorm u v j z * (v.r/Real.sqrt D) ≤
      48*Y^12*Rig.voicePrice Y*(t.U*t.B) := by
  have hj := e.good.jp
  have hV := e.good.hp
  have hr := e.good.rp hz.price
  have hs := ht.sp
  have hU := ht.up
  have hH := ht.hp
  have hB := ht.bp
  have hR := r.toll
  have hL := r.unit
  have ha := r.rule.large
  have hw := r.early
  have hp : 0 ≤ (u.loom v j).price u.A := by
    change 0 ≤ ((2*Rack.span u.W+3)*u.A)*u.A^3
    have hs' := r.width.1
    positivity
  have hp' := r.voice v j
  have hvp := hp.trans hp'
  have h₁ := r.volume
  have h₂ := r.bound
  have h₃ := r.W
  have h₄ := quiet_shrink e hz
  calc
    _ ≤ (t.B/(t.H*t.s)) *
        (Y^7*(Y*(24*Y^3*Y*t.H*t.U^2/v.J * Rig.voicePrice Y))/v.r^2) * v.r := by
      unfold quietNorm
      rw [hu]
      gcongr
    _ = (24*Y^12*Rig.voicePrice Y*(t.U*t.B)) * (t.U/(v.J*v.r*t.s)) := by
      field_simp <;> ring
    _ ≤ (24*Y^12*Rig.voicePrice Y*(t.U*t.B))*2 :=
      mul_le_mul_of_nonneg_left (quiet_ratio e hz hu hv) (by positivity)
    _ = _ := by ring

lemma quiet_head (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (h : KernelRule g A B ε k) (hb : B ≤ Y) (q : Duo) :
    (∑ n ∈ t.headSet q, t.headWeight B n * n.natAbs.divisors.card) ≤
      t.mass*(Y/t.r)*Y := by
  have hr := ht.rp
  have hy := r.toll
  have hB := h.cost
  have hx : X ≤ X^100 := le_self_pow₀ r.large_one (by norm_num)
  have hsub : t.terms q ⊆ t.F := filter_subset _ _
  have hw : (∑ d ∈ t.terms q, ‖t.ω d‖) ≤ t.mass :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  have hi : Set.InjOn (fun d : ℕ => -(d:ℤ)) (↑(t.terms q) : Set ℕ) := by
    intro d _ n _ he
    change -(d:ℤ) = -(n:ℤ) at he
    omega
  rw [headSet,negatives,sum_image hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ Y/t.r)) (zero_le_one.trans hy))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hτ := r.divs d ((ht.freq d (hsub hd)).2.1.trans hx)
  simp only [headWeight,Int.natAbs_neg,Int.natAbs_natCast]
  gcongr

lemma quiet_divisors (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (p : t.Aligned q a b) :
    ((tier q a b).divisors.card:ℝ) ≤ Y := by
  apply r.divs
  refine (p.ceiling ht).trans ?_
  have hx : 4 ≤ X := by linarith [r.large]
  calc
    _ ≤ X*X^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = X^3 := by ring
    _ ≤ X^100 := pow_le_pow_right₀ r.large_one (by decide)

theorem quiet_bound (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (h : KernelRule g A B ε k) (hi : i ∈ g.triples) (hb : B ≤ Y)
    (p : t.Aligned q a b) (e : v.Access X u.W u.cut Y Y) (hz : v.Cusp (tier q a b) D)
    (hu : v.U = t.U) (hv : v.B = t.B) (hh : v.H ≤ t.H)
    (hf : Woven u.k (u.R+1) F) (hj : |j| = 1)
    (hw : Pivot D (tier q a b) W) (hc : AtCusp (tier q a b) W (t.head g i q) f)
    (hs : Seed f) (hZ : ‖z‖ ≤ t.B/(t.H*t.s)) :
    |form (tag (tier q a b)) (sloped j f) (z • u.quietAt v j F D)| ≤
      quietFee Y * t.mass * (t.U*t.B) / tier q a b := by
  have hp := head_packet ht h hi q
  have ha := (head_admissible ht q).dvd
    (show tier q a b ∣ q.1*q.2 from ⟨a*b,p.product.symm⟩)
  obtain ⟨hseed,htone,hshell⟩ := quiet_support r e hz hf hj z
  unfold head at hc
  have he := hc.shear_constant (p.square ht) hw hz.level hp ha
    (fun n _ => head_front t g i n) hs hj (show 3 ≤ u.R by linarith [r.high])
    hseed htone hshell (quiet_span ht r e hz)
  have hx := r.large_one
  have hy := r.toll
  have hq : 0 < (tier q a b:ℝ) := Nat.cast_pos.mpr (p.pos ht)
  have hmass : 0 ≤ t.mass := sum_nonneg fun _ _ => norm_nonneg _
  have hr := ht.rp
  have hB := ht.bp
  have hU := ht.up
  have hV := e.good.rp hz.price
  have hvo := Rig.fee_voice.one hy
  have hR := r.high
  have hR' := r.radius
  have hdiv := quiet_divisors ht r p
  have hlog := r.log
  have hlog' : 0 ≤ Real.log (1+X^100) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hweight := quiet_weight ht r e hz hu hv hh hZ j
  have hm := hshell.amp
  have hhead := quiet_head ht r h hb q
  have hhead' : 0 ≤ ∑ n ∈ t.headSet q, t.headWeight B n * n.natAbs.divisors.card :=
    sum_nonneg fun n hn => mul_nonneg (hp.weight_nn n hn) (Nat.cast_nonneg _)
  rw [show 16*u.R^5*quietNorm u v j z*t.r*(v.r/Real.sqrt D) =
    16*u.R^5*(quietNorm u v j z*(v.r/Real.sqrt D))*t.r by ring] at he
  refine he.trans ?_
  calc
    _ ≤ Y * ((16*Y^5*(48*Y^12*Rig.voicePrice Y*(t.U*t.B))*t.r*(2*Y)*
        (t.mass*(Y/t.r)*Y)) / tier q a b) := by
      refine mul_le_mul hdiv (div_le_div_of_nonneg_right ?_ hq.le)
        (by positivity) (by positivity)
      refine mul_le_mul ?_ hhead hhead' (by positivity)
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hlog zero_le_two)
        (by positivity) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hr.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith : 0 ≤ u.R) hR' 5) (by norm_num)) hweight
        (by positivity) (by positivity)
    _ = quietFee Y * t.mass * (t.U*t.B) / tier q a b := by
      unfold quietFee
      field_simp <;> ring


end
end AdjacentPair.Projective.Stage
