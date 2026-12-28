import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkKlBudget
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdEnergy

section FileWalkPayoff

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

open Series Grid

structure Samples (X Y V : ℝ) (L F : Finset ℕ) (c ω : ℕ → ℝ) : Prop where
  size : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V
  cap : ∀ l ∈ L, |c l| ≤ 625
  weight : Distribution F ω
  shifts : ∀ f ∈ F, 0 < f ∧ (f:ℝ) ≤ X
  tau : ∀ m : ℕ, (m:ℝ) ≤ X^10 → (m.divisors.card:ℝ) ≤ Y

namespace Scales
variable {X Y P V H J : ℝ} {U k : ℕ} {C : ℝ} (s : Scales X Y P V H J U k C)
  {L F : Finset ℕ} {c ω : ℕ → ℝ} (p : Samples X Y V L F c ω)
include s

lemma big_four : X^2*X^2*X^2 + X^2*X^2*X^2 ≤ X^10 := by
  have h1 : 2 ≤ X^4 := (show 2 ≤ X by linarith [s.xBig]).trans
    (le_self_pow₀ s.x (by decide : 4 ≠ 0))
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ X^6)).trans_eq (by ring))

lemma slabSmall {d : ℕ} (hd : d ∈ slab H) : (d:ℝ) ≤ X^2 :=
  (slab_bounds s.h0 hd).2.trans (s.square_cap s.hX)

lemma bandSmall {i : ℤ} (hi : i ∈ band (2*J)) : |(i:ℝ)| ≤ X^2 := by
  have hj := s.j0
  have ht := (le_mul_of_one_le_right hj.le (one_le_pow₀ s.y1)).trans s.prices.jX
  exact ((mem_band (by positivity)).mp hi).trans (by linarith [s.square_cap ht])

include p

lemma colSmall {l : ℕ} (hl : l ∈ L) : (l:ℝ) ≤ X^2 :=
  (p.size l hl).2.trans (by linarith [s.square_cap s.prices.vX,s.v0])

lemma shiftSmall {f : ℕ} (hf : f ∈ F) : (f:ℝ) ≤ X^2 :=
  (p.shifts f hf).2.trans (le_self_pow₀ s.x (by decide))

lemma tauCol {l : ℕ} (hl : l ∈ L) : (l.divisors.card:ℝ) ≤ Y :=
  p.tau _ ((s.colSmall p hl).trans (pow_le_pow_right₀ s.x (by decide)))

lemma tauRow {l r : ℕ} (hl : l ∈ L) (hr : r ∈ slab P) :
    ((r*l).divisors.card:ℝ) ≤ Y := by
  apply p.tau
  rw [Nat.cast_mul]
  have h1 := (slab_bounds s.p0 hr).2.trans (s.square_cap s.prices.pX)
  exact (mul_le_mul h1 (s.colSmall p hl) (by positivity) (by positivity)).trans
    ((le_of_eq (by ring : X^2 * X^2 = X^4)).trans (pow_le_pow_right₀ s.x (by decide)))

lemma tauTrio {l d f : ℕ} (hl : l ∈ L) (hd : d ∈ slab H) (hf : f ∈ F) :
    ((d*f*l).divisors.card:ℝ) ≤ Y := by
  apply p.tau
  push_cast
  apply le_trans _ s.big_four
  exact le_add_of_le_of_nonneg
    (mul_le_mul (mul_le_mul (s.slabSmall hd) (s.shiftSmall p hf) (by positivity) (by positivity))
      (s.colSmall p hl) (by positivity) (by positivity)) (by positivity)

lemma tauSingle {i : ℤ} {f : ℕ} (hf : f ∈ F) (hi : i ∈ band (2*J)) :
    (((f:ℤ)*i).natAbs.divisors.card:ℝ) ≤ Y := by
  apply p.tau
  rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_mul,
    Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg f)]
  exact (mul_le_mul (s.shiftSmall p hf) (s.bandSmall hi) (by positivity) (by positivity)).trans
    ((le_of_eq (by ring : X^2 * X^2 = X^4)).trans (pow_le_pow_right₀ s.x (by decide)))

lemma tauPair {i j : ℤ} {l l' f : ℕ} (hl : l ∈ L) (hl' : l' ∈ L)
    (hf : f ∈ F) (hi : i ∈ band (2*J)) (hj : j ∈ band (2*J)) :
    (((f:ℤ)*det l l' i j).natAbs.divisors.card:ℝ) ≤ Y := by
  apply p.tau
  rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,det]
  push_cast
  rw [mul_sub]
  apply le_trans _ s.big_four
  apply (abs_sub _ _).trans
  have h (a : ℤ) (b : ℕ) (ha : a ∈ band (2*J)) (hb : b ∈ L) :
      |(f:ℝ)*(a*b)| ≤ X^2*X^2*X^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg f),abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b),
      ← mul_assoc]
    exact mul_le_mul (mul_le_mul (s.shiftSmall p hf) (s.bandSmall ha)
      (by positivity) (by positivity)) (s.colSmall p hb) (by positivity) (by positivity)
  exact add_le_add (h i l' hi hl') (h j l hj hl)

lemma shifts_count : (F.card:ℝ) ≤ X^2 := by
  have hx := s.x0
  simpa using mult_count (D := F) (p := 1) (by decide) (H := X^2)
    (by positivity) (fun _ h => ⟨(p.shifts _ h).1,s.shiftSmall p h⟩)

variable {A K : ℕ} {ε D : ℝ} (hx : 1 ≤ (A:ℝ)) (he : 0 ≤ ε) (hd : Series.Budget K D)
  (hs : D*(Y^100)^K ≤ (A:ℝ)^ε)
  (hg : (actual P V J L F (modes (V*Y^60)) c ω).Estimate A K ε (H*V/Y^1000))
  {W : Pane} (hn : ∀ n ∈ W.span, |(n:ℝ)| ≤ 6*X) (hw : (W.span.card:ℝ) ≤ 6*X)
include hx he hd hs hg hn hw

lemma layer_bound (axis : Bool) :
    ‖(actual P V J L F (modes (V*Y^60)) c ω).layer axis H (W.smooth axis J)‖ ≤
      X^2*H^2*V/Y^450 := by
  let g := actual P V J L F (modes (V*Y^60)) c ω
  have h : g.Shape := actual_shape s.p0 s.v0 s.j0 p.size p.cap p.weight
  have hh := s.h0
  have hv := s.v0
  have hy := s.y0
  have hx' := s.x0
  cases axis
  · apply (layer_pair_bound h hh W s.jlt (B := H^2*V/Y^500) (by positivity) ?_).trans
    · apply le_trans _ s.charges.pair1
      gcongr
    intro n h1 n' h2
    exact s.middle p.size p.cap p.weight (hn _ h1) (hn _ h2) hx he hd hs (s.shifts_count p) hg
      (fun _ h' => (p.shifts _ h').1) (fun _ h' => s.tauCol p h')
      (fun _ hl _ hl' _ hf _ hi _ hj _ => s.tauPair p hl hl' hf hi hj)
  apply (layer_axis_bound (g := g) hh W (actual_mass p.weight)
    (actual_cap hv (fun _ h' => (p.size _ h').1) p.cap) (B := H^2/(V*Y^500)) (by positivity) ?_).trans
  · apply le_trans _ s.charges.pair2
    have ht : (g.L.card:ℝ) ≤ 2*V := s.set_count p.size
    gcongr
  intro l hl f hf _ n hn'
  exact s.single (hn n hn') (p.size _ hl) (p.shifts _ hf).1 (fun _ hr => s.tauRow p hl hr)
    (fun _ hi _ => s.tauSingle p hf hi)

lemma total_bound
    (herr : ∀ d ∈ slab H, ∀ r ∈ slab P, ∀ l ∈ L, d.Coprime (r*l) → ∀ f ∈ F,
      ‖W.main d r f l - W.low J d (r*l) f‖ ≤ 1/X^100)
    (hmain : ∀ d ∈ slab H, ∀ r ∈ slab P, ∀ l ∈ L, ∀ f ∈ F, ‖W.main d r f l‖ ≤ X^8)
    (axis : Bool) :
    |physicalTotal W axis P V L F c ω| ≤ X^2/(P*H*Y^400) := by
  have hh := s.h0
  have hy := s.y0
  have hX := s.x0
  have hv : ‖W.volume‖ ≤ X^8 := W.volume_bound.trans (hw.trans
    ((show 6*X ≤ X^2 by nlinarith [s.xBig]).trans (pow_le_pow_right₀ s.x (by decide))))
  have ha := s.layer_bound p hx he hd hs hg hn hw axis
  rw [s.h] at ha herr hmain
  have h0 := transfer_stage W axis s.p0 s.v0 (fun _ h => (p.size _ h).1) p.cap p.weight
    (by positivity) (by positivity) hv herr hmain ha
  rw [← s.h] at h0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < H^4)
  apply h0.trans
  apply le_trans _ s.charges.pay
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul (X^2*H^2*V/Y^450)]
  apply add_le_add _ le_rfl
  apply le_trans _ s.charges.raw
  rw [← mul_assoc]
  have hb := s.burden (F := F) (M := modes (V*Y^60)) p.size c ω
  have ht : 1/X^100 ≤ X^8 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ s.x)).trans (by rw [one_div_one];exact one_le_pow₀ s.x)
  have h1 : 2*X^8 + 1/X^100 ≤ 3*X^8 := by linarith
  gcongr


omit hx he hd hs hg hn hw in
lemma fullApprox {a b : ℤ} {w : ℕ} (h : 0 < w)
    (hw' : X/Y^16 ≤ w) (hcard : ((Icc a b).card:ℝ) ≤ 6*X)
    {d r l : ℕ} (hd' : d ∈ slab H) (hr : r ∈ slab P) (hl : l ∈ L)
    (hcp : d.Coprime (r*l)) (f : ℕ) :
    ‖(Pane.blur a b h k).main d r f l - (Pane.blur a b h k).low J d (r*l) f‖ ≤ 1/X^100 := by
  have hh := s.h0
  have hv := s.v0
  have hy := s.y0
  have hx' := s.x0
  have hj := s.j0
  have hg := s.h1
  obtain ⟨ha,hb⟩ := slab_bounds hh hd'
  obtain ⟨hc,hc',_⟩ := s.mode_bounds (p.size _ hl) (p.size _ hl) hr
  have h1 : 4*J < d*(↑(r*l:ℕ):ℝ) := by
    have h2 := mul_le_mul ha hc (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left
      (s.y4.trans (pow_le_pow_right₀ s.y1 (by decide : 4 ≤ 2000))) hj.le
    linarith only [h2,h3,s.prices.freq,hj]
  have h2 := mul_le_mul hb hc' (Nat.cast_nonneg _) (by positivity)
  have h3 : (d:ℝ)*(↑(r*l:ℕ):ℝ) ≤ (1/Y)*(w*J) := by
    rw [one_div,le_inv_mul_iff₀ hy]
    have hy' : 50*Y ≤ Y^4 := by
      have h1' : 50 ≤ Y := by linarith only [s.y]
      exact (mul_le_mul_of_nonneg_right h1' hy.le).trans
        ((sq Y).symm.le.trans (pow_le_pow_right₀ s.y1 (by decide)))
    have h4 := mul_le_mul_of_nonneg_right hy' (sq_nonneg H)
    linarith only [h4,mul_le_mul_of_nonneg_left h2 hy.le,s.prices.wLow,
      mul_le_mul_of_nonneg_right hw' hj.le]
  apply (Pane.full_low h (slab_pos hd') (Nat.mul_pos (slab_pos hr)
    (Nat.cast_pos.mp (hv.trans_le (p.size _ hl).1))) hcp hj h1 (by positivity) h3 f).trans
  apply le_trans _ s.charges.decay
  rw [← mul_assoc]
  have h4 : 5*H*(10*H)*(2*(6*X)) ≤ X^40*Y := by
    have hh' := s.hX
    apply le_trans (b := 5*X*(10*X)*(2*(6*X)))
    · gcongr
    rw [show 5*X*(10*X)*(2*(6*X)) = X^3 * 600 by ring]
    exact mul_le_mul (pow_le_pow_right₀ s.x (by decide)) (by linarith only [s.y])
      (by norm_num) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul h2 (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans h4

omit hx he hd hs hg hn in
lemma main_le {d r l : ℕ} (hd' : d ∈ slab H) (hr : r ∈ slab P) (hl : l ∈ L) (f : ℕ) :
    ‖W.main d r f l‖ ≤ X^8 := by
  have hh := s.h0
  have hx' := s.x0
  have ha := (slab_bounds hh hd').2.trans (s.square_cap s.hX)
  have hb := (s.mode_bounds (p.size _ hl) (p.size _ hl) hr).2.1
  have h1 : (↑(r*l:ℕ):ℝ) ≤ X^2 := hb.trans (by nlinarith [s.hX,s.xBig])
  have h2 : (W.span.card:ℝ) ≤ X^2 := hw.trans (by nlinarith [s.xBig])
  apply (W.full_bound _ _ _).trans
  apply le_trans (b := X^2*X^2*X^2)
  · gcongr
  rw [show X^2*X^2*X^2 = X^6 by ring]
  exact pow_le_pow_right₀ s.x (by decide)


omit hx he hd hs hg hn in
lemma energy_unit {B : ℝ} (hB : 0 < B) (hcost : 1000*Y*X*V ≤ B*H^2)
    (hl : Rows L c V 625 B) {f : ℕ} (hf : f ∈ F) (hreg : W.Regular f Y) :
    W.energy (panel (P*V) P) L c f ≤
      (panel (P*V) P).weigh (W.joined L c f) -
        2 * (panel (P*V) P).weigh (W.horiz L c f) + X^2/(P*H*Y^400) := by
  rw [← s.h]
  have hh := s.h0
  have hv := s.v0
  have hp := s.p0
  have hy := s.y0
  have hx' := s.x0
  let μ := 24*X/H^2
  have hm : 0 ≤ μ := by unfold μ;positivity
  have h₁ : Y*(4*V/B)*μ ≤ 1 := by
    unfold μ
    field_simp
    linarith [show 0 ≤ Y*X*V by positivity]
  have h₂ : ∀ d ∈ slab H, ∀ r ∈ slab P, H^2/4 ≤ (d:ℝ)*r*V := by
    intro d hd' r hr
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul (slab_bounds hh hd').1 (slab_bounds hp hr).1
        (by positivity) (by positivity)) hv.le
    rw [s.h] at ht ⊢
    linarith
  have h₃ : ∀ d ∈ slab H, ∀ r ∈ slab P, (W.span.card:ℝ) ≤ d*(r*B) := by
    intro d hd' r hr
    apply le_of_mul_le_mul_right _ hv
    have ht := mul_le_mul_of_nonneg_right (h₂ d hd' r hr) hB.le
    linarith only [ht,hcost,mul_le_mul_of_nonneg_right hw hv.le,
      mul_le_mul_of_nonneg_right s.y1 (by positivity : 0 ≤ X*V),mul_pos hx' hv]
  have h₄ : ∀ d ∈ slab H, ∀ r ∈ slab P, ∀ l ∈ L, W.expected d (r*l) ≤ μ := by
    intro d hd' r hr l hl'
    have ht : H^2/4 ≤ (d:ℝ)*(↑(r*l:ℕ):ℝ) := by
      rw [Nat.cast_mul,← mul_assoc]
      apply (h₂ _ hd' _ hr).trans
      gcongr
      exact (p.size l hl').1
    apply (Pane.expected_bound (by positivity) ht).trans
    exact (div_le_div_of_nonneg_right hw (by positivity)).trans_eq (by unfold μ;field_simp;ring)
  apply (hreg.energy_le (panel H P) hl hB (fun d hd' l hl' =>
    Nat.mul_pos (Nat.mul_pos (slab_pos hd') (p.shifts f hf).1) (hl.dpos hl'))
    (fun _ hd' _ hl' => s.tauTrio p hl' hd' hf) (fun _ hl' => s.tauCol p hl') hm h₁ h₃ h₄).trans
  apply add_le_add le_rfl
  rw [Pane.nuisance,mul_add]
  apply le_trans _ (add_halves (X^2/(P*H*Y^400))).le
  apply add_le_add
  · apply le_trans _ s.charges.fee1
    have ht : Y+4 ≤ 2*Y := by linarith [s.y]
    gcongr
  · apply le_trans _ s.charges.fee2
    simp only [panel]
    have hd0 := slab_card hh
    have hr0 := slab_card hp
    have hl0 := s.set_count p.size
    unfold μ
    gcongr


lemma blur_sum {B B' : ℝ} (hB : 0 < B) (hcost : 1000*Y*X*V ≤ B*H^2)
    (hl : Rows L c V 625 B) (hreg : ∀ f ∈ F, W.Regular f Y)
    {R : Finset ℕ} {b : ℕ → ℝ}
    (hr : ∀ r ∈ R, P ≤ r ∧ (r:ℝ) ≤ 2*P) (hb : ∀ r ∈ R, |b r| ≤ 625)
    (rows : Rows (products R L) (coeff R L b c) H (Y^2) B')
    {a t : ℤ} {w : ℕ} (h : 0 < w)
    (hw' : X/Y^16 ≤ w) (hcard : ((Icc a t).card:ℝ) ≤ 6*X)
    (heq : W = Pane.blur a t h k) :
    |∑ f ∈ F, ω f * W.total (products R L) (coeff R L b c) f| ≤ X/Y^20 := by
  have hh := s.h0
  have hv := s.v0
  have hp := s.p0
  have hy := s.y0
  have hx' := s.x0
  have ht (axis : Bool) : |physicalTotal W axis P V L F c ω| ≤ X^2/(P*H*Y^400) := by
    apply s.total_bound p hx he hd hs hg hn hw _ (fun _ h1 _ h2 _ h3 f _ => s.main_le p hw h1 h2 h3 f)
    intro d hd' r hr' l hl' hc f _
    rw [heq]
    exact s.fullApprox p h hw' hcard hd' hr' hl' hc f
  have he' : ∑ f ∈ F, ω f * W.energy (panel (P*V) P) L c f ≤ 4*(X^2/(P*H*Y^400)) := by
    apply le_trans (b := ∑ f ∈ F, ω f *
      ((panel (P*V) P).weigh (W.joined L c f) -
       2 * (panel (P*V) P).weigh (W.horiz L c f) + X^2/(P*H*Y^400)))
    · exact sum_le_sum fun _ hf => mul_le_mul_of_nonneg_left
        (s.energy_unit p hw hB hcost hl hf (hreg _ hf)) (p.weight.nn _ hf)
    have hz := (abs_le.mp (ht false)).2
    have ha := (abs_le.mp (ht true)).1
    simp only [physicalTotal,target,Bool.false_eq_true,↓reduceIte] at hz ha
    simp only [mul_add,mul_sub,mul_left_comm (ω _) (2:ℝ),sum_add_distrib,sum_sub_distrib,
      ← mul_sum,← sum_mul]
    linarith only [hz,ha,mul_le_of_le_one_left (by positivity : 0 ≤ X^2/(P*H*Y^400)) p.weight.mass]
  have hcov : (panel (P*V) P).Covers (products R L) R := by
    rw [← s.h]
    exact panel_covers hh hp rows.size (fun r h' => ⟨(hr r h').1,by linarith [(hr r h').2]⟩)
  have hr' : (R.card:ℝ) ≤ 2*P := by
    simpa using mult_count (D := R) (p := 1) (by decide) (H := 2*P)
      (by positivity) (fun _ h' => ⟨Nat.cast_pos.mp (hp.trans_le (hr _ h').1),(hr _ h').2⟩)
  have hh' := W.total_cauchy hcov rows.bound hb p.weight
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply hh'.trans
  apply le_trans _ s.charges.energy
  apply le_trans (b := (↑(products R L).card:ℝ)*R.card*(Y^2*625)^2*(4*(X^2/(P*H*Y^400))))
  · exact mul_le_mul_of_nonneg_left he' (by positivity)
  have hd' := rows.count
  gcongr

end Scales
end
end AdjacentPair.Long

end FileWalkPayoff

section FileWalkRoll

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

def width (X Y : ℝ) := ⌊X/Y^15⌋₊

namespace Scales

variable {X Y P V H J : ℝ} {U k : ℕ} {C : ℝ} (s : Scales X Y P V H J U k C)
include s

lemma power20 : Y^20 ≤ X := (pow_le_pow_right₀ s.y1 (by decide : 20 ≤ 10000)).trans
  s.prices.xBig

lemma width_upper : (width X Y:ℝ) ≤ X/Y^15 := by
  have hx := s.x0
  have hy := s.y0
  exact Nat.floor_le (by positivity)

lemma width_lower : X/Y^16 ≤ (width X Y:ℝ) := by
  have hy := s.y0
  have h1 : 2 ≤ Y := by linarith [s.y]
  have h2 : 1 ≤ X/Y^16 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ s.y1 (by decide)).trans s.power20)
  have h3 := Nat.lt_floor_add_one (X/Y^15)
  unfold width
  rw [show X/Y^15 = Y*(X/Y^16) by field_simp] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ X/Y^16)]

lemma width_pos : 0 < width X Y := by
  have hx := s.x0
  have hy := s.y0
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.width_lower)

lemma width_spread : (k:ℝ)*width X Y ≤ X := by
  have hx := s.x0
  have hy := s.y0
  apply (mul_le_mul s.order s.width_upper (by positivity) hy.le).trans
  rw [mul_div_assoc',div_le_iff₀ (by positivity),mul_comm Y X]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ s.y1 (by decide)) hx.le

lemma fmargin : X/Y^20 < X/(16*Y) := by
  have hy := s.y0
  have h1 : 16*Y < Y^2 := by nlinarith [s.y]
  exact div_lt_div_of_pos_left s.x0 (by positivity)
    (h1.trans_le (pow_le_pow_right₀ s.y1 (by decide)))

lemma halo_price :
    32*H*(Y^2)^2 + Y*(6*X/Y^20+1)*(2*(Y*Y^2)^2) +
      6*X*(16*(Y^2)^2*Y/Y^20) ≤ X/Y^4 := by
  have hh := s.h0
  have hx := s.x0
  have hy := s.y0
  have ht := s.power20
  have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.y1
    (by decide : 19 ≤ 10000)) hh.le).trans s.prices.hX
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) s.y1) hx.le
  have h4 := mul_le_mul_of_nonneg_left
    (s.y4.trans (pow_le_pow_right₀ s.y1 (by decide : 4 ≤ 9)))
    (by positivity : 0 ≤ X*Y^2)
  field_simp
  linarith only [h1,h2,h4,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Y^2),hx]

lemma blur_price :
    2*k*(width X Y:ℝ)*((Y*Y^2)^2 + (4*Y^2)^2) ≤ X/Y^4 := by
  have hx := s.x0
  have hy := s.y0
  apply le_trans (b := 2*Y*(X/Y^15)*((Y*Y^2)^2 + (4*Y^2)^2))
  · have ht := s.order
    have hw := s.width_upper
    gcongr
  have ht := one_le_pow₀ (n := 2) s.y1
  have hu := mul_le_mul_of_nonneg_right s.y4 (by positivity : 0 ≤ Y^2)
  field_simp
  linarith only [ht,hu,show 0 < Y^6 by positivity]

lemma final_price :
    6*X*(2*Y^3)^2/Y^20 +
    2*((X/Y^20 + 2*(X/Y^4)) + X/Y^20*(2*Y^3)^2) ≤ X/Y := by
  have hx := s.x0
  have hy := s.y0
  have h1 := pow_le_pow_right₀ s.y1 (by decide : 6 ≤ 16)
  have h2 := one_le_pow₀ (n := 6) s.y1
  have h3 := mul_le_mul_of_nonneg_right
    ((show 100 ≤ Y by linarith [s.y]).trans (le_self_pow₀ s.y1 (by decide : 3 ≠ 0)))
    (by positivity : 0 ≤ Y^16)
  field_simp
  linarith only [h1,h2,h3]


variable {q : ℕ} {lo hi : ℤ} (hq : 0 < q) (hq' : (q:ℝ) ≤ Y)
    (hlo : X ≤ 16*(lo:ℝ)) (hhi : (hi:ℝ) ≤ 4*X)
include hq hq' hlo hhi

lemma blur_bounds {n : ℤ}
    (hn : n ∈ (Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).span) :
    X/Y^20 < n ∧ (n:ℝ) ≤ 5*X := by
  rw [Pane.blur_span,mem_Icc] at hn
  obtain ⟨h₁,h₂⟩ := hn
  have ha : lo ≤ (q:ℤ)*n := by
    rw [useLo,neg_le,Int.le_ediv_iff_mul_le (by positivity),neg_mul,neg_le_neg_iff,mul_comm] at h₁
    exact h₁
  have hb : (q:ℤ)*(n-(k:ℤ)*width X Y) ≤ hi := by
    rw [mul_comm,← Int.le_ediv_iff_mul_le (by positivity)]
    exact sub_le_iff_le_add.mpr h₂
  have ha' : (lo:ℝ) ≤ q*(n:ℝ) := by exact_mod_cast ha
  have hb' : (q:ℝ)*((n:ℝ)-k*(width X Y:ℝ)) ≤ hi := by exact_mod_cast hb
  have hx := s.x0
  have hy := s.y0
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < q*(n:ℝ)) (by positivity)
  constructor
  · apply s.fmargin.trans_le
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hq' h0.le]
  have hh : (n:ℝ)-k*width X Y ≤ 4*X := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < q)
    exact (hb'.trans hhi).trans (le_mul_of_one_le_left (by positivity) hq₁)
  linarith [s.width_spread]

lemma blur_cap :
    ((Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).span.card:ℝ) ≤ 6*X := by
  have hx := s.x0
  have hy := s.y0
  have h : (Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).span ⊆
      Icc (1:ℤ) (⌊5*X⌋₊:ℤ) := by
    intro n hn
    obtain ⟨ha,hb⟩ := s.blur_bounds hq hq' hlo hhi hn
    have hp : 0 < n := Int.cast_pos.mp (lt_of_lt_of_le (by positivity) ha.le)
    apply mem_Icc.mpr
    refine ⟨by omega,?_⟩
    rw [← Int.toNat_of_nonneg hp.le,Int.ofNat_le]
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
    exact hb
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  rw [Int.card_Icc,show ((↑⌊5*X⌋₊ + 1 - (1:ℤ)).toNat) = ⌊5*X⌋₊ by omega]
  exact (Nat.floor_le (by positivity)).trans (by linarith)

omit s hq hq' hlo hhi in
lemma blur_subset (a b : ℤ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Icc a b ⊆ (Pane.blur a b hm k).span := by
  rw [Pane.blur_span]
  exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right (by positivity))


variable (ht : ∀ m : ℕ, (m:ℝ) ≤ X^10 → (m.divisors.card:ℝ) ≤ Y)

include ht in
lemma blur_reg {f : ℕ} (hf : (f:ℝ) ≤ X/Y^20) :
    (Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).Regular f Y := by
  have hx := s.x0
  have hy := s.y0
  have h (n : ℤ) (hn : n ∈ (Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).span) :
      0 < n ∧ 0 < n-f ∧ (n:ℝ) ≤ X^10 := by
    obtain ⟨ha,hb⟩ := s.blur_bounds hq hq' hlo hhi hn
    have hh : 0 < n-f := by exact_mod_cast (show (0:ℝ) < n - f by linarith)
    exact ⟨by omega,hh,hb.trans ((s.square_cap le_rfl).trans
      (pow_le_pow_right₀ s.x (by decide)))⟩
  refine ⟨s.y1,fun n hn => (h n hn).1.ne',fun n hn => (h n hn).2.1.ne',?_,?_⟩
  · intro n hn
    apply ht
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (h n hn).1]
    exact (h n hn).2.2
  intro n hn
  apply ht
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (h n hn).2.1,Int.cast_sub,Int.cast_natCast]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (h n hn).2.2

lemma trim_count : ((trimmed q lo hi).card:ℝ) ≤ 6*X :=
  (Nat.cast_le.mpr (card_le_card (blur_subset _ _ _ _))).trans (s.blur_cap hq hq' hlo hhi)

variable {R L : Finset ℕ} {b c : ℕ → ℝ}
  (rows : Rows (products R L) (coeff R L b c) H (Y^2) (Y^20))
include ht rows

lemma corr_error {f : ℕ} (hf : 0 < f) (hf' : (f:ℝ) ≤ X/Y^20) :
    |corr (trimmed q lo hi) (center R L b c) f -
      (Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).total
        (products R L) (coeff R L b c) f| ≤ 2*(X/Y^4) := by
  let W := Pane.blur (useLo q lo) (useHi q hi) s.width_pos k
  let D := products R L
  let a := coeff R L b c
  have hx := s.x0
  have hy := s.y0
  have hh := s.h0
  have hr := s.blur_reg hq hq' hlo hhi ht hf'
  have hsub : trimmed q lo hi ⊆ W.span := blur_subset _ _ _ _
  have he := s.trim_count hq hq' hlo hhi
  have h1 : (f:ℝ) ≤ X^2 := (hf'.trans (div_le_self hx.le (one_le_pow₀ s.y1))).trans
    (le_self_pow₀ s.x (by decide))
  have h2 (d : ℕ) (hd : d ∈ D) : ((d*f).divisors.card:ℝ) ≤ Y := by
    have h3 : (d:ℝ) ≤ X^2 := (rows.size d hd).2.trans
      (by linarith [s.square_cap s.hX])
    apply ht
    rw [Nat.cast_mul]
    exact (mul_le_mul h3 h1 (by positivity) (by positivity)).trans
      ((le_of_eq (by ring : X^2*X^2 = X^4)).trans (pow_le_pow_right₀ s.x (by decide)))
  rw [center_eq,two_mul]
  apply (abs_sub_le _ (∑ n ∈ trimmed q lo hi, residual D a f n) _).trans
  apply add_le_add
  · apply (rows.reduce (by positivity) hf
      (ht _ (h1.trans (pow_le_pow_right₀ s.x (by decide)))) h2
      (fun _ hn => ⟨hr.n0 _ (hsub hn),hr.nf _ (hsub hn),hr.div _ (hsub hn),hr.shift _ (hsub hn)⟩)).trans
    apply le_trans _ s.halo_price
    unfold trimmed at he
    gcongr
  have h3 (n : ℤ) (hn : n ∈ W.span) : |residual D a f n| ≤ (Y*Y^2)^2 + (4*Y^2)^2 :=
    rows.residual_bound (hr.n0 _ hn) (hr.nf _ hn) (hr.div _ hn) (hr.shift _ hn)
  exact (Pane.blur_change s.width_pos k _ (by positivity) h3).trans s.blur_price

lemma center_size {f : ℕ} (hf : (f:ℝ) ≤ X/Y^20) {n : ℤ} (hn : n ∈ trimmed q lo hi) :
    |center R L b c (n-f)| ≤ 2*Y^3 := by
  have hr := s.blur_reg hq hq' hlo hhi ht hf
  have hs := blur_subset (useLo q lo) (useHi q hi) s.width_pos k hn
  have h := (rows.entry_le (hr.nf n hs)).trans
    (mul_le_mul_of_nonneg_right (hr.shift n hs) (sq_nonneg _))
  rw [center_eq,Pi.sub_apply]
  apply (abs_sub _ _).trans
  apply (add_le_add h rows.mean_le).trans
  linarith [mul_le_mul_of_nonneg_right (show 4 ≤ Y by linarith [s.y]) (sq_nonneg Y)]


variable {A : ℕ} (hx : X = (A:ℝ)) {S : Finset ℤ} (hS : Y^20 ≤ S.card)
  (hS' : ∀ d ∈ S, |d| ≤ A)
  (hf : ∀ f ∈ shifts q S, (f:ℝ) ≤ X/Y^20)
include hx hS hS' hf

lemma gap_pay (hm :
    |∑ f ∈ shifts q S, freq q S f * (Pane.blur (useLo q lo) (useHi q hi) s.width_pos k).total
      (products R L) (coeff R L b c) f| ≤ X/Y^20) :
    squareError A S (error q R L b c lo hi) ≤ X/Y := by
  have hy := s.y0
  have hx0 := s.x0
  have hl : 0 ≤ lo := by exact_mod_cast (show (0:ℝ) ≤ lo by linarith)
  have hh : hi ≤ 4*A := by exact_mod_cast (show (hi:ℝ) ≤ 4*A by linarith)
  have h' (n : ℤ) (hn : n ∈ trimmed q lo hi) : |center R L b c n| ≤ 2*Y^3 := by
    simpa using s.center_size hq hq' hlo hhi ht rows
      (f := 0) (by rw [Nat.cast_zero];positivity) hn
  rw [error_eq hq]
  apply (gap_bound hq hl hh hS' (by positivity : 0 ≤ X/Y^20) hf _ h'
    (fun _ hn _ h => s.center_size hq hq' hlo hhi ht rows (hf _ h) hn)).trans
  apply le_trans _ s.final_price
  apply add_le_add
  · exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (s.trim_count hq hq' hlo hhi) (sq_nonneg _)) (by positivity) hS
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply add_le_add _ le_rfl
  let W := Pane.blur (useLo q lo) (useHi q hi) s.width_pos k
  have he (f : ℕ) (h : f ∈ shifts q S) :
      |corr (trimmed q lo hi) (center R L b c) f - W.total (products R L) (coeff R L b c) f|
        ≤ 2*(X/Y^4) := by
    have hf0 := (shift_bounds hq
      (D := (A:ℝ)) (fun d hd => by exact_mod_cast hS' d hd) h).1
    exact s.corr_error hq hq' hlo hhi ht rows hf0 (hf _ h)
  have hh' := weighted_abs (fun f _ => (freq_cap hq S f).1) (freq_mass q S)
    (by positivity : 0 ≤ 2*(X/Y^4)) he
  simp only [mul_sub,sum_sub_distrib] at hh'
  linarith only [(abs_le.mp hm).2,(abs_le.mp hh').2]


omit rows in
theorem finite_bound
    {B : ℝ} (hB : 0 < B) (hcost : 1000*Y*X*V ≤ B*H^2)
    (hr : ∀ r ∈ R, P ≤ r ∧ (r:ℝ) ≤ 2*P)
    (hl' : ∀ l ∈ L, V ≤ l ∧ (l:ℝ) ≤ 2*V)
    (hb : ∀ r ∈ R, |b r| ≤ 625) (hc : ∀ l ∈ L, |c l| ≤ 625)
    (hr' : ∀ r ∈ R, ∀ p : ℕ, p.Prime → p ∣ r → Y^20 < p)
    (hv' : ∀ l ∈ L, ∀ p : ℕ, p.Prime → p ∣ l → Y^20 < p)
    (hB' : ∀ l ∈ L, ∀ p : ℕ, p.Prime → p ∣ l → B < p)
    {K : ℕ} {ε D : ℝ} (he : 0 ≤ ε) (hd : Series.Budget K D)
    (hs : D*(Y^100)^K ≤ (A:ℝ)^ε)
    (hg : (Grid.actual P V J L (shifts q S) (Grid.modes (V*Y^60)) c (freq q S)).Estimate
      A K ε (H*V/Y^1000)) :
    squareError A S (error q R L b c lo hi) ≤ X/Y := by
  have hy := s.y0
  have hx0 := s.x0
  have hp := s.p0
  have hv := s.v0
  have hh := s.h0
  have hsize (d : ℕ) (hd : d ∈ products R L) : H ≤ d ∧ (d:ℝ) ≤ 4*H := by
    obtain ⟨⟨r,l⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hr1,hl1⟩ := mem_product.mp hm
    obtain ⟨hr2,hr3⟩ := hr _ hr1
    obtain ⟨hl2,hl3⟩ := hl' _ hl1
    rw [s.h]
    simp only [Nat.cast_mul]
    exact ⟨mul_le_mul hr2 hl2 hv.le (by positivity),
      (mul_le_mul hr3 hl3 (by positivity) (by positivity)).trans_eq (by ring)⟩
  have rd : Rows (products R L) (coeff R L b c) H (Y^2) (Y^20) := by
    refine ⟨hh,by positivity,hsize,?_,?_⟩
    · intro d hd'
      have h1 : (d:ℝ) ≤ X^2 := (hsize _ hd').2.trans (by linarith [s.square_cap s.hX])
      have h2 := ht _ (h1.trans (pow_le_pow_right₀ s.x (by decide)))
      apply (coeff_bound (Nat.cast_ne_zero.mp (hh.trans_le (hsize _ hd').1).ne') hb hc).trans
      rw [sq]
      exact mul_le_mul h2 (by linarith [s.y]) (by norm_num) hy.le
    intro d hd' p hp' hp1
    obtain ⟨⟨r,l⟩,hm,rfl⟩ := mem_image.mp hd'
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    exact (hp'.dvd_mul.mp hp1).elim (hr' _ h1 p hp') (hv' _ h2 p hp')
  apply s.gap_pay hq hq' hlo hhi ht rd hx hS hS' hf
  let W := Pane.blur (useLo q lo) (useHi q hi) s.width_pos k
  have hxl : 1 ≤ (A:ℝ) := hx ▸ s.x
  have p : Samples X Y V L (shifts q S) c (freq q S) := by
    refine ⟨hl',hc,⟨fun f _ => (freq_cap hq S f).1,freq_mass q S⟩,?_,ht⟩
    intro f h
    exact ⟨(shift_bounds hq (D := (A:ℝ)) (fun d hd' => by exact_mod_cast hS' d hd') h).1,
      (hf _ h).trans (div_le_self hx0.le (one_le_pow₀ s.y1))⟩
  have hn (n : ℤ) (h : n ∈ W.span) : |(n:ℝ)| ≤ 6*X := by
    obtain ⟨ha,hb'⟩ := s.blur_bounds hq hq' hlo hhi h
    rw [abs_of_pos (lt_trans (by positivity) ha)]
    linarith
  have hl : Rows L c V 625 B := ⟨hv,by norm_num,fun _ h => ⟨(hl' _ h).1,
    by linarith [(hl' _ h).2]⟩,hc,hB'⟩
  exact s.blur_sum p hxl he hd hs hg hn (s.blur_cap hq hq' hlo hhi) hB hcost hl
    (fun f h => s.blur_reg hq hq' hlo hhi ht (hf f h)) hr hb rd s.width_pos s.width_lower
    (s.trim_count hq hq' hlo hhi) rfl

end Scales
end
end AdjacentPair.Long

end FileWalkRoll

section FileWalkTranslation

namespace AdjacentPair.Long
open Finset Projective
open scoped Classical
noncomputable section

open Filter Series Grid

structure Rule (δ τ ε σ ξ θ : ℝ) (K : ℕ) : Prop where
  pos : 0 < θ
  small : θ*10000 ≤ 1/100
  gap : θ*10000 ≤ δ
  coarse : θ*10000 ≤ τ
  eps : θ*10000 ≤ ε
  cost : θ*(1 + 100*(K:ℝ)) ≤ ε
  saving : θ*10000 ≤ σ
  span : θ*10000 ≤ ξ

namespace Rule
variable {δ τ ε σ ξ θ : ℝ} {K : ℕ}

lemma choose (hδ : 0 < δ) (ht : 0 < τ) (he : 0 < ε) (hs : 0 < σ)
    (hf : 0 < ξ) (K : ℕ) : ∃ θ : ℝ, Rule δ τ ε σ ξ θ K := by
  let B := min (1/100) (min δ (min τ (min ε (min σ ξ))))
  have hB : 0 < B := by unfold B;positivity
  let θ := min (B/10000) (ε/(1+100*(K:ℝ)))
  have h : θ*10000 ≤ B := (le_div_iff₀ (by norm_num : (0:ℝ)<10000)).mp (min_le_left _ _)
  simp only [B,le_min_iff] at h
  exact ⟨θ,by unfold θ;positivity,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    (le_div_iff₀ (by positivity : 0 < 1+100*(K:ℝ))).mp (min_le_right _ _),h.2.2.2.2.1,h.2.2.2.2.2⟩

variable {x u v : ℝ} (r : Rule δ τ ε σ ξ θ K) (hx : 1 ≤ x) (hy : 10^6 ≤ x^θ)
include r hx hy

set_option maxRecDepth 4096 in
lemma scales {k : ℕ} {C : ℝ} (hc : Series.Budget k C) (hC : C ≤ x^θ)
    (hk : (k:ℝ) ≤ x^θ) (hθ : 300 ≤ θ*k) (hu : domain δ u v) :
    ∃ U : ℕ, Scales x (x^θ) (x^u) (x^v) (x^u*x^v)
      (x^(2*(u+v)-1)*(x^θ)^20) U k C := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hu
  have h0 := zero_lt_one.trans_le hx
  have hδ : 0 < δ := by linarith [r.pos,r.gap]
  have h7 : 1 ≤ x^(u+v) := Real.one_le_rpow hx (by linarith)
  have h8 : 1 ≤ x^v := Real.one_le_rpow hx (by linarith)
  have h9 : 1 ≤ x^θ := by linarith
  have ht : 1 ≤ (x^(u+v))^2*x^v*(x^θ)^70 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h7) h8) (one_le_pow₀ h9)
  refine ⟨⌈(x^(u+v))^2*x^v*(x^θ)^70⌉₊,hx,hy,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,hc,hC,hk,?_⟩
  · rw [← Real.rpow_mul_natCast h0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.small]
  · rw [← Real.rpow_mul_natCast h0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.gap]
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le (u+v) 2,← Real.rpow_sub_one h0.ne']
    rw [mul_comm (2:ℝ) (u+v)]
    norm_num
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le]
    exact (Real.rpow_one x).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith))
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,
      ← Real.rpow_add h0,mul_comm x (x^v),← Real.rpow_add_one h0.ne']
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.gap]
  · rw [← Real.rpow_add h0,← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
    exact (Real.rpow_le_rpow_of_exponent_le hx (show _ ≤ 1 by norm_num;linarith [r.small])).trans_eq
      (Real.rpow_one _)
  · rw [← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,
      ← Real.rpow_add h0,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.small]
  · rw [← Real.rpow_add h0]
    exact Nat.le_ceil _
  · rw [← Real.rpow_add h0]
    have hs := Nat.ceil_lt_add_one (show 0 ≤ (x^(u+v))^2*x^v*(x^θ)^70 by positivity)
    linarith
  rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;exact hθ)


omit hy in
lemma cost_bound {D : ℝ} (hD : D ≤ x^θ) :
    D*((x^θ)^100)^K ≤ x^ε := by
  have h0 := zero_lt_one.trans_le hx
  apply (mul_le_mul_of_nonneg_right hD (by positivity)).trans
  rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith [r.cost]

lemma margin (u v : ℝ) :
    1000*x^θ*x*x^v ≤ x^(v-(2*(u+v)-1)+δ)*(x^u*x^v)^2 := by
  have h0 := zero_lt_one.trans_le hx
  have hy' : 1000 ≤ x^θ := by linarith
  apply le_trans (b := x^θ*x^θ*x*x^v)
  · gcongr
  rw [← Real.rpow_add h0,← Real.rpow_add_one h0.ne',← Real.rpow_add h0,
    ← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith [r.gap,r.pos]

lemma shift_small :
    2*x^(1-ξ) ≤ x/(x^θ)^20 ∧ 2*x^(1-ξ) ≤ x^(1-ξ/2) := by
  have h0 := zero_lt_one.trans_le hx
  have h2 : 2 ≤ x^θ := by linarith
  have hh := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ x^(1-ξ))
  rw [← Real.rpow_add h0] at hh
  constructor
  · apply hh.trans
    rw [le_div_iff₀ (by positivity)]
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
    apply (Real.rpow_le_rpow_of_exponent_le hx _).trans_eq (Real.rpow_one _)
    norm_num
    linarith [r.span,r.pos]
  exact hh.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith [r.span,r.pos]))

omit hy in
lemma bound20 {a : ℝ} (ha : τ ≤ a) : (x^θ)^20 ≤ x^a := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith [r.coarse,r.pos]

omit hy in
lemma full_price (u v : ℝ) :
    x^(u+2*v-σ) ≤ (x^u*x^v)*x^v/(x^θ)^1000 := by
  have h0 := zero_lt_one.trans_le hx
  rw [← Real.rpow_add h0,← Real.rpow_add h0,← Real.rpow_mul_natCast h0.le,← Real.rpow_sub h0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith [r.saving,r.pos]

end Rule
lemma tau_threshold {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (X:ℝ)^10 →
      (m.divisors.card:ℝ) ≤ (X:ℝ)^θ := by
  have h := (tendsto_pow_atTop (α := ℕ) (n := 10) (by decide)).eventually
    (Ord.tau_small (show 0 < θ/10 by positivity))
  filter_upwards [h] with X hx m hm
  by_cases h0 : m = 0
  · simp [h0,Real.rpow_nonneg]
  have hs := hx m (Nat.pos_of_ne_zero h0) (by exact_mod_cast hm)
  simpa only [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg X : (0:ℝ) ≤ X),
    show ((10:ℕ):ℝ)*(θ/10) = θ by push_cast;ring] using hs

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem translation_of_geometric (h : Geometric) : Translation := by
  intro δ hδ
  obtain ⟨τ,ht,ht',hgeo⟩ := h δ hδ
  refine ⟨τ,ht,ht',?_⟩
  intro κ ξ hk hk' hf hf'
  obtain ⟨ε,σ,he,hs,K,hK⟩ := hgeo κ ξ hk hk' hf hf'
  obtain ⟨θ,r⟩ := Rule.choose hδ ht he hs hf K
  have hθ := r.pos
  obtain ⟨k,hk0⟩ := exists_nat_gt (300/θ)
  have hk1 : 300 ≤ θ*k := (div_lt_iff₀' hθ).mp hk0 |>.le
  obtain ⟨C,hC⟩ := Series.budget k
  obtain ⟨D,hD⟩ := Series.budget K
  refine ⟨θ,hθ,?_⟩
  filter_upwards [hK,Ord.rpow_eventually hθ (10^6),Ord.rpow_eventually hθ C,
    Ord.rpow_eventually hθ D,Ord.rpow_eventually hθ k, tau_threshold hθ,eventually_ge_atTop 1]
    with X hX hY hc0 hd0 hk2 hτ hX1
  intro u v q R L b c lo hi S huv hq hq' hr hl hr' hl' hcoarse hsq hb hc hlo hhi hS hS'
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX1
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  obtain ⟨U,s⟩ := r.scales hx hY hC hc0 hk2 hk1 huv
  have hy1 : 1 ≤ (X:ℝ)^θ := by linarith
  have hsize : ∀ f ∈ shifts q S, 0 < f ∧ (f:ℝ) ≤ 2*(X:ℝ)^(1-ξ) := by
    intro f hmem
    obtain ⟨ha,hb'⟩ := shift_bounds hq hS' hmem
    exact ⟨ha,(le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq)).trans hb'⟩
  have hs' : ∀ d ∈ S, |d| ≤ X := by
    intro d hd
    exact_mod_cast (hS' _ hd).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (show 1-ξ ≤ 1 by linarith)).trans_eq
        (Real.rpow_one _))
  have h20 := r.bound20 hx le_rfl
  rw [Real.rpow_sub hx0,Real.rpow_one]
  apply s.finite_bound hq hq' (by exact_mod_cast hlo) (by exact_mod_cast hhi) hτ rfl
    ((r.bound20 hx hk.le).trans hS) hs' (fun f hf0 =>
      (hsize f hf0).2.trans (r.shift_small hx hY).1)
    (by positivity) (r.margin hx hY u v) hr hl hb hc
    (fun i hi p hp hp' => h20.trans_lt (hr' i hi p hp hp'))
    (fun i hi p hp hp' => h20.trans_lt (hl' i hi p hp hp')) hcoarse
    he.le hD (r.cost_bound hx hd0)
  intro a w₁ w₂ ψ ha hw
  let J := (X:ℝ)^(2*(u+v)-1)*((X:ℝ)^θ)^20
  let M := modes ((X:ℝ)^v*((X:ℝ)^θ)^60)
  let g := actual ((X:ℝ)^u) ((X:ℝ)^v) J L (shifts q S) M c (freq q S)
  have hJ : (X:ℝ)^(2*(u+v)-1) ≤ J :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy1)
  have hJ' : J ≤ (X:ℝ)^(2*(u+v)-1+ε) := by
    unfold J
    rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.eps]
  have hm (m : ℤ) (hm : m ∈ M) : m ≠ 0 ∧ |(m:ℝ)| ≤ (X:ℝ)^(v+ε) := by
    obtain ⟨hm0,hm'⟩ := mem_erase.mp hm
    refine ⟨hm0,((mem_band (by positivity)).mp hm').trans ?_⟩
    rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith [r.eps]
  have hw' : Distribution (shifts q S) (freq q S) :=
    ⟨fun _ _ => (freq_cap hq S _).1,freq_mass q S⟩
  have hfreq (f : ℕ) (_ : f ∈ shifts q S) : ‖g.ω f‖ ≤ (X:ℝ)^(-κ) := by
    obtain ⟨ha',hb'⟩ := freq_cap hq S f
    change ‖(freq q S f:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha',Real.rpow_neg hx0.le,← one_div]
    exact hb'.trans (one_div_le_one_div_of_le (by positivity) hS)
  exact (hX u v J L (shifts q S) M g.c g.ω a w₁ w₂ ψ huv hJ hJ' hl hl' hcoarse hsq
    (fun f hm' => ⟨(hsize f hm').1,(hsize f hm').2.trans (r.shift_small hx hY).2⟩)
    hm hfreq (Grid.actual_mass hw') ha hw).trans (r.full_price hx u v)

end
end AdjacentPair.Long

end FileWalkTranslation
