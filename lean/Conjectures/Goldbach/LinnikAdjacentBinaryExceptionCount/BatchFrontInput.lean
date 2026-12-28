import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitChorus
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitStageScale

section FileFrontInput

/-! The conjugated first member of the separated pairing.
Indices are negative so that the horizontal oscillation is conjugated too. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter MeasureTheory
open scoped Classical
noncomputable section

def negatives (S : Finset ℕ) := S.image (fun f : ℕ => -(f:ℤ))

def headSet (t : Stage) (q : Duo) := negatives (t.terms q)

def headSignal (t : Stage) (g : Rule) (i : TripleKey) (m : ℤ) : Signal :=
  fun x => star (t.ω m.natAbs * firstWave g t.r (-m) i x)

def head (t : Stage) (g : Rule) (i : TripleKey) (q : Duo) :=
  packet (t.headSet q) (t.headSignal g i)

def headWeight (t : Stage) (b : ℝ) (m : ℤ) : ℝ :=
  ‖t.ω m.natAbs‖ * (b / t.r)

variable {t : Stage} {X A ρ Z R b ε : ℝ} {k : ℕ} {g : Rule} {i : TripleKey} {q : Duo}

theorem Valid.front_r (ht : Valid t X A ρ Z k) : 0 < t.r := by
  have h₁ : 0 < t.P := by linarith [ht.P.1]
  have h₂ : 0 < t.V := by linarith [ht.V.1]
  have h₃ : 0 < t.M := by linarith [ht.M.1]
  have h₄ : 0 < t.B := by linarith [ht.B]
  have h₅ := ht.d.1
  have h₆ := ht.e.1
  unfold r C s U
  positivity

theorem front_term (hr : 0 < t.r) (h : KernelRule g R b ε k) (hi : i ∈ g.triples) (m : ℤ) :
    SupportAt (t.headSignal g i m) t.r 200 (t.headWeight b m) := by
  have hf := h.front i hi t.r hr (-m)
  refine ⟨hr,by norm_num,mul_nonneg (norm_nonneg _) hf.amp,?_,?_⟩
  · exact continuous_star.measurable.comp (measurable_const.mul hf.meas)
  · intro x hx
    have hn : firstWave g t.r (-m) i x ≠ 0 := by
      intro hz
      simp [headSignal,hz] at hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hf.bound x hn
    refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
    rw [headSignal,norm_star,norm_mul]
    exact mul_le_mul_of_nonneg_left h₆ (norm_nonneg _)

theorem head_front (t : Stage) (g : Rule) (i : TripleKey) (m : ℤ) :
    InFront t.r (t.headSignal g i m) := by
  intro x hx
  refine winL_on (F := sampledLeft g (((-m:ℤ):ℝ)/t.r^2) i) ?_
  change firstWave g t.r (-m) i x ≠ 0
  intro h
  simp [headSignal,h] at hx

theorem head_vertical (t : Stage) (g : Rule) (i : TripleKey) (m : ℤ) :
    Vertical (t.headSignal g i m) := by
  intro y x
  simp only [headSignal,firstWave_vertical g t.r (-m) i y x]

theorem head_packet (ht : Valid t X A ρ Z k) (h : KernelRule g R b ε k) (hi : i ∈ g.triples)
    (q : Duo) : Packet (t.headSet q) (t.headSignal g i) t.r 200 (t.headWeight b) :=
  ⟨ht.front_r,by norm_num,fun m _ => front_term ht.front_r h hi m,
    fun m _ => head_vertical t g i m⟩

theorem head_admissible (ht : Valid t X A ρ Z k) (q : Duo) :
    Admissible (q.1*q.2) (t.headSet q) := by
  intro m hm
  unfold headSet negatives terms at hm
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hf,hc⟩ := mem_filter.mp hf
  have hp := (ht.freq f hf).1
  exact ⟨by omega,by simpa using hc.symm⟩

end
end AdjacentPair.Projective.Stage

end FileFrontInput

section FileFrontCrude

/-! Crude polynomial bounds for error signals. Narrowness controls the
horizontal coordinate. The overlap calculation counts the four entries of
an integer frame, so no uniform estimate for a family of levels is needed. -/
namespace AdjacentPair.Projective

open Finset Filter Long MeasureTheory
open scoped Classical
noncomputable section

variable {X r B M u L N : ℝ} {S D : ℕ} {f g v : Signal} {W : Node}

private lemma crude_tiles {H : ℝ} (hH : 0 ≤ H) :
    (((tiles_finite H).toFinset.card):ℝ) ≤ (2*H+1)^4 := by
  let I := Long.band H
  let F : Frame → (ℤ × ℤ) × (ℤ × ℤ) := fun A =>
    ((A 0 0,A 0 1),(A 1 0,A 1 1))
  have hc : (tiles_finite H).toFinset.card ≤ ((I ×ˢ I) ×ˢ (I ×ˢ I)).card := by
    apply card_le_card_of_injOn F
    · intro A ha
      have he : A ∈ tiles H := (Set.Finite.mem_toFinset _).mp ha
      have ht (i j : Fin 2) : A i j ∈ I := (Long.mem_band hH).mpr (he i j)
      exact mem_product.mpr ⟨mem_product.mpr ⟨ht 0 0,ht 0 1⟩,mem_product.mpr ⟨ht 1 0,ht 1 1⟩⟩
    · intro A _ C _ he
      have h₁ : A 0 0 = C 0 0 := congrArg (fun p => p.1.1) he
      have h₂ : A 0 1 = C 0 1 := congrArg (fun p => p.1.2) he
      have h₃ : A 1 0 = C 1 0 := congrArg (fun p => p.2.1) he
      have h₄ : A 1 1 = C 1 1 := congrArg (fun p => p.2.2) he
      apply integralCoords_injective
      funext i j
      change A i j = C i j
      fin_cases i <;> fin_cases j <;> assumption
  apply (Nat.cast_le.mpr hc).trans
  simp only [card_product,Nat.cast_mul]
  exact (show (I.card:ℝ)*I.card*(I.card*I.card) = (I.card:ℝ)^4 by ring).le.trans
    (pow_le_pow_left₀ (by positivity) (Long.card_band hH) 4)

private lemma crude_geom (hx : 1000 ≤ X) (hf : SupportAt f r B M)
    (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20) :
    r*B + B^2/r ≤ X^61 := by
  have h₁ : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hr₀ := hf.scale
  have hb₀ : 0 < B := zero_lt_one.trans_le hf.width
  have ha : r*B ≤ X^60 := by
    apply (mul_le_mul hr hb hb₀.le (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)
  have hc : B^2/r ≤ X^60 := by
    rw [show B^2/r = B^2*(1/r) by ring]
    apply (mul_le_mul (pow_le_pow_left₀ hb₀.le hb 2) hr' (by positivity) (by positivity)).trans
    rw [← pow_mul,← pow_add]
  rw [show X^61 = X*X^60 from pow_succ' _ _]
  exact (add_le_add ha hc).trans ((two_mul _).symm.le.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private lemma crude_room (hf : SupportAt f r B M) (hn : Narrow f)
    (hb : r*B + B^2/r ≤ X^61) {x : Space} (hx : f x ≠ 0) :
    room (X^61) x := by
  have hr := hf.scale
  have hB := zero_lt_one.trans_le hf.width
  obtain ⟨hu,hv,hw,hd,_⟩ := hf.bounds hx (hn x hx)
  have hh : |x.1 0 * x.2 1 / x.1 1| ≤ r*B := by
    have hz : |horiz x| ≤ 1 := by
      rw [abs_of_nonneg (hn x hx).left]
      exact (hn x hx).right.le
    rw [mul_div_right_comm,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hd
  have hc := (abs_sub_abs_le_abs_sub (x.2 0) (x.1 0*x.2 1/x.1 1)).trans hw
  have ha : 0 ≤ B^2/r := by positivity
  intro i
  fin_cases i <;> constructor <;> simp only [Fin.zero_eta,Fin.mk_one] <;> linarith

private lemma probe_crude (hf : SupportAt f r B M) (hn : Narrow f)
    (hb : r*B + B^2/r ≤ X^61) (hX : 0 < X) (S : ℕ)
    {x : Space} (hx : f x ≠ 0) :
    ‖probe (tag S) f x‖ ≤ (2*(2*X^61*X^61)+1)^4*M := by
  let H := 2*X^61*X^61
  have ht (A : Frame) (ha : f (act (embed A) x) ≠ 0) : A ∈ (tiles_finite H).toFinset :=
    (Set.Finite.mem_toFinset _).mpr
      (intersect_tiles (by positivity) (by positivity) (crude_room hf hn hb hx)
        (hf.bound x hx).1 (crude_room hf hn hb ha))
  have hv (y : Space) : ‖f y‖ ≤ M := by
    by_cases hy : f y = 0
    · rw [hy,norm_zero]
      exact hf.amp
    exact (hf.bound y hy).2.2.2.2.2
  rw [probe_finite _ _ _ ht]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _A ∈ (tiles_finite H).toFinset, M := by
      refine sum_le_sum fun A _ => ?_
      by_cases h : S ∣ (A 1 0).natAbs
      · simpa [tag,h] using hv (act (embed A) x)
      · simpa [tag,h] using hf.amp
    _ = ((tiles_finite H).toFinset.card:ℝ)*M := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (crude_tiles (H := H) (by unfold H; positivity)) hf.amp

private lemma envelope_crude (hx : 1000 ≤ X) (M : ℝ) :
    M*((2*(2*X^61*X^61)+1)^4*M)*(2*X^61)*(2*X^61)*(2*X^61)*(2*X^61) ≤
      (X^500*M)^2 := by
  have hx' : 1 ≤ X := by linarith
  have hp : 0 < X := by linarith
  let R := X^61
  have hr : 1 ≤ R := one_le_pow₀ hx'
  have h₁ : 2*R ≤ X^62 := by
    rw [show X^62 = X*X^61 from pow_succ' _ _]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₂ : 2*(2*R*R)+1 ≤ X^123 := by
    have hs : 1 ≤ R^2 := one_le_pow₀ hr
    calc
      _ ≤ 5*R^2 := by linarith
      _ ≤ X*R^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by unfold R; rw [← pow_mul,← pow_succ']
  calc
    _ = ((2*(2*R*R)+1)^4 * (2*R)^4) * M^2 := by
      change M*((2*(2*R*R)+1)^4*M)*(2*R)*(2*R)*(2*R)*(2*R) = _
      ring
    _ ≤ ((X^123)^4*(X^62)^4)*M^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 4) (pow_le_pow_left₀ (by positivity) h₁ 4)
        (by positivity) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx' (by decide)) (sq_nonneg _)

lemma SupportAt.crude_self (hf : SupportAt f r B M) (hx : 1000 ≤ X) (S : ℕ)
    (hn : Narrow f) (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20) :
    Real.sqrt (form (tag S) f f) ≤ X^500*M := by
  have hX : 0 < X := by linarith
  have hM := hf.amp
  have hB := zero_lt_one.trans_le hf.width
  have hr₀ := hf.scale
  have hc := crude_geom hx hf hr hr' hb
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(le_abs_self _).trans ?_⟩
  have hseed := hf.seed hn
  rw [← Real.norm_eq_abs,form]
  refine le_trans ?_ (envelope_crude hx M)
  refine (hseed.density hseed (tag S)).envelope (A := X^61) (B := X^61)
    (C := X^61) (D := X^61) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) ?_
  intro x hne
  have hf' : f x ≠ 0 := fun he => hne (by simp [density,he])
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf.bounds hf' (hn x hf')
  have h₆ : r*B ≤ X^61 := (le_add_of_nonneg_right (by positivity : 0 ≤ B^2/r)).trans hc
  have h₇ : B^2/r ≤ X^61 := (le_add_of_nonneg_left (by positivity : 0 ≤ r*B)).trans hc
  refine ⟨h₁.trans h₆,h₂.trans h₆,h₃.trans h₇,h₄.trans h₆,?_⟩
  rw [Real.norm_eq_abs,density]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_star]
  exact mul_le_mul h₅ (probe_crude hf hn hc hX S hf') (norm_nonneg _) hM

lemma SupportAt.crude_self_layer (hf : SupportAt f r B M) (hx : 1000 ≤ X) (hs : S ≠ 0)
    (hn : Narrow f) (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20) :
    Real.sqrt (form (component 1 S) f f) ≤ X^500*M :=
  (Real.sqrt_le_sqrt (layer_le_form hs (hf.seed hn))).trans
    (hf.crude_self hx S hn hr hr' hb)

private lemma crude_combine {a b : ℝ} (h₁ : Real.sqrt a ≤ X^500*M)
    (h₂ : Real.sqrt b ≤ X^500*N) : Real.sqrt a * Real.sqrt b ≤ X^1000*M*N := by
  apply (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h₁)).trans
  exact le_of_eq (by rw [mul_mul_mul_comm,← pow_add,mul_assoc])

lemma SupportAt.crude_tag (hf : SupportAt f r B M) (hg : SupportAt g u L N)
    (hx : 1000 ≤ X) (hs : S ≠ 0) (hfn : Narrow f) (hgn : Narrow g)
    (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) :
    |form (tag S) f g| ≤ X^1000*M*N := by
  have hw : Positive (tag S) := fun _ ha => form_class_nn ha hs
  exact (hw.schwarz (hf.seed hfn) (hg.seed hgn)).trans
    (crude_combine (hf.crude_self hx S hfn hr hr' hb) (hg.crude_self hx S hgn hu hu' hl))

lemma SupportAt.crude_layer (hf : SupportAt f r B M) (hg : SupportAt g u L N)
    (hx : 1000 ≤ X) (hs : S ≠ 0) (hfn : Narrow f) (hgn : Narrow g)
    (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) :
    |form (component 1 S) f g| ≤ X^1000*M*N := by
  have hw : Positive (component 1 S) := fun _ ha => form_layer_nn ha one_ne_zero _
  exact (hw.schwarz (hf.seed hfn) (hg.seed hgn)).trans
    (crude_combine (hf.crude_self_layer hx hs hfn hr hr' hb)
      (hg.crude_self_layer hx hs hgn hu hu' hl))

lemma AtCusp.crude_tag (hc : AtCusp S W f v) (hs : S ≠ 0) (hw : Pivot D S W)
    (hd : D ∣ S) (hv : Seed v) (hf : SupportAt f r B M) (hg : SupportAt g u L N)
    (hx : 1000 ≤ X) (hfn : Narrow f) (hgn : Narrow g)
    (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) (j : ℝ) :
    |form (tag S) (Projective.sloped j v) g| ≤ X^1000*M*N :=
  (hc.all_bound hs hw hd (hf.seed hfn) hv (hg.seed hgn) j).trans
    (crude_combine (hf.crude_self_layer hx hs hfn hr hr' hb) (hg.crude_self hx S hgn hu hu' hl))

lemma AtCusp.crude_layer (hc : AtCusp S W f v) (hs : S ≠ 0) (hw : Pivot D S W)
    (hd : D ∣ S) (hv : Seed v) (hf : SupportAt f r B M) (hg : SupportAt g u L N)
    (hx : 1000 ≤ X) (hfn : Narrow f) (hgn : Narrow g)
    (hr : r ≤ X^20) (hr' : 1/r ≤ X^20) (hb : B ≤ X^20)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) (j : ℝ) :
    |form (component 1 S) (Projective.sloped j v) g| ≤ X^1000*M*N :=
  (hc.top_bound hs hw hd (hf.seed hfn) hv (hg.seed hgn) j).trans
    (crude_combine (hf.crude_self_layer hx hs hfn hr hr' hb)
      (hg.crude_self_layer hx hs hgn hu hu' hl))

private lemma packet_value (I : Finset ℤ) (F : ℤ → Signal) (x : Space) :
    packet I F x = ∑ n ∈ I, note n (F n) x := by
  unfold packet
  induction I using Finset.induction_on with
  | empty => simp
  | @insert n I hn ih =>
    rw [sum_insert hn,sum_insert hn]
    exact congrArg (fun z : ℂ => note n (F n) x + z) ih

lemma Packet.support_total {I : Finset ℤ} {F : ℤ → Signal} {w : ℤ → ℝ}
    (h : Packet I F r B w) : SupportAt (packet I F) r B (∑ i ∈ I, w i) := by
  have hh (i : ℤ) (hi : i ∈ I) : SupportAt (note i (F i)) r B (w i) :=
    ((h.support i hi).tuned i).trimmed
  refine ⟨h.radius,h.width,sum_nonneg h.weight_nn,h.seed.meas,?_⟩
  intro x hx
  rw [packet_value] at hx ⊢
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := (hh i hi).bound x he
  refine ⟨h₁,h₂,h₃,h₄,h₅,(norm_sum_le _ _).trans ?_⟩
  refine sum_le_sum fun i hi => ?_
  by_cases hz : note i (F i) x = 0
  · rw [hz,norm_zero]
    exact h.weight_nn i hi
  exact ((hh i hi).bound x hz).2.2.2.2.2

namespace Stage

variable {t : Stage} {A ρ Z ε : ℝ} {k : ℕ} {a : Rule} {i : TripleKey} {q : Duo}

lemma Valid.crude_front_scale (ht : Valid t X A ρ Z k) (hx : 1000 ≤ X) :
    t.r ≤ X^20 ∧ 1/t.r ≤ X^20 ∧ (200:ℝ) ≤ X^20 := by
  have hX : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hs := ht.sp
  have hp := ht.pp
  have hv := ht.vp
  have hd := ht.dp
  have he := ht.ep
  have hc : t.C ≤ X^3 := by
    have hde : 1 ≤ (t.d:ℝ)*t.e :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast ht.d.1) (by exact_mod_cast ht.e.1)
    unfold Stage.C
    apply (div_le_self (by positivity) hde).trans
    rw [show X^3 = X*X^2 from pow_succ' _ _]
    exact mul_le_mul ht.P.2 (pow_le_pow_left₀ hv.le ht.V.2 2) (sq_nonneg _) hX₀.le
  have hc' : 1/t.C ≤ X^3 := by
    have hh : 1 ≤ t.P*t.V^2 := one_le_mul_of_one_le_of_one_le ht.P.1 (one_le_pow₀ ht.V.1)
    have ht' : (t.e:ℝ) ≤ 2*X := ht.e.2.trans (mul_le_mul_of_nonneg_left ht.M.2.1 (by norm_num))
    rw [Stage.C,one_div,inv_div]
    apply (div_le_self (by positivity) hh).trans
    apply (mul_le_mul ht.d.2 ht' he.le hX₀.le).trans
    rw [show X^3 = X*(X*X) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hX₀.le) hX₀.le
  have hu : 1/t.s ≤ X := by
    refine (div_le_iff₀ hs).mpr ?_
    exact le_trans (by norm_num : (1:ℝ) ≤ 1000*(1/4))
      (mul_le_mul hx ht.se.1 (by norm_num) hX₀.le)
  constructor
  · rw [Stage.r,show t.C/t.s = t.C*(1/t.s) by ring]
    apply (mul_le_mul hc hu (by positivity) (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hX (by decide)
  constructor
  · rw [Stage.r,show 1/(t.C/t.s) = t.s*(1/t.C) by rw [one_div,inv_div,div_eq_mul_inv,one_div]]
    apply (mul_le_mul ht.se.2 hc' (div_nonneg zero_le_one ht.cp.le) (sq_nonneg _)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hX (by decide)
  · exact le_trans (by linarith : (200:ℝ) ≤ X) (le_self_pow₀ hX (by decide))

lemma head_support (ht : Valid t X A ρ Z k) (hx : 1000 ≤ X) (h : KernelRule a A B ε k)
    (hi : i ∈ a.triples) (hB : B ≤ X) (q : Duo) :
    SupportAt (t.head a i q) t.r 200 (X^200*t.mass) := by
  have hr := ht.rp
  have hb : 0 < B := zero_lt_one.trans_le h.cost
  have hX : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hu : B/t.r ≤ X^200 := by
    rw [show B/t.r = B*(1/t.r) by ring]
    apply (mul_le_mul hB (ht.crude_front_scale hx).2.1 (by positivity) hX₀.le).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hX (by decide)
  apply (head_packet ht h hi q).support_total.raise
  have he : (∑ m ∈ t.headSet q, t.headWeight B m) =
      (∑ n ∈ t.terms q, ‖t.ω n‖)*(B/t.r) := by
    unfold headSet negatives
    rw [sum_image,sum_mul]
    · simp [headWeight]
    · intro u _ v _ hv
      change -(u:ℤ) = -(v:ℤ) at hv
      exact_mod_cast (neg_inj.mp hv)
  have hm : (∑ n ∈ t.terms q, ‖t.ω n‖) ≤ t.mass :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  rw [he,mul_comm]
  exact mul_le_mul hu hm (by positivity) (by positivity)

private lemma head_coefficient (t : Stage) (N X : ℝ) :
    X^1000*(X^200*t.mass)*N = X^1200*t.mass*N := by
  rw [← mul_assoc (X^1000) (X^200),← pow_add]

lemma head_crude_tag (ht : Valid t X A ρ Z k) (hx : 1000 ≤ X) (h : KernelRule a A B ε k)
    (hi : i ∈ a.triples) (hB : B ≤ X) (hs : S ≠ 0) (hg : SupportAt g u L N) (hn : Narrow g)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) :
    |form (tag S) (t.head a i q) g| ≤ X^1200*t.mass*N := by
  obtain ⟨h₁,h₂,h₃⟩ := ht.crude_front_scale hx
  exact ((head_support ht hx h hi hB q).crude_tag hg hx hs (packet_narrow _ _) hn
    h₁ h₂ h₃ hu hu' hl).trans_eq (head_coefficient _ _ _)

lemma head_crude_layer (ht : Valid t X A ρ Z k) (hx : 1000 ≤ X) (h : KernelRule a A B ε k)
    (hi : i ∈ a.triples) (hB : B ≤ X) (hs : S ≠ 0) (hg : SupportAt g u L N) (hn : Narrow g)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) :
    |form (component 1 S) (t.head a i q) g| ≤ X^1200*t.mass*N := by
  obtain ⟨h₁,h₂,h₃⟩ := ht.crude_front_scale hx
  exact ((head_support ht hx h hi hB q).crude_layer hg hx hs (packet_narrow _ _) hn
    h₁ h₂ h₃ hu hu' hl).trans_eq (head_coefficient _ _ _)

lemma head_cusp_tag (ht : Valid t X A ρ Z k) (hx : 1000 ≤ X) (h : KernelRule a A B ε k)
    (hi : i ∈ a.triples) (hB : B ≤ X) (hc : AtCusp S W (t.head a i q) v)
    (hs : S ≠ 0) (hw : Pivot D S W) (hd : D ∣ S) (hv : Seed v)
    (hg : SupportAt g u L N) (hn : Narrow g)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) (j : ℝ) :
    |form (tag S) (Projective.sloped j v) g| ≤ X^1200*t.mass*N := by
  obtain ⟨h₁,h₂,h₃⟩ := ht.crude_front_scale hx
  exact (hc.crude_tag hs hw hd hv (head_support ht hx h hi hB q) hg hx (packet_narrow _ _) hn
    h₁ h₂ h₃ hu hu' hl j).trans_eq (head_coefficient _ _ _)

lemma head_cusp_layer (ht : Valid t X A ρ Z k) (hx : 1000 ≤ X) (h : KernelRule a A B ε k)
    (hi : i ∈ a.triples) (hB : B ≤ X) (hc : AtCusp S W (t.head a i q) v)
    (hs : S ≠ 0) (hw : Pivot D S W) (hd : D ∣ S) (hv : Seed v)
    (hg : SupportAt g u L N) (hn : Narrow g)
    (hu : u ≤ X^20) (hu' : 1/u ≤ X^20) (hl : L ≤ X^20) (j : ℝ) :
    |form (component 1 S) (Projective.sloped j v) g| ≤ X^1200*t.mass*N := by
  obtain ⟨h₁,h₂,h₃⟩ := ht.crude_front_scale hx
  exact (hc.crude_layer hs hw hd hv (head_support ht hx h hi hB q) hg hx (packet_narrow _ _) hn
    h₁ h₂ h₃ hu hu' hl j).trans_eq (head_coefficient _ _ _)

end Stage
end
end AdjacentPair.Projective

end FileFrontCrude
