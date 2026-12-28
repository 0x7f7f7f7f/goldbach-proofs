import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitSlant
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitOrthogonal
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkGap
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitPeriod
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdEnergy

section FileOrbitChorus

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory Long

variable {l : Loom} {k : ℕ} {R A ε D M : ℝ} {b : ThreadKey} {p : Sheet}
variable {u μ η s : ℝ}

lemma Loom.set (l : Loom) : MeasurableSet {x | l.present x} := by
  let U := fun x : Space => x.1 1/l.radius
  let V := fun x : Space => x.2 1/l.radius
  have hu : Measurable U := by unfold U;fun_prop
  have hv : Measurable V := by unfold V;fun_prop
  have he : Measurable (fun x => (U x-l.slope*V x)*V x) := by fun_prop
  have hz : Measurable (fun _ : Space => (0:ℝ)) := measurable_const
  have h₁ : MeasurableSet {x | cone l.slope (U x) (V x)} := by
    unfold cone
    by_cases hj : l.slope = 1
    · simp only [hj,ite_true] at he ⊢
      exact (measurableSet_lt hz hu).inter (measurableSet_le hz he)
    simp only [hj,ite_false]
    exact (measurableSet_lt hz hu).inter (measurableSet_lt he hz)
  have h₂ : MeasurableSet {x | area x ∈ Set.Icc 1 3} :=
    measurableSet_Icc.preimage (by unfold area;fun_prop)
  have h₃ : MeasurableSet {x | 1 ≤ l.width * U x} := measurableSet_le measurable_const
    (measurable_const.mul hu)
  have h₄ : MeasurableSet {x | U x ≤ l.width} := measurableSet_le hu measurable_const
  have h₅ : MeasurableSet {x | |V x| ≤ l.width} := measurableSet_le hv.abs measurable_const
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))

lemma Loom.Fine.support (h : l.Fine R A ε k D)
    {f : Signal} (hf : Measurable f) (hm : 0 ≤ M)
    (hx : ∀ x, f x ≠ 0 → l.present x ∧ ‖f x‖ ≤ M) :
    SupportAt f l.radius R M := by
  refine ⟨h.radius,h.accurate.wide,hm,hf,?_⟩
  intro x ht
  obtain ⟨⟨hc,ha,h₁,h₂,h₃⟩,he⟩ := hx x ht
  have hr := h.radius
  have hR := zero_lt_one.trans_le h.accurate.wide
  have hw : l.width ≤ R := by linarith [h.range]
  have h₀ := mul_le_mul_of_nonneg_right hw hc.1.le
  refine ⟨ha.1,ha.2.trans h.high,?_,?_,?_,he⟩
  · have h₄ := h₁.trans h₀
    rw [← mul_div_assoc,one_le_div hr] at h₄
    rw [div_le_iff₀ hR,mul_comm];exact h₄
  · rw [mul_comm];exact (div_le_iff₀ hr).mp (h₂.trans hw)
  rw [abs_div,abs_of_pos hr] at h₃
  rw [mul_comm];exact (div_le_iff₀ hr).mp (h₃.trans hw)

def Loom.voice (l : Loom) (b : ThreadKey) (α : ℤ → ℂ) (i : ℤ) : Signal := fun x =>
  if l.present x then α i * (l.coeff b.1 i *
    l.rule.weight3 b.2.2 (area x) (x.1 1/l.radius) (x.2 1/l.radius)) else 0

def Loom.choir (l : Loom) (T : Finset ℤ) (b : ThreadKey) (α : ℤ → ℂ) :=
  packet T (l.voice b α)

def Loom.price (l : Loom) (A : ℝ) := ((2*l.width+3)*A)*A^3

lemma Loom.vertical (l : Loom) (b : ThreadKey) (α : ℤ → ℂ) (i : ℤ) :
    Vertical (l.voice b α i) := by
  intro t x
  simp only [voice,present_move,area_act,(move_bottom _ _).1,(move_bottom _ _).2]


lemma Loom.Fine.price_nn (h : l.Fine R A ε k D) : 0 ≤ l.price A := by
  have hw := h.width
  have hA := h.accurate.large
  unfold Loom.price
  positivity

lemma Loom.Fine.voice (h : l.Fine R A ε k D) (hb : b ∈ l.rule.thread)
    (α : ℤ → ℂ) (i : ℤ) :
    SupportAt (l.voice b α i) l.radius R (‖α i‖ * l.price A) := by
  have hc := (mem_product.mp hb).1
  have hv := (mem_product.mp ((mem_product.mp hb).2)).2
  apply h.support _ (mul_nonneg (norm_nonneg _) h.price_nn)
  · intro x hx
    simp only [Loom.voice] at hx ⊢
    split at hx
    next hh =>
      refine ⟨hh,?_⟩
      rw [ite_eq_left hh,norm_mul,norm_mul,Loom.price]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h.coeff_bound hc i)
        (h.accurate.bound3 hv _ _ _) (norm_nonneg _) (by
          have hw := h.width;have hA := h.accurate.large;positivity)) (norm_nonneg _)
    exact (hx rfl).elim
  apply Measurable.ite l.set _ measurable_const
  simp only [Rule.triples,mem_product] at hv
  have h₁ := h.accurate.measure _ hv.1
  have h₂ := h.accurate.measure _ hv.2.1
  have h₃ := h.accurate.measure _ hv.2.2
  unfold Rule.weight3 area
  fun_prop

lemma Loom.Fine.packet (h : l.Fine R A ε k D) (hb : b ∈ l.rule.thread)
    (T : Finset ℤ) (α : ℤ → ℂ) :
    Packet T (l.voice b α) l.radius R (fun i => ‖α i‖ * l.price A) :=
  ⟨h.radius,h.accurate.wide,fun i _ => h.voice hb α i,fun i _ => l.vertical b α i⟩

lemma Loom.Fine.period_choir (h : l.Fine R A ε k D) (hb : b ∈ l.rule.thread)
    (T : Finset ℤ) (α : ℤ → ℂ) (x : Space) :
    period (l.choir T b α) x =
      if l.present x then ∑ i ∈ T, wave (i*horiz x) *
        (α i * (l.coeff b.1 i * l.rule.weight3 b.2.2 (area x)
          (x.1 1/l.radius) (x.2 1/l.radius))) else 0 := by
  rw [Loom.choir,Projective.packet,period_finset _ (fun i _ => (h.voice hb α i).note i)]
  simp only [(l.vertical b α _).note_period (h.voice hb α _),tune,Loom.voice]
  split
  · rfl
  simp only [mul_zero,sum_const_zero]

def Loom.model (l : Loom) (p : Sheet) (α : ThreadKey → ℤ → ℂ) : Signal :=
  (l.size:ℂ)⁻¹ • ∑ b ∈ l.rule.thread, l.rule.sample7 p.surface b •
    l.choir l.frequencies b (α b)

def Loom.score (l : Loom) (u μ η : ℝ) (q m : ℕ) (a c : ℤ) (b : ThreadKey) (i : ℤ) :=
  l.rule.weight3 b.2.1 u μ η * dualSum q m a c i

lemma Loom.Fine.seed (h : l.Fine R A ε k D) (p : Sheet) (α : ThreadKey → ℤ → ℂ) :
    Seed (l.model p α) :=
  (seed_sum _ fun b hb => ((h.packet hb _ (α b)).seed.smul _)).smul _

lemma Loom.Fine.model_period (h : l.Fine R A ε k D) (p : Sheet) (u μ η : ℝ)
    (q m : ℕ) (a c : ℤ) (x : Space) :
    period (l.model p (l.score u μ η q m a c)) x =
      if l.present x then ∑ d ∈ dualResidues q m a c,
        l.pattern p.surface u μ η (area x) (x.1 1/l.radius) (x.2 1/l.radius)
          (horiz x+d/((q*m:ℕ):ℝ))
      else 0 := by
  have hb (b) (hb' : b ∈ l.rule.thread) : Seed (l.rule.sample7 p.surface b •
      l.choir l.frequencies b (l.score u μ η q m a c b)) :=
    (h.packet hb' _ _).seed.smul _
  rw [Loom.model,period_smul,period_finset _ hb,Loom.pattern_sum]
  split
  next hx =>
    congr 1
    apply sum_congr rfl
    intro b hb
    rw [period_smul,h.period_choir hb,ite_eq_left hx]
    rfl
  next hx =>
    rw [sum_eq_zero,mul_zero]
    intro b hb
    rw [period_smul,h.period_choir hb,ite_eq_right hx,mul_zero]

def Loom.source (l : Loom) (p : Sheet) (s u μ : ℝ) (D' q m : ℕ) (a c : ℤ) :=
  pane l.slope (swungGroup q m a c D' (beam p.field s p.length p.cutoff u μ 0))

lemma Loom.Fits.source_seed (hp : l.Fits p u μ η) (hs : 0 < s)
    (D' q m : ℕ) (a c : ℤ) :
    Seed (l.source p s u μ D' q m a c) := by
  have hb := hp.valid.compact.beam_seed hs hp.valid.length
    (zero_lt_one.trans_le hp.valid.cutoff) hp.valid.ratio u 0
  exact ((hb.pull _).shifted_group _ _ _ _).pane _

def Loom.debris (l : Loom) (p : Sheet) (s u μ η : ℝ) (D' q m : ℕ) (a c : ℤ) :=
   period (l.source p s u μ D' q m a c) - period (l.model p (l.score u μ η q m a c))

theorem Loom.Fine.debris {D' q m : ℕ} (h : l.Fine R A ε k D) (hp : l.Fits p u μ η)
    (hs : 0 < s) (hf : FabricJet k p.surface (R+1) D) (hu : Room3 R u μ η)
    (hL : lengthAt D' (q*m) ≠ 0) (ht : lengthAt D' (q*m)/(l.radius*s) = p.factor*η)
    (a c : ℤ) :
    SupportAt (l.debris p s u μ η D' q m a c) l.radius R
      (((q*m:ℕ):ℝ) * l.loss k A ε D) := by
  apply h.support ((period_measurable (hp.source_seed hs _ _ _ _ _)).sub
    (period_measurable (h.seed _ _))) (mul_nonneg (by positivity) h.loss_nn)
  intro x hx
  simp only [Pi.sub_apply,Loom.source,h.group_period hp hs hL ht,h.model_period] at hx ⊢
  have hc : l.present x := by
    by_contra hn
    simp [hn] at hx
  refine ⟨hc,?_⟩
  rw [ite_eq_left hc,ite_eq_left hc,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun d _ => h.approx hp hf hu hc _)).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ h.loss_nn
  apply Nat.cast_le.mpr
  have hh : dualResidues q m a c ⊆ Finset.range (q*m) :=
    fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1
  exact (card_le_card hh).trans_eq (card_range _)


lemma periodic_sub {f g : Signal} (hf : Periodic f) (hg : Periodic g) : Periodic (f-g) :=
  fun i x => by rw [Pi.sub_apply,Pi.sub_apply,hf,hg]

lemma Loom.Fine.extract {D' q m : ℕ} (h : l.Fine R A ε k D) (hp : l.Fits p u μ η)
    (hs : 0 < s) (hf : FabricJet k p.surface (R+1) D) (hu : Room3 R u μ η)
    (hL : lengthAt D' (q*m) ≠ 0) (ht : lengthAt D' (q*m)/(l.radius*s) = p.factor*η)
    (a c : ℤ) :
    ∃ e : Signal, SupportAt e l.radius R (((q*m:ℕ):ℝ) * l.loss k A ε D) ∧ Narrow e ∧
      ∀ S, fold S (l.source p s u μ D' q m a c) =
        fold S (l.model p (l.score u μ η q m a c) + e) := by
  have hd := h.debris hp hs hf hu hL ht a c
  refine ⟨_,hd.trimmed,trim_narrow _,fun S => ?_⟩
  have he := hd.trimmed.seed (trim_narrow _)
  apply fold_by_period S (hp.source_seed hs _ _ _ _ _) ((h.seed _ _).add he)
  rw [period_add (h.seed _ _) he,hd.period (periodic_sub (period_periodic _) (period_periodic _))]
  exact (add_sub_cancel _ _).symm

def Loom.high (l : Loom) := l.frequencies.erase 0

lemma Loom.Fine.split (h : l.Fine R A ε k D) (b : ThreadKey) (α : ℤ → ℂ) :
    l.choir l.frequencies b α =
      note 0 (l.voice b α 0) + l.choir l.high b α := by
  have hw := h.cutoff
  have hk := h.pos
  have hn : (0:ℤ) ∈ l.frequencies := by
    rw [Loom.frequencies,mem_band (by positivity),Int.cast_zero,abs_zero]
    positivity
  exact (add_sum_erase l.frequencies (fun i => note i (l.voice b α i)) hn).symm

lemma Loom.Fine.zero (h : l.Fine R A ε k D) (hb : b ∈ l.rule.thread)
    (α : ℤ → ℂ) :
    Seed (note 0 (l.voice b α 0)) ∧ Tone 0 (note 0 (l.voice b α 0)) ∧
    Shell (note 0 (l.voice b α 0)) l.radius R (‖α 0‖ * l.price A) :=
  ⟨(h.voice hb α 0).note 0,(l.vertical b α 0).tone (h.voice hb α 0) 0,
    (l.vertical b α 0).shell (h.voice hb α 0) 0⟩

theorem Loom.Fine.raw (h : l.Fine R A ε k D) (hb : b ∈ l.rule.thread)
    (α : ℤ → ℂ) :
    Projective.raw (l.choir l.high b α) ≤
      16 * R^5 * l.size * (l.price A)^2 * ∑ i ∈ l.high, ‖α i‖^2 := by
  apply (h.packet hb l.high α).raw_le.trans
  simp only [mul_pow,← sum_mul,Loom.size]
  exact le_of_eq (by ring)


lemma note_sum_linear {α : Type*} (s : Finset α) (f : α → Signal) (i : ℤ) :
    note i (∑ a ∈ s, f a) = ∑ a ∈ s, note i (f a) := by
  funext x
  by_cases hx : Strip x <;> simp [note,trim,tune,hx,Finset.sum_apply,mul_sum]

lemma note_scalar (z : ℂ) (f : Signal) (i : ℤ) :
    note i (z • f) = z • note i f := by
  funext x
  by_cases hx : Strip x <;> simp [note,trim,tune,hx,mul_left_comm]

lemma Loom.choir_sum (l : Loom) {β : Type*} (s : Finset β) (T : Finset ℤ)
    (b : ThreadKey) (α : β → ℤ → ℂ) :
    l.choir T b (∑ i ∈ s, α i) = ∑ i ∈ s, l.choir T b (α i) := by
  have he (i) : l.voice b (∑ j ∈ s, α j) i = ∑ j ∈ s, l.voice b (α j) i := by
    funext x
    by_cases hx : l.present x <;> simp [voice,hx,Finset.sum_apply,sum_mul]
  simp only [choir,packet,he,note_sum_linear]
  rw [sum_comm]

lemma Loom.choir_smul (l : Loom) (T : Finset ℤ) (b : ThreadKey) (z : ℂ)
    (α : ℤ → ℂ) :
    l.choir T b (z • α) = z • l.choir T b α := by
  have he (i) : l.voice b (z • α) i = z • l.voice b α i := by
    funext x
    by_cases hx : l.present x <;> simp [voice,hx,mul_assoc]
  simp only [choir,packet,he,note_scalar,Finset.smul_sum]

lemma Loom.model_sum (l : Loom) (p : Sheet) {β : Type*} (s : Finset β)
    (α : β → ThreadKey → ℤ → ℂ) :
    l.model p (∑ i ∈ s, α i) = ∑ i ∈ s, l.model p (α i) := by
  simp only [model,Finset.sum_apply,choir_sum,Finset.smul_sum]
  rw [sum_comm]

lemma Loom.model_smul (l : Loom) (p : Sheet) (z : ℂ) (α : ThreadKey → ℤ → ℂ) :
    l.model p (z • α) = z • l.model p α := by
  simp only [model,Pi.smul_apply,choir_smul,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  ring

end
end AdjacentPair.Projective

end FileOrbitChorus

section FileOrbitConstant

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {p q D S : ℕ} {f g v : Signal} {s B N : ℝ} {W : Node}

def shrink (p : ℕ) [NeZero p] (g : Signal) := (p:ℂ)⁻¹ • pull (stretch p)⁻¹ g

lemma Seed.shrink (hg : Seed g) (p : ℕ) [NeZero p] : Seed (Projective.shrink p g) :=
  (hg.pull _).smul _

lemma shrink_period (p : ℕ) [NeZero p] (hg : Seed g) (hn : Tone 0 g) :
    period (shrink p g) = pull (stretch p)⁻¹ (period g) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he (x) : period (shrink p g) x =
      (p:ℂ)⁻¹ * period (pull (stretch p)⁻¹ g) x := by
    simp only [shrink,period,periodAt,Pi.smul_apply,smul_eq_mul,tsum_mul_left]
  funext x
  rw [he,period_down,pull,pull,clean_period p hg]
  simp only [hn _ _,Int.cast_zero,zero_mul,wave_zero,one_mul,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,inv_mul_cancel_left₀ hp]

lemma Tone.shrink (hn : Tone 0 g) (hg : Seed g) (p : ℕ) [NeZero p] :
    Tone 0 (Projective.shrink p g) := by
  intro t x
  rw [shrink_period p hg hn,pull,pull, ← act_mul,stretch_inv_move,act_mul,hn]
  simp

lemma Shell.shrink (h : Shell g s B N) (hg : Seed g) (hn : Tone 0 g)
    (p : ℕ) [NeZero p] : Shell (Projective.shrink p g) (s/Real.sqrt p) B N := by
  have hp := NeZero.ne p
  have hh : 0 < Real.sqrt p := by positivity
  refine ⟨div_pos h.scale hh,h.width,h.amp,?_⟩
  intro x hx
  rw [shrink_period p hg hn,pull] at hx ⊢
  obtain ⟨ha,hb,hl,hu,hd,he⟩ := h.bound _ hx
  rw [area_act] at ha hb
  obtain ⟨h₁,h₂⟩ := stretch_bottom p (act (stretch p)⁻¹ x)
  rw [act_inv',eq_div_iff hh.ne'] at h₁ h₂
  rw [← h₁] at hl hu
  rw [← h₂,abs_mul,abs_of_pos hh] at hd
  rw [div_right_comm,div_mul_eq_mul_div]
  exact ⟨ha,hb,(div_le_iff₀ hh).mpr hl,(le_div_iff₀ hh).mpr hu,(le_div_iff₀ hh).mpr hd,he⟩

def special (a : Bezout p q) [NeZero p] := (stretch p)⁻¹ * (embed (finiteRep a 0))⁻¹

lemma pivot_special (a : Bezout p q) [NeZero p] : Pivot p (p*q) (special a) := by
  have hm : Mark (embed (finiteRep a 0)) 1 1 a.b q (p*a.d) := by
    simpa [finiteRep] using mark_embed (finiteRep a 0)
  refine ⟨a.d,-a.b,-1,1,?_⟩
  simpa [special] using (stretch_mark p).inv.mul hm.inv

lemma rep_move (a : Bezout p q) (j : ℤ) :
    embed (finiteRep a j) = embed (finiteRep a 0) * move j := by
  rw [← shift_eq, ← map_mul]
  congr 1
  apply Subtype.ext
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [finiteRep,shift,frameOf,Matrix.mul_apply,Fin.sum_univ_two,add_comm]


lemma shrink_rep (a : Bezout p q) [NeZero p] (j : ℤ) (hg : Seed g) (hn : Tone 0 g) :
    fold (p*q) (pull (embed (finiteRep a j))⁻¹ (shrink p g)) =
    (p:ℂ)⁻¹ • fold (p*q) (pull (special a) g) := by
  have hs := pivot_special a
  have hd := dvd_mul_right p q
  have hi : (embed (finiteRep a j))⁻¹ = move (-j) * (embed (finiteRep a 0))⁻¹ := by
    rw [rep_move,← move_inv]
    group
  rw [shrink,pull_smul,fold_smul,← pull_mul,hi,← mul_assoc,stretch_inv_move,
    mul_assoc,show (stretch p)⁻¹ * (embed (finiteRep a 0))⁻¹ = special a from rfl,
    pull_mul,hs.fold_eq hd,hs.fold_eq hd g,hn.moved hg]
  simp

lemma zero_step [Fact p.Prime] (h : p.Coprime q) (hg : Seed g) (hn : Tone 0 g)
    (hw : Pivot p (p*q) W) :
    fold q (shrink p g) = fold (p*q) (shrink p g) + fold (p*q) (pull W g) := by
  let a := bezout h
  rw [← (reps_ok h a).old h (hg.shrink p),oldAt,
    fold_sum _ _ (fun j => pull (embed (reps a j))⁻¹ (shrink p g))
      (fun _ _ => (hg.shrink p).pull _),Fintype.sum_option]
  have he : ∀ j : ZMod p, fold (p*q) (pull (embed (reps a (some j)))⁻¹ (shrink p g)) =
      (p:ℂ)⁻¹ • fold (p*q) (pull W g) := by
    intro j
    rw [reps,shrink_rep a j.val hg hn,(pivot_special a).fold_eq (dvd_mul_right p q),
      hw.fold_eq (dvd_mul_right p q),(pivot_special a).pull_eq hw (dvd_mul_right p q)]
  simp_rw [he]
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_const,card_univ,ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_inv_smul₀ hp, reps,map_one,inv_one,pull_one]


lemma zero_step_form [Fact p.Prime] (h : p.Coprime q) (hg : Seed g) (hn : Tone 0 g)
    (hw : Pivot p (p*q) W) (hv : Seed v) (hz : fold q v = 0) :
    form (tag (p*q)) v (pull W g) = -form (tag (p*q)) v (shrink p g) := by
  let a := bezout h
  have hs := hg.shrink p
  have ht := hg.pull W
  have he := (reps_ok h a).old h hs
  rw [zero_step h hg hn hw, ← fold_add _ hs ht] at he
  have hh := old_adj (reps_ok h a) h hs hv
  rw [form_left (hs.oldAt _) (hs.add ht) hv he,form_add hs ht hv,
    form_swap hs hv, form_swap ht hv] at hh
  have h₀ : form (tag q) (shrink p g) v = 0 := by simp [tag_form,hz]
  linarith

theorem AtCusp.constant (h : AtCusp S W f v) (hs : Squarefree S)
    (hw : Pivot D S W) (hd : D ∣ S) (hf : Seed f) (hv : Seed v)
    (hg : Seed g) (hn : Tone 0 g) (hk : Shell g s B N) :
    ∃ z : Signal, Seed z ∧ Tone 0 z ∧ Shell z (s/Real.sqrt D) B N ∧
      |form (tag S) v g| = |form (component 1 S) f z| := by
  induction D using induction_on_primes generalizing W g s v with
  | zero => exact (hs.ne_zero (zero_dvd_iff.mp hd)).elim
  | one =>
    refine ⟨g,hg,hn,by simpa,?_⟩
    obtain ⟨A,ha,rfl⟩ := hw.integer
    have hh := h.change hs hf (pivot_one ha) (pivot_id S) (one_dvd S)
    unfold AtCusp at hh
    rw [pull_one] at hh
    rw [form_swap hv hg,realized_form hh,form_swap hg hf]
  | prime_mul p a hp ih =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m,hm⟩ := hd
    rw [mul_assoc] at hm
    have hpq := (Nat.squarefree_mul_iff.mp (show Squarefree (p*(a*m)) by rwa [← hm])).1
    obtain ⟨Y,hy⟩ := pivot_exists hp.ne_zero hpq
    have hd : a ∣ S := hm ▸ (dvd_mul_of_dvd_right (dvd_mul_right a m) p)
    have h' : ∃ V, Pivot a S V := by
      obtain ⟨b,hb⟩ := exists_eq_mul_right_of_dvd hd
      rw [hb] at hs ⊢
      obtain ⟨h₁,h₂,-⟩ := Nat.squarefree_mul_iff.mp hs
      exact pivot_exists h₂.ne_zero h₁
    obtain ⟨V,hV⟩ := h'
    have hpy : Pivot p S Y := by rwa [hm]
    have hpd : p ∣ S := by rw [hm];exact dvd_mul_right _ _
    have hde : a*p ∣ S := by rw [hm,mul_comm a p,← mul_assoc]; exact dvd_mul_right _ _
    rw [mul_comm p a] at hw
    have hh := (h.change hs hf hw (hV.mul hpy hde) hde).undo hpy hpd
    have hz : fold (a*m) (pull Y⁻¹ v) = 0 := by
      rw [hm] at hh hs hV
      exact hh.kill hs hf (hv.pull _) hV (dvd_mul_right _ _)
    obtain ⟨z,hz',ht,hs',he⟩ := ih hh hV hd (hv.pull _) (hg.shrink p)
      (hn.shrink hg p) (hk.shrink hg hn p)
    refine ⟨z,hz',ht,?_,?_⟩
    · rwa [Nat.cast_mul, Real.sqrt_mul (by positivity), ← div_div]
    rw [← he, ← hpy.inv.isometry hpd v g,hm,
      zero_step_form hpq hg hn hy.inv (hv.pull _) hz,abs_neg]


end
end AdjacentPair.Projective

end FileOrbitConstant

section FileOrbitRamanujan

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

lemma sum_reciprocal {q d : ℕ} (hq : q ≠ 0) (hd : d ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (T : Finset ℤ) (hs : ∀ c ∈ T, c ≠ 0 ∧ q*d ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ H) :
    (∑ c ∈ T, (d:ℝ) / c.natAbs) ≤ 2 * (1 + Real.log (1+H)) / q := by
  let N := ⌊H/(↑(q*d : ℕ):ℝ)⌋₊
  let j (c : ℤ) := c.natAbs / (q*d)
  have ht (c : ℤ) (hc : c ∈ T) : c.natAbs = q*d*j c :=
    (Nat.mul_div_cancel' (hs c hc).2.1).symm
  have hj (c : ℤ) (hc : c ∈ T) : j c ∈ Icc 1 N := by
    rw [mem_Icc]
    constructor
    · have hh := ht c hc
      have hz : c ≠ 0 := (hs c hc).1
      by_contra! he
      rw [show j c = 0 by omega,mul_zero] at hh
      omega
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),mul_comm,← Nat.cast_mul, ← ht c hc]
    exact (hs c hc).2.2
  let g : (ℕ × Bool) → ℝ := fun t => (q:ℝ)⁻¹ * (t.1:ℝ)⁻¹
  let F : ℤ → ℕ × Bool := fun c => (j c,decide (0 ≤ c))
  have hi : Set.InjOn F T := by
    intro a ha b hb he
    have he' : j a = j b := congrArg Prod.fst he
    have he'' : decide (0 ≤ a) = decide (0 ≤ b) := congrArg Prod.snd he
    have ht' := ht a ha
    rw [he',← ht b hb] at ht'
    simp only [decide_eq_decide] at he''
    omega
  have hw (c : ℤ) (hc : c ∈ T) :
      (d:ℝ) / c.natAbs = g (F c) := by
    rw [ht c hc]
    simp only [g,F,Nat.cast_mul,div_eq_mul_inv,mul_inv]
    field_simp
  apply (sum_congr rfl hw).le.trans
  rw [← sum_image hi]
  apply le_trans (b := ∑ t ∈ Icc 1 N ×ˢ (univ : Finset Bool), g t)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => by unfold g; positivity)
    exact image_subset_iff.mpr fun c hc => mem_product.mpr ⟨hj _ hc,mem_univ _⟩
  rw [sum_product]
  simp only [g, sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum]

  have hu : (∑ i ∈ Icc 1 N, (i:ℝ)⁻¹) ≤ 1 + Real.log (1+H) := by
    apply le_trans (b := 1 + Real.log N)
    · simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log N
    by_cases hn : N = 0
    · simp [hn,Real.log_nonneg (by linarith : 1 ≤ 1+H)]
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    have hh : 1 ≤ (↑(q*d:ℕ):ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hq hd))
    exact (Nat.floor_le (by positivity : 0 ≤ H/(↑(q*d : ℕ):ℝ))).trans
      ((div_le_self hH hh).trans (by linarith))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (q:ℝ)⁻¹)) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by rw [div_eq_mul_inv];ring)
def ramWeight (m : ℕ) (c : ℤ) := (c.natAbs.gcd m:ℝ) / c.natAbs

lemma sum_ram {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0) (hc : q.Coprime m)
    {H : ℝ} (hH : 0 ≤ H) (T : Finset ℤ)
    (hs : ∀ c ∈ T, c ≠ 0 ∧ q ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ H) :
    (∑ c ∈ T, ramWeight m c) ≤ m.divisors.card * (2 * (1 + Real.log (1+H)) / q) := by
  let g (c : ℤ) := c.natAbs.gcd m
  have hv (c : ℤ) (_ : c ∈ T) : g c ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm⟩
  rw [← sum_fiberwise_of_maps_to hv,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  let U := T.filter (fun c => g c = d)
  have hx (c) (h : c ∈ U) : ramWeight m c = (d:ℝ) / c.natAbs := by
    rw [ramWeight, ← (mem_filter.mp h).2]
  apply (sum_congr rfl hx).le.trans
  apply sum_reciprocal hq (Nat.pos_of_mem_divisors hd).ne' hH
  intro c h
  obtain ⟨hc',rfl⟩ := mem_filter.mp h
  obtain ⟨hz,hq',ht⟩ := hs c hc'
  exact ⟨hz,(hc.of_dvd_right (Nat.gcd_dvd_right _ _)).mul_dvd_of_dvd_of_dvd hq'
    (Nat.gcd_dvd_left _ _),ht⟩



variable {f g : Signal} {B M N r s H L : ℝ} {q : ℕ} {m n c : ℤ}

lemma ram_ratio (hc : c ≠ 0) (m : ℤ) :
    ‖kl c.natAbs (c.sign*m) (c.sign*0)‖ / |(c:ℝ)| ≤ ramWeight m.natAbs c := by
  have h : (c.sign*m).natAbs = m.natAbs := by
    rcases hc.lt_or_gt with h|h
    · simp [Int.sign_eq_neg_one_of_neg h]
    simp [Int.sign_eq_one_of_pos h]
  rw [mul_zero,ramWeight,← abs_cast_natAbs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [h] using kl_ramanujan c.natAbs (c.sign*m)

lemma shell_ram (h : Shell f r B M) (k : Shell g s B N)
    (hf : Seed f) (hg : Seed g) (hm : Tone m f) (hn : Tone 0 g)
    (hH : 2*B^2*r*s ≤ H) (hq : q ≠ 0) (hm0 : m ≠ 0) (hqm : q.Coprime m.natAbs) :
    |form (tag q) f g| ≤
      16 * B^5 * M * N * r * s * (m.natAbs.divisors.card * (2 * (1 + Real.log (1+H)) / q)) := by
  have hr := h.scale
  have hs := k.scale
  have hb := h.width
  have ha := h.amp
  have he := k.amp
  have hh : 0 ≤ H := le_trans (by positivity) hH
  have hz : 0 ∈ moduli q H := mem_moduli.mpr (by simp [hh])
  have hd : groupSum 0 f g = 0 :=
    (pairing_zero hf hg).symm.trans (pairing_orthogonal hf hg hm hn hm0)
  rw [form_eq_re q hf hg]
  apply (Complex.abs_re_le_norm _).trans
  rw [shell_equation h k hf hg hm hn hH q,← add_sum_erase _ _ hz,hd,zero_add]
  let T := (moduli q H).erase 0
  have ht (c : ℤ) (hc : c ∈ T) : c ≠ 0 ∧ q ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ H :=
    ⟨(mem_erase.mp hc).1,And.symm (mem_moduli.mp (mem_erase.mp hc).2)⟩
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_ram hq (Int.natAbs_ne_zero.mpr hm0) hqm hh T ht) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  have hc' := (ht c hc).1
  rw [group_tone hc' hf hg hm hn,norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (h.arch_bound k hc' (arch_seed hc' hf hg hm hn)) (norm_nonneg _)).trans
  rw [← mul_div_assoc, mul_comm (‖_‖),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ram_ratio hc' m) (by positivity)


lemma coeffAt_bound {S k : ℕ} (hk : k ∣ S) :
    |coeffAt S k| ≤ k / (S:ℝ) := by
  have hm : |(ArithmeticFunction.moebius : ArithmeticFunction ℝ) (S/k)| ≤ 1 := by
    rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := S/k))
  have hn := div_nonneg ((rel_ratio 1).nn S) ((rel_ratio 1).nn k)
  rw [coeffAt,abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_right hn hm).trans (by
    rw [div_eq_mul_inv (k:ℝ)]
    exact rel_step_le 1 hk)

lemma natural_bound {S : ℕ} (hs : S ≠ 0) (hf : Seed f) (hg : Seed g)
    (h : ∀ k ∈ S.divisors, |form (tag k) f g| ≤ L/k) :
    |form (component 1 S) f g| ≤ S.divisors.card * (L / (S:ℝ)) := by
  rw [component_expand one_ne_zero hs (Nat.coprime_one_left _),form_sum _ _ hf hg,
    ← nsmul_eq_mul, ← sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  have hk' := Nat.pos_of_mem_divisors hk
  rw [one_mul,form_factor,abs_mul]
  apply (mul_le_mul (coeffAt_bound (Nat.dvd_of_mem_divisors hk)) (h k hk) (abs_nonneg _)
    (by positivity)).trans
  exact le_of_eq (by field_simp)

lemma packet_ram {U : Finset ℤ} {F : ℤ → Signal} {w : ℤ → ℝ}
    (h : Packet U F r B w) (k : Shell g s B N)
    (hg : Seed g) (hn : Tone 0 g)
    (hH : 2*B^2*r*s ≤ H) (hq : q ≠ 0) (ha : Admissible q U) :
    |form (component 1 q) (packet U F) g| ≤
      q.divisors.card * ((16 * B^5 * N * r * s * (2 * (1 + Real.log (1+H))) *
        (∑ i ∈ U, w i * i.natAbs.divisors.card)) / q) := by
  apply natural_bound hq h.seed hg
  intro d hd
  rw [packet,form_seed_sum _ _ (fun i => note i (F i))
    (fun i hi => (h.support i hi).note i) hg,mul_sum,sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨hi₀,hid⟩ := ha.dvd (Nat.dvd_of_mem_divisors hd) i hi
  apply (shell_ram ((h.vertical i hi).shell (h.support i hi) i) k ((h.support i hi).note i)
    hg ((h.vertical i hi).tone (h.support i hi) i) hn hH (Nat.pos_of_mem_divisors hd).ne'
      hi₀ hid).trans
  exact le_of_eq (by ring)


theorem constant_estimate {S D : ℕ} {W : Node} {v : Signal}
    {U : Finset ℤ} {F : ℤ → Signal} {w : ℤ → ℝ}
    (h : Packet U F r B w) (ha : Admissible S U)
    (hs : Squarefree S) (hw : Pivot D S W) (hd : D ∣ S)
    (hv : Seed v) (hc : AtCusp S W (packet U F) v)
    (hg : Seed g) (hn : Tone 0 g) (hk : Shell g s B N)
    (hH : 2*B^2*r*(s/Real.sqrt D) ≤ H) :
    |form (tag S) v g| ≤
      S.divisors.card * ((16 * B^5 * N * r * (s/Real.sqrt D) * (2 * (1 + Real.log (1+H))) *
        (∑ i ∈ U, w i * i.natAbs.divisors.card)) / S) := by
  obtain ⟨z,hz,h₀,h₁,he⟩ := hc.constant hs hw hd h.seed hv hg hn hk
  rw [he]
  exact packet_ram h h₁ hz h₀ hH hs.ne_zero ha

end
end AdjacentPair.Projective

end FileOrbitRamanujan

section FileOrbitGrowth

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {B M N r s H L : ℝ} {q p : ℕ} {m n c : ℤ}

lemma tau_on {ε A : ℝ} (hε : 0 < ε) (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P →
      ∀ d : ℕ, (d:ℝ) ≤ A * Real.sqrt P → (d.divisors.card:ℝ) ≤ C * P^ε := by
  obtain ⟨K,hk⟩ := eventually_atTop.1 (Ord.tau_small hε)
  refine ⟨max (K:ℝ) (A^ε),by positivity,?_⟩
  intro P hp d hd
  rcases eq_or_ne d 0 with rfl|hne
  · simpa using (show 0 ≤ max (K:ℝ) (A^ε) * P^ε by positivity)
  rcases le_total K d with h|h
  · apply (hk d h d (Nat.pos_of_ne_zero hne) le_rfl).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← Real.mul_rpow ha (zero_le_one.trans hp)]
    exact Real.rpow_le_rpow (by positivity)
      (hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) ha)) hε.le
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hp hε.le))
  exact le_max_of_le_left (by exact_mod_cast (Nat.card_divisors_le_self d).trans h)

lemma growth_arithmetic (m q : ℕ) (B M N r s C : ℝ) {ε P : ℝ} (hP : 1 ≤ P)
    (hA : 0 ≤ 2*B^2*r*s) :
    16 * B^5 * M * N * r * (s*Real.sqrt P) * (C*P^ε) *
      ((m.divisors.card:ℝ) * (4 * Real.sqrt (2*B^2*r*s*Real.sqrt P) / q)) =
    (16 * B^5 * M * N * r * s * C *
      ((m.divisors.card:ℝ) * (4 * Real.sqrt (2*B^2*r*s) / q))) * P^(3/4+ε) := by
  have hp := zero_lt_one.trans_le hP
  rw [Real.sqrt_mul hA, Real.rpow_add hp]
  have ht : P^(3/4:ℝ) = Real.sqrt P * Real.sqrt (Real.sqrt P) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    norm_num
  rw [ht]
  ring

def Growth (p q : ℕ) [NeZero p] (f g : Signal) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
   |form (tag q) f (rising p g k)| ≤ C * (↑(p^k:ℕ):ℝ)^(3/4 + ε)


lemma shell_growth [NeZero p] (h : Shell f r B M) (k : Shell g s B N)
    (hf : Seed f) (hg : Seed g) (hm : Tone m f) (hn : Tone n g)
    (hm0 : m ≠ 0) (q : ℕ) : Growth p q f g := by
  intro ε hε
  have hr := h.scale
  have hs := k.scale
  have hb := h.width
  have ha := h.amp
  have he := k.amp
  have hA : 0 ≤ 2*B^2*r*s := by positivity
  obtain ⟨C,hC,hτ⟩ := tau_on hε hA
  have hint : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg (fun _ => norm_nonneg _)
  let U := 16 * B^5 * M * N * r * s * C *
    ((m.natAbs.divisors.card:ℝ) * (4 * Real.sqrt (2*B^2*r*s) / (↑(1:ℕ):ℝ)))
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨U+(∫ x, ‖f x‖)*(2*N),by positivity,?_⟩
  intro j
  let P : ℝ := ↑(p^j:ℕ)
  have hp : 1 ≤ P := by
    unfold P
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne p))
  have hk := k.dilate (p^j) (period_rising p hg j)
  rw [form_eq_re _ hf (hg.rising _ _),add_mul]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_le_norm_sub_add _ (groupSum 0 f (rising p g j))).trans
  apply add_le_add
  · have ht := shell_off (one_dvd q) h hk hf (hg.rising _ _) hm (hn.rising hg p j)
      (le_of_eq (mul_assoc _ s (Real.sqrt P)).symm) one_ne_zero hm0 (Nat.coprime_one_left _)
      (by positivity : 0 ≤ C * P^ε) (hτ P hp)
    exact ht.trans (growth_arithmetic _ _ _ _ _ _ _ _ hp hA).le
  · apply (hk.zero_bound hf (hg.rising _ _)).trans
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hp (by positivity))

lemma hecke_add [NeZero p] (f g : Signal) : hecke p (f+g) = hecke p f + hecke p g := by
  funext x
  simp [hecke,Finset.sum_apply,pull,sum_add_distrib]

lemma rising_add (p : ℕ) [NeZero p] (f g : Signal) (k : ℕ) :
    rising p (f+g) k = rising p f k + rising p g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp [rising,ih,rise,Finset.sum_apply,pull,sum_add_distrib]

lemma Growth.plus [NeZero p] {a b d e : Signal}
    (h : Growth p q f g) (h' : Growth p q a b)
    (he : ∀ k, form (tag q) d (rising p e k) =
      form (tag q) f (rising p g k) + form (tag q) a (rising p b k)) : Growth p q d e := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := h ε hε
  obtain ⟨B,hb,hB⟩ := h' ε hε
  refine ⟨A+B,by positivity,fun k => ?_⟩
  rw [he,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA _) (hB _))

lemma Growth.left [NeZero p] {a : Signal} (h : Growth p q f g) (h' : Growth p q a g)
    (hf : Seed f) (ha : Seed a) (hg : Seed g) : Growth p q (f+a) g :=
  h.plus h' fun _ => form_add hf ha (hg.rising _ _) _

lemma Growth.right [NeZero p] {b : Signal} (h : Growth p q f g) (h' : Growth p q f b)
    (hf : Seed f) (hg : Seed g) (hb : Seed b) : Growth p q f (g+b) := by
  refine h.plus h' fun k => ?_
  rw [rising_add,form_swap hf ((hg.rising p k).add (hb.rising _ _)),
    form_add (hg.rising _ _) (hb.rising _ _) hf,form_swap (hg.rising _ _) hf,
    form_swap (hb.rising _ _) hf]


end
end AdjacentPair.Projective

end FileOrbitGrowth

section FileOrbitModes

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {f g : Signal} {a b p q : ℕ}

structure Single (a : ℕ) (f : Signal) : Prop where
  seed : Seed f
  shell : ∃ r B M, Shell f r B M
  frequency : ∃ m : ℤ, m ≠ 0 ∧ m.natAbs.Coprime a ∧ Tone m f

inductive Modes (a : ℕ) : Signal → Prop
  | single : ∀ {f}, Single a f → Modes a f
  | add : ∀ {f g}, Modes a f → Modes a g → Modes a (f+g)

lemma Single.mono (h : Single a f) (hb : b ∣ a) : Single b f := by
  obtain ⟨m,hm,hc,ht⟩ := h.frequency
  exact ⟨h.seed,h.shell,m,hm,hc.of_dvd_right hb,ht⟩

lemma Modes.mono (h : Modes a f) (hb : b ∣ a) : Modes b f := by
  induction h with
  | single h => exact .single (h.mono hb)
  | add _ _ ih ig => exact .add ih ig

lemma Modes.seed (h : Modes a f) : Seed f := by
  induction h with
  | single h => exact h.seed
  | add _ _ ih ig => exact ih.add ig

lemma Single.clean (h : Single (p*a) f) (hp : p.Prime) : Clean p f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m,hm,hc,ht⟩ := h.frequency
  apply ht.clean h.seed
  rw [Int.natCast_dvd]
  exact hp.coprime_iff_not_dvd.mp ((hc.of_dvd_right (dvd_mul_right p a)).symm)

lemma Single.stable [Fact p.Prime] (h : Single (p*a) f) (hp : p.Coprime a) :
    Single a (hecke p f) := by
  obtain ⟨m,hm,hc,ht⟩ := h.frequency
  obtain ⟨r,B,M,hs⟩ := h.shell
  have hh : p.Prime := Fact.out
  have he := h.clean hh
  refine ⟨h.seed.hecke p,⟨_,_,_,hs.dilate p (period_hecke p h.seed he)⟩,
    m*(p:ℤ),mul_ne_zero hm (by exact_mod_cast hh.ne_zero),?_,ht.hecke h.seed he⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact (hc.of_dvd_right (dvd_mul_left a p)).mul_left hp

lemma Modes.clean (h : Modes (p*a) f) (hp : p.Prime) : Clean p f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction h with
  | single h => exact h.clean hp
  | @add f g hf hg ih ig =>
    unfold Clean at ih ig
    funext x
    rw [clean_period p (hf.seed.add hg.seed)]
    simp only [period_add hf.seed hg.seed,Pi.add_apply,sum_add_distrib,
      ← clean_period p hf.seed,← clean_period p hg.seed,ih,ig,Pi.zero_apply,add_zero]

lemma Modes.stable [Fact p.Prime] (h : Modes (p*a) f) (hp : p.Coprime a) :
    Modes a (hecke p f) := by
  induction h with
  | single h => exact .single (h.stable hp)
  | add _ _ ih ig => rw [hecke_add]; exact .add ih ig


lemma Modes.growth [NeZero p] (h : Modes a f) (k : Modes b g) (q : ℕ) : Growth p q f g := by
  induction h with
  | add hf hg ih ig => exact ih.left ig hf.seed hg.seed k.seed
  | @single f hf =>
    induction k with
    | add ha hb ia ib => exact ia.right ib hf.seed ha.seed hb.seed
    | single hg =>
      obtain ⟨r,A,M,hr⟩ := hf.shell
      obtain ⟨s,B,N,hs⟩ := hg.shell
      obtain ⟨m,h₀,-,hm⟩ := hf.frequency
      obtain ⟨n,-,-,hn⟩ := hg.frequency
      exact shell_growth (hr.mono (le_max_left _ B)) (hs.mono (le_max_right A _))
        hf.seed hg.seed hm hn h₀ q

theorem modes_cycle : Cycle Modes where
  seed h := h.seed
  clean hp h := h.clean hp
  stable hp h := h.stable hp
  bound := by
    intro a p q f hp _ hpq hq hf
    have h : SmallMoments p q f := hf.growth hf q
    exact h.bound hf.seed hpq hq (hf.clean hp.out)

lemma modes_zero (a : ℕ) : Modes a 0 := by
  have he : period 0 = 0 := by funext; simp [period,periodAt]
  refine .single ⟨Seed.zero,⟨1,1,0,one_pos,le_rfl,le_rfl,?_⟩,1,one_ne_zero,by simp,?_⟩
  · simp [he]
  · simp [Tone,he]

lemma modes_sum {α : Type*} {U : Finset α} {F : α → Signal}
    (h : ∀ i ∈ U, Modes a (F i)) : Modes a (∑ i ∈ U, F i) := by
  induction U using Finset.induction_on with
  | empty => rw [sum_empty]; exact modes_zero _
  | @insert i U hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- First project at S. After moving the cusp, only T = S/a with a dividing
the cusp divisor can remain. The extra factor is at most 4^ω(a) / √a. -/
theorem Modes.transfer {D S : ℕ} {W : Node}
    (h : Modes S f) (hs : Squarefree S) (hg : Seed g) (hw : Pivot D S W) (hd : D ∣ S) :
    ∃ u : Signal, Seed u ∧
      form (component 1 S) f g =
        ∑ T ∈ S.divisors, rel T (S/T) * form (component 1 T) u (pull W g) ∧
      (∀ T ∈ S.divisors, form (component 1 T) u u ≤
        if S/T ∣ D then gain (S/T) * form (tag T) f f else 0) ∧
      form (tag S) u u ≤ form (component 1 S) f f := by
  obtain ⟨u,hu,hc,he⟩ := pivot_expansion hs h.seed hg hw hd
  refine ⟨u,hu,he,?_,hc.norm hs.ne_zero h.seed hu hw hd⟩
  intro T ht
  have h₀ := Nat.dvd_of_mem_divisors ht
  have h₁ := Nat.div_mul_cancel h₀
  exact modes_cycle.layer (a := S/T) (T := T) (D := D) (W := W)
    (by rwa [h₁]) (by rwa [h₁]) (h.mono (Nat.div_dvd_of_dvd h₀))
    hu (by rwa [h₁]) (by rwa [h₁])


end
end AdjacentPair.Projective

end FileOrbitModes

section FileOrbitReverb

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory Long

variable {l : Loom} {k : ℕ} {R A ε D M : ℝ} {b : ThreadKey} {p : Sheet}

lemma form_complex (w : ℕ → ℝ) (z : ℂ) (f : Signal) :
    form w (z • f) (z • f) = ‖z‖^2 * form w f f := by
  have hp (x) : probe w (z • f) x = z * probe w f x := by
    rw [probe,probe,← tsum_mul_left]
    apply tsum_congr
    intro B
    rw [Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.real_smul]
    ring
  have he (x) : density w (z • f) (z • f) x = ‖z‖^2 * density w f f x := by
    rw [density,density,hp,Pi.smul_apply,smul_eq_mul,star_mul]
    rw [show z*f x * (star (probe w f x)*star z) =
      (z*star z)*(f x*star (probe w f x)) by ring]
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]
  unfold form
  simp_rw [he]
  exact integral_const_mul _ _

def Loom.oscillating (l : Loom) (p : Sheet) (α : ThreadKey → ℤ → ℂ) : Signal :=
  (l.size:ℂ)⁻¹ • ∑ b ∈ l.rule.thread, l.rule.sample7 p.surface b • l.choir l.high b (α b)

def Loom.constantMode (l : Loom) (p : Sheet) (α : ThreadKey → ℤ → ℂ) : Signal :=
  (l.size:ℂ)⁻¹ • ∑ b ∈ l.rule.thread, l.rule.sample7 p.surface b • note 0 (l.voice b (α b) 0)

lemma Loom.Fine.model_split (h : l.Fine R A ε k D) (p : Sheet) (α : ThreadKey → ℤ → ℂ) :
    l.model p α = l.constantMode p α + l.oscillating p α := by
  simp only [Loom.model,Loom.constantMode,Loom.oscillating,h.split,smul_add,sum_add_distrib]

lemma Loom.Fine.oscillating (h : l.Fine R A ε k D) (p : Sheet) (α : ThreadKey → ℤ → ℂ) :
    Seed (l.oscillating p α) :=
  (seed_sum _ fun _ hb => ((h.packet hb _ _).seed.smul _)).smul _

lemma Loom.Fine.constantMode (h : l.Fine R A ε k D) (p : Sheet) (α : ThreadKey → ℤ → ℂ) :
    Seed (l.constantMode p α) :=
  (seed_sum _ fun _ hb => ((h.zero hb _).1.smul _)).smul _


def Loom.cost (l : Loom) (R A D : ℝ) :=
  A^7 * (D^2 * (A^7 * (16 * R^5 * (l.price A)^2)))

def Loom.Energy (l : Loom) (α : ThreadKey → ℤ → ℂ) (M : ℝ) :=
  ∀ b ∈ l.rule.thread, ∑ i ∈ l.high, ‖α b i‖^2 ≤ M

lemma Loom.Fine.charge (h : l.Fine R A ε k D) (hf : FabricJet k p.surface (R+1) D)
    {w : ℕ → ℝ} (hw : Positive w) (α : ThreadKey → ℤ → ℂ) :
    form w (l.oscillating p α) (l.oscillating p α) ≤
      (l.size⁻¹)^2 * (A^7 * (D^2 *
        ∑ b ∈ l.rule.thread, form w (l.choir l.high b (α b)) (l.choir l.high b (α b)))) := by
  have hk := h.pos
  have hA := h.accurate.large
  have hv (b) (hb : b ∈ l.rule.thread) : Seed (l.choir l.high b (α b)) := (h.packet hb _ _).seed
  have hn (b) (hb : b ∈ l.rule.thread) := hw _ (hv b hb)
  rw [Loom.oscillating,form_complex,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (hw.sum_bound (v := fun b => l.rule.sample7 p.surface b • l.choir l.high b (α b))
    (fun b hb => (hv b hb).smul _)).trans
  apply mul_le_mul h.accurate.card7 _ (sum_nonneg fun b hb => hw _ ((hv b hb).smul _)) (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  rw [form_complex]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (h.accurate.sample7 hf le_rfl hb) _) (hn b hb)

theorem Loom.Fine.aggregate {β : Type*} {T : Finset β} {w : β → ℕ → ℝ}
    {C : ℝ} {P : β → Sheet} {α : ThreadKey → ℤ → ℂ}
    (h : l.Fine R A ε k D) (hf : ∀ t ∈ T, FabricJet k (P t).surface (R+1) D)
    (hw : ∀ t ∈ T, Positive (w t)) (he : l.Energy α M) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ f, Seed f → Broad f l.radius R → ∑ t ∈ T, form (w t) f f ≤ C * Projective.raw f) :
    ∑ t ∈ T, form (w t) (l.oscillating (P t) α) (l.oscillating (P t) α) ≤
      l.cost R A D * C * M / l.size := by
  have hk := h.pos
  have hA := h.accurate.large
  have hR := h.accurate.wide
  have hc := h.price_nn
  apply (sum_le_sum fun t ht => h.charge (hf t ht) (hw t ht) α).trans
  rw [← mul_sum,← mul_sum,← mul_sum,sum_comm]
  have h₁ (b) (hb : b ∈ l.rule.thread) :
      ∑ t ∈ T, form (w t) (l.choir l.high b (α b)) (l.choir l.high b (α b)) ≤
        C * (16 * R^5 * l.size * (l.price A)^2 * M) := by
    have hp := h.packet hb l.high (α b)
    exact (hB _ hp.seed hp.broad).trans (mul_le_mul_of_nonneg_left
      ((h.raw hb _).trans (mul_le_mul_of_nonneg_left (he b hb) (by positivity))) hC)
  have h₂ := sum_le_card_nsmul _ _ _ h₁
  rw [nsmul_eq_mul] at h₂
  have hu := h₂.trans (mul_le_mul_of_nonneg_right h.accurate.card7 (by positivity))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (by positivity : 0 ≤ A^7))
      (sq_nonneg l.size⁻¹)).trans
  unfold Loom.cost
  exact le_of_eq (by field_simp)


def Loom.drone (l : Loom) (p : Sheet) (α : ThreadKey → ℤ → ℂ) : Signal :=
  (l.size:ℂ)⁻¹ • ∑ b ∈ l.rule.thread, l.rule.sample7 p.surface b • l.voice b (α b) 0

lemma Loom.constant_eq (l : Loom) (p : Sheet) (α : ThreadKey → ℤ → ℂ) :
    l.constantMode p α = note 0 (l.drone p α) := by
  simp only [drone,constantMode,note_scalar,note_sum_linear]

lemma Loom.drone_vertical (l : Loom) (p : Sheet) (α : ThreadKey → ℤ → ℂ) :
    Vertical (l.drone p α) := by
  intro t x
  simp only [drone,Pi.smul_apply,Finset.sum_apply,l.vertical _ _ _ t x]

lemma Loom.Fine.drone {α : ThreadKey → ℤ → ℂ} (h : l.Fine R A ε k D)
    (hf : FabricJet k p.surface (R+1) D)
    (hα : ∀ b ∈ l.rule.thread, ‖α b 0‖ ≤ M) (hM : 0 ≤ M) :
    SupportAt (l.drone p α) l.radius R (A^7*(D*(M*l.price A))/l.size) := by
  have hA := h.accurate.large
  have hD := h.cost
  have hk := h.pos
  have hc := h.price_nn
  have hφ (b) (hb : b ∈ l.rule.thread) := h.voice hb (α b) 0
  apply h.support _ (by positivity)
  · intro x hx
    have hx' : l.present x := by
      by_contra hn
      simp [Loom.drone,Pi.smul_apply,Finset.sum_apply,Loom.voice,hn] at hx
    refine ⟨hx',?_⟩
    rw [Loom.drone,Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hk,Finset.sum_apply,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ (D*(M*l.price A)) ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h.accurate.card7 (by positivity)
    intro b hb
    rw [Pi.smul_apply,smul_eq_mul,norm_mul]
    refine mul_le_mul (h.accurate.sample7 hf le_rfl hb) ?_ (norm_nonneg _) (by positivity)
    by_cases he : l.voice b (α b) 0 x = 0
    · rw [he,norm_zero];positivity
    exact ((hφ b hb).bound x he).2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (hα b hb) hc)
  unfold Loom.drone
  change Measurable (fun x => ((l.size:ℂ)⁻¹ • ∑ b ∈ l.rule.thread,
    l.rule.sample7 p.surface b • l.voice b (α b) 0 : Signal) x)
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro b hb
  exact measurable_const.mul (hφ b hb).meas


variable {X d : ℕ} {σ J : ℝ} {V : Finset ℕ} {α : ThreadKey → ℤ → ℂ}

theorem Loom.Fine.average (h : l.Fine R A ε k D) {P : ℕ → Sheet}
    (hf : ∀ t ∈ V, FabricJet k (P t).surface (R+1) D)
    (he : l.Energy α M) (hM : 0 ≤ M) (hp : Uniform X σ)
    (hd : d ≠ 0) (ha : 2*R^4*l.size ≤ X) (hr : 1 ≤ J) (hr' : J ≤ X)
    (hj : ∀ t ∈ V, J ≤ t ∧ (t:ℝ) ≤ 2*J ∧ d.Coprime t) :
    ∑ t ∈ V, form (component 1 (d*t)) (l.oscillating (P t) α) (l.oscillating (P t) α) ≤
      l.cost R A D * (broadCost R * ((X:ℝ)^σ * bandSize (2*R^4*l.size) d J)) * M / l.size := by
  have hJ := zero_lt_one.trans_le hr
  have hK := h.pos
  refine h.aggregate hf (fun _ _ _ hv => form_layer_nn hv one_ne_zero _) he hM
    (by unfold broadCost bandSize; positivity) ?_
  exact fun _ ht hb => hp.broad_folded hb ht hd ha hr hr' hj

theorem Loom.Fine.full (h : l.Fine R A ε k D)
    (hf : FabricJet k p.surface (R+1) D)
    (he : l.Energy α M) (hM : 0 ≤ M) (hp : Uniform X σ)
    (hd : d ≠ 0) (ha : 2*R^4*l.size ≤ X) :
    form (tag d) (l.oscillating p α) (l.oscillating p α) ≤
      l.cost R A D * (broadCost R * ((X:ℝ)^σ * (1+(2*R^4*l.size)/d))) * M / l.size := by
  have hK := h.pos
  have hh := h.aggregate (T := ({0} : Finset ℕ)) (P := fun _ => p) (w := fun _ => tag d)
    (fun _ _ => hf) (fun _ _ _ hv => form_class_nn hv hd) he hM
    (show 0 ≤ broadCost R * ((X:ℝ)^σ * (1+(2*R^4*l.size)/d)) by unfold broadCost;positivity)
    (fun f hF hb => by rw [sum_singleton];exact hp.broad_full hb hF hd ha)
  rwa [sum_singleton] at hh

lemma Loom.Fine.quiet (h : l.Fine R A ε k D)
    (hf : FabricJet k p.surface (R+1) D)
    (hα : ∀ b ∈ l.rule.thread, ‖α b 0‖ ≤ M) (hM : 0 ≤ M) :
    Seed (l.constantMode p α) ∧ Tone 0 (l.constantMode p α) ∧
    Shell (l.constantMode p α) l.radius R (A^7*(D*(M*l.price A))/l.size) := by
  rw [Loom.constant_eq]
  have hv := l.drone_vertical p α
  have hs := h.drone hf hα hM
  exact ⟨hs.note 0,hv.tone hs 0,hv.shell hs 0⟩

end
end AdjacentPair.Projective

end FileOrbitReverb

section FileOrbitShear

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {S D : ℕ} {j r B M s L : ℝ} {f g v : Signal} {W : Node} {m : ℤ}

def shearWave (j : ℝ) (m : ℤ) (f : Signal) : Signal :=
  fun x => wave (m*(horiz (slant j x)-horiz x)) * f (slant j x)

def InFront (r : ℝ) (f : Signal) :=
  ∀ x, f x ≠ 0 → aperture r x

lemma InFront.slant {x : Space} (h : InFront r f) (hr : 0 < r)
    (hj : |j| = 1) (hx : f (Projective.slant j x) ≠ 0) :
    1 ≤ area x ∧ area x ≤ 3 ∧ r/3 ≤ x.1 1 ∧ x.1 1 ≤ r*3 ∧ |x.2 1| ≤ r*3 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h _ hx).bounds hr
  rw [area_slant] at h₀ h₁
  simp only [Projective.slant,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    one_le_div hr,div_le_iff₀ hr] at h₂ h₃ h₄ h₅
  rw [le_div_iff₀ hr,zero_mul] at h₄
  have he : |j*x.2 1| ≤ r/100 := by
    rw [abs_mul,hj,one_mul,abs_of_nonneg h₄];linarith
  obtain ⟨he',he''⟩ := abs_le.mp he
  exact ⟨h₀,h₁,by linarith,by linarith,by rw [abs_of_nonneg h₄];linarith⟩

lemma InFront.shear (h : InFront r f) (hs : SupportAt f r B M)
    (hj : |j| = 1) (m : ℤ) : SupportAt (shearWave j m f) r 3 M := by
  have hh : Measurable horiz := by unfold horiz; fun_prop
  have hu : Measurable (Projective.slant j) := (slantEquiv j).measurable
  refine ⟨hs.scale,by norm_num,hs.amp,?_,?_⟩
  · exact (wave_continuous.measurable.comp
      (measurable_const.mul ((hh.comp hu).sub hh))).mul (hs.meas.comp hu)
  intro x hx
  have he := right_ne_zero_of_mul (show wave (m*(horiz (Projective.slant j x)-horiz x)) *
    f (Projective.slant j x) ≠ 0 from hx)
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h.slant hs.scale hj he
  rw [shearWave,norm_mul,wave_norm,one_mul]
  exact ⟨h₀,h₁,h₂,h₃,h₄,(hs.bound _ he).2.2.2.2.2⟩

lemma InFront.vertical (h : InFront r f) (hs : SupportAt f r B M)
    (hv : Vertical f) (hj : |j| = 1) (m : ℤ) : Vertical (shearWave j m f) := by
  intro t x
  rw [shearWave,shearWave,slant_move,hv]
  by_cases hx : f (Projective.slant j x) = 0
  · rw [hx,mul_zero,mul_zero]
  have hh := (h.slant hs.scale hj hx).2.2.1
  have hr := hs.scale
  rw [horiz_move (hs.pos hx),horiz_move (by linarith : 0 < x.1 1),add_sub_add_right_eq_sub]

lemma sloped_period (j : ℝ) (f : Signal) :
    period (sloped j f) = sloped j (period f) := by
  funext x
  simp only [sloped,period,periodAt,slant_move]

lemma shear_tune (j : ℝ) (f : Signal) (m : ℤ) :
    sloped j (tune m f) = tune m (shearWave j m f) := by
  funext x
  rw [sloped,tune,tune,shearWave,← mul_assoc,← wave_add]
  ring_nf


lemma SupportAt.widen {C : ℝ} (h : SupportAt f r B M) (hc : B ≤ C) :
    SupportAt f r C M := by
  have hr := h.scale
  have hb := h.width
  refine ⟨hr,hb.trans hc,h.amp,h.meas,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.bound x hx
  have he := mul_le_mul_of_nonneg_left hc hr.le
  exact ⟨h₁,h₂.trans hc,(show r/C ≤ r/B by gcongr).trans h₃,h₄.trans he,h₅.trans he,h₆⟩

lemma sloped_natural (q : ℕ) (j : ℝ) (f : Signal) :
    sloped j (natural q f) = natural q (sloped j f) := by
  funext x
  simp only [sloped,natural,probe,slant_move]

lemma natural_by_period (hs : S ≠ 0) (hf : Seed f) (hg : Seed g) (he : period f = period g) :
    natural S f = natural S g := by
  rw [natural_eq hs hf,natural_eq hs hg]
  exact sum_congr rfl fun i _ => by rw [fold_by_period i hf hg he]

lemma AtCusp.sloped (h : AtCusp S W f v) (j : ℝ) :
    AtCusp S W (Projective.sloped j f) (Projective.sloped j v) := by
  rw [AtCusp,← sloped_fold,h,sloped_pull,sloped_natural]

variable {T : Finset ℤ} {F : ℤ → Signal} {w : ℤ → ℝ} {C : ℝ}

def sheared (j : ℝ) (F : ℤ → Signal) (m : ℤ) := shearWave j m (F m)

lemma Packet.shear (h : Packet T F r B w) (ha : ∀ i ∈ T, InFront r (F i))
    (hj : |j| = 1) (hc : 3 ≤ C) : Packet T (sheared j F) r C w :=
  ⟨h.radius,by linarith,fun i hi => ((ha i hi).shear (h.support i hi) hj i).widen hc,
    fun i hi => (ha i hi).vertical (h.support i hi) (h.vertical i hi) hj i⟩

lemma Packet.period_eq (h : Packet T F r B w) (x : Space) :
    period (packet T F) x = ∑ i ∈ T, tune i (F i) x := by
  rw [packet,period_finset _ (fun i hi => (h.support _ hi).note i)]
  exact sum_congr rfl fun i hi => by rw [(h.vertical _ hi).note_period (h.support _ hi)]

lemma Packet.period_shear (h : Packet T F r B w) (ha : ∀ i ∈ T, InFront r (F i))
    (hj : |j| = 1) :
    period (sloped j (packet T F)) = period (packet T (sheared j F)) := by
  have hh := h.shear ha hj le_rfl
  rw [sloped_period]
  funext x
  rw [sloped,h.period_eq,hh.period_eq]
  exact sum_congr rfl fun i _ => congrFun (shear_tune j (F i) i) x

lemma AtCusp.shear (h : AtCusp S W (packet T F) v) (hs : S ≠ 0) (hf : Packet T F r B w)
    (ha : ∀ i ∈ T, InFront r (F i)) (hj : |j| = 1) :
    AtCusp S W (packet T (sheared j F)) (Projective.sloped j v) := by
  have he := h.sloped j
  rw [AtCusp] at he ⊢
  rw [he,natural_by_period hs (hf.seed.sloped j) (hf.shear ha hj le_rfl).seed
    (hf.period_shear ha hj)]

theorem AtCusp.shear_constant (h : AtCusp S W (packet T F) v)
    (hs : Squarefree S) (hw : Pivot D S W) (hd : D ∣ S)
    (hf : Packet T F r B w) (ha : Admissible S T) (hi : ∀ i ∈ T, InFront r (F i))
    (hv : Seed v) (hj : |j| = 1) (hc : 3 ≤ C)
    (hg : Seed g) (hn : Tone 0 g) (hk : Shell g s C M)
    (hL : 2*C^2*r*(s/Real.sqrt D) ≤ L) :
    |form (tag S) (Projective.sloped j v) g| ≤
      S.divisors.card * ((16 * C^5 * M * r * (s/Real.sqrt D) * (2 * (1 + Real.log (1+L))) *
        (∑ i ∈ T, w i * i.natAbs.divisors.card)) / S) :=
  constant_estimate (hf.shear hi hj hc) ha hs hw hd (hv.sloped j)
    (h.shear hs.ne_zero hf hi hj) hg hn hk hL


lemma form_add_right {a b : Signal} (ha : Seed a) (hb : Seed b) (hg : Seed g)
    (w : ℕ → ℝ) : form w g (a+b) = form w g a + form w g b := by
  rw [form_swap hg (ha.add hb),form_add ha hb hg,form_swap ha hg,form_swap hb hg]

lemma form_slant (w : ℕ → ℝ) (j : ℝ) (v g : Signal) :
    form w v (sloped (-j) g) = form w (sloped j v) g := by
  have he : sloped (-j) (sloped j v) = v := by
    funext x
    simp only [sloped,show slant j (slant (-j) x) = x by simpa using slant_cancel (-j) x]
  rw [← form_sloped w (-j) (sloped j v) g,he]

lemma form_panes (S : ℕ) (hv : Seed v) (hg : Seed g) :
    form (tag S) v g = form (tag S) (sloped 1 v) (pane 1 g) +
      form (tag S) (sloped (-1) v) (pane (-1) g) := by
  have h₁ := (hg.pane 1).sloped (-1)
  have h₂ := (hg.pane (-1)).sloped 1
  have he := (fold_panes hg S).trans (fold_add S h₁ h₂).symm
  rw [form_right he,form_add_right h₁ h₂ hv,form_slant,← form_slant _ (-1)]
  simp only [neg_neg]

theorem Pivot.aim (h : Pivot D S W) (hs : Squarefree S) (hd : D ∣ S) (hf : Seed f) :
    ∃ v : Signal, Seed v ∧ AtCusp S W f v ∧
      ∀ g : Signal, Seed g → ∀ u : Signal, fold S (pull W g) = fold S u →
        form (component 1 S) f g = form (tag S) v u := by
  obtain ⟨φ,hφ,he⟩ := realized_natural hs hf
  refine ⟨pull W φ,hφ.pull W,by rw [AtCusp,h.fold_eq hd,he],?_⟩
  intro g hg u hu
  rw [← form_right hu,h.isometry hd,form_swap hφ hg,realized_form he,form_swap hg hf]

theorem AtCusp.shear_layer {T : ℕ}
    (h : AtCusp S W f v) (hs : Squarefree S) (hw : Pivot D S W) (hd : D ∣ S)
    (hf : Modes S f) (hv : Seed v) (ht : T ∣ S) (j : ℝ) :
    form (component 1 T) (Projective.sloped j v) (Projective.sloped j v) ≤
      if S/T ∣ D then gain (S/T) * form (tag T) f f else 0 := by
  rw [form_sloped]
  have he := Nat.div_mul_cancel ht
  exact modes_cycle.layer (a := S/T) (T := T) (D := D) (W := W)
    (by rwa [he]) (by rwa [he]) (hf.mono (Nat.div_dvd_of_dvd ht))
    hv (by rwa [he]) (by rwa [he])


lemma Packet.modes (h : Packet T F r B w) (ha : Admissible S T) :
    Modes S (packet T F) := by
  apply modes_sum
  intro i hi
  have hv := h.vertical i hi
  have ht := h.support i hi
  exact .single ⟨ht.note i,⟨_,_,_,hv.shell ht i⟩,i,(ha i hi).1,(ha i hi).2.symm,hv.tone ht i⟩

lemma Positive.schwarz {w : ℕ → ℝ} (h : Positive w) (hf : Seed f) (hg : Seed g) :
    |form w f g| ≤ Real.sqrt (form w f f) * Real.sqrt (form w g g) := by
  rw [← Real.sqrt_mul (h f hf)]
  exact (Real.le_sqrt_of_sq_le (by rw [sq_abs];exact form_cauchy hf hg w h))

theorem AtCusp.all_bound (h : AtCusp S W f v) (hs : S ≠ 0)
    (hw : Pivot D S W) (hd : D ∣ S) (hf : Seed f) (hv : Seed v) (hg : Seed g) (j : ℝ) :
    |form (tag S) (Projective.sloped j v) g| ≤
      Real.sqrt (form (component 1 S) f f) * Real.sqrt (form (tag S) g g) := by
  have hp : Positive (tag S) := fun _ hx => form_class_nn hx hs
  apply (hp.schwarz (hv.sloped j) hg).trans
  rw [form_sloped]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h.norm hs hf hv hw hd)) (Real.sqrt_nonneg _)

lemma AtCusp.single_bound {t : ℕ} (h : AtCusp S W f v)
    (hs : Squarefree S) (hw : Pivot D S W) (hd : D ∣ S)
    (hf : Modes S f) (hv : Seed v) (hg : Seed g) (ht : t ∣ S) (j : ℝ) :
    |form (component 1 t) (Projective.sloped j v) g| ≤
      Real.sqrt (if S/t ∣ D then gain (S/t)*form (tag t) f f else 0) *
        Real.sqrt (form (component 1 t) g g) := by
  have hp : Positive (component 1 t) := fun _ hx => form_layer_nn hx one_ne_zero _
  exact (hp.schwarz (hv.sloped j) hg).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (h.shear_layer hs hw hd hf hv ht j)) (Real.sqrt_nonneg _))


theorem AtCusp.top_bound (h : AtCusp S W f v) (hs : S ≠ 0)
    (hw : Pivot D S W) (hd : D ∣ S) (hf : Seed f) (hv : Seed v) (hg : Seed g) (j : ℝ) :
    |form (component 1 S) (Projective.sloped j v) g| ≤
      Real.sqrt (form (component 1 S) f f) * Real.sqrt (form (component 1 S) g g) := by
  have hp : Positive (component 1 S) := fun _ hx => form_layer_nn hx one_ne_zero _
  apply (hp.schwarz (hv.sloped j) hg).trans
  rw [form_sloped]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ((layer_le_form hs hv).trans (h.norm hs hf hv hw hd))) (Real.sqrt_nonneg _)

end
end AdjacentPair.Projective

end FileOrbitShear
