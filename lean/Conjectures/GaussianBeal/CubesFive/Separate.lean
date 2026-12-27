import Conjectures.GaussianBeal.CubesFive.Gain
import Conjectures.GaussianBeal.CubesFive.Realize2
import Conjectures.GaussianBeal.CubesFive.Realize4
import Conjectures.GaussianBeal.CubesFive.Local
import Conjectures.GaussianBeal.CubesFive.Geometry
import Conjectures.Goldbach.FctBalanced.Compare

/- 
SPDX-License-Identifier: Apache-2.0
The half-density and comparison arguments below adapt
Conjectures.Goldbach.FctBalanced.Separate and Compare.
The coordinate reduction uses the one in GaussianBeal.CubesSeven.
-/
noncomputable section
namespace CubesFive
open SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open SquareProfile

namespace Data
private lemma root_eq {K : Type*} [Field K] {w : K} (hw : Shape.hex.Root w) :
    w^2+w+1=0 := by simpa [Shape.Root,Shape.e] using hw

private lemma root_cases {K : Type*} [Field K] {w x : K}
    (hw : Shape.hex.Root w) (hx : Shape.hex.Root x) :
    x = w ∨ x = -w-1 := by
  simpa [Shape.e] using hw.cases hx

private lemma root_det {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : Shape.hex.Root w) : 2*w+1 ≠ 0 := by
  intro e
  have : (3 : K) = 0 := by linear_combination 4 * root_eq hw - (2*w+1) * e
  norm_num at this

private def coord (a : GaussianInt) (i : ℂ) : ℂ :=
  a.re + (a.im : ℂ) * i

private def den {K : Type*} [Field K] (w A B : K) := (w+1)*A-w*B

private def num {K : Type*} [Field K] (b : Bool) (w A B : K) :=
  if b then w*A-(w+1)*B else A+B

private lemma scaled (s : Data) {i w z : Qbar} (hi : i^2 = -1)
    (hw : Shape.hex.Root w) (b : Bool)
    (hz : z^2 = s.lhs b (embG i hi) w / s.rhs b (embG i hi) w)
    (σ : Qbar →+* ℂ) :
    (σ z)^2 * den (σ w) (coord s.a (σ i)) (coord s.b (σ i)) =
      num b (σ w) (coord s.a (σ i)) (coord s.b (σ i)) := by
  let f := embG i hi
  have hn := (s.incident b f hw (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)).2.1
  have eq : z^2 * s.rhs b f w = s.lhs b f w := (eq_div_iff hn).mp hz
  let h := Shape.hex.det w
  have hY : h^s.k * s.Y f w = f s.a + f s.b := by
    unfold Y
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (det_ne hw)),map_add]
  have hX : h^s.k * s.X f w = -w * f s.a + (w+1)*f s.b := by
    unfold X
    rw [mul_add, mul_left_comm _ (-w), hY, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le s.hk,pow_one]
    have e : h = 2*w+1 := by
      simp [h,Shape.det,Shape.vel,Shape.e]; ring
    rw [e]
    ring
  have hZ : h^s.k * s.Z f w = den w (f s.a) (f s.b) := by
    rw [Z,mul_sub,hY,hX,den]
    ring
  have hu : z^2 * den w (f s.a) (f s.b) = num b w (f s.a) (f s.b) := by
    rw [← hZ,mul_left_comm]
    cases b
    · change z^2 * s.Z f w = s.Y f w at eq
      rw [eq,hY]
      rfl
    · change z^2 * (-s.Z f w) = s.X f w at eq
      rw [mul_neg,neg_eq_iff_eq_neg] at eq
      rw [eq,mul_neg,hX]
      simp only [num,ite_true]
      ring
  have hu' := congrArg σ hu
  cases b <;> simpa only [den,num,coord,f,embG_apply,ite_true,Bool.false_eq_true,
    ite_false,map_add,map_sub,map_mul,map_pow,map_one,map_intCast] using hu'

private lemma no_par {a b : GaussianInt} (par : a.re*b.im ≠ a.im*b.re)
    {i j : ℂ} (h : coord a i * coord b j = coord a j * coord b i) :
    i = j := by
  apply mul_left_cancel₀ (show ((a.re : ℂ)*b.im-a.im*b.re) ≠ 0 from
    sub_ne_zero.mpr (by exact_mod_cast par))
  unfold coord at h
  linear_combination -h

private lemma reduce_same {x w A B : ℂ} {b : Bool}
    (h : x * den w A B = num b w A B) :
    (if b then 1-x else x) * den w A B = A+B := by
  cases b
  · exact h
  · simp only [ite_true,den,num] at *
    linear_combination -h

private lemma cross {w A B A' B' : ℂ} (hw : Shape.hex.Root w)
    (h : (A+B) * den w A' B' = (A'+B') * den w A B) :
    A*B' = A'*B := by
  apply mul_left_cancel₀ (root_det hw)
  unfold den at h
  linear_combination -h

private lemma mark_inj {r : Qbar} (hn : 1-r ≠ 0)
    (σ τ : Qbar →+* ℂ) (h : σ (mark r) = τ (mark r)) : σ r = τ r := by
  have hs : 1-σ r ≠ 0 := by simpa using (map_ne_zero σ).mpr hn
  have ht : 1-τ r ≠ 0 := by simpa using (map_ne_zero τ).mpr hn
  simp only [mark,map_div₀,map_add,map_sub,map_one] at h
  linear_combination ((div_eq_div_iff hs ht).mp h) / 2

private lemma cross_swap {w A B u : ℂ} (hw : Shape.hex.Root w)
    (hA : A+B ≠ 0) (hB : A-B ≠ 0)
    (h : u * den w A B = A+B) (h' : u * den (-w-1) A B = A+B) : False := by
  have hu : u ≠ 0 := left_ne_zero_of_mul (h.symm ▸ hA)
  have e := mul_left_cancel₀ hu (h.trans h'.symm)
  unfold den at e
  exact mul_ne_zero (root_det hw) hB (by linear_combination e)

/-- Every mark detects the same real quadratic radical, even if the two
Gaussian inputs have equal norm. -/
theorem separate (s : Data)
    (par : s.a.re*s.b.im ≠ s.a.im*s.b.re)
    {i w r : Qbar} (hi : i^2 = -1) (hw : Shape.hex.Root w)
    (b : Bool) (hr : r^2=s.lhs b (embG i hi) w / s.rhs b (embG i hi) w) :
    Identifies (i*(2*w+1)) (mark r) := by
  have inc := s.incident b (embG i hi) hw (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  have hn : 1-r ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,one_pow] at hr
    exact inc.2.2 ((div_eq_one_iff_eq inc.2.1).mp hr.symm)
  intro σ τ he
  have hy := reduce_same (scaled s hi hw b hr σ)
  have hy' := reduce_same (scaled s hi hw b hr τ)
  rw [← mark_inj hn σ τ he] at hy'
  simp only [map_mul,map_add,map_one,map_ofNat]
  rcases root_cases (hw.map σ) (hw.map τ) with e|e
  · rw [e] at hy' ⊢
    have h : σ i = τ i := by
      apply no_par par
      apply cross (hw.map σ)
      rw [←hy,←hy']
      ring
    rw [h]
  · rw [e] at hy' ⊢
    have iq (ρ : Qbar →+* ℂ) : (ρ i)^2 = -1 := by
      rw [← map_pow,hi,map_neg,map_one]
    rcases eq_or_eq_neg_of_sq_eq_sq (τ i) (σ i) ((iq τ).trans (iq σ).symm) with h|h
    · rw [h] at hy'
      have hp : s.a+s.b ≠ 0 := by
        intro h0
        have eq := s.hd
        rw [h0,mul_zero] at eq
        exact pow_ne_zero _ s.hd0 eq.symm
      have hm : s.a-s.b ≠ 0 := by
        intro h0
        apply par
        rw [sub_eq_zero.mp h0,mul_comm]
      have hA := (map_ne_zero σ).mpr (embG_ne_zero i hi hp)
      have hB := (map_ne_zero σ).mpr (embG_ne_zero i hi hm)
      simp only [map_add,map_sub,embG_apply,map_mul,map_intCast] at hA hB
      exact (cross_swap (hw.map σ) hA hB hy hy').elim
    · rw [h]
      ring

private lemma extract {w A B A' B' : ℂ} (hw : Shape.hex.Root w)
    (h : num true w A B * den w A' B' = num true w A' B' * den w A B) :
    A*B' = A'*B := by
  apply mul_left_cancel₀ (root_det hw)
  simp only [num,den,ite_true] at h
  linear_combination h

private lemma identify_i {a b : GaussianInt} (par : a.re*b.im ≠ a.im*b.re)
    {i j w w' u v : ℂ} (hw : Shape.hex.Root w) (hw' : Shape.hex.Root w')
    (h : u * den w (coord a i) (coord b i) = num true w (coord a i) (coord b i))
    (h' : v * den w' (coord a j) (coord b j) = num true w' (coord a j) (coord b j))
    (h1 : w'=w → v=u) (h2 : w'≠w → u*v=1) : i=j := by
  apply no_par par
  apply extract hw
  by_cases e : w'=w
  · rw [h1 e,e] at h'
    rw [← h,← h']
    ring
  · have hv := h2 e
    rw [(root_cases hw hw').resolve_left e] at h'
    have f : v * num true w (coord a j) (coord b j) = den w (coord a j) (coord b j) := by
      simp only [num,den,ite_true] at h' ⊢
      linear_combination -h'
    rw [← h,← f]
    linear_combination den w (coord a i) (coord b i) * num true w (coord a j) (coord b j) * hv

private lemma irrational_three {w i : ℂ} (hw : Shape.hex.Root w) (hi : i^2 = -1)
    {m n : ℤ} (hn : n ≠ 0)
    (h : 3*(m : ℂ)+(2*w+1)*i*(n : ℂ) = 0) : False := by
  have hw' : (2*w+1)^2 = -3 := by linear_combination 4 * root_eq hw
  have hs : ((2*w+1)*i)^2 = 3 := by rw [mul_pow,hw',hi];norm_num
  have he : ((-3 * (m:ℚ) / n : ℚ) : ℂ) = (2*w+1)*i := by
    push_cast
    rw [div_eq_iff (by exact_mod_cast hn : (n:ℂ) ≠ 0)]
    linear_combination -h
  have hf : IsSquare ((3:ℕ):ℚ) := by
    refine ⟨-3 * (m:ℚ) / n,?_⟩
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul,he,← sq,hs]
    norm_num
  obtain ⟨r,hr⟩ := Rat.isSquare_natCast_iff.mp hf
  by_cases h2 : 2 ≤ r
  · nlinarith
  · interval_cases r <;> omega

private lemma cross_false {w A B A' B' : ℂ} (hw : Shape.hex.Root w)
    (h : num false w A B * num false (-w-1) A' B' =
      den w A B * den (-w-1) A' B') :
    (1-w)*A*B'+(w+2)*B*A' = 0 := by
  simp only [num,den,Bool.false_eq_true,ite_false] at h
  linear_combination h - (A-B)*(A'-B') * root_eq hw

private lemma identify_w {a b : GaussianInt} (par : a.re*b.im ≠ a.im*b.re)
    {i j w w' u v : ℂ} (hw : Shape.hex.Root w) (hw' : Shape.hex.Root w')
    (hi : i^2 = -1) (hj : j^2 = -1) (ha : coord a i ≠ 0) (hb : coord b i ≠ 0)
    (h : u * den w (coord a i) (coord b i) = num false w (coord a i) (coord b i))
    (h' : v * den w' (coord a j) (coord b j) = num false w' (coord a j) (coord b j))
    (h2 : w'≠w → u*v=1) : w=w' := by
  by_contra he
  have hv := h2 (Ne.symm he)
  rw [(root_cases hw hw').resolve_left (Ne.symm he)] at h'
  have eq := cross_false (A:=coord a i) (B:=coord b i) (A':=coord a j) (B':=coord b j) hw (by
    rw [← h,← h',mul_mul_mul_comm,hv,one_mul])
  rcases eq_or_eq_neg_of_sq_eq_sq j i (hj.trans hi.symm) with ej|ej
  · rw [ej] at eq
    exact mul_ne_zero (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) ha) hb (by linear_combination eq)
  · rw [ej] at eq
    apply irrational_three hw hi (m := a.re*b.re+a.im*b.im) (sub_ne_zero.mpr par)
    push_cast
    unfold coord at eq
    linear_combination eq + (3*(a.im : ℂ)*b.im)*hi


/-- The factor i in the quartic mark turns conjugation of i into inversion
of the fourth root. This lets the mark recover the hexagonal root. -/
theorem separate_four (s : Data)
    (par : s.a.re*s.b.im ≠ s.a.im*s.b.re)
    {i w r : Qbar} (hi : i^2 = -1) (hw : Shape.hex.Root w)
    (b : Bool) (hr : r^4=s.lhs b (embG i hi) w / s.rhs b (embG i hi) w) :
    Identifies w (i*mark r) := by
  have inc := s.incident b (embG i hi) hw (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  have hn : 1-r ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,one_pow] at hr
    exact inc.2.2 ((div_eq_one_iff_eq inc.2.1).mp hr.symm)
  intro σ τ ht
  by_contra hne
  have e := (root_cases (hw.map σ) (hw.map τ)).resolve_left (Ne.symm hne)
  have iq (ρ : Qbar →+* ℂ) : (ρ i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hi0 : σ i ≠ 0 := by
    intro eh
    have v := iq σ
    rw [eh] at v
    norm_num at v
  have hy := scaled s (z:=r^2) hi hw b (by rw [← pow_mul]; exact hr)
  rw [map_mul,map_mul] at ht
  by_cases hei : τ i = σ i
  · rw [hei] at ht
    have hh := mark_inj hn σ τ (mul_left_cancel₀ hi0 ht)
    have hy1 := reduce_same (hy σ)
    have hy2 := reduce_same (hy τ)
    rw [map_pow,hh] at hy1
    rw [map_pow,hei,e] at hy2
    have hp : s.a+s.b ≠ 0 := by
      intro h0
      have eq := s.hd
      rw [h0,mul_zero] at eq
      exact pow_ne_zero _ s.hd0 eq.symm
    have hm : s.a-s.b ≠ 0 := by
      intro h0
      apply par
      rw [sub_eq_zero.mp h0,mul_comm]
    have hA := (map_ne_zero σ).mpr (embG_ne_zero i hi hp)
    have hB := (map_ne_zero σ).mpr (embG_ne_zero i hi hm)
    simp only [map_add,map_sub,embG_apply,map_mul,map_intCast] at hA hB
    exact cross_swap (hw.map σ) hA hB hy1 hy2
  have he := (eq_or_eq_neg_of_sq_eq_sq (τ i) (σ i) ((iq τ).trans (iq σ).symm)).resolve_left hei
  rw [he,neg_mul,← mul_neg] at ht
  have hh := mul_left_cancel₀ hi0 ht
  have hprod : σ r * τ r = 1 := by
    have hs : 1-σ r ≠ 0 := by simpa using (map_ne_zero σ).mpr hn
    have ht' : 1-τ r ≠ 0 := by simpa using (map_ne_zero τ).mpr hn
    simp only [mark,map_div₀,map_add,map_sub,map_one] at hh
    rw [← neg_div] at hh
    linear_combination -((div_eq_div_iff hs ht').mp hh)/2
  have hv : (σ (r^2))^2 * (τ (r^2))^2 = 1 := by
    rw [map_pow,map_pow,← mul_pow,← mul_pow,hprod,one_pow,one_pow]
  cases b
  · have c (a : GaussianInt) (ha : a ≠ 0) : coord a (σ i) ≠ 0 := by
      simpa only [coord,embG_apply,map_add,map_mul,map_intCast] using
        (map_ne_zero σ).mpr (embG_ne_zero i hi ha)
    have ha : s.a ≠ 0 := fun e => par (by rw [e];simp)
    have hb : s.b ≠ 0 := fun e => par (by rw [e];simp)
    exact hne (identify_w par (hw.map σ) (hw.map τ) (iq σ) (iq τ)
      (c _ ha) (c _ hb) (hy σ) (hy τ) (fun _ => hv))
  · exact hei (identify_i par (hw.map σ) (hw.map τ) (hy σ) (hy τ)
      (fun h => (hne h.symm).elim) (fun _ => hv)).symm

end Data

open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open NumberField Filter Finset Real
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted Cyclic.Bridge
open scoped Classical BigOperators

private lemma nonsquare_three : ¬ IsSquare (3 : ℚ) := by
  intro h
  have hh : IsSquare ((3:ℕ):ℚ) := by simpa using h
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp hh
  by_cases h2 : 2 ≤ n
  · nlinarith
  · interval_cases n <;> omega

/-- Both the fourth and third roots of unity are available in conductor 12. -/
private lemma adequate_three : Adequate 12 3 := by
  intro E _ _ ζ h
  have h4 : IsPrimitiveRoot (ζ^3) 4 := h.pow (by decide) rfl
  have h3 : IsPrimitiveRoot (ζ^4) 3 := h.pow (by decide) rfl
  have hs := (SquareProfile.adequate h4).mul (Neighbours.adequate h3)
  norm_num at hs ⊢
  exact hs

variable {K : Type} [Field K] [NumberField K]

private lemma nonscalar [IsGalois ℚ K] {x t : K}
    (hx : x^2 = ((3 : ℚ) : K)) (h : Separated x t) (r : ℚ) : t ≠ r := by
  intro he
  obtain ⟨τ,hτ⟩ := moves nonsquare_three hx
  apply hτ
  exact h τ 1 (by simp [he])

private lemma splitting_three [IsGalois ℚ K] {x t ζ : K}
    (hx : x^2 = ((3 : ℚ) : K)) (hζ : IsPrimitiveRoot ζ 12)
    (h : Separated x t) : Nonempty (Split t) := by
  refine ⟨12,inferInstance,choices hζ t,?_,?_⟩
  · intro y
    by_cases hn : (choices hζ t y).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨τ,_,hτ⟩ := choice_spec hζ ha
      have hsub : choices hζ t y ⊆ choices hζ x (τ x) := by
        intro b hb
        obtain ⟨σ,rfl,hσ⟩ := choice_spec hζ hb
        rw [← h σ τ (hσ.trans hτ.symm)]
        exact choice_mem hζ _ _
      exact (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans
        (half hζ adequate_three nonsquare_three hx _)
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  filter_upwards [frob_residues hζ] with v hv
  exact ⟨_,choice_mem hζ _ _,hv⟩

private lemma quote_two {t : K} {v : FinPlace K} {d : ℝ}
    (h : Q2.Net v.resPrime (v.embedding t) d) :
    QuoteQS .D (row t) v (d * lp v - correction t v) := by
  obtain ⟨w,A,hw,hp,hb,hf⟩ := h
  have he : (fun i => v.embedding (row t i)) = row (v.embedding t) := by
    ext i
    fin_cases i <;> simp [row]
  refine ⟨w/35,A,by positivity,?_,?_,fun F => ?_⟩
  · rw [← he,← Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rwa [Flag.map_slope,he]
  rw [Flag.map_slope,he,sub_add_cancel,corr_val,sub_neg_eq_add,← add_mul,
    ← mul_assoc,mul_div_cancel_right₀ _ (lp_pos v).ne']
  have heq (u v : ℝ) : 35*(Energy.RQS .D * u + v*(w/35)) =
      Energy.RQB .D * u + v*w := by
    rw [Energy.R_valQS,Energy.R_valQB]
    ring
  rw [Column.PayQS,show 35*(w/35)=w by ring,heq]
  exact hf F

private lemma quote_four {t : K} {v : FinPlace K} {d : ℝ}
    (h : Q4.Net v.resPrime (v.embedding t) d) :
    QuoteFS .D (row t) v (d * lp v - correction t v) := by
  obtain ⟨w,A,hw,hp,hb,hf⟩ := h
  have he : (fun i => v.embedding (row t i)) = row (v.embedding t) := by
    ext i
    fin_cases i <;> simp [row]
  refine ⟨w/35,A,by positivity,?_,?_,fun F => ?_⟩
  · rw [← he,← Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rwa [Flag.map_slope,he]
  rw [Flag.map_slope,he,sub_add_cancel,corr_val,sub_neg_eq_add,← add_mul,
    ← mul_assoc,mul_div_cancel_right₀ _ (lp_pos v).ne']
  have heq (u v : ℝ) : 35*(Energy.RFS .D * u + v*(w/35)) =
      Energy.RFB .D * u + v*w := by
    rw [Energy.R_valFS,Energy.R_valFB]
    ring
  rw [Column.PayFS,show 35*(w/35)=w by ring,heq]
  exact hf F

variable {ι : Type} [Fintype ι]

private lemma in_field_two [IsGalois ℚ K] {i ζ : K} {t : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (h : MarkBoundQS .D K (-0.43275 - Cover.feeQB .D))
    (hi : i^2 = ((3 : ℚ) : K)) (hζ : IsPrimitiveRoot ζ 12) (hw : ∃ w : K, Shape.hex.Root w) (h₂ : ∃ a : K, a^2 = 2)
    (hs : ∀ j, Separated i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ v : FinPlace K, Q2.Earnings v.resPrime (fun j => v.embedding (t j)) (g v.resPrime)) :
    primeSum g ≤ H - Fintype.card ι * 0.43275 := by
  have hn (j) : row (t j) 0 ≠ 0 ∧ ∀ r : ℚ, row (t j) 1 ≠ r*row (t j) 0 := by
    refine ⟨one_ne_zero,fun r => ?_⟩
    change t j ≠ (r:K)*1
    rw [mul_one]
    exact nonscalar hi (hs j) r
  have hr (j) : ReadyQS (row (t j)) := by
    refine ⟨hw,h₂,?_⟩
    intro _
    change Nonempty (Split (t j / 1))
    rw [div_one]
    exact splitting_three hi hζ (hs j)
  choose C hC he using fun j => SquareProfile.total (t j)
  have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
    total_resPrime K (hg.mul_left (fun p => log p.val))
  have hb := h.sum hn hr (hp.sub (Total.sum (s:=Finset.univ) fun j _ => hC j)) (by
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun j => quote_two (t:=t j) (hd j),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl)
  have ha' := Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)
  rw [Finset.expect_sum_comm] at ha'
  simp_rw [← he] at ha'
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha' hb
  linarith only [ha',hb]

private lemma in_field_four [IsGalois ℚ K] {w : K} {t : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (h : MarkBoundFS .D K (-0.43215 - Cover.feeFB .D))
    (hw : Shape.hex.Root w) (h₂ : ∃ a : K, a^2 = 2)
    (hs : ∀ j, Separated w (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ v : FinPlace K, Q4.Earnings v.resPrime (fun j => v.embedding (t j)) (g v.resPrime)) :
    primeSum g ≤ H - Fintype.card ι * 0.43215 := by
  have hn (j) : row (t j) 0 ≠ 0 ∧ ∀ r : ℚ, row (t j) 1 ≠ r*row (t j) 0 := by
    refine ⟨one_ne_zero,fun r => ?_⟩
    change t j ≠ (r:K)*1
    rw [mul_one]
    exact Neighbours.nonrational hw (hs j) r
  have hr (j) : ReadyFS (row (t j)) := by
    refine ⟨⟨w,hw⟩,h₂,?_⟩
    intro _
    change Nonempty (Split (t j / 1))
    rw [div_one]
    exact Neighbours.splitting hw (hs j)
  choose C hC he using fun j => SquareProfile.total (t j)
  have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
    total_resPrime K (hg.mul_left (fun p => log p.val))
  have hb := h.sum hn hr (hp.sub (Total.sum (s:=Finset.univ) fun j _ => hC j)) (by
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun j => quote_four (t:=t j) (hd j),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl)
  have ha' := Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)
  rw [Finset.expect_sum_comm] at ha'
  simp_rw [← he] at ha'
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha' hb
  linarith only [ha',hb]

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

theorem compare_two {i w : Qbar} {t : ι → Qbar} {H : ℝ} {g : Nat.Primes → ℝ}
    (hi : i^2 = -1) (hw : Shape.hex.Root w)
    (hs : ∀ j, Identifies (i*(2*w+1)) (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Q2.Earnings p (fun j => σ (t j)) (g p)) :
    primeSum g ≤ H - Fintype.card ι * 0.43275 := by
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 12
  obtain ⟨K,_,_,_,f,hf,hK⟩ := realizationQS
    (((((Set.finite_range t).insert i).insert a).insert w).insert ζ)
    (Realization.suffices_boundQS .D) (sub_pos.mpr (fee_upperQB .D))
  obtain ⟨ζ',rfl⟩ := hf (Set.mem_insert _ _)
  have hζ' : IsPrimitiveRoot ζ' 12 := hζ.of_map_of_injective f.injective
  have hf' : insert w (insert a (insert i (Set.range t))) ⊆ Set.range f := by
    intro x hx
    exact hf (Set.mem_insert_of_mem _ hx)
  obtain ⟨w',rfl⟩ := hf' (Set.mem_insert _ _)
  obtain ⟨a',rfl⟩ := hf' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨i',rfl⟩ := hf' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  choose z hz using fun j => hf' (show t j ∈ _ from .inr (.inr (.inr ⟨j,rfl⟩)))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have hi' : i'^2 = -1 := f.injective (by rw [map_pow,map_neg,map_one,hi])
  have hx : (i'*(2*w'+1))^2 = ((3:ℚ):K) := by
    rw [mul_pow,hi',Neighbours.rad hw']
    norm_num
  refine in_field_two (t:=z) (hK (totally_complex hw')) hx hζ' ⟨w',hw'⟩
    ⟨a',f.injective (by rw [map_pow,map_ofNat,ha'])⟩ ?_ hg ?_ ?_
  · exact fun j => SquareProfile.sep f (by
      rw [hz,map_mul,map_add,map_mul,map_ofNat,map_one]
      exact hs j)
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,hz] using ha τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,hz] using hl v.resPrime τ

theorem compare_four {w : Qbar} {t : ι → Qbar} {H : ℝ} {g : Nat.Primes → ℝ}
    (hw : Shape.hex.Root w)
    (hs : ∀ j, Identifies w (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Q4.Earnings p (fun j => σ (t j)) (g p)) :
    primeSum g ≤ H - Fintype.card ι * 0.43215 := by
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  obtain ⟨K,_,_,_,f,hf,hK⟩ := realizationFS
    (((Set.finite_range t).insert a).insert w)
    (Realization.suffices_boundFS .D) (sub_pos.mpr (fee_upperFB .D))
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨a',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  choose z hz using fun j => hf (show t j ∈ _ from .inr (.inr ⟨j,rfl⟩))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  refine in_field_four (t:=z) (hK (totally_complex hw')) hw'
    ⟨a',f.injective (by rw [map_pow,map_ofNat,ha'])⟩ ?_ hg ?_ ?_
  · exact fun j => SquareProfile.sep f (by rw [hz]; exact hs j)
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,hz] using ha τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,hz] using hl v.resPrime τ

end CubesFive
