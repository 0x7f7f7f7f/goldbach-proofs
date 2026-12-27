import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Localization

/- Write both fourth moments over the same quadruples. The two numerator
indices are multiplied by the two denominators from the conjugated waves. -/

open Finset MeasureTheory
noncomputable section
namespace Annulus.Random

abbrev Row := ℕ × ℕ
abbrev Quad := (Row × Row) × (Row × Row)

def rows (T : ℝ) : Finset Row := Icc 1 (N T) ×ˢ Icc 1 (N T)
def quads (T : ℝ) : Finset Quad :=
  (rows T ×ˢ rows T) ×ˢ (rows T ×ˢ rows T)

def positiveTerm (q : Quad) : ℕ := (q.1.1.2*q.1.2.2)*(q.2.1.1*q.2.2.1)
def negativeTerm (q : Quad) : ℕ := (q.1.1.1*q.1.2.1)*(q.2.1.2*q.2.2.2)
def term (q : Quad) (c : Row → ℂ) : ℂ :=
  c q.1.1 * c q.1.2 * star (c q.2.1) * star (c q.2.2)

lemma quads_card (T : ℝ) : (quads T).card = N T ^ 8 := by
  simp only [quads,rows,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  ring

lemma expand (T : ℝ) (c : Row → ℂ) :
    (‖∑ i ∈ rows T, c i‖ : ℂ)^4 = ∑ q ∈ quads T, term q c := by
  let z := ∑ i ∈ rows T, c i
  calc
    _ = z*z*star z*star z := by
      rw [show z*z*star z*star z = (z*star z)^2 by ring]
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      change (‖z‖ : ℂ)^4 = _
      ring
    _ = _ := by
      rw [show z*z*star z*star z = (z*z) * (star z*star z) by ring]
      simp only [z,quads,term,sum_product,star_sum,← mul_assoc]
      simp only [← mul_sum,← sum_mul]

def rowPhase (t : ℝ) (i : Row) : ℂ := e (t * (Real.log i.2 - Real.log i.1))
def qPhase (q : Quad) (t : ℝ) : ℂ :=
  e (t * (Real.log (positiveTerm q) - Real.log (negativeTerm q)))

def rowChip {T : ℝ} (draw : Toss T) (i : Row) : ℂ :=
  star (chip draw i.1) * chip draw i.2

variable {T : ℝ} {q : Quad}

lemma qbox (hq : q ∈ quads T) :
    InBox T 4 (positiveTerm q) ∧ InBox T 4 (negativeTerm q) := by
  simp only [quads,rows,mem_product] at hq
  rcases hq with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨⟨he,hf⟩,⟨hg,hh⟩⟩⟩
  exact ⟨((InBox.one hb).mul (InBox.one hd)).mul ((InBox.one he).mul (InBox.one hg)),
    ((InBox.one ha).mul (InBox.one hc)).mul ((InBox.one hf).mul (InBox.one hh))⟩

lemma qsize (hq : q ∈ quads T) :
    positiveTerm q ≤ N T ^ 4 ∧ negativeTerm q ≤ N T ^ 4 := by
  simp only [quads,rows,mem_product,mem_Icc] at hq
  rcases hq with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨⟨he,hf⟩,⟨hg,hh⟩⟩⟩
  rw [show N T ^ 4 = (N T*N T)*(N T*N T) by ring]
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul hb.2 hd.2) (Nat.mul_le_mul he.2 hg.2),
    Nat.mul_le_mul (Nat.mul_le_mul ha.2 hc.2) (Nat.mul_le_mul hf.2 hh.2)⟩

lemma term_mul (q : Quad) (c g : Row → ℂ) :
    term q (fun i => c i * g i) = term q c * term q g := by
  simp only [term,star_mul']
  ring

lemma term_phase (hq : q ∈ quads T) (t : ℝ) : term q (rowPhase t) = qPhase q t := by
  simp only [quads,rows,mem_product,mem_Icc] at hq
  rcases hq with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨⟨he,hf⟩,⟨hg,hh⟩⟩⟩
  simp only [term,rowPhase,← e_neg,← e_add,qPhase,positiveTerm,negativeTerm,Nat.cast_mul]
  congr 1
  have h₁ := ha.1
  have h₂ := hb.1
  have h₃ := hc.1
  have h₄ := hd.1
  have h₅ := he.1
  have h₆ := hf.1
  have h₇ := hg.1
  have h₈ := hh.1
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  ring

lemma term_chip (hq : q ∈ quads T) (draw : Toss T) :
    term q (rowChip draw) = chip draw (positiveTerm q) * star (chip draw (negativeTerm q)) := by
  simp only [quads,rows,mem_product,mem_Icc] at hq
  rcases hq with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨⟨he,hf⟩,⟨hg,hh⟩⟩⟩
  have h₁ := ha.1
  have h₂ := hb.1
  have h₃ := hc.1
  have h₄ := hd.1
  have h₅ := he.1
  have h₆ := hf.1
  have h₇ := hg.1
  have h₈ := hh.1
  unfold positiveTerm negativeTerm
  repeat rw [chip_mul draw (by positivity) (by positivity)]
  simp only [term,rowChip,star_mul',star_star]
  ring

def coeff (f W : ℝ → ℝ) (h T a : ℝ) (i : Row) :=
  (weight f W h T a i.1 i.2 : ℂ)

lemma expand_time (f W : ℝ → ℝ) (h T a t : ℝ) :
    (‖shortWave f W h T t a‖ : ℂ)^4 =
      ∑ q ∈ quads T, term q (coeff f W h T a) * qPhase q t := by
  have he : shortWave f W h T t a =
      ∑ i ∈ rows T, coeff f W h T a i * rowPhase t i := by rw [rows,sum_product]; rfl
  rw [he,expand]
  exact sum_congr rfl fun q hq => by rw [term_mul,term_phase hq]

lemma expand_model (f W : ℝ → ℝ) (h T a : ℝ) :
    avg T (fun draw => (‖sample f W h T a draw‖ : ℂ)^4) =
      ∑ q ∈ quads T, term q (coeff f W h T a) *
        (if positiveTerm q = negativeTerm q then 1 else 0) := by
  have he (draw : Toss T) : sample f W h T a draw =
      ∑ i ∈ rows T, coeff f W h T a i * rowChip draw i := by rw [rows,sum_product]; rfl
  simp_rw [he,expand,term_mul]
  rw [avg_sum T (quads T) (fun q draw => term q (coeff f W h T a) * term q (rowChip draw))]
  refine sum_congr rfl fun q hq => ?_
  rw [avg_smul T _ (fun draw => term q (rowChip draw))]
  simp_rw [term_chip hq]
  exact congrArg (_ * ·) (avg_orthogonal (qbox hq).1 (qbox hq).2)

end Annulus.Random
