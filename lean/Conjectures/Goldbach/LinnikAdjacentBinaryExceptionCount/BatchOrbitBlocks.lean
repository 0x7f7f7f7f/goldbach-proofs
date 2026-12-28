import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitLines
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkBlocks
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitStageScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchFrontInput

section FileOrbitBlocks

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage


variable {t : Stage} {u : Rig} {g : Rule} {i : TripleKey}
  {X A ρ Z Y B ε J : ℝ} {k : ℕ} {q : Duo} {a b : ℕ} {z : ℂ}

def blockBill (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (q : Duo) (a b : ℕ) :=
  (∑ c ∈ (q.2/b).divisors, t.runBill u g i Y J j q a b c) +
    ∑ c ∈ (tier q a b).divisors, t.restBill u g i Y J j q a b c

def blockInput (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (J : ℝ)
    (q : Duo) (a b : ℕ) :=
  (∑ c ∈ (q.2/b).divisors, t.runInput u g i J q b c) +
    ∑ c ∈ (tier q a b).divisors, t.restInput u g i J q a b c

lemma block_form {ι : Type*} {T : Finset ι} {w : ℕ → ℝ} {f : Signal} {v : ι → Signal}
    {C : ι → ℝ} {D : ℝ} (hd : 0 ≤ D) (hf : Seed f) (hv : ∀ j ∈ T, Seed (v j))
    (hc : ∀ j ∈ T, D * |form w f (v j)| ≤ C j) :
    D * |form w f (∑ j ∈ T, v j)| ≤ ∑ j ∈ T, C j := by
  rw [form_swap hf (seed_sum T hv),form_seed_sum _ _ _ hv hf]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hd).trans
  rw [mul_sum]
  exact sum_le_sum fun j hj => by rw [form_swap (hv j hj) hf];exact hc j hj

lemma Lines.block_piece (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Aligned q a b)
    (hZ : ‖z‖ ≤ t.factor) (hj : J ∈ t.blocks) :
    Seed (z • t.blockInput u g i J q a b) ∧
    rel (tier q a b) (a*b) * |form (component 1 (tier q a b)) (t.head g i q)
        (z • t.blockInput u g i J q a b)| ≤
      t.blockBill u g i Y J 1 q a b + t.blockBill u g i Y J (-1) q a b := by
  have hr := block_range l.ht hj
  have hf := (l.woven _ p.mem).compact
  have hs (c : ℕ) (hc : c ∈ (q.2/b).divisors) : t.Slice q a b c :=
    ⟨p,Nat.dvd_of_mem_divisors hc⟩
  have h₁ (c : ℕ) (hc : c ∈ (q.2/b).divisors) : Seed (z • t.runInput u g i J q b c) :=
    (((hs c hc).access l.ht l.r l.hz hr).good.entry_seed hf _).smul z
  have h₂ (c : ℕ) (hc : c ∈ (tier q a b).divisors) : Seed (z • t.restInput u g i J q a b c) :=
    ((p.idle_access l.ht l.r (Nat.dvd_of_mem_divisors hc) hr).good.entry_seed hf _).smul z
  have h₃ := seed_sum _ h₁
  have h₄ := seed_sum _ h₂
  simp only [blockInput,smul_add,smul_sum]
  refine ⟨h₃.add h₄,?_⟩
  rw [form_add_right h₃ h₄ (l.seed q)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) ((rel_ratio _).nn _)).trans
  rw [mul_add,blockBill,blockBill,add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  exact add_le_add
    (block_form ((rel_ratio _).nn _) (l.seed q) h₁
      (fun c hc => l.run_input (hs c hc) hr hZ))
    (block_form ((rel_ratio _).nn _) (l.seed q) h₂
      (fun _ hc => l.rest_input p (Nat.dvd_of_mem_divisors hc) hr hZ))

theorem Lines.beam_bound (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Aligned q a b)
    (hZ : ‖z‖ ≤ t.factor) :
    rel (tier q a b) (a*b) * |form (component 1 (tier q a b)) (t.head g i q)
      (z • t.beamSum g i q u.W)| ≤
    ∑ J ∈ t.blocks, (t.blockBill u g i Y J 1 q a b + t.blockBill u g i Y J (-1) q a b) := by
  have he : t.beamSum g i q u.W = ∑ J ∈ t.blocks, t.blockInput u g i J q a b :=
    beamSum_group l.ht l.hw p l.r.early l.hz (l.woven _ p.mem).compact
  rw [he,smul_sum]
  exact block_form ((rel_ratio _).nn _) (l.seed q)
    (fun _ hJ => (l.block_piece p hZ hJ).1) (fun _ hJ => (l.block_piece p hZ hJ).2)

end Stage

end
end AdjacentPair.Projective

end FileOrbitBlocks

section FileOrbitBlockBudget

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

def dual (t : Stage) (ρ : ℝ) :=
  t.Q * Real.sqrt t.N * (Real.sqrt (t.energy*t.mainWeight) +
    t.mass * Real.sqrt (t.crossWeight ρ))

def original (t : Stage) := t.mass * (t.U+t.U*t.B)

def allSides (t : Stage) (H : Duo → ℕ → ℕ → ℝ) :=
  ∑ q ∈ t.pairs, ∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a, H q a b

def blockPrice (Y : ℝ) := 8*Y^4*(1+quietFee Y) + pairPrice Y

lemma fee_blockPrice : Fee blockPrice :=
  (((fee_const (show (1:ℝ) ≤ 8 by norm_num)).mul (fee_id.pow 4)).mul
    ((fee_const le_rfl).add fee_quiet)).add fee_pairPrice

lemma original_nonneg (ht : t.Valid X A ρ Z k) : 0 ≤ t.original := by
  have hu := ht.up
  have hb := ht.bp
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  unfold original
  positivity

lemma dual_nonneg (ht : t.Valid X A ρ Z k) : 0 ≤ t.dual ρ := by
  have hq := ht.qp
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  unfold dual
  positivity

lemma budget_nn (ht : t.Valid X A ρ Z k) : 0 ≤ t.budget ρ := add_nonneg
  (original_nonneg ht) (dual_nonneg ht)

lemma original_budget (ht : t.Valid X A ρ Z k) : t.original ≤ t.budget ρ :=
  le_add_of_nonneg_right (dual_nonneg ht)

lemma dual_budget (ht : t.Valid X A ρ Z k) : t.dual ρ ≤ t.budget ρ :=
  le_add_of_nonneg_left (original_nonneg ht)

lemma Valid.main (ht : t.Valid X A ρ Z k) :
    t.frontBase false*t.due ρ false ≤ t.energy*t.mainWeight := by
  have hq := ht.qp
  have hy := ht.yp
  have he := t.energy_nn
  have hj := ht.jp
  change t.energy*(1+t.Y/t.Q^2)*(1+t.overhang) ≤ _
  rw [mainWeight,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [show 0 ≤ (t.E:ℝ)/t.J by positivity]

lemma Valid.cross (ht : t.Valid X A ρ Z k) :
    Real.sqrt (t.frontBase true*t.due ρ true) = t.mass*Real.sqrt (t.crossWeight ρ) := by
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  rw [show t.frontBase true*t.due ρ true = t.mass^2*t.crossWeight ρ by
    change (t.mass^2 * Real.sqrt t.Y/t.Q)*t.spreadCost ρ = _
    unfold spreadCost crossWeight
    ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm]

lemma Lines.paired_total (l : Lines t u g i X A ρ Z Y B ε k) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hj' : |j| = 1) :
    t.blockSum (t.payRun u g i Y J j) (t.payRest u g i Y J j) ≤ pairPrice Y * t.dual ρ := by
  have h := l.paired_bound hj hj' false
  have k' := l.paired_bound hj hj' true
  rw [l.ht.cross] at k'
  have hp := fee_pairPrice.one l.r.toll
  have hq := l.ht.qp
  have he := blockSum_add t (t.pairedRun u g i Y J j false) (t.pairedRun u g i Y J j true)
    (t.pairedRest u g i Y J j false) (t.pairedRest u g i Y J j true)
  change t.blockSum (t.payRun u g i Y J j) (t.payRest u g i Y J j) =
    t.paired u g i Y J j false + t.paired u g i Y J j true at he
  rw [he]
  apply (add_le_add h k').trans
  rw [← mul_add,dual,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt l.ht.main) le_rfl)
    (by positivity)


lemma Lines.allowance_sum (l : Lines t u g i X A ρ Z Y B ε k) :
    2*Y^4 * (∑ _q ∈ t.pairs, t.allowance Y) ≤ 8*Y^4*(1+quietFee Y)*t.original := by
  have hp := l.ht.qp
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right l.ht.pair_count (l.ht.allowance l.r))
    (by positivity : 0 ≤ 2*Y^4)).trans
  exact le_of_eq (by unfold allowance original;field_simp;ring)

lemma Lines.sides_bound (l : Lines t u g i X A ρ Z Y B ε k) {P R : Duo → ℕ → ℕ → ℝ}
    (h : ∀ q a b, t.Aligned q a b → P q a b ≤ R q a b) :
    t.allSides P ≤ t.allSides R := by
  refine sum_le_sum fun q hq => sum_le_sum fun a ha => sum_le_sum fun b hb => h _ _ _ ?_
  exact ⟨hq,Nat.dvd_of_mem_divisors ha,Nat.dvd_of_mem_divisors (mem_filter.mp hb).1,
    (mem_filter.mp hb).2⟩

lemma Lines.block_bound (l : Lines t u g i X A ρ Z Y B ε k) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hj' : |j| = 1) :
    t.allSides (t.blockBill u g i Y J j) ≤ blockPrice Y * t.budget ρ := by
  let P := t.payRun u g i Y J j
  let R := t.payRest u g i Y J j
  let A₁ : OnRun := fun _ _ _ _ _ => t.allowance Y
  let A₂ : OnRest := fun _ _ _ _ => t.allowance Y
  have ha := l.ht.allowance l.r
  have h₁ := (l.repeat_bound (fun _ => t.allowance Y) (fun _ _ => ha)).trans l.allowance_sum
  have h₂ := l.paired_total hj hj'
  have h₃ : t.allSides (t.blockBill u g i Y J j) ≤
      t.blockSum (fun q a b c h => A₁ q a b c h + P q a b c h)
        (fun q a b c => A₂ q a b c + R q a b c) := by
    unfold allSides blockSum
    refine sum_le_sum fun q hq => sum_le_sum fun a ha' => sum_le_sum fun b hb => ?_
    have p : t.Aligned q a b := ⟨hq,Nat.dvd_of_mem_divisors ha',
      Nat.dvd_of_mem_divisors (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
    apply add_le_add _ le_rfl
    apply sum_le_sum
    intro c hc
    have v : t.Slice q a b c := ⟨p,Nat.dvd_of_mem_divisors hc⟩
    rw [sum_add_distrib,runBill]
    apply add_le_add _ le_rfl
    have he := Nat.mem_divisors_self _ (v.dp l.ht).ne'
    exact single_le_sum (f := fun _ => t.allowance Y) (fun _ _ => ha) he
  apply h₃.trans
  rw [blockSum_add,blockPrice,add_mul]
  have hp := fee_pairPrice.one l.r.toll
  have he := fee_quiet.one l.r.toll
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (original_budget l.ht) (by positivity)))
    (h₂.trans (mul_le_mul_of_nonneg_left (dual_budget l.ht) (by positivity)))

end Stage

end
end AdjacentPair.Projective

end FileOrbitBlockBudget

section FileOrbitTranspose

/-! Reversing the pair of moduli and orienting the two complementary divisors.
Both row coordinates change sign when swapped. Thus the determinant, including
its sign, and the argument of the rear signal are unchanged. -/

namespace AdjacentPair.Projective.Stage

open Finset Filter Long
open scoped Classical
noncomputable section

variable {t : Stage} {X A B ρ Z ε C : ℝ} {k : ℕ} {g : Rule} {b : TripleKey} {q : Duo}

def transpose (t : Stage) : Stage :=
  { t with
    E₁ := t.E₂
    E₂ := t.E₁
    pairs := t.pairs.image Prod.swap
    w₁ := fun q x => t.w₂ q.swap (-x)
    w₂ := fun q x => t.w₁ q.swap (-x)
    ψ := fun q => t.ψ q.swap }

lemma transpose_E (t : Stage) : t.transpose.E = t.E := Nat.mul_comm _ _
lemma transpose_d₀ (t : Stage) : t.transpose.d₀ = t.d₀ := by
  rw [d₀,transpose_E] <;> rfl
lemma transpose_Q (t : Stage) : t.transpose.Q = t.Q := by
  rw [Q,transpose_E] <;> rfl
lemma transpose_wide (t : Stage) : t.transpose.wide ↔ t.wide := and_comm
lemma transpose_budget (t : Stage) (ρ : ℝ) : t.transpose.budget ρ = t.budget ρ := by
  simp only [budget,mainWeight,crossWeight,overhang,transpose_E,transpose_Q] <;> rfl

lemma transpose_mem (t : Stage) (q : Duo) : q.swap ∈ t.transpose.pairs ↔ q ∈ t.pairs := by
  change q.swap ∈ t.pairs.image Prod.swap ↔ _
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    have he' : v = q := congrArg Prod.swap he
    exact he' ▸ hv
  · exact fun h => mem_image.mpr ⟨q,h,rfl⟩

lemma transpose_cut {f : ℝ → ℂ} (h : Cut k A f) : Cut k A (fun x => f (-x)) := by
  constructor
  · intro x
    have hu : ContDiff ℝ k (fun y : ℝ => -y) := contDiff_id.neg
    refine ⟨(h.jet (-x)).smooth.comp hu,?_⟩
    intro j hj
    rw [iteratedDeriv_comp_neg,norm_smul]
    simpa [norm_pow] using (h.jet (-x)).bound j hj
  · intro x hx
    exact h.off (-x) (by simpa using hx)

lemma GoodPair.transpose (h : GoodPair t ρ Z q) : GoodPair t.transpose ρ Z q.swap := by
  have he : q.swap.1*q.swap.2 = q.1*q.2 := Nat.mul_comm _ _
  refine ⟨h.right,h.left,?_,?_,?_⟩
  · rw [he]
    exact h.square
  · rw [he,transpose_d₀]
    exact h.unit
  · rw [he]
    exact h.rough

lemma Valid.transpose (h : Valid t X A ρ Z k) : Valid t.transpose X A ρ Z k := by
  refine ⟨h.P,h.V,h.J,h.M,h.d,h.e,?_,h.B,h.freq,h.row,?_,?_⟩
  · rw [transpose_E]
    exact h.E
  · intro v hv
    change v ∈ t.pairs.image Prod.swap at hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact (h.pair q hq).transpose
  · intro v hv
    change v ∈ t.pairs.image Prod.swap at hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.smooth q hq
    exact ⟨transpose_cut h₂,transpose_cut h₁,h₃,h₄⟩

lemma transpose_head (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) :
    t.transpose.head g b q.swap = t.head g b q := by
  have he : q.swap.1*q.swap.2 = q.1*q.2 := Nat.mul_comm _ _
  unfold head headSet terms
  rw [he] <;> rfl

def flipRow (p : ℤ × ℤ) : ℤ × ℤ := (-p.2,-p.1)

lemma flipRow_flipRow (p : ℤ × ℤ) : flipRow (flipRow p) = p := by simp [flipRow]

lemma flipRow_det (q : Duo) (p : ℤ × ℤ) :
    det q.swap.1 q.swap.2 (flipRow p).1 (flipRow p).2 = det q.1 q.2 p.1 p.2 := by
  change (-p.2)*(q.1:ℤ)-(-p.1)*(q.2:ℤ) = p.1*(q.2:ℤ)-p.2*(q.1:ℤ)
  ring

private lemma neg_band {R : ℝ} {x : ℤ} : -x ∈ band R ↔ x ∈ band R := by
  rw [band,mem_Icc,mem_Icc]
  omega

lemma flipRow_mem (t : Stage) (q : Duo) (p : ℤ × ℤ) :
    flipRow p ∈ t.transpose.rowsAt q.swap ↔ p ∈ t.rowsAt q := by
  rw [rowsAt_spec,rowsAt_spec,flipRow_det,transpose_wide,transpose_d₀]
  change (-p.2 ∈ band (2*t.T₂) ∧ -p.1 ∈ band (2*t.T₁) ∧ _) ↔ _
  rw [neg_band,neg_band]
  exact and_left_comm

lemma transpose_index (t : Stage) (q : Duo) (p : ℤ × ℤ) :
    t.transpose.index q.swap (flipRow p).1 (flipRow p).2 = t.index q p.1 p.2 := by
  rw [index,flipRow_det,transpose_d₀] <;> rfl

lemma transpose_atWeight (t : Stage) (q : Duo) (p : ℤ × ℤ) :
    t.transpose.atWeight q.swap (flipRow p).1 (flipRow p).2 = t.atWeight q p.1 p.2 := by
  change t.w₂ q (-(((-p.2:ℤ):ℝ)/t.T₂)) * t.w₁ q (-(((-p.1:ℤ):ℝ)/t.T₁)) = _
  simp only [Int.cast_neg,neg_div,neg_neg,atWeight]
  exact mul_comm _ _

lemma transpose_rearAt (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (p : ℤ × ℤ) :
    t.transpose.rearAt g b q.swap m (flipRow p).1 (flipRow p).2 =
      t.rearAt g b q m p.1 p.2 := by
  unfold rearAt
  rw [transpose_atWeight,transpose_index] <;> rfl

lemma transpose_rear (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) :
    t.transpose.rear g b q.swap = t.rear g b q := by
  unfold rear
  symm
  refine sum_congr rfl fun m _ => ?_
  refine sum_bij (fun p _ => flipRow p) (fun p hp => (flipRow_mem t q p).mpr hp)
    ?_ ?_ (fun p _ => (transpose_rearAt t g b q m p).symm)
  · intro p _ u _ he
    simpa only [flipRow_flipRow] using congrArg flipRow he
  · intro p hp
    exact ⟨flipRow p,(flipRow_mem t q _).mp (by rwa [flipRow_flipRow]),flipRow_flipRow p⟩

/- The two coordinates of a are the parts discarded from the level. -/
def retained (q a : Duo) := (q.1/a.1)*(q.2/a.2)

private lemma retained_eq {a : Duo} (ha : a ∈ q.1.divisors ×ˢ q.2.divisors) :
    retained q a * (a.1*a.2) = q.1*q.2 := by
  obtain ⟨hl,hr⟩ := mem_product.mp ha
  rw [retained,mul_mul_mul_comm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hl),
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr)]

private lemma retained_div (hn : q.1*q.2 ≠ 0) {a : Duo}
    (ha : a ∈ q.1.divisors ×ˢ q.2.divisors) :
    (q.1*q.2)/(retained q a) = a.1*a.2 := by
  have he := retained_eq ha
  have hp : 0 < retained q a := Nat.pos_of_ne_zero
    (fun h => hn (by rw [← he,h,zero_mul]))
  rw [← he,Nat.mul_div_cancel_left _ hp]

private lemma first_dvd (hc : q.1.Coprime q.2) {a a' : Duo}
    (ha : a ∈ q.1.divisors ×ˢ q.2.divisors) (ha' : a' ∈ q.1.divisors ×ˢ q.2.divisors)
    (he : a.1*a.2 = a'.1*a'.2) : a.1 ∣ a'.1 := by
  have hl := Nat.dvd_of_mem_divisors (mem_product.mp ha).1
  have hr := Nat.dvd_of_mem_divisors (mem_product.mp ha').2
  exact ((hc.of_dvd_left hl).of_dvd_right hr).dvd_of_dvd_mul_right
    (by rw [← he]; exact dvd_mul_right _ _)

lemma split_level_sum (hn : q.1*q.2 ≠ 0) (hc : q.1.Coprime q.2) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ (q.1*q.2).divisors, F k (q.1*q.2/k)) =
       ∑ a₁ ∈ q.1.divisors, ∑ a₂ ∈ q.2.divisors,
         F ((q.1/a₁)*(q.2/a₂)) (a₁*a₂) := by
  have hl : q.1 ≠ 0 := fun h => hn (by rw [h,zero_mul])
  have hr : q.2 ≠ 0 := fun h => hn (by rw [h,mul_zero])
  symm
  calc
    _ = ∑ a ∈ q.1.divisors ×ˢ q.2.divisors, F (retained q a) (a.1*a.2) := by
      rw [sum_product] <;> rfl
    _ = _ := by
      refine sum_bij (fun a _ => retained q a) ?_ ?_ ?_ ?_
      · intro a ha
        exact Nat.mem_divisors.mpr ⟨⟨a.1*a.2,(retained_eq ha).symm⟩,hn⟩
      · intro a ha a' ha' he
        have hh : a.1*a.2 = a'.1*a'.2 := by
          rw [← retained_div hn ha,← retained_div hn ha',he]
        have e₁ := Nat.dvd_antisymm (first_dvd hc ha ha' hh) (first_dvd hc ha' ha hh.symm)
        have hp := Nat.pos_of_dvd_of_pos
          (Nat.dvd_of_mem_divisors (mem_product.mp ha).1) (Nat.pos_of_ne_zero hl)
        rw [← e₁] at hh
        exact Prod.ext e₁ (Nat.eq_of_mul_eq_mul_left hp hh)
      · intro k hk
        have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hk)
        have hd : q.1*q.2/k ∣ q.1*q.2 := ⟨k,he.symm⟩
        obtain ⟨a₁,a₂,h₁,h₂,ha⟩ := exists_dvd_and_dvd_of_dvd_mul hd
        have hm : (a₁,a₂) ∈ q.1.divisors ×ˢ q.2.divisors :=
          mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,hl⟩,Nat.mem_divisors.mpr ⟨h₂,hr⟩⟩
        have hn' : a₁*a₂ ≠ 0 := by
          intro h
          exact hn (by rw [← he,ha,h,zero_mul])
        refine ⟨(a₁,a₂),hm,mul_right_cancel₀ hn' ?_⟩
        exact (retained_eq hm).trans (by rw [← ha,mul_comm k]; exact he.symm)
      · intro a ha
        rw [retained_div hn ha]

lemma form_split {f v : Signal} (hn : q.1*q.2 ≠ 0) (hc : q.1.Coprime q.2)
    (hf : Seed f) (hv : Seed v) :
    form (tag (q.1*q.2)) f v =
      ∑ a₁ ∈ q.1.divisors, ∑ a₂ ∈ q.2.divisors,
        rel ((q.1/a₁)*(q.2/a₂)) (a₁*a₂) *
          form (component 1 ((q.1/a₁)*(q.2/a₂))) f v := by
  have hh := form_reconstruct (D := 1) hn hf hv
  simp only [one_mul] at hh
  exact hh.trans (split_level_sum hn hc (fun k a => rel k a * form (component 1 k) f v))

def pointPhase (z : ℂ) := z / (‖z‖:ℂ)

lemma pointPhase_bound (z : ℂ) : ‖pointPhase z‖ ≤ 1 := by
  rw [pointPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  exact (div_self (norm_ne_zero_iff.mpr h)).le

lemma pointPhase_exact (z : ℂ) : star (pointPhase z) * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hz : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [pointPhase,Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
    mul_comm _ z,Complex.mul_conj,div_eq_iff hz,← Complex.ofReal_mul,← sq,Complex.sq_norm]

lemma pair_phase {f v : Signal} (hf : Seed f) (hv : Seed v) (S : ℕ) :
    ‖pairing S f v‖ = form (tag S) f (pointPhase (pairing S f v) • v) := by
  rw [form_eq_re S hf (hv.smul _)]
  have he := pairing_scale S (1:ℂ) (pointPhase (pairing S f v)) f v
  rw [one_smul,one_mul,pointPhase_exact] at he
  rw [he,Complex.ofReal_re]

def side (t : Stage) (g : Rule) (b : TripleKey) (ζ : Duo → ℂ) (q : Duo) (a₁ a₂ : ℕ) :=
  rel ((q.1/a₁)*(q.2/a₂)) (a₁*a₂) *
    |form (component 1 ((q.1/a₁)*(q.2/a₂))) (t.head g b q) (ζ q • t.rear g b q)|

def forward (t : Stage) (g : Rule) (b : TripleKey) (ζ : Duo → ℂ) :=
  ∑ q ∈ t.pairs, ∑ a₁ ∈ q.1.divisors, ∑ a₂ ∈ q.2.divisors with a₂ ≤ a₁,
    t.side g b ζ q a₁ a₂

lemma side_nn (t : Stage) (g : Rule) (b : TripleKey) (ζ : Duo → ℂ) (q : Duo) (a₁ a₂ : ℕ) :
    0 ≤ t.side g b ζ q a₁ a₂ :=
  mul_nonneg ((rel_ratio _).nn _) (abs_nonneg _)

lemma transpose_side (t : Stage) (g : Rule) (b : TripleKey) (ζ : Duo → ℂ)
    (q : Duo) (a₁ a₂ : ℕ) :
    t.transpose.side g b (fun v => ζ v.swap) q.swap a₂ a₁ = t.side g b ζ q a₁ a₂ := by
  unfold side
  rw [transpose_head,transpose_rear,Nat.mul_comm (q.swap.1/a₂) (q.swap.2/a₁),
    Nat.mul_comm a₂ a₁] <;> rfl

lemma transpose_forward (t : Stage) (g : Rule) (b : TripleKey) (ζ : Duo → ℂ) :
    t.transpose.forward g b (fun q => ζ q.swap) =
      ∑ q ∈ t.pairs, ∑ a₁ ∈ q.1.divisors, ∑ a₂ ∈ q.2.divisors,
        if a₁ ≤ a₂ then t.side g b ζ q a₁ a₂ else 0 := by
  have hinj : Set.InjOn Prod.swap (t.pairs : Set Duo) := by
    intro q _ v _ he
    exact congrArg Prod.swap he
  rw [forward,show t.transpose.pairs = t.pairs.image Prod.swap from rfl,sum_image hinj]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [sum_filter,transpose_side]
  rw [sum_comm] <;> rfl

lemma bound_forward (t : Stage) (g : Rule) (b : TripleKey) (ζ : Duo → ℂ) :
    (∑ q ∈ t.pairs, ∑ a₁ ∈ q.1.divisors, ∑ a₂ ∈ q.2.divisors,
      t.side g b ζ q a₁ a₂) ≤
        t.forward g b ζ + t.transpose.forward g b (fun q => ζ q.swap) := by
  rw [transpose_forward,forward,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun a₁ _ => ?_
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun a₂ _ => ?_
  have hn := side_nn t g b ζ q a₁ a₂
  rcases le_total a₂ a₁ with h | h
  · rw [if_pos h]
    exact le_add_of_nonneg_right (by split <;> first | exact hn | exact le_rfl)
  · rw [if_pos h]
    exact le_add_of_nonneg_left (by split <;> first | exact hn | exact le_rfl)

lemma pair_side (ht : Valid t X A ρ Z k) (h : KernelRule g A B ε k)
    (hi : b ∈ g.triples) (ζ : Duo → ℂ) (hq : q ∈ t.pairs) :
    form (tag (q.1*q.2)) (t.head g b q) (ζ q • t.rear g b q) ≤
      ∑ a₁ ∈ q.1.divisors, ∑ a₂ ∈ q.2.divisors, t.side g b ζ q a₁ a₂ := by
  have hp := ht.pair q hq
  have hf : Seed (t.head g b q) := (head_packet ht h hi q).seed
  have hv := (rear_seed ht ht.sp h hi hq).smul (ζ q)
  rw [form_split hp.square.ne_zero hp.coprime hf hv]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (le_abs_self _) ((rel_ratio _).nn _)

theorem pair_forward (ht : Valid t X A ρ Z k) (h : KernelRule g A B ε k)
    (hi : b ∈ g.triples) :
    ∃ ζ : Duo → ℂ, (∀ q, ‖ζ q‖ ≤ 1) ∧
      (∑ q ∈ t.pairs, ‖pairing (q.1*q.2) (t.head g b q) (t.rear g b q)‖) ≤
        t.forward g b ζ + t.transpose.forward g b (fun q => ζ q.swap) := by
  let ζ := fun q : Duo => pointPhase (pairing (q.1*q.2) (t.head g b q) (t.rear g b q))
  refine ⟨ζ,fun _ => pointPhase_bound _,le_trans ?_ (bound_forward t g b ζ)⟩
  refine sum_le_sum fun q hq => ?_
  have hf : Seed (t.head g b q) := (head_packet ht h hi q).seed
  rw [pair_phase hf (rear_seed ht ht.sp h hi hq)]
  exact pair_side ht h hi ζ hq

theorem pair_reduce (ht : Valid t X A ρ Z k) (hw : t.wide) (h : KernelRule g A B ε k)
    (hi : b ∈ g.triples)
    (hz : ∀ s : Stage, s.Valid X A ρ Z k → s.wide → ∀ ζ : Duo → ℂ,
      (∀ q, ‖ζ q‖ ≤ 1) → s.forward g b ζ ≤ C*s.budget ρ) :
    (∑ q ∈ t.pairs, ‖pairing (q.1*q.2) (t.head g b q) (t.rear g b q)‖) ≤
      2*C*t.budget ρ := by
  obtain ⟨ζ,hζ,ha⟩ := pair_forward ht h hi
  have h₁ := hz t ht hw ζ hζ
  have h₂ := hz t.transpose ht.transpose ((transpose_wide t).mpr hw)
    (fun q => ζ q.swap) (fun q => hζ q.swap)
  rw [transpose_budget] at h₂
  exact ha.trans ((add_le_add h₁ h₂).trans_eq (by ring))

end
end AdjacentPair.Projective.Stage

end FileOrbitTranspose
