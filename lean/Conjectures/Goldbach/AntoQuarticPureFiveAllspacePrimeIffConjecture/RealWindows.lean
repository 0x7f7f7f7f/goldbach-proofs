import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TransferGrid
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MetricFacts
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BandMiddle
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WordLengths
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! An input with a missing residue has zero projection on that
coordinate. Its diagonal energy is the window packet energy. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
variable {P H Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P]

lemma shiftPhase_write (π : ∀ p, Γ →+ F p) (β : AddChar Γ ℂ) (x w : Γ)
    (p : P) (y : SieveRow F) (χ : AddChar (F p) ℂ) :
    shiftPhase F π β x w (rowWrite F p y χ) =
      χ (π p (x+w)) * shiftPhase F π β x w (rowWrite F p y 0) := by
  rw [shiftPhase,shiftPhase,rowWrite,rowWrite,rowShift_change]
  simp only [map_add,AddChar.add_apply,AddChar.map_add_eq_mul,AddChar.compAddMonoidHom_apply]
  ring

variable [∀ p, Fintype (F p)] {N : ℕ} (q : ∀ p, Grid N →+ F p)
  (W : Finset Quad) (f : Quad → Quad → H → ℂ)

def actual (x : Quad) (t : Grid N) (β : Freq N) (y : SieveRow F) : H → ℂ :=
  rowShift F q y t • packet W f x (β+rowShift F q y)

omit [∀ p, Fintype (F p)] in
lemma actual_apply (x : Quad) (t : Grid N) (β : Freq N) (y : SieveRow F) :
    actual F q W f x t β y =
      ∑ w ∈ W, shiftPhase F q β t (reduce N w) y • f x w := by
  simp only [actual,packet,smul_sum,smul_smul,shiftPhase]

lemma actual_mean (x : Quad) (t : Grid N) (β : Freq N)
    (hz : ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (t + reduce N w) ≠ 0)
    (p : P) (y : SieveRow F) :
    mean F p (actual F q W f x t β) y = 0 := by
  rw [mean]
  simp_rw [actual_apply]
  rw [expect_sum_comm]
  refine sum_eq_zero fun w hw => ?_
  by_cases hf : f x w = 0
  · simp [hf]
  conv_lhs =>
    arg 2
    ext χ
    rw [shiftPhase_write,mul_smul]
  funext i
  simp only [expect_apply,Pi.smul_apply,smul_eq_mul,← expect_mul,
    AddChar.expect_apply_eq_ite,ite_eq_right (hz w hw hf p),zero_mul,Pi.zero_apply]

variable [Fintype H] [DecidableEq H]

omit [∀ p, Fintype (F p)] in
lemma actual_atoms (x : Quad) (t : Grid N) (β : Freq N) :
    actual F q W f x t β =
      ∑ v ∈ W ×ˢ (univ : Finset H), f x v.1 v.2 • atom F q β t (reduce N v.1) v.2 := by
  funext y i
  rw [actual_apply,sum_product]
  simp only [atom,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,
    mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq H] in
lemma packet_coeff (x : Quad) (hf : ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1) :
    (∑ v ∈ W ×ˢ (univ : Finset H), ‖f x v.1 v.2‖^2) ≤ (W.card:ℝ) := by
  rw [sum_product]
  exact (sum_le_sum hf).trans_eq (by simp)

omit [DecidableEq H] in
lemma phase_quad (A : Matrix H H ℂ) (u : H → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    star (z • u) ⬝ᵥ (A *ᵥ (z • u)) = star u ⬝ᵥ (A *ᵥ u) := by
  rw [star_smul,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_smul,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

def packetEnergy (T : Small.Symbol (Grid N) H) (r : ℝ) (x : Quad) (β : Freq N) :=
  vecSq (packet W f x β) - r * (star (packet W f x β) ⬝ᵥ (T β *ᵥ packet W f x β)).re

variable [NeZero N]

lemma actual_energy (T : Small.Symbol (Grid N) H) (r c : ℝ) (Φ : P → Small.Symbol (Grid N) H)
    (x : Quad) (t : Grid N) (β : Freq N)
    (hz : ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (t + reduce N w) ≠ 0) :
    (rDot (actual F q W f x t β)
      (system F q (mainBlock T r 0) c Φ β (actual F q W f x t β))).re =
      ∑ y, packetEnergy W f T r x (β + rowShift F q y) := by
  rw [rDot_re]
  refine sum_congr rfl fun y _ => ?_
  simp only [system,row,actual_mean F q W f x t β hz,mulVec_zero,sum_const_zero,smul_zero,add_zero]
  rw [actual,phase_quad _ _ _ (AddChar.norm_apply _ _),prof,main_quad,sub_zero,one_mul]
  rfl

lemma actual_total (T : Small.Symbol (Grid N) H) (r c : ℝ) (Φ : P → Small.Symbol (Grid N) H)
    (X : Finset Quad) (v : Quad → Grid N)
    (hz : ∀ x ∈ X, ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (v x + reduce N w) ≠ 0) :
    (∑ t ∈ X ×ˢ (univ : Finset (Freq N)), (rDot (actual F q W f t.1 (v t.1) t.2)
      (system F q (mainBlock T r 0) c Φ t.2 (actual F q W f t.1 (v t.1) t.2))).re) =
      sizeFactor F (Grid N) X * (𝔼 x ∈ X, 𝔼 β, packetEnergy W f T r x β) := by
  rw [sum_product]
  have he (x) (hx : x ∈ X) :
      (∑ β, (rDot (actual F q W f x (v x) β)
        (system F q (mainBlock T r 0) c Φ β (actual F q W f x (v x) β))).re) =
        Fintype.card (SieveRow F) * (Fintype.card (Grid N) : ℝ) *
          (𝔼 β, packetEnergy W f T r x β) := by
    simp_rw [actual_energy F q W f T r c Φ x (v x) _ (hz x hx)]
    rw [sum_comm]
    have hh (y) : (∑ β, packetEnergy W f T r x (β + rowShift F q y)) =
        ∑ β, packetEnergy W f T r x β :=
      Equiv.sum_comp (Equiv.addRight (rowShift F q y)) _
    simp only [hh,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_assoc,← AddChar.card_eq (α := Grid N),Fintype.card_mul_expect]
  rw [sum_congr rfl he,← mul_sum,← card_mul_expect,sizeFactor]
  ring

end
end Quartic5.Fock

end

section

/-! The transfer estimate at the chosen mesh, including all internal
columns and all actual coefficients in the window. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
open Real (exp exp_add exp_pos exp_le_exp)

lemma transfer_small {a r h : ℝ} (ha : 1000 ≤ a) (hr : 1 ≤ r) (hr' : r ≤ exp (a/1000))
    (hh : 0 ≤ h) (hh' : h ≤ exp (a/1000)) :
    2 * r * h * (r+1) * exp (-0.05*a) * (8*h+2) ≤ exp (-0.018*a) := by
  let E := exp (a/1000)
  have hE : 1 ≤ E := hr.trans hr'
  have h1 : r+1 ≤ 2*E := by linarith only [hE,show r ≤ E from hr']
  have h2 : 8*h+2 ≤ 10*E := by linarith only [hE,show h ≤ E from hh']
  have h3 : 40 ≤ exp (0.01*a) * exp (0.01*a) := by
    have he : 11 ≤ exp (0.01*a) := by linarith only [Real.add_one_le_exp (0.01*a),ha]
    exact (by norm_num : (40:ℝ) ≤ 11*11).trans (mul_self_le_mul_self (by norm_num) he)
  calc
    _ ≤ 2 * E * E * (2*E) * exp (-0.05*a) * (10*E) := by
      have hp := zero_le_one.trans hE
      have hr0 := zero_le_one.trans hr
      gcongr
    _ = 40 * (E^4 * exp (-0.05*a)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right h3 (by unfold E; positivity :
        0 ≤ E^4 * exp (-0.05*a))).trans
      unfold E
      rw [← Real.exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
      norm_num
      linarith only [ha]

lemma transfer_budget {a r V : ℝ} {h : ℕ} (D : ℕ)
    (ha : 1000 ≤ a) (hr : 1 ≤ r) (hr' : r ≤ exp (a/1000))
    (hh' : (h : ℝ) ≤ exp (a/1000)) (hV : 0 ≤ V) :
    2*r*D * ((D*h:ℕ):ℝ) * (⌊r/exp (-0.05*a)⌋₊ + 1 : ℝ) *
        (exp (-0.05*a)^2 * (2*V*(4*h)) + 2*V*exp (-0.05*a)^2) ≤
      V * ((D:ℝ)^2 * exp (-0.018*a)) := by
  have hd : exp (-0.05*a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ha])
  rw [mul_comm (2*V) (exp _ ^ 2)]
  apply (realTransfer_small (zero_le_one.trans hr) (Nat.cast_nonneg D)
    (Nat.cast_nonneg (D*h)) (exp_pos _) hd (by positivity) (by positivity)).trans
  have h1 := transfer_small ha hr hr' (Nat.cast_nonneg h) hh'
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hV)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

variable {P H : Type*} [Fintype H] [DecidableEq H]
  {F : P → Type*} [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
  [∀ p, Nontrivial (F p)] {N B : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {L a S r c : ℝ} {T : Small.Symbol (Grid N) H} {Φ : P → Small.Symbol (Grid N) H}

set_option maxHeartbeats 600000 in
theorem packet_control (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    {X W : Finset Quad} {v : Quad → Grid N} {f : Quad → Quad → H → ℂ} {η : ℝ}
    (hcrt : Correlated F q X v (chargeSet F (a+S)) η)
    (hf : ∀ x ∈ X, ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1)
    (hz : ∀ x ∈ X, ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (v x + reduce N w) ≠ 0) :
    -(sizeFactor F (Grid N) X * (𝔼 x ∈ X, 𝔼 β, packetEnergy W f T r x β)) ≤
      sizeFactor F (Grid N) X * ((W.card:ℝ)^2 * exp (-0.018*a)) := by
  let Δ := exp (-0.05*a)
  let V := sizeFactor F (Grid N) X
  let D := W ×ˢ (univ : Finset H)
  let C := X ×ˢ (univ : Finset (Freq N))
  have hinv (l : ℝ) (hl : l ∈ Set.Icc (-r) 0) := h.inverse s hL hq hl.2
  choose! U hU using hinv
  let R (l) := residue F q (U l) (mainBlock T r l) c Φ
  let A (x : Quad × Freq N) :=
    rowLin F (prof F q (mainBlock T r 0) x.2) c (masks F q Φ x.2)
  let t (x : Quad × Freq N) (i : Quad × H) := atom F q x.2 (v x.1) (reduce N i.1) i.2
  let g (x : Quad × Freq N) (i : Quad × H) := f x.1 i.1 i.2
  let y (x : Quad × Freq N) := actual F q W f x.1 (v x.1) x.2
  let u (x : Quad × Freq N) (l : ℝ) (i : Quad × H) :=
    phased F q (U l) x.2 (v x.1) (reduce N i.1) i.2
  let e (x : Quad × Freq N) (l : ℝ) (i : Quad × H) :=
    phased F q (R l) x.2 (v x.1) (reduce N i.1) i.2
  have hu (l) (hl : l ∈ Set.Icc (-r) 0) (i : Quad × H) (_ : i ∈ D) :
      (∑ x ∈ C, rSq (u x l i)) ≤ 2*V*(4*Fintype.card H) := by
    apply phased_global F q (U l) hcrt (hU l hl).support
    have he := sum_le_sum (s := univ) fun β _ => (hU l hl).bounded β
    exact he.trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq,mul_comm])
  have hv (l) (hl : l ∈ Set.Icc (-r) 0) (i : Quad × H) (_ : i ∈ D) :
      (∑ x ∈ C, rSq (e x l i)) ≤ 2*V*Δ^2 :=
    phased_global F q (R l) hcrt (hU l hl).residual (hU l hl).energy _ _
  have hk := varying_transfer C A (fun x _ => h.symmetric x.2) (zero_le_one.trans s.gain)
    (by exact exp_pos _ : 0 < Δ) (Nat.cast_nonneg W.card) (fun x _ => h.bounded s x.2)
    D t g y (fun x _ => actual_atoms F q W f x.1 (v x.1) x.2)
    (fun x hx => packet_coeff W f x.1 (hf _ (mem_product.mp hx).1)) u e
    (fun x _ l _ i _ => phased_inverse F q (U l) T r c l Φ x.2 (v x.1) (reduce N i.1) i.2)
    hu hv
  rw [← actual_total F q W f T r c Φ X v hz]
  apply hk.trans
  rw [show D.card = W.card * Fintype.card H by simp [D]]
  exact transfer_budget W.card s.base s.gain s.gain_le h.dimension
    (by unfold V sizeFactor; positivity)

open Supply

theorem window_of_correlated (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    {W : Finset Quad} {v : Quad → Grid N} {f : Quad → Quad → H → ℂ} {η : ℝ}
    (hcrt : Correlated F q (box4 (2*B)) v (chargeSet F (a+S)) η)
    (hf : ∀ x ∈ box4 (2*B), ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1)
    (hz : ∀ x ∈ box4 (2*B), ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (v x + reduce N w) ≠ 0) :
    WindowBound B a r W f T := by
  have hn : 0 < (box4 (2*B)).card :=
    card_pos.mpr ⟨0,box_mem.mpr (by rw [norm_zero]; positivity)⟩
  have hv : 0 < sizeFactor F (Grid N) (box4 (2*B)) := by unfold sizeFactor; positivity
  have he := packet_control s hL hq h hcrt hf hz
  rw [← mul_neg] at he
  have hq' := le_of_mul_le_mul_left he hv
  simp only [packetEnergy,vecSq,expect_sub_distrib,← mul_expect] at hq'
  have hr := zero_lt_one.trans_le s.gain
  unfold WindowBound
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hx := le_mul_of_one_le_left (by positivity : 0 ≤ (W.card:ℝ)^2 * exp (-0.018*a)) s.gain
  linarith only [hq',hx]


end
end Quartic5.Fock

end

section

/-! A translation estimate for the quartic boxes. It will also give the
second moment of the smoothing kernel in the scalar restoration. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply

lemma box_card_nat (D : ℕ) : ((box4 D).card:ℝ) = (2*(D:ℝ)+1)^4 := by
  rw [box_card (Nat.cast_nonneg _),Int.floor_natCast,Int.cast_natCast]

lemma box_nonempty (D : ℕ) : (box4 D).Nonempty :=
  ⟨0,box_mem.mpr (by rw [norm_zero]; positivity)⟩

lemma quad_nat_norm (x : Quad) : ∃ m : ℕ, ‖x‖ = (m:ℝ) := by
  refine ⟨max x.1.natAbs (max x.2.1.natAbs (max x.2.2.1.natAbs x.2.2.2.natAbs)),?_⟩
  simp only [Prod.norm_def,Nat.cast_max,Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,
    Int.cast_natCast]

def overlap (W : Finset Quad) (d : Quad) := W.filter fun x => x+d ∈ W

lemma overlap_le (D : ℕ) {d : Quad} {R : ℝ} (hd : ‖d‖ ≤ R) :
    (box4 D).card - ((overlap (box4 D) d).card:ℝ) ≤ 8*R*(2*D+1)^3 := by
  obtain ⟨m,hm⟩ := quad_nat_norm d
  have hm' : (m:ℝ) ≤ R := hm.symm.le.trans hd
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (2*(D:ℝ)+1)^3))
  by_cases he : m ≤ D
  · have hs : box4 (D-m:ℕ) ⊆ overlap (box4 D) d := by
      intro x hx
      have hb := box_mem.mp hx
      rw [Nat.cast_sub he] at hb
      apply mem_filter.mpr
      constructor
      · exact box_mem.mpr (hb.trans (sub_le_self _ (Nat.cast_nonneg _)))
      exact box_mem.mpr ((norm_add_le x d).trans (by rw [hm]; linarith only [hb]))
    have hk : ((box4 (D-m:ℕ)).card:ℝ) ≤ (overlap (box4 D) d).card :=
      Nat.cast_le.mpr (card_le_card hs)
    have ha := cube_loss D m
    linarith only [ha,hk]
  rw [box_card_nat]
  have hm1 : (D:ℝ)+1 ≤ m := by exact_mod_cast Nat.lt_of_not_ge he
  have hm2 : 2*(D:ℝ)+1 ≤ 8*m := by linarith only [hm1,show 0 ≤ (D:ℝ) from Nat.cast_nonneg D]
  apply (sub_le_self _ (Nat.cast_nonneg _)).trans
  rw [show 4 = (3:ℕ)+1 from rfl,pow_succ']
  exact mul_le_mul_of_nonneg_right hm2 (by positivity)

lemma sum_trim {X : Type*} {S T : Finset X} (h : S ⊆ T)
    {g : X → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(∑ x ∈ T, g x) - ∑ x ∈ S, g x‖ ≤ (T.card:ℝ)-S.card := by
  rw [← sum_sdiff_eq_sub h]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun x _ => hg x).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

lemma sum_shift (W : Finset Quad) (d : Quad)
    {g : Quad → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(∑ x ∈ W, g (x+d)) - ∑ x ∈ W, g x‖ ≤
      2 * ((W.card:ℝ)-(overlap W d).card) := by
  let S := overlap W d
  let e := (Equiv.addRight d).toEmbedding
  have hs : S.map e ⊆ W := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  have h1 := sum_trim hs hg
  rw [sum_map,card_map] at h1
  have h2 := sum_trim (show S ⊆ W from filter_subset _ _) (fun x => hg (x+d))
  rw [← sub_sub_sub_cancel_right _ _ (∑ x ∈ S, g (x+d)),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

lemma sum_character_box (D : ℕ) {d : Quad} {R : ℝ} (hd : ‖d‖ ≤ R)
    {g : Quad → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (hm : ∀ x, g (x+d) = g x * g d)
    (hs : 1 ≤ ‖g d-1‖) :
    ‖∑ x ∈ box4 D, g x‖ ≤ 16*R*(2*D+1)^3 := by
  have he := sum_shift (box4 D) d hg
  simp_rw [hm] at he
  rw [← sum_mul,← mul_sub_one,norm_mul] at he
  apply (le_mul_of_one_le_right (norm_nonneg _) hs).trans
  apply he.trans
  linarith only [overlap_le D hd]

lemma distant {A : Type*} [AddCommGroup A] [Fintype A] {χ : AddChar A ℂ} (hχ : χ ≠ 0) :
    ∃ x, 1 ≤ ‖χ x - 1‖ := by
  by_contra! h
  have hp : ‖∑ x, (χ x - 1)‖ < ∑ _x : A, (1:ℝ) :=
    (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty fun x _ => h x)
  rw [sum_sub_distrib,AddChar.sum_eq_ite,ite_eq_right hχ,zero_sub,Quartic5.metric_neg] at hp
  simp only [sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,lt_self_iff_false] at hp

end
end Quartic5.Fock

end

section

/-! On short charged rows, an integer period can be taken as the
product of the residue cardinalities. Simultaneous surjectivity suffices
even if more than one residue has the same characteristic. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge Supply
open Real (exp exp_add exp_le_exp exp_pos)

def leftMul (γ : Quad) : Quad →+ Quad where
  toFun := Quartic5.prod γ
  map_zero' := by
    apply Field.ofQuad_inj
    rw [Field.ofQuad_mul,map_zero,mul_zero]
  map_add' x y := by
    apply Field.ofQuad_inj
    rw [Field.ofQuad_mul,map_add,map_add,Field.ofQuad_mul,Field.ofQuad_mul,mul_add]

lemma leftMul_surj {γ : Quad} (hγ : (normForm γ).natAbs = 1) :
    Function.Surjective (leftMul γ) := by
  obtain ⟨v,hv,_⟩ := inverse_exists hγ
  intro x
  refine ⟨Quartic5.prod v x,?_⟩
  change Quartic5.prod γ (Quartic5.prod v x) = _
  rw [← Quartic5.prod_assoc,Quartic5.prod_comm γ,hv,one_prod]

lemma reduce_diff {m : ℕ} {x y : Quad} (he : reduce m x = reduce m y) :
    ∃ t : Quad, x-y = m • t := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := (congruent_level m x y).mp ((Residue.reduce_eq m x y).mp he)
  refine ⟨(b,c,d,e),?_⟩
  ext <;> simp [hb,hc,hd,he]

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)]

def rowPeriod (y : SieveRow F) : ℕ :=
  ∏ p ∈ rowActive F y, Fintype.card (F p)

lemma rowPeriod_pos (y : SieveRow F) : 0 < rowPeriod F y :=
  prod_pos fun _ _ => Fintype.card_pos

lemma rowPeriod_le {y : SieveRow F} {A : ℝ} (h : y ∈ realLabels F (chargeSet F A)) :
    (rowPeriod F y:ℝ) ≤ exp A := by
  rw [rowPeriod,Nat.cast_prod,← rowVolume,volume_bill,exp_le_exp]
  exact (mem_chargeSet F _ _).mp (mem_filter.mp h).2

lemma rowPeriod_dvd (y z : SieveRow F) (p : P) (h : (y-z) p ≠ 0) :
    Fintype.card (F p) ∣ rowPeriod F y * rowPeriod F z := by
  have hm (u : SieveRow F) (hu : u p ≠ 0) : Fintype.card (F p) ∣ rowPeriod F u :=
    dvd_prod_of_mem _ ((mem_active F _ _).mpr hu)
  by_cases hy : y p = 0
  · exact dvd_mul_of_dvd_right (hm z (fun hz => h (by simp [hy,hz]))) _
  exact dvd_mul_of_dvd_left (hm y hy) _

variable (π : ∀ p, Γ →+ F p) (v : Quad →+ Γ)

def charAt (y : SieveRow F) (x : Quad) := realPhase F (centres F π v x) y

omit [∀ p, Fintype (F p)] in
lemma charAt_add (y : SieveRow F) (x a : Quad) :
    charAt F π v y (x+a) = charAt F π v y x * charAt F π v y a := by
  have he (t : Quad) : charAt F π v y t = rowShift F π y (-v t) := phase_eval F π y _
  rw [he,he,he,map_add,neg_add,AddChar.map_add_eq_mul]

lemma charAt_period (y z : SieveRow F) (x : Quad) :
    charAt F π v (y-z) ((rowPeriod F y * rowPeriod F z) • x) = 1 := by
  apply prod_eq_one
  intro p _
  by_cases h : (y-z) p = 0
  · rw [h]; rfl
  obtain ⟨n,hn⟩ := rowPeriod_dvd F y z p h
  rw [centres,map_nsmul,← smul_neg,map_nsmul,hn,Nat.mul_comm,mul_smul,
    card_nsmul_eq_zero,smul_zero,AddChar.map_zero_eq_one]

lemma charAt_nontrivial (hv : Function.Surjective fun x => fun p => π p (v x))
    {y : SieveRow F} (hy : y ≠ 0) : ∃ t, 1 ≤ ‖charAt F π v y t - 1‖ := by
  obtain ⟨p,hp⟩ : ∃ p, y p ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨b,hb⟩ := distant hp
  obtain ⟨t,ht⟩ := hv (Pi.single p b)
  have hh : centres F π v (-t) = Pi.single p b := by
    funext j
    rw [centres,map_neg v,neg_neg]
    exact congrFun ht j
  refine ⟨-t,?_⟩
  rw [charAt,hh,realPhase,prod_eq_single p]
  · rwa [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,AddChar.map_zero_eq_one]
  simp

lemma charAt_short (hv : Function.Surjective fun x => fun p => π p (v x))
    {A : ℝ} {y z : SieveRow F} (hy : y ∈ realLabels F (chargeSet F A))
    (hz : z ∈ realLabels F (chargeSet F A)) (h : y ≠ z) :
    ∃ d, ‖d‖ ≤ exp (2*A) ∧ 1 ≤ ‖charAt F π v (y-z) d - 1‖ := by
  let m := rowPeriod F y * rowPeriod F z
  have hm : 0 < m := mul_pos (rowPeriod_pos F y) (rowPeriod_pos F z)
  let _ : NeZero m := ⟨hm.ne'⟩
  have hk : (m:ℝ) ≤ exp (2*A) := by
    rw [two_mul,exp_add]
    unfold m
    rw [Nat.cast_mul]
    exact mul_le_mul (rowPeriod_le F hy) (rowPeriod_le F hz) (by positivity) (exp_pos _).le
  obtain ⟨t,ht⟩ := charAt_nontrivial F π v hv (sub_ne_zero.mpr h)
  obtain ⟨d,hd,hb⟩ := grid_balanced (reduce m t)
  obtain ⟨u,hu⟩ := reduce_diff hd
  refine ⟨d,hb.trans (by linarith only [hk,exp_pos (2*A)]),?_⟩
  rw [sub_eq_iff_eq_add.mp hu,charAt_add,charAt_period,one_mul]
  exact ht

theorem charAt_orth (hv : Function.Surjective fun x => fun p => π p (v x))
    (A : ℝ) (D : ℕ) :
    rowCorrelation F (box4 D) (fun _ => 1) (centres F π v) (chargeSet F A)
      (16*exp (2*A)*(2*D+1)^3) := by
  intro y hy z hz h
  obtain ⟨d,hd,hh⟩ := charAt_short F π v hv hy hz h
  simp only [Complex.ofReal_one,one_mul]
  exact sum_character_box D hd (g := charAt F π v (y-z))
    (fun x => (realPhase_norm F (centres F π v x) (y-z)).le)
    (fun x => charAt_add F π v _ x d) hh

variable {F π v} [∀ p, Nontrivial (F p)] {B : ℕ} {L a S r c : ℝ}

lemma Scale.crt_budget (s : Scale F L a S r c) (hL : L = 3*Real.log B) :
    (realLabels F (chargeSet F (a+S))).card * (16*exp (2*(a+S))) ≤ (B:ℝ) := by
  have h12 : (16:ℝ) ≤ exp 11 := by
    rw [show (11:ℝ) = 4+7 by norm_num, exp_add]
    exact (show (16:ℝ) ≤ (4+1)*(7+1) by norm_num).trans
      (mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _) (by norm_num) (exp_pos _).le)
  apply (mul_le_mul (row_label_count F (a+S)) (mul_le_mul_of_nonneg_right h12
    (exp_pos (2*(a+S))).le) (by positivity) (exp_pos _).le).trans
  conv_rhs => rw [← Real.exp_log (s.box_pos hL)]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [s.last,s.mass,s.cut,s.large,hL]

theorem Scale.correlated (s : Scale F L a S r c) (hL : L = 3*Real.log B)
    (hv : Function.Surjective fun x => fun p => π p (v x)) :
    ∃ η, Correlated F π (box4 (2*B)) v (chargeSet F (a+S)) η := by
  rw [show (2:ℝ)*B = ((2*B:ℕ):ℝ) by push_cast; rfl]
  refine ⟨_,by positivity,charAt_orth F π v hv (a+S) (2*B),?_⟩
  rw [← mul_assoc,box_card_nat,pow_succ' _ 3]
  refine mul_le_mul_of_nonneg_right ((s.crt_budget hL).trans ?_) (by positivity)
  push_cast
  linarith only [s.box_pos hL]


end
end Quartic5.Fock

end

section

/-! Common actual-input estimate for the low and middle frequency
ranges. There is no independence assumption on the coefficients. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge
variable {P H : Type*} [Fintype H] [DecidableEq H]
  {F : P → Type*} [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
  [∀ p, Nontrivial (F p)] {N B : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {L a S r c : ℝ} {T : Small.Symbol (Grid N) H} {Φ : P → Small.Symbol (Grid N) H}

theorem window (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    {γ : Quad} {W : Finset Quad} {f : Quad → Quad → H → ℂ}
    (hγ : (normForm γ).natAbs = 1)
    (hf : ∀ x ∈ box4 (2*B), ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1)
    (hz : ∀ x ∈ box4 (2*B), ∀ w ∈ W, f x w ≠ 0 →
      ∀ p, q p (reduce N (Quartic5.prod γ x + w)) ≠ 0) :
    WindowBound B a r W f T := by
  let v := (reduce N).comp (leftMul γ)
  have hv : Function.Surjective fun x => fun p => q p (v x) :=
    hq.onto.comp (leftMul_surj hγ)
  obtain ⟨η,hcrt⟩ := s.correlated (π := q) (v := v) hL hv
  apply window_of_correlated s hL hq h hcrt hf
  intro x hx w hw hw' p
  change q p (reduce N (Quartic5.prod γ x) + reduce N w) ≠ 0
  rw [← map_add]
  exact hz x hx w hw hw' p

end
end Quartic5.Fock

end

section

/-! Actual prime-ideal labels in the common quotient model. To count
deleted points, translate each of them by one small representative of
each class and keep the original class as a second coordinate. -/
namespace Quartic5.Fock
open Finset
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge Quartic5.Field Mid

abbrev wordField (P : Ideal O) (hp : Prime P) : Field (LocalField P) := by
  let _ : (checked P).IsMaximal := by
    rw [checked_eq hp]
    exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  exact Ideal.Quotient.field (checked P)

def wordResidue (P : Ideal O) (hp : Prime P) :
    let _ := wordField P hp
    Word.Residue (LocalField P) := by
  let _ := wordField P hp
  refine ⟨localMap P,?_,?_⟩
  · change Ideal.Quotient.mk (checked P) (ofQuad one) = 1
    rw [ofQuad_one,map_one]
  intro u v
  change Ideal.Quotient.mk (checked P) (ofQuad (Quartic5.prod u v)) = _
  rw [ofQuad_mul,map_mul]
  rfl

lemma wordResidue_map (P : Ideal O) (hp : Prime P) :
    let _ := wordField P hp
    (wordResidue P hp).map = localMap P := rfl

lemma wordResidue_grid {N T : ℕ} [NeZero N] (hn : T.factorial ∣ N) {P : Ideal O}
    (hp : Prime P) (ht : P.absNorm ≤ T) (x : Quad) :
    let _ := wordField P hp
    (wordResidue P hp).map x = gridMap N P (reduce N x) := (gridMap_small hn hp ht x).symm

abbrev LabelSpace (J : Finset (Ideal O)) := ∀ i : J, LocalField i.val

def labelMap (J : Finset (Ideal O)) : Quad →+ LabelSpace J where
  toFun x i := localMap i.val x
  map_zero' := by funext; simp
  map_add' x y := by funext; simp

variable {J : Finset (Ideal O)}

lemma labelMap_onto (hp : ∀ P ∈ J, Prime P) : Function.Surjective (labelMap J) := by
  intro y
  choose u hu using fun i : J => Ideal.Quotient.mk_surjective (y i)
  obtain ⟨x,hx⟩ := Sieve.reduce_surjective hp (fun i : J => Ideal.Quotient.mk i.val (u i))
  refine ⟨x,funext fun i => ?_⟩
  change localMap i.val x = y i
  rw [← hu i]
  exact (localMap_eq (hp _ i.property) x _).mpr (congrFun hx i)

lemma label_card (hp : ∀ P ∈ J, Prime P) :
    Fintype.card (LabelSpace J) = ∏ P ∈ J, P.absNorm := by
  rw [Fintype.card_pi,prod_subtype J (p := fun P => P ∈ J) (fun _ => Iff.rfl)]
  exact prod_congr rfl fun i _ => field_card (hp _ i.property)

lemma label_card_le {T : ℕ} (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) :
    Fintype.card (LabelSpace J) ≤ T^J.card := by
  rw [label_card (fun P hP => (hp P hP).1),← prod_const]
  exact prod_le_prod fun P hP => (hp P hP).2

section Count
variable {K : Type*} [AddCommGroup K] [Fintype K] {T : ℕ} {τ : Quad →+ K}

lemma label_lift (hs : Function.Surjective τ) (ht : Fintype.card K ≤ T) (k : K) :
    ∃ x : Quad, ‖x‖ ≤ T ∧ τ x = k := by
  let _ : NeZero (Fintype.card K) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨y,rfl⟩ := hs k
  obtain ⟨x,hx,hb⟩ := grid_balanced (reduce (Fintype.card K) y)
  obtain ⟨z,hz⟩ := reduce_diff hx
  have hk : (Fintype.card K:ℝ) ≤ T := Nat.cast_le.mpr ht
  refine ⟨x,hb.trans (by linarith only [hk,show 0 ≤ (T:ℝ) from Nat.cast_nonneg T]),?_⟩
  rw [sub_eq_iff_eq_add.mp hz,map_add,map_nsmul,card_nsmul_eq_zero,zero_add]

lemma bad_count [DecidableEq K] (hs : Function.Surjective τ) (ht : Fintype.card K ≤ T) (D : Finset K) :
    ((box4 T).filter fun x => τ x ∈ D).card * Fintype.card K ≤
      (box4 (2*T:ℕ)).card * D.card := by
  choose u hu hv using label_lift hs ht
  let f (p : Quad × K) := (p.1 + u p.2, τ p.1)
  have hf : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (x+u i, τ x) = (y+u j, τ y) at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have hh := congrArg τ h1
    rw [map_add,map_add,h2,hv,hv] at hh
    obtain rfl := add_left_cancel hh
    rw [add_right_cancel h1]
  rw [← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn f _ hf.injOn
  intro p hp
  have h := mem_filter.mp (mem_product.mp hp).1
  apply mem_product.mpr
  refine ⟨box_mem.mpr ?_,h.2⟩
  change ‖p.1 + u p.2‖ ≤ _
  push_cast
  exact (norm_add_le _ _).trans (by linarith only [box_mem.mp h.1,hu p.2])

end Count

theorem bad_card {T : ℕ} (hP : ∀ P ∈ J, Prime P)
    (hh : Fintype.card (∀ i : J, LocalField i.val) ≤ T)
    (D : Finset (∀ i : J, LocalField i.val)) {γ : Quad}
    (hγ : (normForm γ).natAbs = 1) :
    (((box4 T).filter fun x =>
        (fun i : J => localMap i.val (-(Quartic5.prod γ x))) ∈ D).card:ℝ) *
        Fintype.card (∀ i : J, LocalField i.val) ≤ 27*(2*(T:ℝ)+1)^4 * D.card := by
  let τ := (labelMap J).comp (-(leftMul γ))
  have hs : Function.Surjective τ := by
    apply (labelMap_onto hP).comp
    intro y
    obtain ⟨x,hx⟩ := leftMul_surj hγ (-y)
    exact ⟨x,by rw [AddMonoidHom.neg_apply,hx,neg_neg]⟩
  have hb : (((box4 T).filter fun x => τ x ∈ D).card:ℝ) * Fintype.card (LabelSpace J) ≤
      ((box4 (2*T:ℕ)).card:ℝ) * D.card := by
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr (bad_count hs hh D)
  apply hb.trans
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [box_card_nat]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (2:ℝ)^4 ≤ 27 by norm_num) (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [show 0 ≤ (T:ℝ) from Nat.cast_nonneg T]) _

end
end Quartic5.Fock

end

section

/-! Parseval at the window centres. The positive wave convention
introduces the difference ξ − η∘ρ in the small box factor. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge
variable {N B D : ℕ} [NeZero N] {X P W : Finset Quad} {γ : Quad}

def scalarPacket (W : Finset Quad) (γ : Quad) (P : Finset Quad)
    (x : Quad) (ξ : Freq N) : ℂ :=
  ∑ w ∈ W, ξ (reduce N w) * (if x + Quartic5.prod γ w ∈ P then 1 else 0)

lemma box_parseval (f : Quad → ℂ) {R : ℝ} (hx : ∀ x ∈ X, ‖x‖ ≤ R)
    (hn : 2*R < (N:ℝ)) :
    (𝔼 η : Freq N, ‖∑ x ∈ X, f x * η (reduce N x)‖^2) =
      ∑ x ∈ X, ‖f x‖^2 := by
  have hp (η : Freq N) (x y : Quad) :
      f x * η (reduce N x) * conj (f y * η (reduce N y)) =
        (f x * conj (f y)) * η (reduce N (x-y)) := by
    rw [map_mul,map_sub,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hd (x) (hx' : x ∈ X) (y) (hy : y ∈ X) :
      reduce N (x-y) = 0 ↔ y = x := by
    constructor
    · intro h
      have ht : ‖x-y‖ < (N:ℝ) :=
        (norm_sub_le x y).trans_lt (by linarith only [hx x hx',hx y hy,hn])
      exact (sub_eq_zero.mp (small_eq_zero ht h)).symm
    rintro rfl
    simp
  simp_rw [he]
  rw [← Complex.re_expect]
  simp_rw [map_sum,sum_mul,mul_sum,hp,expect_sum_comm,← mul_expect,
    AddChar.expect_apply_eq_ite,Complex.re_sum]
  refine sum_congr rfl fun x hx' => ?_
  rw [sum_eq_single_of_mem x hx']
  · simp
  intro y hy hy'
  rw [ite_eq_right (mt (hd x hx' y hy).mp hy'),mul_zero]
  rfl

omit [NeZero N] in
lemma translated_wave (P X : Finset Quad) (d : Quad) (η : Freq N)
    (hX : ∀ y ∈ P, y-d ∈ X) :
    (∑ x ∈ X, (if x+d ∈ P then (1:ℂ) else 0) * η (reduce N x)) =
      wave P η * η (-reduce N d) := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  unfold wave
  rw [sum_mul]
  symm
  refine sum_bij' (fun y _ => y-d) (fun x _ => x+d)
    (fun y hy => mem_filter.mpr ⟨hX y hy,by simpa using hy⟩) (fun x hx => (mem_filter.mp hx).2)
    (fun y _ => sub_add_cancel y d) (fun x _ => add_sub_cancel_right x d) ?_
  intro y _
  rw [map_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]

omit [NeZero N] in
lemma packet_wave (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hP : P ⊆ box4 B) (hW : ∀ w ∈ W, ‖Quartic5.prod γ w‖ ≤ B)
    (ξ η : Freq N) :
    (∑ x ∈ box4 (2*B), scalarPacket W γ P x ξ * η (reduce N x)) =
      wave P η * wave W (ξ - η.compAddMonoidHom ρ.toAddMonoidHom) := by
  simp only [scalarPacket,sum_mul,mul_assoc]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    rw [wave]
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hX : ∀ y ∈ P, y - Quartic5.prod γ w ∈ box4 (2*B) := by
    intro y hy
    exact box_mem.mpr ((norm_sub_le _ _).trans (by
      linarith only [box_mem.mp (hP hy),hW w hw]))
  rw [← mul_sum,translated_wave P _ _ η hX,AddChar.sub_apply,AddChar.compAddMonoidHom_apply,
    AddEquiv.coe_toAddMonoidHom,map_neg ρ,hρ]
  ring

theorem packet_parseval (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hP : P ⊆ box4 B) (hN : 4*B < N) (hW : ∀ w ∈ W, ‖Quartic5.prod γ w‖ ≤ B)
    (ξ : Freq N) :
    (∑ x ∈ box4 (2*B), ‖scalarPacket W γ P x ξ‖^2) =
      𝔼 η : Freq N, ‖wave P η‖^2 *
        ‖wave W (ξ - η.compAddMonoidHom ρ.toAddMonoidHom)‖^2 := by
  have hn : 2*(2*(B:ℝ)) < N := by
    linarith only [show (4:ℝ)*B < N by exact_mod_cast hN]
  rw [← box_parseval (N := N) (fun x => scalarPacket W γ P x ξ)
    (fun _ hx => box_mem.mp hx) hn]
  refine expect_congr rfl fun η _ => ?_
  rw [packet_wave ρ hρ hP hW,norm_mul,mul_pow]

def smoothed (W : Finset Quad) (g : Freq N → ℝ) (ξ : Freq N) :=
  𝔼 υ, g (ξ+υ) * ‖wave W υ‖^2

lemma smoothed_eq (W : Finset Quad) (g : Freq N → ℝ) (ξ : Freq N) :
    smoothed W g ξ = 𝔼 υ, g υ * ‖wave W (υ-ξ)‖^2 := by
  rw [smoothed,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (Fintype.sum_equiv (Equiv.addLeft ξ) _ _ fun υ => ?_)
  rw [show (Equiv.addLeft ξ) υ = ξ+υ from rfl,add_sub_cancel_left]

theorem packet_total (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hP : P ⊆ box4 B) (hN : 4*B < N) (hW : ∀ w ∈ W, ‖Quartic5.prod γ w‖ ≤ B)
    (g : Freq N → ℝ) :
    (box4 (2*B)).card * (𝔼 x ∈ box4 (2*B), 𝔼 ξ,
      g ξ * ‖scalarPacket W γ P x ξ‖^2) =
      𝔼 η, smoothed W g (η.compAddMonoidHom ρ.toAddMonoidHom) * ‖wave P η‖^2 := by
  rw [card_mul_expect,← expect_sum_comm]
  simp_rw [← mul_sum,packet_parseval ρ hρ hP hN hW,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun η _ => ?_
  rw [smoothed_eq,expect_mul]
  exact expect_congr rfl fun ξ _ => by ring

lemma window_parseval (hN : 4*B < N) (hD : D ≤ B) :
    (𝔼 ξ : Freq N, ‖wave (box4 D) ξ‖^2) = ((box4 D).card:ℝ) := by
  apply Edge.parseval (fun _ hx => box_mem.mp hx)
  exact_mod_cast (by omega : 2*D < N)

lemma point_parseval (hP : P ⊆ box4 B) (hN : 4*B < N) :
    (𝔼 ξ : Freq N, ‖wave P ξ‖^2) = (P.card:ℝ) := by
  apply Edge.parseval (fun _ hx => box_mem.mp (hP hx))
  exact_mod_cast (by omega : 2*B < N)

theorem restore_mass (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hP : P ⊆ box4 B) (hN : 4*B < N) (hD : D ≤ B)
    (hW : ∀ w ∈ box4 D, ‖Quartic5.prod γ w‖ ≤ B) :
    (box4 (2*B)).card / ((box4 D).card:ℝ) *
      (𝔼 x ∈ box4 (2*B), 𝔼 ξ : Freq N, ‖scalarPacket (box4 D) γ P x ξ‖^2) = P.card := by
  have hn : 0 < ((box4 D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have he := packet_total ρ hρ hP hN hW (fun _ => (1:ℝ))
  simp only [smoothed,one_mul,window_parseval hN hD,← mul_expect,point_parseval hP hN] at he
  rw [div_mul_eq_mul_div,he,mul_div_cancel_left₀ _ hn.ne']


end
end Quartic5.Fock

end

section

/-! The cubic smoothing kernel and the scalar restoration error.
The Lipschitz assumption uses a single average over the displacement
pool, also covering maxima over collections of frequency translates. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge
variable {N B D : ℕ} [NeZero N] {P U : Finset Quad} {γ z : Quad}
  {R Λ : ℝ} {g : Freq N → ℝ}

lemma overlap_correlation (W : Finset Quad) (d : Quad) :
    ((overlap W d).card:ℝ) ≤
      𝔼 ξ : Freq N, (ξ (reduce N d)).re * ‖wave W ξ‖^2 := by
  rw [correlation]
  have he : ((overlap W d).card:ℝ) =
      ∑ x ∈ W, if x+d ∈ W then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    apply le_trans _ (single_le_sum (f := fun y =>
      if reduce N (x+d-y) = 0 then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hx)
    simp
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma char_dist_sq (ξ : Freq N) (u : Grid N) :
    ‖ξ u - 1‖^2 = 2 * (1 - (ξ u).re) := by
  have h := congrArg (fun x : ℝ => x^2) (AddChar.norm_apply ξ u)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at h ⊢
  linarith only [h]

lemma dist_second (hN : 4*B < N) (hD : D ≤ B) {u : Quad} (hu : ‖u‖ ≤ R) :
    (𝔼 ξ : Freq N, ‖ξ (reduce N u)-1‖^2 * ‖wave (box4 D) ξ‖^2) ≤
      16*R/(2*D+1) * (box4 D).card := by
  have he (ξ : Freq N) :
      ‖ξ (reduce N u)-1‖^2 * ‖wave (box4 D) ξ‖^2 =
      2 * (‖wave (box4 D) ξ‖^2 - (ξ (reduce N u)).re * ‖wave (box4 D) ξ‖^2) := by
    rw [char_dist_sq]; ring
  simp_rw [he]
  rw [← mul_expect,expect_sub_distrib,window_parseval hN hD]
  apply le_trans _ (show 2*(8*R*(2*D+1)^3) = 16*R/(2*D+1) * ((box4 D).card:ℝ) by
    rw [box_card_nat]
    field_simp
    ring).le
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (overlap_correlation (N := N) (box4 D) u) _).trans
      (overlap_le D hu)) zero_le_two

lemma dist_first (hN : 4*B < N) (hD : D ≤ B) {u : Quad} (hu : ‖u‖ ≤ R) :
    (𝔼 ξ : Freq N, ‖ξ (reduce N u)-1‖ * ‖wave (box4 D) ξ‖^2) ≤
      Real.sqrt (16*R/(2*D+1)) * (box4 D).card := by
  have hR := (norm_nonneg u).trans hu
  have hh := expect_mul_sq_le_sq_mul_sq univ
    (fun ξ : Freq N => ‖ξ (reduce N u)-1‖ * ‖wave (box4 D) ξ‖)
    (fun ξ => ‖wave (box4 D) ξ‖)
  simp only [mul_assoc,← sq,mul_pow] at hh
  rw [window_parseval hN hD] at hh
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  rw [mul_pow,Real.sq_sqrt (by positivity),sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dist_second hN hD hu) (Nat.cast_nonneg _)

lemma shift_mean (hN : 4*B < N) (hD : D ≤ B)
    (hU : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R) :
    (𝔼 ξ : Freq N, (𝔼 u ∈ U, ‖ξ (reduce N (Quartic5.prod u z)) - 1‖) *
      ‖wave (box4 D) ξ‖^2) ≤ Real.sqrt (16*R/(2*D+1)) * (box4 D).card := by
  simp_rw [expect_mul]
  rw [expect_comm]
  rcases U.eq_empty_or_nonempty with rfl | h
  · rw [expect_empty]
    positivity
  exact expect_le h fun u hu => dist_first hN hD (hU _ hu)

lemma smoothed_gap (hN : 4*B < N) (hD : D ≤ B)
    (hLip : ∀ ξ ψ, |g (ξ+ψ) - g ξ| ≤
      Λ * 𝔼 u ∈ U, ‖ψ (reduce N (Quartic5.prod u z)) - 1‖)
    (hU : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R) (hΛ : 0 ≤ Λ) (ξ : Freq N) :
    |g ξ - smoothed (box4 D) g ξ / ((box4 D).card:ℝ)| ≤
      Λ * Real.sqrt (16*R/(2*D+1)) := by
  have hp : 0 < ((box4 D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have hdiv (u t : ℝ) :
      u / ((box4 D).card:ℝ) - t = (u - t * (box4 D).card) / (box4 D).card := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  rw [abs_sub_comm,hdiv,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shift_mean hN hD hU) hΛ)
  unfold smoothed
  rw [← window_parseval hN hD,mul_expect,← expect_sub_distrib,mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun ψ _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖wave (box4 D) ψ‖),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hLip _ _) (sq_nonneg _)

theorem restore_gap (ρ : Grid N ≃+ Grid N)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hP : P ⊆ box4 B) (hN : 4*B < N) (hD : D ≤ B)
    (hW : ∀ w ∈ box4 D, ‖Quartic5.prod γ w‖ ≤ B)
    (hLip : ∀ ξ ψ, |g (ξ+ψ) - g ξ| ≤
      Λ * 𝔼 u ∈ U, ‖ψ (reduce N (Quartic5.prod u z)) - 1‖)
    (hU : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R) (_hR : 0 ≤ R) (hΛ : 0 ≤ Λ) :
    |(𝔼 η : Freq N, g (η.compAddMonoidHom ρ.toAddMonoidHom) * ‖wave P η‖^2) -
      (box4 (2*B)).card / ((box4 D).card:ℝ) *
        (𝔼 x ∈ box4 (2*B), 𝔼 ξ : Freq N,
          g ξ * ‖scalarPacket (box4 D) γ P x ξ‖^2)| ≤
      Λ * Real.sqrt (16*R/(2*D+1)) * P.card := by
  rw [div_mul_eq_mul_div,packet_total ρ hρ hP hN hW,expect_div,← expect_sub_distrib,
    ← point_parseval hP hN,mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun η _ => ?_)
  rw [← div_mul_eq_mul_div,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖wave P η‖)]
  exact mul_le_mul_of_nonneg_right (smoothed_gap hN hD hLip hU hΛ _) (sq_nonneg _)

end
end Quartic5.Fock

end

section

/-! Scalar row data as a one-dimensional positive matrix symbol.
Taking absolute values of the mask preserves all local squares. -/
namespace Quartic5.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge Supply

def blockOne (t : ℝ) : Matrix Unit Unit ℂ := t • (1 : Matrix Unit Unit ℂ)

lemma blockOne_cap {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ blockOne t ∧ blockOne t ≤ 1 := by
  constructor
  · exact smul_nonneg ht zero_le_one
  exact (smul_le_smul_of_nonneg_right ht' zero_le_one).trans_eq (one_smul _ _)

lemma blockOne_sub (x y : ℝ) : ‖blockOne x - blockOne y‖ = |x-y| := by
  rw [blockOne,blockOne,← sub_smul,norm_smul,NormOneClass.norm_one,mul_one,Real.norm_eq_abs]

lemma blockOne_quad (t : ℝ) (u : Unit → ℂ) :
    (star u ⬝ᵥ (blockOne t *ᵥ u)).re = t * ‖u ()‖^2 := by
  rw [blockOne,smul_mulVec,one_mulVec,dotProduct_smul,Complex.real_smul,
    Complex.re_ofReal_mul,vecSq_dot_re]
  simp [vecSq]

lemma blockOne_mask (t : ℝ) (u : Unit → ℂ) :
    (∑ i, ‖(blockOne |t| *ᵥ u) i‖^2) = t^2 * ‖u ()‖^2 := by
  rw [blockOne,smul_mulVec,one_mulVec]
  simp [Real.norm_eq_abs,mul_pow,sq_abs]

lemma blockOne_rare {I : Type*} [Fintype I] [Nonempty I] (φ : I → ℝ) :
    ‖𝔼 i, (blockOne |φ i|)^4‖ = 𝔼 i, φ i ^ 4 := by
  have h4 : Even 4 := by decide
  have hp : 0 ≤ 𝔼 i, φ i ^ 4 := expect_nonneg fun _ _ => by positivity
  have he : (𝔼 i, (blockOne |φ i|)^4) = blockOne (𝔼 i, φ i ^ 4) := by
    simp only [blockOne,smul_pow,one_pow,h4.pow_abs]
    rw [mat_average,← Finset.sum_smul,smul_smul,Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
  rw [he,blockOne,norm_smul,NormOneClass.norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg hp]

lemma square_control {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u^2-v^2| ≤ 2 * |u-v| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith only [hu,hv])) (abs_nonneg _)

variable {P Γ : Type*} [AddCommGroup Γ] {F : P → Type*} [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] {a S r c L : ℝ}

lemma scalar_local {π : ∀ p, Γ →+ F p} {Ψ : AddChar Γ ℂ → ℝ} {φ : P → AddChar Γ ℂ → ℝ}
    (h : ScalarLocal F π a r c Ψ φ) :
    Local F π a r c (fun ξ => blockOne (Ψ ξ ^ 2)) (fun p ξ => blockOne |φ p ξ|) := by
  intro β u hu
  let v : SieveSpace F := WithLp.toLp 2 fun y => u y ()
  have hv (y) : v y = u y () := rfl
  have hh (p y) : rowMean F p v y = mean F p u y () := by
    rw [rowMean_apply,mean_eq,Pi.smul_apply,Finset.sum_apply]
    rfl
  have h0 : ∀ y, v y ≠ 0 → bill F (rowActive F y) ≤ a := by
    exact fun y hy => hu y (fun e => hy (by rw [hv,e]; rfl))
  have he := h β v h0
  simp only [EuclideanSpace.norm_sq_eq,rowCut_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    hv,hh] at he
  simp only [blockOne_quad,blockOne_mask]
  simp only [Fintype.sum_unique]
  linarith only [he]

variable {N : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {Ψ : Freq N → ℝ} {φ : P → Freq N → ℝ}

theorem ScalarSymbols.blocks (h : ScalarSymbols F q a S r c Ψ φ) (s : Scale F L a S r c) :
    Symbols F q a S r c (fun ξ => blockOne (Ψ ξ^2)) (fun p ξ => blockOne |φ p ξ|) := by
  have h2 : 2 ≤ Real.exp (a/2000) := by
    linarith only [Real.add_one_le_exp (a/2000),s.small,s.cut,s.log_lower]
  have he : 2 * (Real.exp (a/2000)/N) ≤ Real.exp (a/1000)/N := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)) (Nat.cast_nonneg _)
  refine ⟨?_,?_,?_,?_,?_,scalar_local h.lower,?_,?_⟩
  · simpa using (Real.one_le_exp_iff.mpr (by linarith only [s.base] : 0 ≤ a/1000))
  · intro ξ
    apply blockOne_cap (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h.target _)
  · exact fun p ξ => blockOne_cap (abs_nonneg _) (h.mask p ξ)
  · intro p ξ χ
    simp only [h.fixed p ξ χ]
  · intro p
    rw [blockOne_rare]
    exact h.rare p
  · intro β i
    rw [blockOne_sub]
    exact (square_control (h.target _) (h.target _)).trans
      ((mul_le_mul_of_nonneg_left (h.target_step β i) zero_le_two).trans he)
  intro p β i
  rw [blockOne_sub]
  apply (abs_abs_sub_abs_le _ _).trans
  apply (h.mask_step p β i).trans
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans he

def indicatorPacket (γ : Quad) (A : Finset Quad) (x w : Quad) (_ : Unit) : ℂ :=
  if x + Quartic5.prod γ w ∈ A then 1 else 0

omit [NeZero N] in
lemma indicator_apply (γ : Quad) (A W : Finset Quad) (x : Quad) (ξ : Freq N) :
    packet W (indicatorPacket γ A) x ξ () = scalarPacket W γ A x ξ := by
  simp only [packet,indicatorPacket,Finset.sum_apply,Pi.smul_apply,scalarPacket,smul_eq_mul]

variable [∀ p, Nontrivial (F p)] {B D : ℕ} {W A U : Finset Quad}
  {γ z : Quad} {ρ : Grid N ≃+ Grid N} {R Λ : ℝ}

theorem scalar_window (s : Scale F L a S r c) (hL : L = 3*Real.log B)
    (hq : Residues F q B L) (h : ScalarSymbols F q a S r c Ψ φ)
    (hγ : (normForm γ).natAbs = 1)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hPq : ∀ p x, x ∈ A → q p (ρ.symm (reduce N x)) ≠ 0) :
    (𝔼 x ∈ box4 (2*B), 𝔼 ξ : Freq N, Ψ ξ ^ 2 * ‖scalarPacket W γ A x ξ‖^2) ≤
      r⁻¹ * (𝔼 x ∈ box4 (2*B), 𝔼 ξ : Freq N, ‖scalarPacket W γ A x ξ‖^2) +
      (W.card:ℝ)^2 * Real.exp (-0.018*a) := by
  obtain ⟨δ,hδ,hδ'⟩ := inverse_exists hγ
  have he (x w) :
      reduce N (Quartic5.prod δ x + w) = ρ.symm (reduce N (x+Quartic5.prod γ w)) := by
    apply ρ.injective
    rw [map_add,map_add ρ,hρ,hρ,← Quartic5.prod_assoc,Quartic5.prod_comm γ,hδ,one_prod,
      ρ.apply_symm_apply,map_add]
  have hf (x : Quad) (_ : x ∈ box4 (2*B)) (w) (_ : w ∈ W) :
      (∑ i, ‖indicatorPacket γ A x w i‖^2) ≤ 1 := by
    by_cases hx : x + Quartic5.prod γ w ∈ A <;> simp [indicatorPacket,hx]
  have hz (x : Quad) (_ : x ∈ box4 (2*B)) (w) (_ : w ∈ W)
      (hw : indicatorPacket γ A x w ≠ 0) (p) :
      q p (reduce N (Quartic5.prod δ x + w)) ≠ 0 := by
    rw [he]
    exact hPq p _ (by_contra fun h' => hw (by funext; simp [indicatorPacket,h']))
  have ht := window s hL hq (h.blocks s) hδ' hf hz
  simpa only [WindowBound,blockOne_quad,Fintype.sum_unique,show (default:Unit) = () from rfl,indicator_apply] using ht

theorem restore_scalar (s : Scale F L a S r c) (hL : L = 3*Real.log B)
    (hq : Residues F q B L) (h : ScalarSymbols F q a S r c Ψ φ)
    (hγ : (normForm γ).natAbs = 1)
    (hρ : ∀ x, ρ (reduce N x) = reduce N (Quartic5.prod γ x))
    (hP : A ⊆ box4 B) (hN : 4*B < N) (hD : D ≤ B)
    (hW : ∀ w ∈ box4 D, ‖Quartic5.prod γ w‖ ≤ B)
    (hPq : ∀ p x, x ∈ A → q p (ρ.symm (reduce N x)) ≠ 0)
    (hLip : ∀ ξ ψ, |Ψ (ξ+ψ)^2 - Ψ ξ^2| ≤
      Λ * 𝔼 u ∈ U, ‖ψ (reduce N (Quartic5.prod u z)) - 1‖)
    (hU : ∀ u ∈ U, ‖Quartic5.prod u z‖ ≤ R) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ) :
    (𝔼 η : Freq N, Ψ (η.compAddMonoidHom ρ.toAddMonoidHom)^2 * ‖wave A η‖^2) ≤
      r⁻¹ * (A.card:ℝ) + Λ * Real.sqrt (16*R/(2*D+1)) * A.card +
        (box4 D).card * ((box4 (2*B)).card:ℝ) * Real.exp (-0.018*a) := by
  have hgap := (le_abs_self _).trans
    (restore_gap (g := fun ξ => Ψ ξ^2) ρ hρ hP hN hD hW hLip hU hR hΛ)
  have hmass := restore_mass ρ hρ hP hN hD hW
  let d := ((box4 D).card : ℝ)
  let t := ((box4 (2*B)).card : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have hb := mul_le_mul_of_nonneg_left
    (scalar_window (W := box4 D) s hL hq h hγ hρ hPq)
    (by unfold d t; positivity : 0 ≤ t/d)
  rw [mul_add,mul_left_comm _ r⁻¹] at hb
  have hc : t/d * (d^2 * Real.exp (-0.018*a)) = d * t * Real.exp (-0.018*a) := by
    field_simp
  unfold d t at hb hc
  rw [hmass,hc] at hb
  linarith only [hgap,hb]


end
end Quartic5.Fock

end
