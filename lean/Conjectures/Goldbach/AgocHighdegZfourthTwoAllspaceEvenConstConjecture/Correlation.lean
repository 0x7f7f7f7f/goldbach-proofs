import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticStep
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticWords

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from RealWindows in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! An input with a missing residue has zero projection on that
coordinate. Its diagonal energy is the window packet energy. -/
namespace Qrt2.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
variable {P H Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P]

variable [∀ p, Fintype (F p)] {N : ℕ} (q : ∀ p, Grid N →+ F p)
  (W : Finset Triple) (f : Triple → Triple → H → ℂ)

def actual (x : Triple) (t : Grid N) (β : Freq N) (y : SieveRow F) : H → ℂ :=
  rowShift F q y t • packet W f x (β+rowShift F q y)

omit [∀ p, Fintype (F p)] in
lemma actual_apply (x : Triple) (t : Grid N) (β : Freq N) (y : SieveRow F) :
    actual F q W f x t β y =
      ∑ w ∈ W, shiftPhase F q β t (reduce N w) y • f x w := by
  simp only [actual,packet,smul_sum,smul_smul,shiftPhase]

lemma actual_mean (x : Triple) (t : Grid N) (β : Freq N)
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
lemma actual_atoms (x : Triple) (t : Grid N) (β : Freq N) :
    actual F q W f x t β =
      ∑ v ∈ W ×ˢ (univ : Finset H), f x v.1 v.2 • atom F q β t (reduce N v.1) v.2 := by
  funext y i
  rw [actual_apply,sum_product]
  simp only [atom,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,
    mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq H] in
lemma packet_coeff (x : Triple) (hf : ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1) :
    (∑ v ∈ W ×ˢ (univ : Finset H), ‖f x v.1 v.2‖^2) ≤ (W.card:ℝ) := by
  rw [sum_product]
  exact (sum_le_sum hf).trans_eq (by simp)

omit [DecidableEq H] in
lemma phase_quad (A : Matrix H H ℂ) (u : H → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    star (z • u) ⬝ᵥ (A *ᵥ (z • u)) = star u ⬝ᵥ (A *ᵥ u) := by
  rw [star_smul,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_smul,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

def packetEnergy (T : Cubic81.Small.Symbol (Grid N) H) (r : ℝ) (x : Triple) (β : Freq N) :=
  vecSq (packet W f x β) - r * (star (packet W f x β) ⬝ᵥ (T β *ᵥ packet W f x β)).re

variable [NeZero N]

lemma actual_energy (T : Cubic81.Small.Symbol (Grid N) H) (r c : ℝ) (Φ : P → Cubic81.Small.Symbol (Grid N) H)
    (x : Triple) (t : Grid N) (β : Freq N)
    (hz : ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (t + reduce N w) ≠ 0) :
    (rDot (actual F q W f x t β)
      (system F q (mainBlock T r 0) c Φ β (actual F q W f x t β))).re =
      ∑ y, packetEnergy W f T r x (β + rowShift F q y) := by
  rw [rDot_re]
  refine sum_congr rfl fun y _ => ?_
  simp only [system,row,actual_mean F q W f x t β hz,mulVec_zero,sum_const_zero,smul_zero,add_zero]
  rw [actual,phase_quad _ _ _ (AddChar.norm_apply _ _),prof,main_quad,sub_zero,one_mul]
  rfl

lemma actual_total (T : Cubic81.Small.Symbol (Grid N) H) (r c : ℝ) (Φ : P → Cubic81.Small.Symbol (Grid N) H)
    (X : Finset Triple) (v : Triple → Grid N)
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
end Qrt2.Fock

end

section

/-! The transfer estimate at the chosen mesh, including all internal
columns and all actual coefficients in the window. -/
namespace Qrt2.Fock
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
  {L a S r c : ℝ} {T : Cubic81.Small.Symbol (Grid N) H} {Φ : P → Cubic81.Small.Symbol (Grid N) H}

set_option maxHeartbeats 600000 in
theorem packet_control (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    {X W : Finset Triple} {v : Triple → Grid N} {f : Triple → Triple → H → ℂ} {η : ℝ}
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
  let A (x : Triple × Freq N) :=
    rowLin F (prof F q (mainBlock T r 0) x.2) c (masks F q Φ x.2)
  let t (x : Triple × Freq N) (i : Triple × H) := atom F q x.2 (v x.1) (reduce N i.1) i.2
  let g (x : Triple × Freq N) (i : Triple × H) := f x.1 i.1 i.2
  let y (x : Triple × Freq N) := actual F q W f x.1 (v x.1) x.2
  let u (x : Triple × Freq N) (l : ℝ) (i : Triple × H) :=
    phased F q (U l) x.2 (v x.1) (reduce N i.1) i.2
  let e (x : Triple × Freq N) (l : ℝ) (i : Triple × H) :=
    phased F q (R l) x.2 (v x.1) (reduce N i.1) i.2
  have hu (l) (hl : l ∈ Set.Icc (-r) 0) (i : Triple × H) (_ : i ∈ D) :
      (∑ x ∈ C, rSq (u x l i)) ≤ 2*V*(4*Fintype.card H) := by
    apply phased_global F q (U l) hcrt (hU l hl).support
    have he := sum_le_sum (s := univ) fun β _ => (hU l hl).bounded β
    exact he.trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq,mul_comm])
  have hv (l) (hl : l ∈ Set.Icc (-r) 0) (i : Triple × H) (_ : i ∈ D) :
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
    {W : Finset Triple} {v : Triple → Grid N} {f : Triple → Triple → H → ℂ} {η : ℝ}
    (hcrt : Correlated F q (box3 (2*B)) v (chargeSet F (a+S)) η)
    (hf : ∀ x ∈ box3 (2*B), ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1)
    (hz : ∀ x ∈ box3 (2*B), ∀ w ∈ W, f x w ≠ 0 → ∀ p, q p (v x + reduce N w) ≠ 0) :
    WindowBound B a r W f T := by
  have hn : 0 < (box3 (2*B)).card :=
    card_pos.mpr ⟨0,box_mem.mpr (by rw [norm_zero]; positivity)⟩
  have hv : 0 < sizeFactor F (Grid N) (box3 (2*B)) := by unfold sizeFactor; positivity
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
end Qrt2.Fock

end

section

/-! A translation estimate for the quartic boxes. It will also give the
second moment of the smoothing kernel in the scalar restoration. -/
namespace Qrt2.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply

lemma sum_character_box (D : ℕ) {d : Triple} {R : ℝ} (hd : ‖d‖ ≤ R)
    {g : Triple → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (hm : ∀ x, g (x+d) = g x * g d)
    (hs : 1 ≤ ‖g d-1‖) :
    ‖∑ x ∈ box3 D, g x‖ ≤ 16*R*(2*D+1)^3 := by
  have he := sum_shift (box3 D) d hg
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
  rw [sum_sub_distrib,AddChar.sum_eq_ite,ite_eq_right hχ,zero_sub,Qrt2.metric_neg] at hp
  simp only [sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,lt_self_iff_false] at hp

end
end Qrt2.Fock

end

section

/-! On short charged rows, an integer period can be taken as the
product of the residue cardinalities. Simultaneous surjectivity suffices
even if more than one residue has the same characteristic. -/
namespace Qrt2.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge Supply
open Real (exp exp_add exp_le_exp exp_pos)

def leftMul (γ : Triple) : Triple →+ Triple where
  toFun := Qrt2.prod γ
  map_zero' := by
    apply Field.ofTriple_inj
    rw [Field.ofTriple_mul,map_zero,mul_zero]
  map_add' x y := by
    apply Field.ofTriple_inj
    rw [Field.ofTriple_mul,map_add,map_add,Field.ofTriple_mul,Field.ofTriple_mul,mul_add]

lemma leftMul_surj {γ : Triple} (hγ : (normForm γ).natAbs = 1) :
    Function.Surjective (leftMul γ) := by
  obtain ⟨v,hv,_⟩ := inverse_exists hγ
  intro x
  refine ⟨Qrt2.prod v x,?_⟩
  change Qrt2.prod γ (Qrt2.prod v x) = _
  rw [← Qrt2.prod_assoc,Qrt2.prod_comm γ,hv,one_prod]

lemma reduce_diff {m : ℕ} {x y : Triple} (he : reduce m x = reduce m y) :
    ∃ t : Triple, x-y = m • t := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := (GridResidue.reduce_eq m x y).mp he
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

variable (π : ∀ p, Γ →+ F p) (v : Triple →+ Γ)

def charAt (y : SieveRow F) (x : Triple) := realPhase F (centres F π v x) y

omit [∀ p, Fintype (F p)] in
lemma charAt_add (y : SieveRow F) (x a : Triple) :
    charAt F π v y (x+a) = charAt F π v y x * charAt F π v y a := by
  have he (t : Triple) : charAt F π v y t = rowShift F π y (-v t) := phase_eval F π y _
  rw [he,he,he,map_add,neg_add,AddChar.map_add_eq_mul]

lemma charAt_period (y z : SieveRow F) (x : Triple) :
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
    rowCorrelation F (box3 D) (fun _ => 1) (centres F π v) (chargeSet F A)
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
  have h12 : (16:ℝ) ≤ exp 15 := by linarith only [Real.add_one_le_exp 15]
  apply (mul_le_mul (row_label_count F (a+S)) (mul_le_mul_of_nonneg_right h12
    (exp_pos (2*(a+S))).le) (by positivity) (exp_pos _).le).trans
  conv_rhs => rw [← Real.exp_log (s.box_pos hL)]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [s.last,s.mass,s.cut,s.large,hL]

theorem Scale.correlated (s : Scale F L a S r c) (hL : L = 3*Real.log B)
    (hv : Function.Surjective fun x => fun p => π p (v x)) :
    ∃ η, Correlated F π (box3 (2*B)) v (chargeSet F (a+S)) η := by
  rw [show (2:ℝ)*B = ((2*B:ℕ):ℝ) by push_cast; rfl]
  refine ⟨_,by positivity,charAt_orth F π v hv (a+S) (2*B),?_⟩
  rw [← mul_assoc,box_card_nat,pow_succ' _ 3]
  refine mul_le_mul_of_nonneg_right ((s.crt_budget hL).trans ?_) (by positivity)
  push_cast
  linarith only [s.box_pos hL]


end
end Qrt2.Fock

end

section

/-! Common actual-input estimate for the low and middle frequency
ranges. There is no independence assumption on the coefficients. -/
namespace Qrt2.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge
variable {P H : Type*} [Fintype H] [DecidableEq H]
  {F : P → Type*} [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
  [∀ p, Nontrivial (F p)] {N B : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {L a S r c : ℝ} {T : Cubic81.Small.Symbol (Grid N) H} {Φ : P → Cubic81.Small.Symbol (Grid N) H}

theorem window (s : Scale F L a S r c) (hL : L = 3 * Real.log B)
    (hq : Residues F q B L) (h : Symbols F q a S r c T Φ)
    {γ : Triple} {W : Finset Triple} {f : Triple → Triple → H → ℂ}
    (hγ : (normForm γ).natAbs = 1)
    (hf : ∀ x ∈ box3 (2*B), ∀ w ∈ W, ∑ i, ‖f x w i‖^2 ≤ 1)
    (hz : ∀ x ∈ box3 (2*B), ∀ w ∈ W, f x w ≠ 0 →
      ∀ p, q p (reduce N (Qrt2.prod γ x + w)) ≠ 0) :
    WindowBound B a r W f T := by
  let v := (reduce N).comp (leftMul γ)
  have hv : Function.Surjective fun x => fun p => q p (v x) :=
    hq.onto.comp (leftMul_surj hγ)
  obtain ⟨η,hcrt⟩ := s.correlated (π := q) (v := v) hL hv
  apply window_of_correlated s hL hq h hcrt hf
  intro x hx w hw hw' p
  change q p (reduce N (Qrt2.prod γ x) + reduce N w) ≠ 0
  rw [← map_add]
  exact hz x hx w hw hw' p

end
end Qrt2.Fock

end

section

/-! Actual prime-ideal labels in the common quotient model. To count
deleted points, translate each of them by one small representative of
each class and keep the original class as a second coordinate. -/
namespace Qrt2.Fock
open Finset
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Supply Edge Qrt2.Field Mid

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
  · change Ideal.Quotient.mk (checked P) (ofTriple one) = 1
    rw [ofTriple_one,map_one]
  intro u v
  change Ideal.Quotient.mk (checked P) (ofTriple (Qrt2.prod u v)) = _
  rw [ofTriple_mul,map_mul]
  rfl

lemma wordResidue_map (P : Ideal O) (hp : Prime P) :
    let _ := wordField P hp
    (wordResidue P hp).map = localMap P := rfl

lemma wordResidue_grid {N T : ℕ} [NeZero N] (hn : T.factorial ∣ N) {P : Ideal O}
    (hp : Prime P) (ht : P.absNorm ≤ T) (x : Triple) :
    let _ := wordField P hp
    (wordResidue P hp).map x = gridMap N P (reduce N x) := (gridMap_small hn hp ht x).symm

abbrev LabelSpace (J : Finset (Ideal O)) := ∀ i : J, LocalField i.val

def labelMap (J : Finset (Ideal O)) : Triple →+ LabelSpace J where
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
variable {K : Type*} [AddCommGroup K] [Fintype K] {T : ℕ} {τ : Triple →+ K}

lemma label_lift (hs : Function.Surjective τ) (ht : Fintype.card K ≤ T) (k : K) :
    ∃ x : Triple, ‖x‖ ≤ T ∧ τ x = k := by
  let _ : NeZero (Fintype.card K) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨y,rfl⟩ := hs k
  obtain ⟨x,hx,hb⟩ := grid_balanced (reduce (Fintype.card K) y)
  obtain ⟨z,hz⟩ := reduce_diff hx
  have hk : (Fintype.card K:ℝ) ≤ T := Nat.cast_le.mpr ht
  refine ⟨x,hb.trans (by linarith only [hk,show 0 ≤ (T:ℝ) from Nat.cast_nonneg T]),?_⟩
  rw [sub_eq_iff_eq_add.mp hz,map_add,map_nsmul,card_nsmul_eq_zero,zero_add]

lemma bad_count [DecidableEq K] (hs : Function.Surjective τ) (ht : Fintype.card K ≤ T) (D : Finset K) :
    ((box3 T).filter fun x => τ x ∈ D).card * Fintype.card K ≤
      (box3 (2*T:ℕ)).card * D.card := by
  choose u hu hv using label_lift hs ht
  let f (p : Triple × K) := (p.1 + u p.2, τ p.1)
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
    (D : Finset (∀ i : J, LocalField i.val)) {γ : Triple}
    (hγ : (normForm γ).natAbs = 1) :
    (((box3 T).filter fun x =>
        (fun i : J => localMap i.val (-(Qrt2.prod γ x))) ∈ D).card:ℝ) *
        Fintype.card (∀ i : J, LocalField i.val) ≤ 81*(2*(T:ℝ)+1)^4 * D.card := by
  let τ := (labelMap J).comp (-(leftMul γ))
  have hs : Function.Surjective τ := by
    apply (labelMap_onto hP).comp
    intro y
    obtain ⟨x,hx⟩ := leftMul_surj hγ (-y)
    exact ⟨x,by rw [AddMonoidHom.neg_apply,hx,neg_neg]⟩
  have hb : (((box3 T).filter fun x => τ x ∈ D).card:ℝ) * Fintype.card (LabelSpace J) ≤
      ((box3 (2*T:ℕ)).card:ℝ) * D.card := by
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr (bad_count hs hh D)
  apply hb.trans
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [box_card_nat]
  push_cast
  rw [show (81:ℝ) = 3^4 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [show 0 ≤ (T:ℝ) from Nat.cast_nonneg T]) _

end
end Qrt2.Fock

end
