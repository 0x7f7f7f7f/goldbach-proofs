import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Windows
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Residues

open Finset
namespace Heads

variable {A D X H k T U Z : ℕ} (h : Ready A D X H k T U Z)
include h
private lemma many (n a r v : ℕ) (hn : 128*k^2 ≤ n) (hX : n ≤ X)
    (ha : a ∈ Icc 1 2) (ha' : a = head n) (hr : r ∈ range 96) (hv : v ∈ Icc 1 8)
    (hv' : ∃ e : ℕ, v = 2^e) (h3 : ¬n ≡ poly a r 0 [MOD 3])
    (hv'' : ∀ j : ℕ, poly a r j ≤ n → v ∣ n-poly a r j ∧ ((n-poly a r j)/v) % 4 = 1)
    (ht : n ∉ trouble a r v X A H k T) :
    Real.log n ^ (D-A-6) ≤ ((good D n).card:ℝ) := by
  have hk := h.kpos
  have hp : k^2 < n := by nlinarith
  have hn' : 1 ≤ n := by omega
  have hs := h.sizes n a r hn ha hr
  have hl (j : ℕ) (hj : j < T) : poly a r j < n := lt_of_le_of_lt (hs j hj).1 hp
  obtain ⟨i,hi,_,cut⟩ := cut_choice X k v n hk (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 hv' hn hX
  have hI : n ∈ Icc 1 X := mem_Icc.mpr ⟨hn',hX⟩
  unfold trouble at ht
  simp only [mem_union,not_or] at ht
  have hsq : ∑ j ∈ range T, W (n-poly a r j)^2 ≤ (T:ℝ)*H^(A+3) :=
    le_of_not_gt fun hh => ht.1.1 (mem_filter.mpr ⟨hI,hh⟩)
  have he : ∑ j ∈ range T, border k v (poly a r j) n ≤ (T:ℝ)/(2*H) :=
    le_of_not_gt fun hh => ht.1.2 (mem_filter.mpr ⟨hI,hh⟩)
  have hc : (T:ℝ)/H ≤ count (poly a r) T (i*k) n :=
    le_of_not_gt fun hh => ht.2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hI,h3,hh⟩⟩)
  have hc' : count (poly a r) T (i*k) n =
      ∑ j ∈ range T, small (n-poly a r j) (i*k) := by
    unfold count small
    refine sum_congr rfl fun j hj => sum_congr rfl fun d _ => ?_
    simp only [show (n ≡ poly a r j [MOD d]) ↔ d ∣ n-poly a r j from
      Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' (hl j (mem_range.mp hj)).le)]
  rw [hc'] at hc
  have hm : (T:ℝ)/H ≤ ∑ j ∈ range T, W (n-poly a r j) := by
    have hs' := sum_le_sum (s:=range T) fun j hj =>
      let vv := hv'' j (hl j (mem_range.mp hj)).le
      cut (poly a r j) (hs j (mem_range.mp hj)).1 vv.1 vv.2
    rw [←mul_sum,sum_add_distrib,←mul_sum] at hs'
    linarith only [hs',he,hc,show (T:ℝ)/(2*H) = T/H/2 by ring]
  apply le_trans _ (support A D n T H a r ha' h.tpos h.h hl (fun j hj => (hs j hj).2) hm hsq)
  have hH := h.h
  have hd := h.d
  have hd' : D-1 = (D-A-6)+(A+5) := by omega
  have hlog : Real.log n ≤ H := by
    have hh := h.low
    have hh' := Real.log_le_log (show (0:ℝ) < n by positivity) (show (n:ℝ) ≤ X by exact_mod_cast hX)
    linarith
  apply (le_div_iff₀ (by positivity)).mpr
  rw [h.t,Nat.cast_pow,hd',pow_add _ (D-A-6) (A+5)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Real.log_nonneg (by exact_mod_cast hn')) hlog _) (by positivity)

theorem conclusion :
    (((Icc 3 X).filter fun n => ¬16 ∣ n ∧
       ((good D n).card:ℝ) < Real.log n ^ (D-A-6)).card:ℝ) ≤
      100000000000000000 * (X:ℝ) / Real.log X ^ A := by
  let R := fun a r => (Icc 1 8).biUnion (fun v => trouble a r v X A H k T)
  let S := fun a => (range 96).biUnion (R a)
  let F := (Icc 1 2).biUnion S
  let V := 50000000000000 * (X:ℝ)/H^A
  have hr (a r : ℕ) : ((R a r).card:ℝ) ≤ 8 * V := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_ofNat] using
      many_sets (Icc 1 8) (fun v => trouble a r v X A H k T) V (trouble_le h a r)
  have hs (a : ℕ) : ((S a).card:ℝ) ≤ 96 * (8 * V) := by
    simpa only [card_range,Nat.cast_ofNat] using many_sets (range 96) (R a) (8*V) (fun r _ => hr a r)
  have hf : (F.card:ℝ) ≤ 2 * (96 * (8 * V)) := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_ofNat] using
      many_sets (Icc 1 2) S _ (fun a _ => hs a)
  have incl : ((Icc 3 X).filter fun n => ¬16 ∣ n ∧
       ((good D n).card:ℝ) < Real.log n ^ (D-A-6)) ⊆ range (128*k^2) ∪ F := by
    intro n hn
    obtain ⟨hN,h16,he⟩ := mem_filter.mp hn
    rw [mem_union,mem_range]
    refine or_iff_not_imp_left.mpr fun hnk => ?_
    obtain ⟨ha,r,hr,v,hv,h2,h3,hv'⟩ := residues n h16
    refine mem_biUnion.mpr ⟨head n,ha,mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨v,hv,?_⟩⟩⟩
    exact of_not_not fun hh => he.not_ge (many h n _ r v (le_of_not_gt hnk)
      (mem_Icc.mp hN).2 ha rfl hr hv h2 h3 hv' hh)
  have hh := h.h
  have hx := h.x
  have hk : k^2 * H^A ≤ X := calc
    _ ≤ k^2 * H^((A+5)*2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by omega))
    _ = (k * H^(A+5))^2 := by rw [mul_pow,←pow_mul]
    _ ≤ (Nat.sqrt X)^2 := Nat.pow_le_pow_left h.top _
    _ ≤ X := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  have h0 : ((range (128*k^2)).card:ℝ) ≤ 128 * (X:ℝ)/H^A := by
    rw [card_range, le_div_iff₀ (by positivity)]
    exact_mod_cast (show 128*k^2*H^A ≤ 128*X by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk)
  have hl := h.low
  have hp := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast (show 1 < X by omega))
  refine (Nat.cast_le.mpr ((card_le_card incl).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  apply le_trans (add_le_add h0 hf)
  calc
    _ ≤ 100000000000000000 * (X:ℝ)/H^A := by unfold V; field_simp; linarith
    _ ≤ _ := by gcongr; linarith
