import Conjectures.TriangleLogSaving.Zj04.Base

open Finset
namespace ZReg

private theorem pickBin {K : ℕ} (r B : ℝ) (n : ℕ) (S : Finset (Fin (K+1)))
    (hb : ∀ p ∈ S, -2 < x p ∧ x p ≤ -2 + n*r) (h : n * B < (S.card : ℝ)) :
    ∃ R ⊆ S, B < (R.card : ℝ) ∧ ∀ p ∈ R, ∀ q ∈ R, x p - x q ≤ r := by
  induction n generalizing S with
  | zero =>
    have hpos : 0 < S.card := by exact_mod_cast (show (0:ℝ) < S.card by simpa using h)
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    have := hb p hp
    simp at this
    exact (not_lt.mpr this.2 this.1).elim
  | succ n ih =>
    let P := fun p : Fin (K+1) => x p ≤ -2 + n*r
    by_cases he : (n:ℝ)*B < (S.filter P).card
    · obtain ⟨R,hR,hc,hd⟩ := ih (S.filter P) (fun p hp =>
        ⟨(hb p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩) he
      exact ⟨R,hR.trans (filter_subset P S),hc,hd⟩
    · refine ⟨S.filter (fun p => ¬P p), filter_subset _ _, ?_, ?_⟩
      · have eq := card_filter_add_card_filter_not (s := S) P
        have eq' := congrArg Nat.cast (α := ℕ) (β := ℝ) eq
        rw [Nat.cast_add] at eq'
        rw [Nat.cast_succ] at h
        linarith
      · intro p hp q hq
        have hhi := (hb p (mem_filter.mp hp).1).2
        have hlo : -2 + n*r < x q := lt_of_not_ge (mem_filter.mp hq).2
        rw [Nat.cast_succ] at hhi
        linarith

private theorem pickGreedy {K : ℕ} (d B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (S : Finset (Fin (K+1))) (h : (n:ℝ)*B < S.card)
    (hl : ∀ p ∈ S, ((S.filter (fun q => |x q - x p| ≤ d)).card : ℝ) ≤ B) :
    ∃ w : Fin n → Fin (K+1), (∀ i, w i ∈ S) ∧
      (∀ i j, i < j → d ≤ x (w j) - x (w i)) := by
  induction n generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    have hpos : (0:ℝ) < S.card := lt_of_le_of_lt (by positivity) h
    obtain ⟨p,hp,hm⟩ := exists_min_image S x (card_pos.mp (by exact_mod_cast hpos))
    let P := fun q : Fin (K+1) => |x q - x p| ≤ d
    let R := S.filter (fun q => ¬P q)
    have hs : R ⊆ S := filter_subset _ _
    have hc : (n:ℝ)*B < R.card := by
      have eq : ((S.filter P).card : ℝ) + R.card = S.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := S) P
      have hle : ((S.filter P).card : ℝ) ≤ B := hl p hp
      rw [Nat.cast_succ] at h
      linarith
    have hR : ∀ q ∈ R, ((R.filter (fun u => |x u - x q| ≤ d)).card : ℝ) ≤ B := by
      intro q hq
      refine le_trans ?_ (hl q (hs hq))
      exact Nat.cast_le.mpr (card_le_card (fun u hu =>
        mem_filter.mpr ⟨hs (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩))
    obtain ⟨w,hw,hd⟩ := ih R hc hR
    refine ⟨Fin.cons (α := fun _ => Fin (K+1)) p w, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hp
      | succ i => exact hs (hw i)
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have hg : d < |x (w j) - x p| := lt_of_not_ge (mem_filter.mp (hw j)).2
          rw [abs_of_nonneg (sub_nonneg.mpr (hm _ (hs (hw j))))] at hg
          exact hg.le
        | succ i => exact hd i j (Fin.succ_lt_succ_iff.mp hij)

theorem pick (r : ℝ) (hr : 0 < r) : ∃ η : ℝ, 0 < η ∧
    ∀ (K : ℕ) (S : Finset (Fin (K+1))) (T d : ℝ), 0 < T → 0 < d →
    T / 16 ≤ S.card → (∀ p ∈ S, x p ∈ box) →
    (∀ p ∈ S, ((S.filter (fun q => |x q - x p| ≤ d)).card : ℝ) ≤ η*T) →
    ∃ w : Fin 8 → Fin (K+1), (∀ i, w i ∈ S) ∧
      (∀ i j, i < j → d ≤ x (w j) - x (w i)) ∧ x (w 7) - x (w 0) ≤ r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/r)
  have hnpos : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let η : ℝ := 1 / (256 * n)
  have heta : 0 < η := by unfold η; positivity
  refine ⟨η,heta,?_⟩
  intro K S T d hT _hD hcard hbox hl
  have hb : ∀ p ∈ S, -2 < x p ∧ x p ≤ -2 + n*r := by
    intro p hp
    have h₁ : -1 ≤ x p := (hbox p hp).1
    have h₂ : x p ≤ 0 := (hbox p hp).2
    have hnr := (div_lt_iff₀ hr).mp hn
    constructor <;> linarith
  have hc : (n:ℝ)*(8*(η*T)) < S.card := by
    have he : (n:ℝ)*(8*(η*T)) = T / 32 := by
      unfold η
      field_simp
      ring
    linarith
  obtain ⟨R,hR,hcR,hdiam⟩ := pickBin r (8*(η*T)) n S hb hc
  have hlR : ∀ p ∈ R, ((R.filter (fun q => |x q - x p| ≤ d)).card : ℝ) ≤ η*T := by
    intro p hp
    refine le_trans ?_ (hl p (hR hp))
    exact Nat.cast_le.mpr (card_le_card (fun q hq =>
      mem_filter.mpr ⟨hR (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩))
  obtain ⟨w,hw,hsep⟩ := pickGreedy d (η*T) (by positivity) 8 R (by simpa using hcR) hlR
  exact ⟨w,fun i => hR (hw i),hsep,hdiam _ (hw 7) _ (hw 0)⟩

end ZReg
