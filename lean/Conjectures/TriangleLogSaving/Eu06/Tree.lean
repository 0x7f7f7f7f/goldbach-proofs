import Conjectures.TriangleLogSaving.Eu06.Split
open Finset Real
open scoped Classical
noncomputable section
namespace EU6.Cost
variable {α β : Type} {d k : ℕ}
variable {A : Finset α} {f : Fin d → α → ℝ} {p : α → Color d}
    {W : Color d → Finset (Finset α)}

structure Size (k d : ℕ) : Prop where
  low : 100 ≤ k
  eq : d = 4*k*100000000000000
  fit : 1000000*log ((d:ℝ)+1) ≤ k / 200000000000000

lemma Size.dim (hd : Size k d) : 0 < d := by rw [hd.eq]; have := hd.low; positivity

lemma size_exists : ∃ k d, Size k d := by
  refine ⟨10^100,4*(10^100)*100000000000000,by
    constructor
    · norm_num
    · rfl
    · have hh : (↑(4*(10^100)*100000000000000 : ℕ):ℝ)+1 ≤ 10^200 := by norm_num
      have h := log_le_log (by positivity) hh
      rw [log_pow] at h
      norm_num at h ⊢
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]⟩

lemma little (hd : Size k d) (ha : A.Nonempty)
    (hs : loss A p < cnt A * (1000000 * log ((d:ℝ)+1))) :
    cnt (light A p k) ≤ cnt A/100000000000000 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hd.low)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)/2 by positivity)
  exact (light_loss p k).trans ((hs.le.trans
    (mul_le_mul_of_nonneg_left hd.fit (nn _))).trans_eq (by ring))

private lemma small_sum (hd : Size k d) (ha : A.Nonempty)
    (hw : Grid f W) (hm : monot A f p)
    (hs : loss A p < cnt A * (1000000 * log ((d:ℝ)+1))) :
    ∃ j, charge W A (fun x => p x j) ≤ amount d * cnt A / 3000000 := by
  have hr : cnt (rare (heavy A p k) k) ≤ amount d / 100000000000000 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    unfold cnt amount
    exact_mod_cast rare_count hd.low (heavy_size p k ha)
  have hl := little hd ha hs
  have he : (4:ℝ)*k = d / 100000000000000 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast hd.eq.symm
  have pos := amount_pos d
  have hh := nn A
  have hv := avg_bound hw hm k
  rw [he] at hv
  have hc : (∑ j, charge W A (fun x => p x j)) ≤
      ∑ _j : Fin d, amount d * cnt A / 3000000 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact hv.trans (by
      have hh₁ := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ amount d * (d:ℝ) by positivity)
      have hh₂ := mul_le_mul_of_nonneg_left hr
        (show 0 ≤ (d:ℝ)*cnt A by positivity)
      linarith only [hh₁,hh₂,show 0 ≤ amount d * (d:ℝ) * cnt A by positivity])
  have : NeZero d := ⟨hd.dim.ne'⟩
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hc
  exact ⟨i,hi⟩

def pot (W : Color d → Finset (Finset α)) (A : Finset α) :=
  ∑ v, ∑ C ∈ W v, phi (A ∩ C)
def rate (d : ℕ) := amount d / 1000000

lemma rec_step [Fintype β] [DecidableEq β] (q : α → β)
    (hc : charge W A q ≤ rate d * loss A q)
    (hh : ∀ b, pot W (fiber A q b) ≤ rate d * phi (fiber A q b)) :
    pot W A ≤ rate d * phi A := by
  have h : charge W A q = pot W A - ∑ b, pot W (fiber A q b) := by
    have hid (b : β) (C : Finset α) : fiber A q b ∩ C = fiber (A ∩ C) q b := by
      ext x; simp [fiber,and_assoc,and_left_comm,and_comm]
    unfold charge loss pot
    simp_rw [hid,sum_sub_distrib]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun b v => ∑ C ∈ W v, phi (fiber (A ∩ C) q b))]
    exact congrArg (_ - ·) (sum_congr rfl fun _ _ => sum_comm)
  rw [h,loss,mul_sub] at hc
  have hsum := sum_le_sum (s:=univ) fun b _ => hh b
  rw [← mul_sum] at hsum
  linarith

lemma upper (hd : Size k d) (hw : Grid f W) (A : Finset α) :
    pot W A ≤ rate d * phi A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : 2 ≤ A.card
    · have ha : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨p,hp⟩ := Classical.axiomOfChoice (fun j => median A hA (f j))
      let q : α → Color d := fun x j => p j x
      have hm : monot A f q := fun j => (hp j).2
      have hs (j : Fin d) (b : Bool) : fiber A (p j) b ⊂ A :=
        ⟨filter_subset _ _,fun he => by
          have h := (hp j).1 b
          have hh := card_le_card he
          omega⟩
      by_cases hl : loss A q < cnt A * (1000000*log ((d:ℝ)+1))
      · obtain ⟨j,hj⟩ := small_sum hd ha hw hm hl
        refine rec_step (p j) ?_ (fun b => ih _ (hs j b))
        exact hj.trans ((show amount d * cnt A / 3000000 = rate d * (cnt A/3) by
          unfold rate; ring).le.trans (mul_le_mul_of_nonneg_left
            (balanced_loss (p j) (hp j).1) (div_nonneg (amount_pos d).le (by norm_num))))
      refine rec_step q ?_ ?_
      · exact (whole_bound hw hm).trans ((show amount d * cnt A * log ((d:ℝ)+1) =
          rate d * (cnt A * (1000000*log ((d:ℝ)+1))) by unfold rate; ring).le.trans
          (mul_le_mul_of_nonneg_left (le_of_not_gt hl) (div_nonneg (amount_pos d).le (by norm_num))))
      intro b
      let j : Fin d := ⟨0,hd.dim⟩
      exact ih _ (Finset.ssubset_of_subset_of_ssubset (fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1, congrFun (mem_filter.mp hx).2 j⟩) (hs j (b j)))
    have hzero (B : Finset α) (ht : B ⊆ A) : phi B = 0 := by
      have h := card_le_card ht
      rcases show B.card = 0 ∨ B.card = 1 by omega with h|h <;> simp [phi,cnt,h]
    have hzero' (C : Finset α) : phi (A ∩ C) = 0 := hzero _ inter_subset_left
    simp only [pot,hzero',sum_const_zero,hzero A (Subset.refl _),mul_zero,le_refl]

end EU6.Cost
