import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallTrack

noncomputable section
open scoped Classical
namespace HRC
open EIC
open ERL (F)
open Fund

variable {n : ℕ} {k : Type} [Field k]

-- Every relative diagonal factor centralizes the entire row word.
private theorem shift_rows (hn : n = 2 ∨ n = 3) (i j : Fin n) (l : List (E n k))
    (hl : ∀ p ∈ l, p.1 ≠ p.2.1) (g : Op (F k)) (hg : Commute (scale k (delta j - delta i)) g) :
    Commute (scale k (delta j - delta i))
      ((l.map incRow).foldl (fun m p => x p.1 p.2 * m) g) := by
  induction l generalizing g with
  | nil => exact hg
  | cons p l ih =>
    rw [List.map_cons,List.foldl_cons]
    apply ih (fun e he => hl _ (List.mem_cons_of_mem _ he))
    apply Commute.mul_right _ hg
    exact scale_comm _ (Aroot_rt hn (hl p (List.mem_cons_self ..)))
      (delta_diff_orth hn j i p.1 p.2.1) _

private theorem shift_word (hn : n = 2 ∨ n = 3) (i j : Fin n) (q : ℕ) (l : List (E n k))
    (hl : ∀ p ∈ l, p.1 ≠ p.2.1) :
    Commute (scale k (q • (delta j - delta i))) (word (l.map incRow)) := by
  induction q with
  | zero =>
    rw [zero_smul,scale_zero]
    exact Commute.one_left _
  | succ q ih =>
    rw [succ_nsmul,scale_add]
    exact ih.mul_left (shift_rows hn i j l hl 1 (Commute.one_right _))

private theorem body_shift (hn : n = 2 ∨ n = 3) (i j : Fin n) (h : T n k)
    (hh : ∀ l ∈ h, ∀ p ∈ l, p.1 ≠ p.2.1) :
    body i h = body j h * scale k (h.length • (delta j - delta i)) := by
  induction h with
  | nil => simp [body,scale_zero]
  | cons l h ih =>
    have he : h.length • (delta j - delta i) + beta i =
        beta j + (h.length + 1) • (delta j - delta i) := by
      rw [succ_nsmul]
      unfold beta
      abel
    have hc := shift_word hn i j (h.length+1) l (hh _ (List.mem_cons_self ..))
    rw [body,body,List.length_cons,ih (fun e he => hh _ (List.mem_cons_of_mem _ he)),
      mul_assoc,← mul_assoc (scale k _),← scale_add,he,scale_add]
    simp only [mul_assoc,hc.eq]

theorem large_indep (hn : n = 2 ∨ n = 3) (q : ℕ) (i j : Fin n) (h : T n k)
    (hh : flag q h) : large q i h = large q j h := by
  rw [large_body,large_body,body_shift hn i j h hh.2,hh.1,mul_assoc,← scale_add,← smul_add,
    sub_add_cancel]

end HRC
