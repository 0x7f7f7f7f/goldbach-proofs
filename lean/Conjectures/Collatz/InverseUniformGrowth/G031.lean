import Conjectures.Collatz.InverseUniformGrowth.G032
section
 

noncomputable section
namespace MathFind.Bridge

open Real Ternary.Cover


 
theorem transport_plan {ok ok' : ℕ → ℕ → Prop} {a b s H : ℕ} {xs : Plan}
    (f : ℕ → ℕ) (hsa : s ≤ a)
    (hlen : ∀ l r, s ≤ l → l ≤ r → r ≤ b → f l ≤ f r ∧ f r - f l = r-l)
    (hpred : ∀ l r, s ≤ l → l < r → r ≤ b → ok l r → ok' (f l) (f r))
    (h : Legal ok H a b xs) :
    ∃ ys, Legal ok' H (f a) (f b) ys ∧ covered ys = covered xs ∧
      price logSegment logGap (f a) ys = price logSegment logGap a xs := by
  induction xs generalizing a with
  | nil => exact ⟨[],(hlen a b hsa h le_rfl).1,rfl,rfl⟩
  | cons y xs ih =>
    obtain ⟨l,r⟩ := y
    obtain ⟨hal,hlr,hs,hb,ht⟩ := h
    have hsl := hsa.trans hal
    have hrb := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    obtain ⟨hfl,hgap⟩ := hlen a l hsa hal (hlr.le.trans hrb)
    have hseg := (hlen l r hsl hlr.le hrb).2
    have hOK := hpred l r hsl hlr hrb hb
    obtain ⟨ys,hv,hcov,hpr⟩ := ih (hsl.trans hlr.le) ht
    refine ⟨(f l,f r)::ys,⟨hfl,by omega,by omega,hOK,hv⟩,?_,?_⟩
    · rw [covered,covered,hseg,hcov]
    · rw [price,price,hgap,hseg,hpr]

theorem transport_cover_le {ok ok' : ℕ → ℕ → Prop} {a b H : ℕ} {ε : ℝ}
    (f : ℕ → ℕ) (hab : a ≤ b)
    (hlen : ∀ l r, a ≤ l → l ≤ r → r ≤ b → f l ≤ f r ∧ f r - f l = r-l)
    (hpred : ∀ l r, a ≤ l → l < r → r ≤ b → ok l r → ok' (f l) (f r)) :
    S ok ε H a b ≤ S ok' ε H (f a) (f b) := by
  obtain ⟨xs,⟨hl,hp⟩,he⟩ := best_attained ok logSegment logGap ε H hab
  obtain ⟨ys,hv,hcov,hpr⟩ := transport_plan f le_rfl hlen hpred hl
  unfold S
  rw [← he, ← hcov]
  exact le_best ⟨hv,by rwa [hpr,hcov]⟩


 
theorem rebase_cover {ok ok' : ℕ → ℕ → Prop} {a n : ℕ}
    (h : ∀ l r, l < r → r ≤ n → (ok l r ↔ ok' (a+l) (a+r))) (H : ℕ) (ε : ℝ) :
    S ok ε H 0 n = S ok' ε H a (a+n) := by
  apply le_antisymm
  · have hl := transport_cover_le (ok := ok) (ok' := ok') (H := H) (ε := ε)
      (fun i => a+i) (Nat.zero_le n) (fun _ _ _ _ _ => by omega)
      (fun l r _ hlr hr => (h l r hlr hr).mp)
    simpa only [Nat.add_zero] using hl
  · have hp (l r : ℕ) (hl : a ≤ l) (hlr : l < r) (hr : r ≤ a+n) :
        ok' l r → ok (l-a) (r-a) := by
      have he := h (l-a) (r-a) (by omega) (by omega)
      rw [Nat.add_sub_of_le hl,Nat.add_sub_of_le (hl.trans hlr.le)] at he
      exact he.mpr
    have hr := transport_cover_le (ok := ok') (ok' := ok) (H := H) (ε := ε)
      (fun i => i-a) (Nat.le_add_right a n) (fun _ _ _ _ _ => by omega) hp
    simpa only [Nat.sub_self,Nat.add_sub_cancel_left] using hr


 
theorem count_inside {a i : ℕ} {u v : Word} (hu : u.length = a)
    (hi : i ≤ v.length) (t : Word) :
    ones (((u++v)++t).take (a+i)) = ones u + ones (v.take i) := by
  rw [List.take_append_of_le_length (show a+i ≤ (u++v).length by
          rw [List.length_append,hu]; omega),
    List.take_append,List.take_of_length_le (show u.length ≤ a+i by omega),
    hu,Nat.add_sub_cancel_left,ones_append]

theorem bad_inside {d a l r : ℕ} {u v : Word} (ha : d ∣ a) (hu : u.length = a)
    (hlr : l < r) (hr : r ≤ v.length) (t : Word) :
    bad d v l r ↔ bad d ((u++v)++t) (a+l) (a+r) := by
  simp only [bad,high,Nat.dvd_add_right ha,count_inside hu hr t,
    count_inside hu (hlr.le.trans hr) t,Nat.add_sub_add_left]

theorem gapWeight_reset {d a b : ℕ} {u v : Word}
    (hab : a ≤ b) (ha : d ∣ a) (hu : u.length = a) (hv : v.length = b-a)
    (t : Word) (H : ℕ) (ε A : ℝ) :
    gapWeight d H a b ε A ((u++v)++t) = exp (-A*cover d H (b-a) ε v) := by
  have he := rebase_cover (ok := bad d v) (ok' := bad d ((u++v)++t)) (a := a)
    (n := b-a) (fun _ _ hlr hr => bad_inside ha hu hlr (hr.trans hv.ge) t) H ε
  rw [Nat.add_sub_of_le hab] at he
  unfold gapWeight cover
  rw [he]


 
theorem gapSections_local {d H : ℕ} {ε A K : ℝ}
    (hl : ∀ N : ℕ, d ∣ N → ∀ (j : ℕ) (x : ℤ),
       avg N (fun w => exp (-A*cover d H N ε w)*probe (min j (ones w)) x w) ≤ K) :
    GapSections d H ε A K := by
  intro a b hab ha hb u hu
  refine ⟨fun v => exp (-A*cover d H (b-a) ε v),fun _ => (exp_pos _).le,?_,
    hl (b-a) (Nat.dvd_sub hb ha)⟩
  intro v hv t
  exact (gapWeight_reset hab ha hu hv t H ε A).le

theorem gapSections_of_local {d H : ℕ} {ε A K : ℝ}
    (_hd : 0 < d)
    (hl : ∀ N : ℕ, d ∣ N → ∀ (j : ℕ) (x : ℤ),
       avg N (fun w => exp (-A*cover d H N ε w)*probe (min j (ones w)) x w) ≤ K) :
    GapSections d H ε A K :=
  gapSections_local hl

end MathFind.Bridge
end
end
