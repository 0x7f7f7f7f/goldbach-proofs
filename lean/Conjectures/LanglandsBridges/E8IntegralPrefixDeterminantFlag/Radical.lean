import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Detect

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {k : Type} [Field k] [CharP (F k) 3] {l : Lab} {M : Mat (F k)}

theorem reduce_to_arc (s : Finset L) (hs : ∀ a ∈ s, Rt a ∧ extNeg a)
    (hadd : ∀ a ∈ s, ∀ b ∈ s, Rt (a+b) → a+b ∈ s)
    (hM : l.Roots (· ∈ s) M) (hb : Over (base k) M)
    (hr : l.Tested (reg k) M) : l.Arc M := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨a,ha,hmax⟩ := s.exists_max_image ht he
      obtain ⟨hu,hn⟩ := hs a ha
      have hcl (x : L) (hx : x ∈ s) (y : L) (hy : y ∈ s) (hrt : Rt (x+y)) :
          x+y ∈ s.erase a := by
        refine Finset.mem_erase.mpr ⟨?_,hadd x hx y hy hrt⟩
        intro he
        have h₀ := hmax x hx
        have h₁ := (hs y hy).2.1
        have he' := congrArg ht he
        rw [ht_add] at he'
        omega
      obtain ⟨N,t,hN,rfl⟩ := extract (S' := (· ∈ s.erase a)) hM hu
        (fun b _ h => or_iff_not_imp_left.mpr (fun h' => Finset.mem_erase.mpr ⟨h',h⟩))
        (by
          intro b _ h
          have hb := (Finset.mem_erase.mp h).2
          refine ⟨?_,hcl _ ha _ hb⟩
          intro he
          have hh := (hs b hb).2.1
          rw [he,ht_neg] at hh
          exact (not_lt_of_ge hn.1.le) (by omega))
      have ht : l.Tri height (ht a) (· ∈ s.erase a) N :=
        Wd.tri hN hn.1 (fun b _ _ h => ⟨hmax b (Finset.mem_erase.mp h).2,h⟩)
      have htb : t ∈ base k :=
        read_param (S:=base k) (t:=t) hu hn (Finset.notMem_erase _ _) ht (over_test hb)
      have htr : t ∈ reg k := read_param (S:=reg k) (t:=t) hu hn (Finset.notMem_erase _ _) ht hr
      have h₁ := hb.mul (X_over (l:=l) ((base k).neg_mem htb) a)
      have h₂ := tested_mul hr (X_over (l:=l) ((reg k).neg_mem htr) a)
      rw [mul_assoc,l.X_add hu,add_neg_cancel,l.X_zero,mul_one] at h₁ h₂
      have hn' := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun x hx => hs _ (Finset.mem_erase.mp hx).2)
        (fun x hx y hy => hcl x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2) hN h₁ h₂
      exact hn'.mul (.single hu ⟨htb,htr⟩)
    · exact hM.mono (fun a _ _ ha => False.elim (he ⟨a,ha⟩))

theorem arc_of_test (h : l.Neg M) (hr : l.Tested (reg k) M) : l.Arc M := by
  let s := (Finset.univ.image l.a).filter extNeg
  have he (a : L) : a ∈ s ↔ Rt a ∧ extNeg a := by
    simp [s,← l.full,Set.mem_range]
  refine reduce_to_arc s (fun a ha => (he a).mp ha) ?_ ?_ (neg_over h) hr
  · intro a ha b hb hr
    obtain ⟨h₁,h₂⟩ := (he a).mp ha
    obtain ⟨h₃,h₄⟩ := (he b).mp hb
    exact (he _).mpr ⟨hr,neg_add h₁ h₃ h₂ h₄ hr⟩
  · exact h.mono (fun a _ ha hn => (he a).mpr ⟨ha,hn.1⟩)

end Flag8.Lab
