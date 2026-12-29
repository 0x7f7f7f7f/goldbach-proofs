import Conjectures.TriangleLogSaving.Ec03.Support
import Mathlib.Combinatorics.Pigeonhole

open Finset Real
noncomputable section
namespace EC03

private theorem collect {α : Type} (S : Finset α) (f : α → ℕ) (L : ℕ)
    (hL : 0 < L) (hs : 0 < S.card) (hf : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ L) :
    ∃ m : ℕ, (S.filter fun x => f x = m).Nonempty ∧
    S.card ≤ L * (S.filter fun x => f x = m).card := by
  have h := fun x hx => mem_Icc.mpr (hf x hx)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hb : (Icc 1 L).card • ((S.card:ℝ)/L) ≤ (S.card:ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_div_cancel₀ _ hl.ne']
  obtain ⟨m,_,hm⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to h
    (nonempty_Icc.mpr hL) hb
  rw [div_le_iff₀ hl,mul_comm] at hm
  have h' : S.card ≤ L*(S.filter fun x => f x = m).card := by exact_mod_cast hm
  refine ⟨m,card_pos.mp ?_,h'⟩
  exact Nat.pos_of_mul_pos_left (hs.trans_le h')

variable {U R Y Z d P z : ℕ} {D E : Finset (ℕ × ℕ)} [Fact P.Prime]

theorem Sample.concentrate (h : Sample U R Y Z d P z D E) :
    ∃ n : ℕ, ∃ T : Finset (ZMod P × ZMod P),
      T.Nonempty ∧ T ⊆ pool Y R Z d z D E ∧
      (∀ x ∈ T, center z x.1.val x.2.val = n) ∧
      (pool (P:=P) Y R Z d z D E).card ≤ 10*Y^2000*T.card := by
  let S := pool (P:=P) Y R Z d z D E
  let f := fun x : ZMod P × ZMod P => 3*x.1.val+z*x.2.val
  have s := h.par.sc
  have hs : 0 < S.card := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn := h.size
    unfold S at hz
    rw [hz,Nat.cast_zero,mul_zero,zero_mul] at hn
    have hu := h.par.upos
    have hy := s.ypos
    exact hn.not_gt (by positivity)
  have hf (x) (hx : x ∈ S) : 1 ≤ f x ∧ f x ≤ 10*Y^2000 := by
    have fr := (h.extract x hx).1
    have h₁ := fr.ub
    have h₂ := fr.vb
    have h₃ := fr.xpos
    unfold f
    omega
  obtain ⟨m,hm,hc⟩ := collect S f (10*Y^2000) (Nat.mul_pos (by decide) (s.ypow _)) hs hf
  refine ⟨3*(z+2)*m,S.filter (fun x => f x = m),hm,filter_subset _ _,?_,hc⟩
  exact fun x hx => congrArg (fun y => 3*(z+2)*y) (mem_filter.mp hx).2

end EC03
