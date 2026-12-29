import Mathlib
import Conjectures.TriangleLogSaving.Dg03.Finish
import Conjectures.TriangleLogSaving.Dg03.Brun
import Conjectures.TriangleLogSaving.Dg03.VdC

/- The denominator is expanded with falling factorials. To estimate their
tails we apply the same argument to the centered indicator of the rough
set. A sieve majorant transfers a second moment to the full interval
after deleting the distinguished point. The full classes there are
periodic, so the additive large sieve bounds their variance. -/
open Filter

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem Conjectures.TriangleLogSaving.Dg03 : (open scoped Classical in
let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let L := fun x : ℕ => (ArithmeticFunction.liouville x : ℝ)
∀ ε : ℝ, 0 < ε → ∃ X : ℕ, 8 ≤ X ∧ ∀ N : ℕ, X ≤ N → Even N →
 let J := (Finset.Icc 1 (N-1)).filter fun x =>
   N ≤ 3*x ∧ 3*x ≤ 2*N ∧ rough N x ∧ rough N (N-x)
 let M := J.card
 let S := (Finset.Ico M (2*M)).filter Nat.Prime
 let f := fun x : ℕ => L x - (∑ z ∈ J, L z)/(M:ℝ)
 let H := fun p x : ℕ => J.filter fun y => y % p = x % p
 let D := if 2 ≤ M ∧ S.Nonempty then
   (∑ p ∈ S, |∑ x ∈ J, ∑ y ∈ (H p x).erase x,
       f x * f (N-y) / ((H p x).card:ℝ)|) / (S.card:ℝ)
   else 0
 D ≤ ε * (N:ℝ) / (Real.log N)^2) := by
  classical
  intro rough L ε hε
  obtain ⟨n₁,h₁⟩ := Dg03.brun
  obtain ⟨n₂,h₂⟩ := Dg03.mix
  obtain ⟨m₀,hp⟩ := Dg03.prime_mass
  obtain ⟨r,hr⟩ := exists_nat_gt (64 / ε)
  obtain ⟨T,ht⟩ := eventually_atTop.mp Dg03.large_eventually
  obtain ⟨V,hv⟩ := eventually_atTop.mp (Dg03.R_top.eventually (eventually_ge_atTop r))
  refine ⟨8+n₁+n₂+m₀^2+T+V, by omega, ?_⟩
  intro N hN _ J M S f H D
  have u := ht N (by omega)
  obtain ⟨ν, hν, hl⟩ := h₁ N (by omega)
  have he : 64 ≤ ε * (Dg03.R N : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hr).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv N (by omega))) hε.le)
  have hJ : J ⊆ Dg03.X N := by
    intro x hx
    have t := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr (by omega)
  have ha (x : ℕ) (hx : x ∈ J) : 1 ≤ Dg03.dens N * ν x := by
    obtain ⟨h,_,_,ha,hb⟩ := Finset.mem_filter.mp hx
    have h₀ := hl x h ha hb
    have hr' := u.rp
    have hl' := u.lp
    rw [Dg03.dens, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact (div_le_iff₀ (by positivity)).mp h₀ |>.trans (mul_comm _ _).le
  exact Dg03.finish u hν (h₂ N (by omega) ν hν) hJ ha
    (fun hm => hp J.card (u.sqrt_le hm (by omega))) hε he
