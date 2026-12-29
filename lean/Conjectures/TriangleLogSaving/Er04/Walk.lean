import Conjectures.TriangleLogSaving.Er04.Core
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace ER4

open Finset

/-- A small prime from the first label cannot divide the sum when the
second label has no small prime and its large prime exceeds the cutoff. -/
private theorem supported_prime {n a b p q l : ℕ}
    (hsum : a*p + b*q = n) (hq : q.Prime) (hq2 : n < q^2)
    (hb : small n b = {1}) (hl : l.Prime) (hmem : l ∈ small n a) :
    Nat.Coprime n l := by
  apply Nat.Coprime.symm
  apply hl.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨_, hcut, ha⟩ := mem_small.mp hmem
  have hd' : l ∣ b*q := by
    rw [← hsum] at hd
    simpa using Nat.dvd_sub hd (dvd_mul_of_dvd_left ha p)
  rcases hl.dvd_mul.mp hd' with h | h
  · have hm : l ∈ small n b := mem_small.mpr ⟨hl.pos, hcut, h⟩
    rw [hb] at hm
    exact hl.ne_one (mem_singleton.mp hm)
  · have he := (Nat.prime_dvd_prime_iff_eq hl hq).mp h
    rw [he] at hcut
    exact hq2.not_ge ((Nat.pow_le_pow_right hq.pos (by decide : 2 ≤ 16)).trans
      (cut_iff.mp hcut))

private theorem supported_lcm {n a b p q : ℕ} {D : Finset ℕ}
    (hsum : a*p + b*q = n) (hq : q.Prime) (hq2 : n < q^2)
    (hb : small n b = {1}) (hD : small n a = D)
    (hpos : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ D = {1,u,v}) :
    Nat.Coprime n (D.lcm id) := by
  obtain ⟨u, v, hu, hv, _, hs⟩ := hpos
  have hU := supported_prime hsum hq hq2 hb hu (by rw [hD, hs]; simp)
  have hV := supported_prime hsum hq hq2 hb hv (by rw [hD, hs]; simp)
  apply (hU.mul_right hV).of_dvd_right
  rw [hs]
  apply Finset.lcm_dvd
  intro d hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact one_dvd _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

private theorem neutral_lcm {n a : ℕ} (h : small n a = {1}) :
    Nat.Coprime n ((small n a).lcm id) := by
  rw [h]
  simp

/-- At each double positive position one can move backwards along a row
and forwards along a column, including through the wrap at position zero. -/
private theorem neighbours : ∀ i : Fin 12, i.val % 4 = 0 →
    (i-1).val % 4 = 3 ∧ (i-1).val % 2 ≠ 0 ∧ i-1+1 = i ∧
    i.val % 2 = 0 ∧ (i+1).val % 4 = 1 := by decide

/-- Every edge on the walk has admissible labels prime to the sum. -/
theorem walk_fit (n : ℕ) : (open scoped Classical in
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
let _σ : ℝ := ∏ l ∈ (Finset.Icc 3 T).filter (fun l => l.Prime ∧ l ∣ n),
 ((l:ℝ)-1)/((l:ℝ)-2)
let walk12 := fun r : (Fin 12 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ∀ i : Fin 12, allowed (r i) ∧
  (if i.val % 4 = 0 ∨ i.val % 4 = 3 then pos (r i).1.1 else neg (r i).1.1) ∧
  (if i.val % 4 < 2 then pos (r i).1.2 else neg (r i).1.2) ∧
  (if i.val % 2 = 0 then sc (r i) = sc (r (i+1)) else sr (r i) = sr (r (i+1)))
∀ r, walk12 r → ∀ i, Fit n (r i)) := by
  classical
  intro L m J E c sig sr sc pos neg allowed T _σ walk12 r hr i
  have tagged {x : ℕ} (h : pos x ∨ neg x) : ∃ t ∈ tags (cut n), small n x = label t := by
    rcases h with h | h
    · obtain ⟨t,ht,heq⟩ := tag_from (n := n) (a := x) h.2
      exact ⟨t, tag_mem ht, heq⟩
    · exact ⟨(1,1), tag_neutral _, h.2.trans label_neutral.symm⟩
  obtain ⟨⟨he,_,_,ha,hb⟩,hl,hright,hstep⟩ := hr i
  obtain ⟨heJ, hsum, _, hp, hq, hp2, hq2, _⟩ := mem_filter.mp he
  obtain ⟨haJ, hbJ⟩ := mem_product.mp (mem_product.mp heJ).1
  refine ⟨(mem_Icc.mp haJ).1, (mem_Icc.mp hbJ).1, hsum, hp, hq, hp2, hq2,
    tagged ha, tagged hb, ?_⟩
  by_cases hi : i.val % 4 = 0
  · obtain ⟨hprev, hodd, hback, heven, hnext⟩ := neighbours i hi
    rw [ite_eq_left (Or.inl hi)] at hl
    rw [ite_eq_left (show i.val % 4 < 2 by omega)] at hright
    rw [ite_eq_left heven] at hstep
    obtain ⟨hf, _, hnf, hrow⟩ := hr (i-1)
    rw [ite_eq_right hodd, hback] at hrow
    rw [ite_eq_right (show ¬ (i-1).val % 4 < 2 by omega)] at hnf
    obtain ⟨hg, hng, _⟩ := hr (i+1)
    rw [ite_eq_right (show ¬ ((i+1).val % 4 = 0 ∨ (i+1).val % 4 = 3) by omega)] at hng
    obtain ⟨_, hfSum, _, _, hqf, _, hqf2, _⟩ := mem_filter.mp hf.1
    obtain ⟨_, hgSum, _, hpg, _, hpg2, _⟩ := mem_filter.mp hg.1
    exact Nat.Coprime.mul_right
      (supported_lcm hfSum hqf hqf2 hnf.2 (congrArg Prod.snd hrow) hl.2)
      (supported_lcm ((Nat.add_comm _ _).trans hgSum) hpg hpg2 hng.2
        (congrArg Prod.snd hstep.symm) hright.2)
  · split at hl <;> split at hright
    · omega
    · exact Nat.Coprime.mul_right (supported_lcm hsum hq hq2 hright.2 rfl hl.2)
        (neutral_lcm hright.2)
    · exact Nat.Coprime.mul_right (neutral_lcm hl.2)
        (supported_lcm ((Nat.add_comm _ _).trans hsum) hp hp2 hl.2 rfl hright.2)
    · exact Nat.Coprime.mul_right (neutral_lcm hl.2) (neutral_lcm hright.2)

end ER4
