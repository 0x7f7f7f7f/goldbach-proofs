import Conjectures.TriangleLogSaving.Dg03.Variance

namespace Dg03

open Finset
noncomputable section

def Mixing (N : ℕ) (ν : ℤ → ℝ) : Prop :=
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2 * K N →
    ∀ (h : ι → ℤ) (pick : ι → Bool) (f : ι → ℤ → ℝ) (w : ℤ → ℤ → ℝ),
      (∀ i, h i ≠ 0 ∧ |h i| ≤ (L N : ℤ)^3) →
      (∀ i x, |f i x| ≤ 1) → (∀ d e, |w d e| ≤ 1) →
      |∑ x ∈ I N, (ν x - 1) *
        ∑ d ∈ I N, ∑ e ∈ I N, w d e *
          ∏ i, f i (x + h i * (if pick i then d else e))| ≤
        (N : ℝ)^3 / (L N : ℝ) ^ R N

def Atom (N : ℕ) (S : Finset ℕ) (G : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ K N ∧
    ∃ (h : ι → ℤ) (f : ι → ℤ → ℝ) (w : ℕ → ℝ),
      (∀ i, h i ∈ steps N) ∧ (∀ i x, |f i x| ≤ 1) ∧ bounded S w ∧
      ∀ x, G x = ∑ p ∈ S, w p * ∏ i, f i (x + h i * p)

variable {N : ℕ} {J S : Finset ℕ} {ν : ℤ → ℝ} {G G' : ℕ → ℝ}

lemma Atom.abs (ha : Atom N S G) (x : ℕ) : |G x| ≤ S.card := by
  classical
  obtain ⟨ι,iι,_,h,f,w,_,hf,hw,e⟩ := ha
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ S, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      rw [abs_mul, abs_prod]
      have hprod : (∏ i, |f i (x+h i*p)|) ≤ ∏ _ : ι, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hf _ _
      simpa using mul_le_mul (hw _ hp) hprod
        (prod_nonneg fun _ _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := by simp

lemma Atom.mean (ha : Atom N S G) (hn : 0 < (N:ℝ)) (hs : 0 < (S.card:ℝ)) :
    Atom N S (fun _ => avg N G) := by
  classical
  have hab : |avg N G| ≤ (S.card:ℝ) := by
    rw [avg, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const, Xcard, nsmul_eq_mul, mul_comm] using
      sum_le_sum (s := X N) (g := fun _ => (S.card:ℝ)) (fun x _ => ha.abs x)
  refine ⟨Fin 0, inferInstance, by simp, fun _ => 0, fun _ _ => 0,
    fun _ => avg N G / S.card, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
  · intro _ _
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact hab
  · intro x
    simp [mul_div_cancel₀ _ hs.ne']

lemma steps_bounds {x : ℤ} (hx : x ∈ steps N) :
    x ≠ 0 ∧ |x| ≤ (L N:ℤ)^3 := by
  obtain ⟨h,hx⟩ := mem_erase.mp hx
  exact ⟨h,(abs_le.mpr (mem_Icc.mp hx)).trans (by exact_mod_cast Wle N)⟩

def err (N : ℕ) := (N : ℝ)^3 / (L N : ℝ) ^ R N
def pair (N : ℕ) (ν : ℤ → ℝ) (G G' : ℕ → ℝ) :=
  ∑ x ∈ X N, (ν x - 1) * (G x * G' x)

set_option maxHeartbeats 800000 in
lemma atom_pair (hν : Mixing N ν) (hs : S ⊆ X N) (ha : Atom N S G) (hb : Atom N S G') :
    |pair N ν G G'| ≤ err N := by
  classical
  obtain ⟨ι,iι,hi,h,f,w,hh,hf,hw,e⟩ := ha
  obtain ⟨κ,iκ,hj,k,g,v,hk,hg,hv,e'⟩ := hb
  let b (d e : ℤ) : ℝ := (if d.toNat ∈ S then w d.toNat else 0) *
    (if e.toNat ∈ S then v e.toNat else 0)
  have hb' (d e : ℤ) : |b d e| ≤ 1 := by
    unfold b
    split_ifs with hd he <;> try simp only [mul_zero, zero_mul, abs_zero, zero_le_one]
    rw [abs_mul]
    exact mul_le_one₀ (hw _ hd) (abs_nonneg _) (hv _ he)
  have t := hν (ι ⊕ κ) (by rw [Fintype.card_sum]; omega)
    (Sum.elim h k) (Sum.elim (fun _ => true) (fun _ => false)) (Sum.elim f g) b
    (by rintro (i|i); exact steps_bounds (hh i); exact steps_bounds (hk i))
    (by rintro (i|i); exact hf i; exact hg i) hb'
  refine le_trans (le_of_eq ?_) t
  rw [sum_int]
  unfold pair
  congr 1
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [e, e', sum_mul_sum, sum_int]
  symm
  rw [← sum_subset hs (by
    intro d _ hd
    simp [b, hd])]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_int, ← sum_subset hs (by
    intro y _ hy
    simp [b, hy])]
  refine sum_congr rfl fun y hy => ?_
  rw [Fintype.prod_sum_type]
  simp only [b, Int.toNat_natCast, hd, hy, ite_true, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false]
  ring

lemma centered_pair (u : Setup N J ν) (hν : Mixing N ν)
    (ha : Atom N (primes J.card) G) (hb : Atom N (primes J.card) G') :
    |pair N ν (ctr N G) (ctr N G')| ≤ 4 * err N := by
  have a := ha.mean u.np u.sp
  have b := hb.mean u.np u.sp
  have he : pair N ν (ctr N G) (ctr N G') =
      pair N ν G G' - pair N ν (fun _ => avg N G) G' -
      pair N ν G (fun _ => avg N G') + pair N ν (fun _ => avg N G) (fun _ => avg N G') := by
    simp only [pair, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold ctr; ring
  rw [he]
  have h₁ := abs_le.mp (atom_pair hν u.Sle ha hb)
  have h₂ := abs_le.mp (atom_pair hν u.Sle a hb)
  have h₃ := abs_le.mp (atom_pair hν u.Sle ha b)
  have h₄ := abs_le.mp (atom_pair hν u.Sle a b)
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
lemma sum_pair {ι : Type} [Fintype ι] (u : Setup N J ν) (hν : Mixing N ν)
    (F : ι → ℕ → ℝ) (ha : ∀ i, Atom N (primes J.card) (F i))
    (he : ∀ x ∈ X N, G x = ∑ i, F i x) :
    |pair N ν (ctr N G) (ctr N G)| ≤ (Fintype.card ι : ℝ)^2 * (4 * err N) := by
  have h₀ : avg N G = ∑ i, avg N (F i) := by
    rw [avg, sum_congr rfl he, sum_comm]
    simp only [avg, div_eq_mul_inv, sum_mul]
  have h₁ (x : ℕ) (hx : x ∈ X N) : ctr N G x = ∑ i, ctr N (F i) x := by
    simp only [ctr, he x hx, h₀, sum_sub_distrib]
  have e : pair N ν (ctr N G) (ctr N G) =
      ∑ i, ∑ j, pair N ν (ctr N (F i)) (ctr N (F j)) := by
    unfold pair
    calc
      _ = ∑ x ∈ X N, ∑ i, ∑ j, (ν x - 1) * (ctr N (F i) x * ctr N (F j) x) := by
        refine sum_congr rfl fun x hx => ?_
        rw [h₁ x hx, sum_mul_sum]
        simp only [mul_sum]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, 4 * err N := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun j _ => centered_pair u hν (ha i) (ha j)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end
end Dg03
