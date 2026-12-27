import Conjectures.OddPerfect.ZelinskyZ12First313.Reduction

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! Common gap reduction for prefixes with 2φ(K)−K equal to one or three.
The equality T = 2φ(K) is obtained from the ordered support itself.
All variables are natural numbers. -/
namespace Z12Gen
open Z12Reduce

structure Param where
  c : ℕ
  d : ℕ
  x : ℕ
  B : ℕ
  g : ℕ
  k : ℕ

def Param.K (F : Param) := 15*F.c*F.d*F.x
def Param.T (F : Param) := 16*(F.c-1)*(F.d-1)*(F.x-1)
def Param.A (F : Param) (y : ℕ) := F.B*(y-1)
def Param.E (F : Param) (y : ℕ) := y-F.B
def Param.W (F : Param) (y u : ℕ) := F.E y*u-F.A y
def Param.support (F : Param) (y u v : ℕ) := [3,5,F.c,F.d,F.x,y,u,v]

structure Valid (F : Param) : Prop where
  Bgt : 1 < F.B
  Beven : Even F.B
  gpos : 0 < F.g
  klt : F.k < F.B
  gk : F.g*F.k = 3
  K : F.K = F.g*(F.B-1)
  T : F.T = F.g*F.B

structure Case (F : Param) (n y u v : ℕ) : Prop where
  valid : Valid F
  n2 : 2 ≤ n
  prim : Primitive n
  bad : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p
  gap : rad n = 2*(rad n).totient + 3
  primes : (F.support y u v).toFinset = n.primeFactors
  nodup : (F.support y u v).Nodup
  product : rad n = F.K*y*(u*v)
  yp : y.Prime
  yo : Odd y
  yu : y ≤ u
  uv : u ≤ v
  yB : F.B < y
  sum : F.E y*(u*v) + F.A y + F.k = F.A y*(u+v)
  uLo : F.A y < F.E y*u
  uHi : F.E y*u ≤ 2*F.A y
  wOdd : Odd (F.W y u)
  eq : F.W y u * v + F.k = F.A y*(u-1)

variable {F : Param} {n y u v : ℕ}

theorem case_of (hf : Valid F)
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,F.c,F.d,F.x,y,u,v].toFinset = n.primeFactors)
    (hord : [3,5,F.c,F.d,F.x,y,u,v].Pairwise (· < ·)) : Case F n y u v := by
  have h3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [← hl]; simp)
  have hym : y ∈ n.primeFactors := by rw [← hl]; simp
  have hyo : Odd y := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hym)
  have huo : Odd u := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by rw [← hl]; simp))
  have hyp := Nat.prime_of_mem_primeFactors hym
  have hg := gap_three hn ho h3 hk hpr hb
  obtain ⟨_,_,hs,_,_,hf'⟩ := rad_facts hn ho h3 hk
  have hd := hord.nodup
  have hr : rad n = F.K*y*(u*v) := by
    rw [rad, ← hl, List.prod_toFinset _ hd]
    simp only [Param.K, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have ht : 2*(rad n).totient = F.T*(y-1)*(u-1)*(v-1) := by
    have hφ : (rad n).totient = ∏ p ∈ (rad n).primeFactors, (p-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
    rw [hφ, hf', ← hl, List.prod_toFinset _ hd]
    simp only [Param.T, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num
    ring
  have he : (F.B-1)*y*(u*v) = F.B*(y-1)*(u-1)*(v-1)+F.k := by
    apply Nat.eq_of_mul_eq_mul_left hf.gpos
    calc
      _ = F.K*y*(u*v) := by rw [hf.K]; ring
      _ = rad n := hr.symm
      _ = F.T*(y-1)*(u-1)*(v-1)+3 := by rw [← ht]; exact hg
      _ = _ := by rw [hf.T,← hf.gk]; ring
  have hyuv : y ≤ u ∧ u ≤ v := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at hord
    obtain ⟨_,_,_,_,_,hx,hu,_⟩ := hord
    exact ⟨(hx _ (.inl rfl)).le, (hu _ (.inl rfl)).le⟩
  obtain ⟨hyu,huv⟩ := hyuv
  have hy := hyp.one_lt
  have hu := hy.trans_le hyu
  have hv := hu.trans_le huv
  have hB : F.B < y := by
    by_contra! h
    have hlow : F.B*(y-1) ≤ (F.B-1)*y := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
      omega
    have hprod : (u-1)*(v-1)+1 ≤ u*v := by
      zify [hu.le,hv.le]
      have hu' : (2:ℤ) ≤ u := by omega
      have hv' : (2:ℤ) ≤ v := by omega
      linarith only [hu',hv']
    have hh := Nat.mul_le_mul hlow hprod
    have ht' : F.k < F.B*(y-1) := hf.klt.trans_le
      (le_mul_of_one_le_right (Nat.zero_le _) (by omega))
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at hh
    omega
  have hsum : F.E y*(u*v) + F.A y + F.k = F.A y*(u+v) := by
    unfold Param.E Param.A
    zify [hf.Bgt.le,hB.le,hy.le,hu.le,hv.le] at he ⊢
    linarith only [he]
  have hl' : F.A y < F.E y*u := by
    have ht' : F.k < F.A y*(u-1) := by
      unfold Param.A
      exact hf.klt.trans_le ((le_mul_of_one_le_right (Nat.zero_le _)
        (show 1 ≤ y-1 by omega)).trans (le_mul_of_one_le_right (Nat.zero_le _) (by omega)))
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [Nat.mul_sub,Nat.mul_one] at ht'
    rw [Nat.mul_add,← Nat.mul_assoc] at hsum
    omega
  have hh' : F.E y*u ≤ 2*F.A y := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < v)
    calc
      _ = F.E y*(u*v) := Nat.mul_assoc _ _ _
      _ ≤ F.A y*(u+v) := by omega
      _ ≤ F.A y*(2*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hodd : Odd (F.W y u) := by
    have heven := hf.Beven
    have heo : Odd (F.E y) := by
      unfold Param.E
      rw [Nat.odd_iff] at hyo ⊢
      rw [Nat.even_iff] at heven
      omega
    have hodd' := heo.mul huo
    have hA : Even (F.A y) := heven.mul_right _
    unfold Param.W
    rw [Nat.even_iff] at hA
    rw [Nat.odd_iff] at hodd' ⊢
    omega
  have hweq : F.W y u*v + F.k = F.A y*(u-1) := by
    unfold Param.W
    zify [hl'.le,hu.le] at hsum ⊢
    linarith only [hsum]
  exact ⟨hf,hn,hpr,hb,hg,hl,hd,hr,hyp,hyo,hyu,huv,hB,hsum,hl',hh',hodd,hweq⟩

theorem Case.v_bound (s : Case F n y u v) : v ≤ F.A y*u := by
  have hw : 1 ≤ F.W y u := Nat.sub_pos_of_lt s.uLo
  have hh := Nat.mul_le_mul_right v hw
  rw [one_mul] at hh
  exact hh.trans ((Nat.le_add_right _ F.k).trans
    (s.eq.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le u _))))

theorem root_bounds (s : Case F n y u v) :
    F.B+1 ≤ y ∧ y ≤ 3*F.B ∧ F.K*F.B^3 ≤ rad n ∧ rad n ≤ 324*F.K*F.B^7 := by
  have hy := s.yp.pos
  have hy3 : y ≤ 3*F.B := by
    have h : F.E y*y ≤ (2*F.B)*y := by
      refine ((Nat.mul_le_mul_left _ s.yu).trans s.uHi).trans ?_
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left F.B (Nat.sub_le y _))
    have h' := Nat.le_of_mul_le_mul_right h hy
    unfold Param.E at h'
    omega
  have ha : F.A y ≤ F.B*(3*F.B) :=
    Nat.mul_le_mul_left F.B ((Nat.sub_le y 1).trans hy3)
  have hu : u ≤ 2*(F.B*(3*F.B)) := by
    have he : 1 ≤ F.E y := Nat.sub_pos_of_lt s.yB
    have h := Nat.mul_le_mul_right u he
    rw [one_mul] at h
    exact h.trans (s.uHi.trans (Nat.mul_le_mul_left _ ha))
  have hv := s.v_bound.trans (Nat.mul_le_mul ha hu)
  refine ⟨s.yB,hy3,?_,?_⟩
  · rw [s.product,show F.K*F.B^3 = F.K*F.B*(F.B*F.B) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left F.K s.yB.le)
      (Nat.mul_le_mul (s.yB.le.trans s.yu) ((s.yB.le.trans s.yu).trans s.uv))
  · rw [s.product]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left F.K hy3) (Nat.mul_le_mul hu hv)).trans (by
      exact le_of_eq (by ring))

end Z12Gen

end Conjectures.OddPerfect.ZelinskyZ12First103
