import Conjectures.OddPerfect.ZelinskyZ12First397.Rects397

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! Arithmetic for 3,5,17,397,719 and a final sorted triple. The factor
three in the gap cancels, leaving a difference of one. -/
namespace Z12Box397
open Z12Reduce

def K : ℕ := 72787965
def B : ℕ := 24262656
def A (y : ℕ) := B*(y-1)
def E (y : ℕ) := y-B
def W (y u : ℕ) := E y*u-A y

def support (y u v : ℕ) := [3,5,17,397,719,y,u,v]

structure Case (n y u v : ℕ) : Prop where
  n2 : 2 ≤ n
  prim : Primitive n
  bad : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p
  gap : rad n = 2*(rad n).totient + 3
  primes : (support y u v).toFinset = n.primeFactors
  nodup : (support y u v).Nodup
  product : rad n = K*y*(u*v)
  yp : y.Prime
  yu : y ≤ u
  uv : u ≤ v
  yB : B < y
  sum : E y*(u*v) + A y + 1 = A y*(u+v)
  uLo : A y < E y*u
  uHi : E y*u ≤ 2*A y
  wOdd : Odd (W y u)
  eq : W y u * v + 1 = A y*(u-1)

theorem case_of {n y u v : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,17,397,719,y,u,v].toFinset = n.primeFactors)
    (hord : [3,5,17,397,719,y,u,v].Pairwise (· < ·)) : Case n y u v := by
  have h3 : 3 ∣ n := Nat.dvd_of_mem_primeFactors (by rw [← hl]; simp)
  have hym : y ∈ n.primeFactors := by rw [← hl]; simp
  have hyo : Odd y := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hym)
  have huo : Odd u := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by rw [← hl]; simp))
  have hyp := Nat.prime_of_mem_primeFactors hym
  have hg := gap_three hn ho h3 hk hpr hb
  obtain ⟨_,_,hs,_,_,hf⟩ := rad_facts hn ho h3 hk
  have hd := hord.nodup
  have hr : rad n = K*y*(u*v) := by
    rw [rad, ← hl, List.prod_toFinset _ hd]
    simp only [K, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have ht : 2*(rad n).totient = 3*B*(y-1)*(u-1)*(v-1) := by
    have hφ : (rad n).totient = ∏ p ∈ (rad n).primeFactors, (p-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
    rw [hφ, hf, ← hl, List.prod_toFinset _ hd]
    simp only [B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num
    ring
  have he := hg
  rw [ht, hr] at he
  have hyuv : y ≤ u ∧ u ≤ v := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at hord
    obtain ⟨_,_,_,_,_,hx,hu,_⟩ := hord
    exact ⟨(hx _ (.inl rfl)).le, (hu _ (.inl rfl)).le⟩
  obtain ⟨hyu,huv⟩ := hyuv
  have hy := hyp.one_lt
  have hu := hy.trans_le hyu
  have hv := hu.trans_le huv
  have hB : B < y := by
    by_contra! h
    have hlow : 3*B*(y-1) ≤ K*y := by
      rw [Nat.mul_sub,Nat.mul_one]
      unfold B K at *
      omega
    have hprod : (u-1)*(v-1)+1 ≤ u*v := by
      zify [hu.le,hv.le]
      have hu' : (2:ℤ) ≤ u := by omega
      have hv' : (2:ℤ) ≤ v := by omega
      linarith only [hu',hv']
    have hh := Nat.mul_le_mul hlow hprod
    have ht' : 3 < 3*B*(y-1) := lt_of_lt_of_le (by decide)
      (Nat.mul_le_mul_left (3*B) (show 1 ≤ y-1 by omega))
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at hh
    omega
  have hsum : E y*(u*v) + A y + 1 = A y*(u+v) := by
    unfold E A
    zify [hB.le,hy.le,hu.le,hv.le] at he ⊢
    unfold K at he
    unfold B at he ⊢
    push_cast at he ⊢
    linarith only [he]
  have hl' : A y < E y*u := by
    have ht' : 1 < A y*(u-1) := lt_of_lt_of_le (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left B (show 1 ≤ y-1 by omega))
        (show 1 ≤ u-1 by omega))
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [Nat.mul_sub,Nat.mul_one] at ht'
    rw [Nat.mul_add,← Nat.mul_assoc] at hsum
    omega
  have hh' : E y*u ≤ 2*A y := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < v)
    calc
      _ = E y*(u*v) := Nat.mul_assoc _ _ _
      _ ≤ A y*(u+v) := by omega
      _ ≤ A y*(2*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hodd : Odd (W y u) := by
    have heo : Odd (E y) := by
      unfold E B
      rw [Nat.odd_iff] at hyo ⊢
      unfold B at hB
      omega
    have hodd' := heo.mul huo
    have hA : Even (A y) := (by decide : Even B).mul_right _
    unfold W
    rw [Nat.even_iff] at hA
    rw [Nat.odd_iff] at hodd' ⊢
    omega
  have hweq : W y u*v + 1 = A y*(u-1) := by
    unfold W
    zify [hl'.le,hu.le] at hsum ⊢
    linarith only [hsum]
  exact ⟨hn,hpr,hb,hg,hl,hd,hr,hyp,hyu,huv,hB,hsum,hl',hh',hodd,hweq⟩

variable {n y u v : ℕ}

theorem Case.v_bound (s : Case n y u v) : v ≤ A y*u := by
  have hw : 1 ≤ W y u := Nat.sub_pos_of_lt s.uLo
  have hh := Nat.mul_le_mul_right v hw
  rw [one_mul] at hh
  exact hh.trans ((Nat.le_succ _).trans (s.eq.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le u _))))

theorem root_bounds (s : Case n y u v) :
    B+1 ≤ y ∧ y ≤ 3*B ∧ K*B^3 ≤ rad n ∧ rad n ≤ 2^210 := by
  have hy := s.yp.pos
  have hy3 : y ≤ 3*B := by
    have h : E y*y ≤ (2*B)*y := by
      refine ((Nat.mul_le_mul_left _ s.yu).trans s.uHi).trans ?_
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left B (Nat.sub_le y _))
    have h' := Nat.le_of_mul_le_mul_right h hy
    unfold E at h'
    omega
  have ha : A y ≤ B*(3*B) := Nat.mul_le_mul_left B ((Nat.sub_le y 1).trans hy3)
  have hu : u ≤ 2*(B*(3*B)) := by
    have he : 1 ≤ E y := Nat.sub_pos_of_lt s.yB
    have h := Nat.mul_le_mul_right u he
    rw [one_mul] at h
    exact h.trans (s.uHi.trans (Nat.mul_le_mul_left _ ha))
  have hv := s.v_bound.trans (Nat.mul_le_mul ha hu)
  refine ⟨s.yB,hy3,?_,?_⟩
  · rw [s.product,show K*B^3 = K*B*(B*B) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left K s.yB.le)
      (Nat.mul_le_mul (s.yB.le.trans s.yu) ((s.yB.le.trans s.yu).trans s.uv))
  · rw [s.product]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left K hy3) (Nat.mul_le_mul hu hv)).trans (by decide)

end Z12Box397

end Conjectures.OddPerfect.ZelinskyZ12First397
