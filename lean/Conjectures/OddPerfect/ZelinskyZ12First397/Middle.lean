import Conjectures.OddPerfect.ZelinskyZ12First397.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! A bounded scan for the remaining prime pair in the gap-three equation.
    The lower and upper endpoints of each interval are inclusive.
    The cut point belongs to the half-sum scan. -/
namespace Z12Pair

theorem product_eq {P T u v s : ℕ} (hpt : P < T) (hu : 1 < u) (huv : u < v)
    (hs : 2*s = u+v) (he : P*u*v = T*(u-1)*(v-1)+3) :
    (2*T)*s = (T-P)*(u*v)+(T+3) := by
  have hv := hu.trans huv
  zify [hpt.le,hu.le,hv.le] at he hs ⊢
  linear_combination he + T * hs

/-- The endpoint polynomial is positive to the right of v. -/
theorem upper_endpoint {P T u v U s : ℕ} (hpt : P < T) (hu : 1 < u)
    (huv : u < v) (hT : T < (T-P)*u)
    (hs : 2*s = u+v) (he : P*u*v = T*(u-1)*(v-1)+3)
    (hU : (T-P)*U*U+T+3 ≤ 2*T*U) : U ≤ v := by
  have hprod := product_eq hpt hu huv hs he
  by_contra! h
  have hv : T < (T-P)*v :=
    hT.trans_le (Nat.mul_le_mul_left _ huv.le)
  have hU' := hv.trans_le (Nat.mul_le_mul_left _ h.le)
  have h₁ := Nat.mul_pos (Nat.sub_pos_of_lt hU') (Nat.sub_pos_of_lt h)
  have h₂ := Nat.mul_pos (Nat.sub_pos_of_lt hv) (Nat.sub_pos_of_lt (huv.trans h))
  zify [hpt.le,hU'.le,hv.le,h.le,(huv.trans h).le] at h₁ h₂ hs hprod hU
  linarith only [h₁,h₂,hU,hprod,congrArg (fun x : ℤ => (T:ℤ)*x) hs]

/-- Use the upper endpoint U to obtain a lower bound on s=(u+v)/2. -/
def sumFloor (D T c U : ℕ) : ℕ :=
  if T < D*U ∧ D*U*U + T + 3 ≤ 2*T*U then
    max c ((D*U*U-T-3)/(2*(D*U-T)))
  else c

theorem sumFloor_le {P T u v U c s : ℕ} (hpt : P < T) (hu : 1 < u)
    (huv : u < v) (hT : T < (T-P)*u) (hcu : c ≤ u) (hU : u ≤ U)
    (hs : 2*s = u+v) (he : P*u*v = T*(u-1)*(v-1)+3) :
    sumFloor (T-P) T c U ≤ s := by
  unfold sumFloor
  split
  · rename_i h
    obtain ⟨ht,hdisc⟩ := h
    have hv := upper_endpoint hpt hu huv hT hs he hdisc
    have hprod := product_eq hpt hu huv hs he
    have hpos := Nat.zero_le ((T-P)*(U-u)*(v-U))
    have hbound : (T-P)*U*U ≤ 2*((T-P)*U-T)*s + T + 3 := by
      zify [hpt.le,hU,hv,ht.le] at hs hprod hpos ⊢
      linear_combination hpos + hprod - ((T:ℤ)-P)*U * hs
    apply max_le (by omega)
    have hd : 0 < 2*((T-P)*U-T) := by omega
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm s]
    omega
  · omega

def directCheck (D T L c : ℕ) : Bool :=
  allBetween (fun k =>
    (T*(2*k)-3) % (D*(2*k+1)-T) != 0) 32 (L/2) (c/2)

theorem directCheck_sound {P T u v L c : ℕ} (hc : directCheck (T-P) T L c = true)
    (hpt : P < T) (hu : 1 < u) (huo : Odd u) (huv : u < v)
    (hT : T < (T-P)*u) (hl : L ≤ u) (huc : u < c)
    (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  obtain ⟨k,hk⟩ := huo
  have hv := hu.trans huv
  have hdiv : T*(2*k) = ((T-P)*u-T)*v + 3 := by
    zify [hpt.le,hu.le,hv.le,hT.le] at hk he ⊢
    linear_combination he - T * hk
  have ha := allBetween_sound (i := k) hc (by omega) (by omega)
  rw [← hk,hdiv,Nat.add_sub_cancel,Nat.mul_mod_right] at ha
  contradiction

/-- Cheap square tests before evaluating the exact integer square root. -/
def squareBit (m bits a : ℕ) : Bool :=
  (bits >>> (a % m)) % 2 == 1

theorem squareBit_ok {m bits : ℕ} (hm : 0 < m)
    (hc : allBetween (fun i => squareBit m bits (i*i)) 12 0 m = true) (j : ℕ) :
    squareBit m bits (j*j) = true := by
  have h := allBetween_sound (i := j % m) hc (Nat.zero_le _) (Nat.mod_lt _ hm)
  unfold squareBit at h ⊢
  rw [Nat.mul_mod j j]
  exact h

private def mask960 : ℕ := 0x200000200001002000002000202000200001200010002000002000203000200000210000002010002000202000211000200000002001002000212000200000200001002010003000202000201001200000002000002010202000200000210000002000003000202000210000200010002001002010213

set_option maxHeartbeats 1000000 in
private theorem bit960 (j : ℕ) : squareBit 960 mask960 (j*j) = true :=
  squareBit_ok (by decide) (by decide +kernel) _

private def mask1001 : ℕ := 0x91000042002418a0100488110018014064010200108800c00301280c18228042020058004020411100102002400a100400a81021800408408032010085040030608001902a402000008184240401120140000014013044828002000100c0088324108050800807200809002442060010190260010122041002c14213

set_option maxHeartbeats 1000000 in
private theorem bit1001 (j : ℕ) : squareBit 1001 mask1001 (j*j) = true :=
  squareBit_ok (by decide) (by decide +kernel) _

private def mask323 : ℕ := 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213

set_option maxHeartbeats 1000000 in
private theorem bit323 (j : ℕ) : squareBit 323 mask323 (j*j) = true :=
  squareBit_ok (by decide) (by decide +kernel) _

def notSquare (d : ℕ) : Bool :=
  !(squareBit 960 mask960 d) ||
  !(squareBit 1001 mask1001 d) ||
  !(squareBit 323 mask323 d) ||
  Nat.sqrt d * Nat.sqrt d != d

theorem notSquare_ok (j : ℕ) : notSquare (j*j) = false := by
  simp [notSquare,bit960,bit1001,bit323,Nat.sqrt_eq]

def skipsSum (D T s : ℕ) : Bool :=
  let q := ((2*T)*s-(T+3))/D
  s*s ≤ q || notSquare (s*s-q)

theorem skipsSum_false {P T u v s : ℕ} (hpt : P < T) (hu : 1 < u)
    (huv : u < v) (hs : 2*s = u+v) (he : P*u*v = T*(u-1)*(v-1)+3) :
    skipsSum (T-P) T s = false := by
  have hprod := product_eq hpt hu huv hs he
  have hj : u ≤ s := by omega
  have hsq : s*s-u*v = (s-u)*(s-u) := by
    apply Nat.sub_eq_of_eq_add
    zify [hj] at hs ⊢
    linear_combination u * hs
  unfold skipsSum
  rw [hprod,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hpt)]
  dsimp only
  have hspos := Nat.mul_pos (Nat.sub_pos_of_lt (show u < s by omega))
    (Nat.sub_pos_of_lt (show u < s by omega))
  simp only [hsq,notSquare_ok,Bool.or_false,decide_eq_false_iff_not]
  omega

/-- Scan one arithmetic progression of candidate half-sums.
    r is an untrusted offset from the lower bound. -/
def sumCheck (D T c U r : ℕ) : Bool :=
  let M := D / Nat.gcd D (2*T)
  let b := sumFloor D T c U + r % M
  let cap := (D*c*c-T-3)/(2*(D*c-T))
  T < D*c && (2*T)*b % D == (T+3) % D &&
    allBetween (fun i => skipsSum D T (b+M*i)) 32 0 ((cap+M-b)/M)

theorem sumCheck_sound {P T u v c U r : ℕ} (hc : sumCheck (T-P) T c U r = true)
    (hpt : P < T) (hu : 1 < u) (huo : Odd u) (hvo : Odd v)
    (huv : u < v) (hl : c ≤ u) (hU : u ≤ U)
    (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  simp only [sumCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨ht,heq⟩,hall⟩ := hc
  let D := T-P
  let M := D / Nat.gcd D (2*T)
  let f := sumFloor D T c U
  let b := f + r % M
  let cap := (D*c*c-T-3)/(2*(D*c-T))
  have hD : 0 < D := Nat.sub_pos_of_lt hpt
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hD)
  let s := (u+v)/2
  have hsu : 2*s = u+v := by unfold s; rw [Nat.odd_iff] at huo hvo; omega
  have hprod := product_eq hpt hu huv hsu he
  have hs : (2*T)*s ≡ T+3 [MOD T-P] := by
    change (2*T)*s % (T-P) = (T+3) % (T-P)
    rw [hprod,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
  have hhi : 2*((T-P)*c-T)*s + T + 3 ≤ (T-P)*c*c := by
    have hpos := Nat.zero_le ((T-P)*(u-c)*(v-c))
    zify [ht.le,hpt.le,hl,hl.trans huv.le] at hsu hprod hpos ⊢
    linear_combination hpos + ((T:ℤ)-P)*c * hsu - hprod
  have ht' := ht.trans_le (Nat.mul_le_mul_left _ hl)
  have hfloor : f ≤ s := sumFloor_le hpt hu huv ht' hl hU hsu he
  have hcap : s ≤ cap := by
    apply (Nat.le_div_iff_mul_le (by unfold D; omega : 0 < 2*(D*c-T))).mpr
    rw [mul_comm s]
    unfold D
    omega
  have h₀ : (2*T)*b ≡ (2*T)*s [MOD D] := Nat.ModEq.trans heq hs.symm
  have hcancel : b ≡ s [MOD M] := Nat.ModEq.cancel_left_div_gcd hD h₀
  have hbs : b ≤ s := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hfloor
    rw [ha] at hcancel
    have hmod : (r % M) % M = a % M := Nat.ModEq.add_left_cancel' f hcancel
    rw [Nat.mod_mod] at hmod
    unfold b
    have hle := (show r % M = a % M from hmod).le.trans (Nat.mod_le a M)
    omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hbs).mp hcancel
  have hi' : b + M*i = s := by omega
  have hlim : i < (cap+M-b)/M := by
    apply (Nat.le_div_iff_mul_le hM).mpr
    rw [Nat.succ_mul,mul_comm i]
    omega
  have hbad : skipsSum D T (b+M*i) = true :=
    allBetween_sound (i := i) hall (Nat.zero_le _) hlim
  unfold D at hbad
  rw [hi',skipsSum_false hpt hu huv hsu he] at hbad
  contradiction

def intervalCheck (P T L U c r : ℕ) : Bool :=
  directCheck (T-P) T L c && (U < c || sumCheck (T-P) T c U r)

theorem intervalCheck_sound {P T L U c r u v : ℕ}
    (hc : intervalCheck P T L U c r = true)
    (hpt : P < T) (hu : 1 < u) (huo : Odd u) (hvo : Odd v)
    (huv : u < v) (hT : T < (T-P)*u) (hL : L ≤ u) (hU : u ≤ U)
    (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  simp only [intervalCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases lt_or_ge u c with h|h
  · exact directCheck_sound hc.1 hpt hu huo huv hT hL h he
  exact sumCheck_sound (hc.2.resolve_left (by omega)) hpt hu huo hvo huv h hU he

end Z12Pair

end Conjectures.OddPerfect.ZelinskyZ12First397
