import Mathlib
import Conjectures.LanglandsBridges.PureStepCriticalFlags.RootAction

/- Exhaustive root coordinates and the linear critical equations. -/

namespace CriticalE6

/-- Read the six simple-root multiplicities from decimal digits. -/
def pureR (n : ℤ) : D :=
  ![n / 100000 % 10, n / 10000 % 10, n / 1000 % 10, n / 100 % 10, n / 10 % 10, n % 10]

private def posCodes : List ℤ :=
  [1,10,100,1000,10000,100000,11,1100,100010,101000,110000,100011,101010,101100,110010,111000,101011,101110,110011,111010,111100,101111,111011,111110,211010,111111,211011,211110,211021,211111,212110,211121,212111,212121,312121,322121]

private def pureQ (a b c d e f : ℤ) :=
  a*a+b*b+c*c+d*d+e*e+f*f-a*b-a*c-c*d-a*e-e*f

set_option maxHeartbeats 2000000 in
private lemma pure_bound : ∀ (a : Fin 4) (b c : Fin 3) (d : Fin 2) (e : Fin 3) (f : Fin 2),
    pureQ a b c d e f = 1 →
    (100000*(a:ℤ)+10000*b+1000*c+100*d+10*e+f) ∈ posCodes := by
  decide

private lemma pure_pos (s : D) (hs : root s) (hp : 0 ≤ s) :
    ∃ t ∈ posCodes, s = pureR t := by
  have p0 : 0 ≤ s 0 := hp 0
  have u0 : s 0 ≤ 3 := (root_bound hs 0).2
  have p1 : 0 ≤ s 1 := hp 1
  have u1 : s 1 ≤ 2 := (root_bound hs 1).2
  have p2 : 0 ≤ s 2 := hp 2
  have u2 : s 2 ≤ 2 := (root_bound hs 2).2
  have p3 : 0 ≤ s 3 := hp 3
  have u3 : s 3 ≤ 1 := (root_bound hs 3).2
  have p4 : 0 ≤ s 4 := hp 4
  have u4 : s 4 ≤ 2 := (root_bound hs 4).2
  have p5 : 0 ≤ s 5 := hp 5
  have u5 : s 5 ≤ 1 := (root_bound hs 5).2
  have hq : pureQ (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) = 1 := by
    norm_num [root, b, C, Fin.sum_univ_six] at hs
    unfold pureQ
    linarith only [hs]
  refine ⟨100000*s 0+10000*s 1+1000*s 2+100*s 3+10*s 4+s 5, ?_, ?_⟩
  · have hh := pure_bound
      ⟨(s 0).toNat, by omega⟩ ⟨(s 1).toNat, by omega⟩ ⟨(s 2).toNat, by omega⟩ ⟨(s 3).toNat, by omega⟩ ⟨(s 4).toNat, by omega⟩ ⟨(s 5).toNat, by omega⟩
    simp only [Int.toNat_of_nonneg p0, Int.toNat_of_nonneg p1, Int.toNat_of_nonneg p2,
      Int.toNat_of_nonneg p3, Int.toNat_of_nonneg p4, Int.toNat_of_nonneg p5] at hh
    exact hh hq
  · funext i
    fin_cases i <;> simp [pureR] <;> omega

lemma pure_induction (P : D → Prop)
    (h1 : P (pureR 1) ∧ P (-pureR 1))
    (h10 : P (pureR 10) ∧ P (-pureR 10))
    (h100 : P (pureR 100) ∧ P (-pureR 100))
    (h1000 : P (pureR 1000) ∧ P (-pureR 1000))
    (h10000 : P (pureR 10000) ∧ P (-pureR 10000))
    (h100000 : P (pureR 100000) ∧ P (-pureR 100000))
    (h11 : P (pureR 11) ∧ P (-pureR 11))
    (h1100 : P (pureR 1100) ∧ P (-pureR 1100))
    (h100010 : P (pureR 100010) ∧ P (-pureR 100010))
    (h101000 : P (pureR 101000) ∧ P (-pureR 101000))
    (h110000 : P (pureR 110000) ∧ P (-pureR 110000))
    (h100011 : P (pureR 100011) ∧ P (-pureR 100011))
    (h101010 : P (pureR 101010) ∧ P (-pureR 101010))
    (h101100 : P (pureR 101100) ∧ P (-pureR 101100))
    (h110010 : P (pureR 110010) ∧ P (-pureR 110010))
    (h111000 : P (pureR 111000) ∧ P (-pureR 111000))
    (h101011 : P (pureR 101011) ∧ P (-pureR 101011))
    (h101110 : P (pureR 101110) ∧ P (-pureR 101110))
    (h110011 : P (pureR 110011) ∧ P (-pureR 110011))
    (h111010 : P (pureR 111010) ∧ P (-pureR 111010))
    (h111100 : P (pureR 111100) ∧ P (-pureR 111100))
    (h101111 : P (pureR 101111) ∧ P (-pureR 101111))
    (h111011 : P (pureR 111011) ∧ P (-pureR 111011))
    (h111110 : P (pureR 111110) ∧ P (-pureR 111110))
    (h211010 : P (pureR 211010) ∧ P (-pureR 211010))
    (h111111 : P (pureR 111111) ∧ P (-pureR 111111))
    (h211011 : P (pureR 211011) ∧ P (-pureR 211011))
    (h211110 : P (pureR 211110) ∧ P (-pureR 211110))
    (h211021 : P (pureR 211021) ∧ P (-pureR 211021))
    (h211111 : P (pureR 211111) ∧ P (-pureR 211111))
    (h212110 : P (pureR 212110) ∧ P (-pureR 212110))
    (h211121 : P (pureR 211121) ∧ P (-pureR 211121))
    (h212111 : P (pureR 212111) ∧ P (-pureR 212111))
    (h212121 : P (pureR 212121) ∧ P (-pureR 212121))
    (h312121 : P (pureR 312121) ∧ P (-pureR 312121))
    (h322121 : P (pureR 322121) ∧ P (-pureR 322121))
    (s : D) (hs : root s) : P s := by
  have hp (t : ℤ) (ht : t ∈ posCodes) : P (pureR t) ∧ P (-pureR t) := by
    simp only [posCodes, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases root_sign hs with hn | hu
  · obtain ⟨t, ht, he⟩ := pure_pos (-s) ((root_neg_iff _).mpr hs) (neg_nonneg.mpr hn)
    rw [show s = -pureR t by rw [← he, neg_neg]]
    exact (hp t ht).2
  · obtain ⟨t, ht, he⟩ := pure_pos s hs hu
    rw [he]
    exact (hp t ht).1

end CriticalE6

noncomputable section
namespace CriticalE6
namespace PureCalc

variable {k : Type} [Field k]

def pack (r : D) : ℤ :=
  100000*r 0 + 10000*r 1 + 1000*r 2 + 100*r 3 + 10*r 4 + r 5

def unpack (z : ℤ) : D := if z < 0 then -pureR (-z) else pureR z

def norm (r : D) : ℤ :=
  r 0*r 0 + r 1*r 1 + r 2*r 2 + r 3*r 3 + r 4*r 4 + r 5*r 5 -
  r 0*r 1 - r 0*r 2 - r 2*r 3 - r 0*r 4 - r 4*r 5

lemma norm_root (r : D) : norm r = 1 ↔ root r := by
  have h : b r r = 2 * norm r := by
    norm_num [b, C, Fin.sum_univ_six, norm]
    ring
  rw [root, h]
  omega

lemma flip_root (r : D) (hr : root r) : root (flip r) := by
  rw [← norm_root] at *
  convert hr using 1
  simp [norm, flip]
  ring

lemma inv_flip (r : D) : flip (flip r) = r := by
  funext i
  fin_cases i <;> rfl

lemma id_pack : ∀ r : D, root r → unpack (pack r) = r := by
  apply pure_induction (fun r => unpack (pack r) = r) <;> decide

lemma root_eq {r s : D} (hr : root r) (hs : root s) : r = s ↔ pack r = pack s :=
  ⟨congrArg pack, fun h => (id_pack _ hr).symm.trans ((congrArg unpack h).trans (id_pack _ hs))⟩

def cm (Y : M k) (z : ℤ) := cf (unpack z) Y

def get (c : ℤ → k) (r : D) : k := if norm r = 1 then c (pack r) else 0

lemma cf_get (Y : M k) (r : D) : cf r Y = get (cm Y) r := by
  unfold get
  by_cases hr : root r
  · rw [ite_eq_left ((norm_root _).mpr hr), cm, id_pack _ hr]
  · rw [ite_eq_right (mt (norm_root _).mp hr), cf_nonroot _ hr]

def oneRow (c : ℤ → k) (p : Fin 6 → k) (a : D) :=
  get c (e 0 - a) + get c (e 2 - a) + get c (e 3 - a) +
  ((if pack a = 100000 then p 0 else 0) + (if pack a = 1000 then p 2 else 0) +
    (if pack a = 100 then p 3 else 0))

def row (c : ℤ → k) (p : Fin 6 → k) (a : D) :=
  if pack (flip a) = pack a then oneRow c p a
  else oneRow c p a + oneRow c p (flip a)

def pc (Y : M k) (i : Fin 6) := pair (e i) Y

lemma psi_br (Y : M k) (a : D) (ha : root a) :
    psi (br (E a) Y) = oneRow (cm Y) (pc Y) a := by
  have eq (i : Fin 6) :
      (if e i = a then pair a Y else 0) =
        if pack a = pack (e i) then pc Y i else 0 := by
    by_cases h : a = e i
    · subst a; simp [pc]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right (mt (root_eq ha (root_e i)).mpr h)]
  rw [psi, cf_br_E _ _ (root_e 0) ha, cf_br_E _ _ (root_e 2) ha, cf_br_E _ _ (root_e 3) ha,
    eq, eq, eq, cf_get, cf_get, cf_get, oneRow]
  rw [show pack (e 0) = 100000 from rfl, show pack (e 2) = 1000 from rfl,
    show pack (e 3) = 100 from rfl]
  abel

lemma row_br (Y : M k) (a : D) (ha : root a) :
    psi (if flip a = a then br (E a) Y else br (E a) Y + br (E (flip a)) Y) =
      row (cm Y) (pc Y) a := by
  unfold row
  by_cases h : flip a = a
  · rw [ite_eq_left h, ite_eq_left (congrArg pack h), psi_br _ _ ha]
  · have hadd (x y : M k) : psi (x+y) = psi x + psi y := by
      simp only [psi, map_add]
      abel
    rw [ite_eq_right h, ite_eq_right (mt (root_eq (flip_root a ha) ha).mpr h),
      hadd, psi_br _ _ ha, psi_br _ _ (flip_root _ ha)]

lemma row_flip (c : ℤ → k) (p : Fin 6 → k) (a : D) (ha : root a) :
    row c p (flip a) = row c p a := by
  unfold row
  rw [inv_flip]
  by_cases h : pack (flip a) = pack a
  · rw [(root_eq (flip_root _ ha) ha).mpr h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]

end PureCalc
end CriticalE6
end

noncomputable section
namespace CriticalE6
namespace PureCalc
variable {k : Type} [Field k]

def full (l s b r u a p t q w v j : k) : M k :=
  shape l s b r u a p t q +
  w • (E (-pureR 1100) + E (-pureR 11)) +
  v • (E (-pureR 1000) + E (-pureR 100) + E (-pureR 10) + E (-pureR 1)) +
  j • (E (pureR 101010) + E (pureR 101100) + E (pureR 100011))

lemma full_zero (l s b r u a p t q : k) :
    full l s b r u a p t q 0 0 0 = shape l s b r u a p t q := by
  simp [full]

def ind (z w : ℤ) : k := if z = w then 1 else 0

def fs (l s b r u a p t _q w v j : k) (z : ℤ) : k :=
  l * (ind z (-322121)) +
  s * (ind z (-312121)) +
  b * (ind z (-212110) + ind z (-211021) + ind z (-211111)) +
  r * (ind z (-101111)) +
  u * (ind z (-101010) + ind z (-101100) + ind z (-100011)) +
  a * (ind z 10000) +
  p * (ind z 111010 + ind z 111100 + ind z 110011) +
  t * (ind z 322121) +
  w * (ind z (-1100) + ind z (-11)) +
  v * (ind z (-1000) + ind z (-100) + ind z (-10) + ind z (-1)) +
  j * (ind z 101010 + ind z 101100 + ind z 100011)

private lemma cpe (x : D) (hx : root x) (d : D) (hd : root d) :
    cf d (E x : M k) = ind (pack d) (pack x) := by
  simp only [cf_E _ _ hd, ind, root_eq hd hx]

set_option maxHeartbeats 2000000 in
lemma cf_full (l s b r u a p t q w v j : k) (d : D) (hd : root d) :
    cf d (full l s b r u a p t q w v j) = fs l s b r u a p t q w v j (pack d) := by
  simp only [full, shape, map_add, map_smul, smul_eq_mul, cf_H, mul_zero, add_zero,
    cpe (-θ) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![3,1,2,1,2,1] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![2,1,2,1,1,0] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![2,1,1,0,2,1] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![2,1,1,1,1,1] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![1,0,1,1,1,1] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![1,0,1,0,1,0] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![1,0,1,1,0,0] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (-(![1,0,0,0,1,1] : D)) ((norm_root _).mp (by decide)) d hd,
    cpe (e 1) ((norm_root _).mp (by decide)) d hd,
    cpe (![1,1,1,0,1,0] : D) ((norm_root _).mp (by decide)) d hd,
    cpe (![1,1,1,1,0,0] : D) ((norm_root _).mp (by decide)) d hd,
    cpe (![1,1,0,0,1,1] : D) ((norm_root _).mp (by decide)) d hd,
    cpe θ ((norm_root _).mp (by decide)) d hd,
    cpe (-pureR 1100) ((norm_root _).mp (by decide)) d hd,
    cpe (-pureR 11) ((norm_root _).mp (by decide)) d hd,
    cpe (-pureR 1000) ((norm_root _).mp (by decide)) d hd,
    cpe (-pureR 100) ((norm_root _).mp (by decide)) d hd,
    cpe (-pureR 10) ((norm_root _).mp (by decide)) d hd,
    cpe (-pureR 1) ((norm_root _).mp (by decide)) d hd,
    cpe (pureR 101010) ((norm_root _).mp (by decide)) d hd,
    cpe (pureR 101100) ((norm_root _).mp (by decide)) d hd,
    cpe (pureR 100011) ((norm_root _).mp (by decide)) d hd]
  rfl

lemma cf_shape (l s b r u a p t q : k) (d : D) (hd : root d) :
    cf d (shape l s b r u a p t q) = fs l s b r u a p t q 0 0 0 (pack d) := by
  rw [← full_zero, cf_full _ _ _ _ _ _ _ _ _ _ _ _ _ hd]

lemma cm_shape (l s b r u a p t q : k) (z : ℤ)
    (hz : norm (unpack z) = 1 ∧ pack (unpack z) = z) :
    cm (shape l s b r u a p t q) z = fs l s b r u a p t q 0 0 0 z := by
  rw [cm, cf_shape _ _ _ _ _ _ _ _ _ _ ((norm_root _).mp hz.1), hz.2]

end PureCalc
end CriticalE6
end

noncomputable section
namespace CriticalE6
namespace PureCalc
variable {k : Type} [Field k]

variable (l s b r u a p t q w v j : k)

lemma fs_m1 : fs l s b r u a p t q w v j (-1) = v := by
  norm_num [fs, ind]

lemma fs_m10 : fs l s b r u a p t q w v j (-10) = v := by
  norm_num [fs, ind]

lemma fs_m100 : fs l s b r u a p t q w v j (-100) = v := by
  norm_num [fs, ind]

lemma fs_m1000 : fs l s b r u a p t q w v j (-1000) = v := by
  norm_num [fs, ind]

lemma fs_m10000 : fs l s b r u a p t q w v j (-10000) = 0 := by
  norm_num [fs, ind]

lemma fs_m100000 : fs l s b r u a p t q w v j (-100000) = 0 := by
  norm_num [fs, ind]

lemma fs_m11 : fs l s b r u a p t q w v j (-11) = w := by
  norm_num [fs, ind]

lemma fs_m1100 : fs l s b r u a p t q w v j (-1100) = w := by
  norm_num [fs, ind]

lemma fs_m100010 : fs l s b r u a p t q w v j (-100010) = 0 := by
  norm_num [fs, ind]

lemma fs_m101000 : fs l s b r u a p t q w v j (-101000) = 0 := by
  norm_num [fs, ind]

lemma fs_m110000 : fs l s b r u a p t q w v j (-110000) = 0 := by
  norm_num [fs, ind]

lemma fs_m100011 : fs l s b r u a p t q w v j (-100011) = u := by
  norm_num [fs, ind]

lemma fs_m101010 : fs l s b r u a p t q w v j (-101010) = u := by
  norm_num [fs, ind]

lemma fs_m101100 : fs l s b r u a p t q w v j (-101100) = u := by
  norm_num [fs, ind]

lemma fs_m110010 : fs l s b r u a p t q w v j (-110010) = 0 := by
  norm_num [fs, ind]

lemma fs_m111000 : fs l s b r u a p t q w v j (-111000) = 0 := by
  norm_num [fs, ind]

lemma fs_m101011 : fs l s b r u a p t q w v j (-101011) = 0 := by
  norm_num [fs, ind]

lemma fs_m101110 : fs l s b r u a p t q w v j (-101110) = 0 := by
  norm_num [fs, ind]

lemma fs_m110011 : fs l s b r u a p t q w v j (-110011) = 0 := by
  norm_num [fs, ind]

lemma fs_m111010 : fs l s b r u a p t q w v j (-111010) = 0 := by
  norm_num [fs, ind]

lemma fs_m111100 : fs l s b r u a p t q w v j (-111100) = 0 := by
  norm_num [fs, ind]

lemma fs_m101111 : fs l s b r u a p t q w v j (-101111) = r := by
  norm_num [fs, ind]

lemma fs_m111011 : fs l s b r u a p t q w v j (-111011) = 0 := by
  norm_num [fs, ind]

lemma fs_m111110 : fs l s b r u a p t q w v j (-111110) = 0 := by
  norm_num [fs, ind]

lemma fs_m211010 : fs l s b r u a p t q w v j (-211010) = 0 := by
  norm_num [fs, ind]

lemma fs_m111111 : fs l s b r u a p t q w v j (-111111) = 0 := by
  norm_num [fs, ind]

lemma fs_m211011 : fs l s b r u a p t q w v j (-211011) = 0 := by
  norm_num [fs, ind]

lemma fs_m211110 : fs l s b r u a p t q w v j (-211110) = 0 := by
  norm_num [fs, ind]

lemma fs_m211021 : fs l s b r u a p t q w v j (-211021) = b := by
  norm_num [fs, ind]

lemma fs_m211111 : fs l s b r u a p t q w v j (-211111) = b := by
  norm_num [fs, ind]

lemma fs_m212110 : fs l s b r u a p t q w v j (-212110) = b := by
  norm_num [fs, ind]

lemma fs_m211121 : fs l s b r u a p t q w v j (-211121) = 0 := by
  norm_num [fs, ind]

lemma fs_m212111 : fs l s b r u a p t q w v j (-212111) = 0 := by
  norm_num [fs, ind]

lemma fs_m212121 : fs l s b r u a p t q w v j (-212121) = 0 := by
  norm_num [fs, ind]

lemma fs_m312121 : fs l s b r u a p t q w v j (-312121) = s := by
  norm_num [fs, ind]

lemma fs_m322121 : fs l s b r u a p t q w v j (-322121) = l := by
  norm_num [fs, ind]

lemma fs_p1 : fs l s b r u a p t q w v j 1 = 0 := by
  norm_num [fs, ind]

lemma fs_p10 : fs l s b r u a p t q w v j 10 = 0 := by
  norm_num [fs, ind]

lemma fs_p100 : fs l s b r u a p t q w v j 100 = 0 := by
  norm_num [fs, ind]

lemma fs_p1000 : fs l s b r u a p t q w v j 1000 = 0 := by
  norm_num [fs, ind]

lemma fs_p10000 : fs l s b r u a p t q w v j 10000 = a := by
  norm_num [fs, ind]

lemma fs_p100000 : fs l s b r u a p t q w v j 100000 = 0 := by
  norm_num [fs, ind]

lemma fs_p11 : fs l s b r u a p t q w v j 11 = 0 := by
  norm_num [fs, ind]

lemma fs_p1100 : fs l s b r u a p t q w v j 1100 = 0 := by
  norm_num [fs, ind]

lemma fs_p100010 : fs l s b r u a p t q w v j 100010 = 0 := by
  norm_num [fs, ind]

lemma fs_p101000 : fs l s b r u a p t q w v j 101000 = 0 := by
  norm_num [fs, ind]

lemma fs_p110000 : fs l s b r u a p t q w v j 110000 = 0 := by
  norm_num [fs, ind]

lemma fs_p100011 : fs l s b r u a p t q w v j 100011 = j := by
  norm_num [fs, ind]

lemma fs_p101010 : fs l s b r u a p t q w v j 101010 = j := by
  norm_num [fs, ind]

lemma fs_p101100 : fs l s b r u a p t q w v j 101100 = j := by
  norm_num [fs, ind]

lemma fs_p110010 : fs l s b r u a p t q w v j 110010 = 0 := by
  norm_num [fs, ind]

lemma fs_p111000 : fs l s b r u a p t q w v j 111000 = 0 := by
  norm_num [fs, ind]

lemma fs_p101011 : fs l s b r u a p t q w v j 101011 = 0 := by
  norm_num [fs, ind]

lemma fs_p101110 : fs l s b r u a p t q w v j 101110 = 0 := by
  norm_num [fs, ind]

lemma fs_p110011 : fs l s b r u a p t q w v j 110011 = p := by
  norm_num [fs, ind]

lemma fs_p111010 : fs l s b r u a p t q w v j 111010 = p := by
  norm_num [fs, ind]

lemma fs_p111100 : fs l s b r u a p t q w v j 111100 = p := by
  norm_num [fs, ind]

lemma fs_p101111 : fs l s b r u a p t q w v j 101111 = 0 := by
  norm_num [fs, ind]

lemma fs_p111011 : fs l s b r u a p t q w v j 111011 = 0 := by
  norm_num [fs, ind]

lemma fs_p111110 : fs l s b r u a p t q w v j 111110 = 0 := by
  norm_num [fs, ind]

lemma fs_p211010 : fs l s b r u a p t q w v j 211010 = 0 := by
  norm_num [fs, ind]

lemma fs_p111111 : fs l s b r u a p t q w v j 111111 = 0 := by
  norm_num [fs, ind]

lemma fs_p211011 : fs l s b r u a p t q w v j 211011 = 0 := by
  norm_num [fs, ind]

lemma fs_p211110 : fs l s b r u a p t q w v j 211110 = 0 := by
  norm_num [fs, ind]

lemma fs_p211021 : fs l s b r u a p t q w v j 211021 = 0 := by
  norm_num [fs, ind]

lemma fs_p211111 : fs l s b r u a p t q w v j 211111 = 0 := by
  norm_num [fs, ind]

lemma fs_p212110 : fs l s b r u a p t q w v j 212110 = 0 := by
  norm_num [fs, ind]

lemma fs_p211121 : fs l s b r u a p t q w v j 211121 = 0 := by
  norm_num [fs, ind]

lemma fs_p212111 : fs l s b r u a p t q w v j 212111 = 0 := by
  norm_num [fs, ind]

lemma fs_p212121 : fs l s b r u a p t q w v j 212121 = 0 := by
  norm_num [fs, ind]

lemma fs_p312121 : fs l s b r u a p t q w v j 312121 = 0 := by
  norm_num [fs, ind]

lemma fs_p322121 : fs l s b r u a p t q w v j 322121 = t := by
  norm_num [fs, ind]

end PureCalc
end CriticalE6
end

noncomputable section
namespace CriticalE6
namespace PureCalc
variable {k : Type} [Field k]

lemma row_m100 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 100) = c 1100 := by
  change (0 + c 1100 + 0 + (0 + 0 + 0)) + (0 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m1000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 1000) = c 101000 + c 1100 + c 100010 := by
  change (c 101000 + 0 + c 1100 + (0 + 0 + 0)) + (c 100010 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m10000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 10000) = c 110000 := by
  change (c 110000 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m100000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 100000) = c 101000 := by
  change (0 + c 101000 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m1100 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 1100) = c 101100 + c 100011 := by
  change (c 101100 + 0 + 0 + (0 + 0 + 0)) + (c 100011 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m101000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 101000) = c 101100 + c 101010 := by
  change (0 + 0 + c 101100 + (0 + 0 + 0)) + (0 + c 101010 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m110000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 110000) = c 111000 := by
  change (0 + c 111000 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m101010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 101010) = c 101110 := by
  change (0 + 0 + c 101110 + (0 + 0 + 0)) = _
  simp

lemma row_m101100 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 101100) = c 101011 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + c 101011 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m111000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 111000) = c 111100 + c 111010 := by
  change (0 + 0 + c 111100 + (0 + 0 + 0)) + (0 + c 111010 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m101110 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 101110) = c 101111 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + 0 + c 101111 + (0 + 0 + 0)) = _
  simp

lemma row_m111010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 111010) = c 211010 + c 111110 := by
  change (c 211010 + 0 + c 111110 + (0 + 0 + 0)) = _
  simp

lemma row_m111100 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 111100) = c 111011 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + c 111011 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m101111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 101111) = 0 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m111110 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 111110) = c 211110 + c 211011 + c 111111 := by
  change (c 211110 + 0 + 0 + (0 + 0 + 0)) + (c 211011 + 0 + c 111111 + (0 + 0 + 0)) = _
  simp [add_assoc]

lemma row_m211010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 211010) = c 211110 := by
  change (0 + 0 + c 211110 + (0 + 0 + 0)) = _
  simp

lemma row_m111111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 111111) = c 211111 := by
  change (c 211111 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m211110 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 211110) = c 212110 + c 211111 := by
  change (0 + c 212110 + 0 + (0 + 0 + 0)) + (0 + 0 + c 211111 + (0 + 0 + 0)) = _
  simp

lemma row_m211111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 211111) = c 212111 := by
  change (0 + c 212111 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m212110 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 212110) = c 211121 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + 0 + c 211121 + (0 + 0 + 0)) = _
  simp

lemma row_m212111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 212111) = c 212121 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + c 212121 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m212121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 212121) = c 312121 := by
  change (c 312121 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m312121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 312121) = 0 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_m322121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (-pureR 322121) = 0 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p1 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 1) = p 3 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + 0 + 0 + (0 + 0 + p 3)) = _
  simp

lemma row_p10 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 10) = p 2 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + 0 + 0 + (0 + p 2 + 0)) = _
  simp

lemma row_p10000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 10000) = 0 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p100000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 100000) = p 0 := by
  change (0 + 0 + 0 + (p 0 + 0 + 0)) = _
  simp

lemma row_p11 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 11) = c (-100) + c (-1000) := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + c (-100) + c (-1000) + (0 + 0 + 0)) = _
  simp

lemma row_p100010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 100010) = c (-10) + c (-1000) + c (-100000) := by
  change (c (-10) + 0 + 0 + (0 + 0 + 0)) + (c (-1000) + c (-100000) + 0 + (0 + 0 + 0)) = _
  simp [add_assoc]

lemma row_p110000 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 110000) = c (-10000) := by
  change (c (-10000) + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p100011 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 100011) = c (-11) + c (-1100) + c (-101000) := by
  change (c (-11) + 0 + 0 + (0 + 0 + 0)) + (c (-1100) + 0 + c (-101000) + (0 + 0 + 0)) = _
  simp [add_assoc]

lemma row_p101010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 101010) = c (-100010) := by
  change (0 + c (-100010) + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p110010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 110010) = c (-110000) := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + c (-110000) + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p101011 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 101011) = c (-100011) + c (-101010) := by
  change (0 + c (-100011) + 0 + (0 + 0 + 0)) + (0 + 0 + c (-101010) + (0 + 0 + 0)) = _
  simp

lemma row_p110011 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 110011) = c (-111000) := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + 0 + c (-111000) + (0 + 0 + 0)) = _
  simp

lemma row_p111010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 111010) = c (-110010) := by
  change (0 + c (-110010) + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p101111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 101111) = c (-101011) := by
  change (0 + 0 + c (-101011) + (0 + 0 + 0)) = _
  simp

lemma row_p111011 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 111011) = c (-110011) + c (-111010) := by
  change (0 + c (-110011) + 0 + (0 + 0 + 0)) + (0 + 0 + c (-111010) + (0 + 0 + 0)) = _
  simp

lemma row_p211010 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 211010) = c (-111010) := by
  change (c (-111010) + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p111111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 111111) = c (-111011) := by
  change (0 + 0 + c (-111011) + (0 + 0 + 0)) = _
  simp

lemma row_p211011 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 211011) = c (-111011) + c (-111110) + c (-211010) := by
  change (c (-111011) + 0 + 0 + (0 + 0 + 0)) + (c (-111110) + 0 + c (-211010) + (0 + 0 + 0)) = _
  simp [add_assoc]

lemma row_p211021 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 211021) = c (-211110) := by
  change (0 + 0 + 0 + (0 + 0 + 0)) + (0 + c (-211110) + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p211111 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 211111) = c (-111111) + c (-211011) := by
  change (c (-111111) + 0 + c (-211011) + (0 + 0 + 0)) = _
  simp

lemma row_p211121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 211121) = c (-211021) + c (-211111) := by
  change (0 + 0 + c (-211021) + (0 + 0 + 0)) + (0 + c (-211111) + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p212121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 212121) = c (-211121) := by
  change (0 + c (-211121) + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p312121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 312121) = c (-212121) := by
  change (c (-212121) + 0 + 0 + (0 + 0 + 0)) = _
  simp

lemma row_p322121 (c : ℤ → k) (p : Fin 6 → k) :
    row c p (pureR 322121) = 0 := by
  change (0 + 0 + 0 + (0 + 0 + 0)) = _
  simp

end PureCalc
end CriticalE6
end

namespace CriticalE6

variable {k : Type} [Field k]

theorem pure_tor_cf (h : Fin 6 → k) (Y : M k) (i : Fin 6) :
    cf (e i) (br (h,0) Y) = pair (e i) (h,0) * cf (e i) Y := by
  have ht (j : Fin 6) : cf (e i) (torAd j Y) = (C (e i) j : k) * cf (e i) Y :=
    cf_apply _ (root_e i) _
  rw [br_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, ht, smul_eq_mul, pair_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

variable [CharP k 2]

theorem lin_tor {Y : M k} (hy : lin Y) :
    Y.1 = Y.1 0 • (H θ : M k).1 ∧ cf (e 0) Y = 0 ∧ cf (e 2) Y = 0 ∧ cf (e 3) Y = 0 := by
  obtain ⟨⟨h₂,h₃⟩,_,hp,hr,ht⟩ := hy
  have hrow (d : D) (hd : root d) : PureCalc.row (PureCalc.cm Y) (PureCalc.pc Y) d = 0 :=
    (PureCalc.row_br Y _ hd).symm.trans (hr _ hd)
  have hp0 : pair (e 0) Y = 0 := (PureCalc.row_p100000 (PureCalc.cm Y) (PureCalc.pc Y)).symm.trans
    (hrow _ (by decide))
  have hp2 : pair (e 2) Y = 0 := (PureCalc.row_p10 (PureCalc.cm Y) (PureCalc.pc Y)).symm.trans
    (hrow _ (by decide))
  have hp3 : pair (e 3) Y = 0 := (PureCalc.row_p1 (PureCalc.cm Y) (PureCalc.pc Y)).symm.trans
    (hrow _ (by decide))
  have hc0 : cf (e 0) Y = 0 := by
    have h := ht (![0,1,0,0,0,0] : Fin 6 → k) rfl rfl
    simpa [psi,pure_tor_cf,pair_apply,Fin.sum_univ_six,C,e] using h
  have hc2 : cf (e 2) Y = 0 := by
    have h := ht (![1,0,0,0,0,0] : Fin 6 → k) rfl rfl
    simpa [psi,pure_tor_cf,pair_apply,Fin.sum_univ_six,C,e,hc0] using h
  have hc3 : cf (e 3) Y = 0 := by simpa [psi,hc0,hc2] using hp
  refine ⟨?_,hc0,hc2,hc3⟩
  norm_num [pair_apply, Fin.sum_univ_six, C, e, CharTwo.neg_eq] at hp0 hp2 hp3
  simp only [CharTwo.two_eq_zero,zero_mul,zero_add,add_zero] at hp0 hp2 hp3
  have z₂ : Y.1 2 = 0 := hp3
  have z₄ := h₂.symm.trans z₂
  have z₁ : Y.1 1 = 0 := by simpa [z₂,z₄] using hp0
  have z₃ : Y.1 3 = Y.1 0 := (CharTwo.add_eq_zero.mp hp2).symm
  have z₅ := h₃.symm.trans z₃
  have h3k : (3:k) = 1 := by rw [show (3:k) = 2+1 by ring, CharTwo.two_eq_zero,zero_add]
  funext i
  fin_cases i <;> simp [z₁,z₂,z₃,z₄,z₅,H,θ,h3k,CharTwo.two_eq_zero]

end CriticalE6

noncomputable section
namespace CriticalE6
namespace PureCalc
variable {k : Type} [Field k]

variable [CharP k 2]

private lemma eq_add {a b : k} (h : a + b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

private lemma eq_tail {a b d : k} (hab : a = b) (h : a+b+d = 0) : d = 0 := by
  rw [hab, ← two_mul, CharTwo.two_eq_zero, zero_mul, zero_add] at h
  exact h

set_option maxHeartbeats 2000000 in
private lemma solve_rows (c : ℤ → k) (p : Fin 6 → k) (q : k)
    (hflip : ∀ r, root r → c (pack (flip r)) = c (pack r))
    (hrow : ∀ r, root r → row c p r = 0)
    (h0 : c 100000 = 0) (h2 : c 1000 = 0) (h3 : c 100 = 0) :
    ∀ d, root d → c (pack d) = fs (c (-322121)) (c (-312121)) (c (-212110)) (c (-101111)) (c (-101010)) (c 10000) (c 111010) (c 322121) q (c (-1100)) (c (-1000)) (c 101010) (pack d) := by
  have hp100000 : c 100000 = 0 :=
    h0
  have hp1000 : c 1000 = 0 :=
    h2
  have hp100 : c 100 = 0 :=
    h3
  have hp1100 : c 1100 = 0 :=
    ((row_m100 c p).symm.trans (hrow (-pureR 100) ((norm_root _).mp (by decide))))
  have hp110000 : c 110000 = 0 :=
    ((row_m10000 c p).symm.trans (hrow (-pureR 10000) ((norm_root _).mp (by decide))))
  have hp101000 : c 101000 = 0 :=
    ((row_m100000 c p).symm.trans (hrow (-pureR 100000) ((norm_root _).mp (by decide))))
  have hp111000 : c 111000 = 0 :=
    ((row_m110000 c p).symm.trans (hrow (-pureR 110000) ((norm_root _).mp (by decide))))
  have hp101110 : c 101110 = 0 :=
    ((row_m101010 c p).symm.trans (hrow (-pureR 101010) ((norm_root _).mp (by decide))))
  have hp101011 : c 101011 = 0 :=
    ((row_m101100 c p).symm.trans (hrow (-pureR 101100) ((norm_root _).mp (by decide))))
  have hp101111 : c 101111 = 0 :=
    ((row_m101110 c p).symm.trans (hrow (-pureR 101110) ((norm_root _).mp (by decide))))
  have hp111011 : c 111011 = 0 :=
    ((row_m111100 c p).symm.trans (hrow (-pureR 111100) ((norm_root _).mp (by decide))))
  have hp211110 : c 211110 = 0 :=
    ((row_m211010 c p).symm.trans (hrow (-pureR 211010) ((norm_root _).mp (by decide))))
  have hp211111 : c 211111 = 0 :=
    ((row_m111111 c p).symm.trans (hrow (-pureR 111111) ((norm_root _).mp (by decide))))
  have hp212111 : c 212111 = 0 :=
    ((row_m211111 c p).symm.trans (hrow (-pureR 211111) ((norm_root _).mp (by decide))))
  have hp211121 : c 211121 = 0 :=
    ((row_m212110 c p).symm.trans (hrow (-pureR 212110) ((norm_root _).mp (by decide))))
  have hp212121 : c 212121 = 0 :=
    ((row_m212111 c p).symm.trans (hrow (-pureR 212111) ((norm_root _).mp (by decide))))
  have hp312121 : c 312121 = 0 :=
    ((row_m212121 c p).symm.trans (hrow (-pureR 212121) ((norm_root _).mp (by decide))))
  have hm10000 : c (-10000) = 0 :=
    ((row_p110000 c p).symm.trans (hrow (pureR 110000) ((norm_root _).mp (by decide))))
  have hm100010 : c (-100010) = 0 :=
    ((row_p101010 c p).symm.trans (hrow (pureR 101010) ((norm_root _).mp (by decide))))
  have hm110000 : c (-110000) = 0 :=
    ((row_p110010 c p).symm.trans (hrow (pureR 110010) ((norm_root _).mp (by decide))))
  have hm111000 : c (-111000) = 0 :=
    ((row_p110011 c p).symm.trans (hrow (pureR 110011) ((norm_root _).mp (by decide))))
  have hm110010 : c (-110010) = 0 :=
    ((row_p111010 c p).symm.trans (hrow (pureR 111010) ((norm_root _).mp (by decide))))
  have hm101011 : c (-101011) = 0 :=
    ((row_p101111 c p).symm.trans (hrow (pureR 101111) ((norm_root _).mp (by decide))))
  have hm111010 : c (-111010) = 0 :=
    ((row_p211010 c p).symm.trans (hrow (pureR 211010) ((norm_root _).mp (by decide))))
  have hm111011 : c (-111011) = 0 :=
    ((row_p111111 c p).symm.trans (hrow (pureR 111111) ((norm_root _).mp (by decide))))
  have hm211110 : c (-211110) = 0 :=
    ((row_p211021 c p).symm.trans (hrow (pureR 211021) ((norm_root _).mp (by decide))))
  have hm211121 : c (-211121) = 0 :=
    ((row_p212121 c p).symm.trans (hrow (pureR 212121) ((norm_root _).mp (by decide))))
  have hm212121 : c (-212121) = 0 :=
    ((row_p312121 c p).symm.trans (hrow (pureR 312121) ((norm_root _).mp (by decide))))
  have hp101100 : c 101100 = c 101010 :=
    (eq_add ((row_m101000 c p).symm.trans (hrow (-pureR 101000) ((norm_root _).mp (by decide)))))
  have hp100011 : c 100011 = c 101010 :=
    (eq_add ((row_m1100 c p).symm.trans (hrow (-pureR 1100) ((norm_root _).mp (by decide))))).symm.trans hp101100
  have hp111100 : c 111100 = c 111010 :=
    (eq_add ((row_m111000 c p).symm.trans (hrow (-pureR 111000) ((norm_root _).mp (by decide)))))
  have hp212110 : c 212110 = 0 :=
    (eq_add ((row_m211110 c p).symm.trans (hrow (-pureR 211110) ((norm_root _).mp (by decide))))).trans hp211111
  have hm100 : c (-100) = c (-1000) :=
    (eq_add ((row_p11 c p).symm.trans (hrow (pureR 11) ((norm_root _).mp (by decide)))))
  have hm100011 : c (-100011) = c (-101010) :=
    (eq_add ((row_p101011 c p).symm.trans (hrow (pureR 101011) ((norm_root _).mp (by decide)))))
  have hm110011 : c (-110011) = 0 :=
    (eq_add ((row_p111011 c p).symm.trans (hrow (pureR 111011) ((norm_root _).mp (by decide))))).trans hm111010
  have hm1 : c (-1) = c (-1000) :=
    (hflip (-pureR 100) ((norm_root _).mp (by decide))).trans hm100
  have hm10 : c (-10) = c (-1000) :=
    (hflip (-pureR 1000) ((norm_root _).mp (by decide)))
  have hm11 : c (-11) = c (-1100) :=
    (hflip (-pureR 1100) ((norm_root _).mp (by decide)))
  have hm101000 : c (-101000) = 0 :=
    (hflip (-pureR 101000) ((norm_root _).mp (by decide))).symm.trans hm100010
  have hm101100 : c (-101100) = c (-101010) :=
    (hflip (-pureR 101100) ((norm_root _).mp (by decide))).symm.trans hm100011
  have hm101110 : c (-101110) = 0 :=
    (hflip (-pureR 101110) ((norm_root _).mp (by decide))).symm.trans hm101011
  have hm111100 : c (-111100) = 0 :=
    (hflip (-pureR 111100) ((norm_root _).mp (by decide))).symm.trans hm110011
  have hm111110 : c (-111110) = 0 :=
    (hflip (-pureR 111110) ((norm_root _).mp (by decide))).symm.trans hm111011
  have hm211011 : c (-211011) = 0 :=
    (hflip (-pureR 211110) ((norm_root _).mp (by decide))).trans hm211110
  have hm111111 : c (-111111) = 0 :=
    (eq_add ((row_p211111 c p).symm.trans (hrow (pureR 211111) ((norm_root _).mp (by decide))))).trans hm211011
  have hm211021 : c (-211021) = c (-212110) :=
    (hflip (-pureR 212110) ((norm_root _).mp (by decide)))
  have hm211111 : c (-211111) = c (-212110) :=
    (eq_add ((row_p211121 c p).symm.trans (hrow (pureR 211121) ((norm_root _).mp (by decide))))).symm.trans hm211021
  have hm212111 : c (-212111) = 0 :=
    (hflip (-pureR 212111) ((norm_root _).mp (by decide))).symm.trans hm211121
  have hp1 : c 1 = 0 :=
    (hflip (pureR 1) ((norm_root _).mp (by decide))).symm.trans hp100
  have hp10 : c 10 = 0 :=
    (hflip (pureR 10) ((norm_root _).mp (by decide))).symm.trans hp1000
  have hp11 : c 11 = 0 :=
    (hflip (pureR 11) ((norm_root _).mp (by decide))).symm.trans hp1100
  have hp100010 : c 100010 = 0 :=
    (hflip (pureR 100010) ((norm_root _).mp (by decide))).symm.trans hp101000
  have hp110010 : c 110010 = 0 :=
    (hflip (pureR 110010) ((norm_root _).mp (by decide))).symm.trans hp111000
  have hp110011 : c 110011 = c 111010 :=
    (hflip (pureR 110011) ((norm_root _).mp (by decide))).symm.trans hp111100
  have hp111110 : c 111110 = 0 :=
    (hflip (pureR 111011) ((norm_root _).mp (by decide))).trans hp111011
  have hp211010 : c 211010 = 0 :=
    (eq_add ((row_m111010 c p).symm.trans (hrow (-pureR 111010) ((norm_root _).mp (by decide))))).trans hp111110
  have hp211011 : c 211011 = 0 :=
    (hflip (pureR 211011) ((norm_root _).mp (by decide))).symm.trans hp211110
  have hp211021 : c 211021 = 0 :=
    (hflip (pureR 211021) ((norm_root _).mp (by decide))).symm.trans hp212110
  have hp111111 : c 111111 = 0 :=
    eq_tail (hp211110.trans hp211011.symm) ((row_m111110 c p).symm.trans (hrow (-pureR 111110) ((norm_root _).mp (by decide))))
  have hm100000 : c (-100000) = 0 :=
    eq_tail hm10 ((row_p100010 c p).symm.trans (hrow (pureR 100010) ((norm_root _).mp (by decide))))
  have hm211010 : c (-211010) = 0 :=
    eq_tail (hm111011.trans hm111110.symm) ((row_p211011 c p).symm.trans (hrow (pureR 211011) ((norm_root _).mp (by decide))))
  apply pure_induction (fun d => c (pack d) = fs (c (-322121)) (c (-312121)) (c (-212110)) (c (-101111)) (c (-101010)) (c 10000) (c 111010) (c 322121) q (c (-1100)) (c (-1000)) (c 101010) (pack d))
  · exact ⟨hp1.trans (fs_p1 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm1.trans (fs_m1 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp10.trans (fs_p10 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm10.trans (fs_m10 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp100.trans (fs_p100 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm100.trans (fs_m100 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp1000.trans (fs_p1000 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m1000 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨(fs_p10000 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm10000.trans (fs_m10000 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp100000.trans (fs_p100000 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm100000.trans (fs_m100000 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp11.trans (fs_p11 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm11.trans (fs_m11 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp1100.trans (fs_p1100 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m1100 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp100010.trans (fs_p100010 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm100010.trans (fs_m100010 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp101000.trans (fs_p101000 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm101000.trans (fs_m101000 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp110000.trans (fs_p110000 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm110000.trans (fs_m110000 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp100011.trans (fs_p100011 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm100011.trans (fs_m100011 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨(fs_p101010 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m101010 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp101100.trans (fs_p101100 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm101100.trans (fs_m101100 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp110010.trans (fs_p110010 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm110010.trans (fs_m110010 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp111000.trans (fs_p111000 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm111000.trans (fs_m111000 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp101011.trans (fs_p101011 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm101011.trans (fs_m101011 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp101110.trans (fs_p101110 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm101110.trans (fs_m101110 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp110011.trans (fs_p110011 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm110011.trans (fs_m110011 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨(fs_p111010 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm111010.trans (fs_m111010 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp111100.trans (fs_p111100 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm111100.trans (fs_m111100 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp101111.trans (fs_p101111 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m101111 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp111011.trans (fs_p111011 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm111011.trans (fs_m111011 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp111110.trans (fs_p111110 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm111110.trans (fs_m111110 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp211010.trans (fs_p211010 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm211010.trans (fs_m211010 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp111111.trans (fs_p111111 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm111111.trans (fs_m111111 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp211011.trans (fs_p211011 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm211011.trans (fs_m211011 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp211110.trans (fs_p211110 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm211110.trans (fs_m211110 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp211021.trans (fs_p211021 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm211021.trans (fs_m211021 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp211111.trans (fs_p211111 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm211111.trans (fs_m211111 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp212110.trans (fs_p212110 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m212110 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp211121.trans (fs_p211121 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm211121.trans (fs_m211121 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp212111.trans (fs_p212111 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm212111.trans (fs_m212111 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp212121.trans (fs_p212121 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      hm212121.trans (fs_m212121 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨hp312121.trans (fs_p312121 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m312121 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  · exact ⟨(fs_p322121 _ _ _ _ _ _ _ _ _ _ _ _).symm,
      (fs_m322121 _ _ _ _ _ _ _ _ _ _ _ _).symm⟩

lemma lin_full (Y : M k) (hy : lin Y) :
    ∃ l s b r u a p t q w v j : k, Y = full l s b r u a p t q w v j := by
  obtain ⟨hc, h0, h2, h3⟩ := lin_tor hy
  let c := cm Y
  let q := Y.1 0
  have ht (d : D) (hd : root d) : c (pack d) = cf d Y := by
    unfold c cm
    rw [id_pack _ hd]
  have hflip (d : D) (hd : root d) : c (pack (flip d)) = c (pack d) := by
    rw [ht _ (flip_root _ hd), ht _ hd, hy.2.1 _ hd]
  have hr (d : D) (hd : root d) : row c (pc Y) d = 0 := by
    rw [← row_br _ _ hd]
    exact hy.2.2.2.1 _ hd
  have h := solve_rows c (pc Y) q hflip hr ((ht _ (root_e 0)).trans h0)
    ((ht _ (root_e 2)).trans h2) ((ht _ (root_e 3)).trans h3)
  refine ⟨(c (-322121)), (c (-312121)), (c (-212110)), (c (-101111)), (c (-101010)), (c 10000), (c 111010), (c 322121), q, (c (-1100)), (c (-1000)), (c 101010), M_ext ?_ ?_⟩
  · simp [full, shape, E, q]; exact hc
  · intro d hd
    rw [← ht _ hd, cf_full _ _ _ _ _ _ _ _ _ _ _ _ _ hd, h _ hd]

end PureCalc
end CriticalE6
end
