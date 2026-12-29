import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.RootAction

/- The root list, Cartan coordinates, and spaces supporting the centralizer. -/

namespace MovingContact

variable {k : Type} [Field k]

private def cartSet (eight : Bool) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => ¬ (i = l eight ∨ (eight = false ∧ i = 7)))

private lemma cartF (eight : Bool) : f eight k = ∑ i ∈ cartSet eight, E (-e i) := by
  simp only [cartSet, Finset.sum_filter, f, ite_not]

private lemma cartSum (g : Fin 8 → k) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  simp [Fin.sum_univ_succ]
  abel

private lemma cartFst (eight : Bool) (Y : M k) (hf : br (f eight k) Y = 0)
    (i : Fin 8) (hi : i ∈ cartSet eight) : cf (e i) Y = 0 := by
  have h := congrArg (fun Z : M k => Z.1 i) hf
  simp only [cartF,map_sum,LinearMap.sum_apply,Prod.fst_sum,Finset.sum_apply] at h
  rw [Finset.sum_eq_single_of_mem i hi] at h
  · simpa [fst_br_E _ ((root_neg_iff _).mpr (root_e i)),H,e] using h
  · intro j _ hj
    simp [fst_br_E _ ((root_neg_iff _).mpr (root_e j)),H,e,Ne.symm hj]

private lemma cartAll (eight : Bool) (Y : M k) (hf : br (f eight k) Y = 0) (s : D)
    (hs : root s) :
    ∑ i ∈ cartSet eight, (cf (s + e i) Y + if s = -e i then pair (-e i) Y else 0) = 0 := by
  have h := congrArg (cf s) hf
  rw [cartF,map_sum,LinearMap.sum_apply,map_sum,map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [cf_br_E _ _ hs ((root_neg_iff _).mpr (root_e i)),sub_neg_eq_add]

private lemma cartPair (eight : Bool) (Y : M k) (hf : br (f eight k) Y = 0)
    (i : Fin 8) (hi : i ∈ cartSet eight) : pair (-e i) Y = 0 := by
  have h := cartAll eight Y hf (-e i) ((root_neg_iff _).mpr (root_e i))
  have hz (j : Fin 8) : cf (-e i + e j) Y = 0 := by
    apply cf_nonroot
    rw [neg_add_eq_sub, root_sub_iff (root_e j) (root_e i), b_e_left]
    exact (show ∀ i j : Fin 8, C (e i) j ≠ 1 by decide) i j
  rw [Finset.sum_eq_single_of_mem i hi] at h
  · rw [hz,ite_eq_left rfl,zero_add] at h
    exact h
  · intro j _ hj
    have hne : -e i ≠ -e j := by
      intro he
      have h' := congrFun (neg_inj.mp he) j
      simp [e,hj] at h'
    rw [hz,ite_eq_right hne,add_zero]

private lemma cartPos (eight : Bool) (Y : M k) (hf : br (f eight k) Y = 0)
    (i : Fin 8) (hi : i ∈ cartSet eight) : pair (e i) Y = 0 := by
  have h := cartPair eight Y hf i hi
  have hn (j : Fin 8) : C (-e i) j = -C (e i) j := by
    rw [← b_e_left, b_neg_right, b_e_left]
  simpa only [pair_apply,hn,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] using h

private lemma cartNext (eight : Bool) (Y : M k) (hf : br (f eight k) Y = 0) (s : D)
    (hs : root s) : (∑ i ∈ cartSet eight, cf (s + e i) Y) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (cartAll eight Y hf s hs)
  rw [cartPair eight Y hf i hi,ite_self,add_zero]


variable [CharP k 2]

private lemma cart_three : (3:k) = 1 := by
  rw [show (3:k) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]

private lemma cart_four : (4:k) = 0 := by
  rw [show (4:k) = 2+2 by ring,CharTwo.add_self_eq_zero]

lemma cart7_eq :
    (H ![0,1,1,0,0,0,0,0] + H ![0,1,0,0,1,0,1,0] : M k) = H θ7 := by
  refine Prod.ext ?_ (by simp [H])
  funext i
  fin_cases i <;> simp [H,θ7,cart_three,cart_four,CharTwo.two_eq_zero,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 600000 in
lemma cart8 (Y : M k) (hf : br (f true k) Y = 0) :
    (∀ i : Fin 8, i ≠ 7 → cf (e i) Y = 0) ∧
    (∀ s, root s → cf (s + e 0) Y + cf (s + e 1) Y + cf (s + e 2) Y +
      cf (s + e 3) Y + cf (s + e 4) Y + cf (s + e 5) Y + cf (s + e 6) Y = 0) ∧
    Y.1 = (Y.1 1 • H θ : M k).1 := by
  refine ⟨fun i hi => cartFst true Y hf i (by simp [cartSet,l,hi]),?_,?_⟩
  · intro s hs
    simpa [cartSet, Finset.sum_filter,cartSum,l] using cartNext true Y hf s hs
  have h0 := cartPos true Y hf 0 (by decide)
  have h1 := cartPos true Y hf 1 (by decide)
  have h2 := cartPos true Y hf 2 (by decide)
  have h3 := cartPos true Y hf 3 (by decide)
  have h4 := cartPos true Y hf 4 (by decide)
  have h5 := cartPos true Y hf 5 (by decide)
  have h6 := cartPos true Y hf 6 (by decide)
  norm_num [pair_apply,cartSum,C,e,CharTwo.neg_eq] at h0 h1 h2 h3 h4 h5 h6
  simp only [CharTwo.two_eq_zero,zero_mul,zero_add,add_zero] at h0 h1 h2 h3 h4 h5 h6
  have z0 : Y.1 0 = 0 := h1
  have z2 : Y.1 2 = 0 := h3
  have z3 : Y.1 3 = 0 := by simpa [z0] using h2
  have z4 : Y.1 4 = Y.1 1 := by
    rw [z2,add_zero,CharTwo.add_eq_zero] at h0
    exact h0.symm
  have z5 : Y.1 5 = 0 := by simpa [z0] using h4
  have z6 : Y.1 6 = Y.1 1 := (CharTwo.add_eq_zero.mp h5).symm.trans z4
  have z7 : Y.1 7 = 0 := by simpa [z5] using h6
  have h₅ : (5:k) = 1 := by rw [show (5:k) = 4+1 by ring,cart_four,zero_add]
  have h₆ : (6:k) = 0 := by rw [show (6:k) = 3+3 by ring,CharTwo.add_self_eq_zero]
  funext i
  fin_cases i <;> simp [H,θ,z0,z2,z3,z4,z5,z6,z7,CharTwo.two_eq_zero,cart_three,cart_four,h₅,h₆]

set_option maxHeartbeats 600000 in
lemma cart7 (Y : M k) (hf : br (f false k) Y = 0) (hy : Y.1 7 = 0) :
    (∀ i : Fin 8, i ≠ 3 → i ≠ 7 → cf (e i) Y = 0) ∧
    (∀ s, root s → cf (s + e 0) Y + cf (s + e 1) Y + cf (s + e 2) Y +
      cf (s + e 4) Y + cf (s + e 5) Y + cf (s + e 6) Y = 0) ∧
    Y.1 = (Y.1 2 • H ![0,1,1,0,0,0,0,0] + Y.1 4 • H ![0,1,0,0,1,0,1,0] : M k).1 := by
  refine ⟨fun i hi hi' => cartFst false Y hf i (by simp [cartSet,l,hi,hi']),?_,?_⟩
  · intro s hs
    simpa [cartSet, Finset.sum_filter,cartSum,l] using cartNext false Y hf s hs
  have h0 := cartPos false Y hf 0 (by decide)
  have h1 := cartPos false Y hf 1 (by decide)
  have h2 := cartPos false Y hf 2 (by decide)
  have h4 := cartPos false Y hf 4 (by decide)
  have h5 := cartPos false Y hf 5 (by decide)
  norm_num [pair_apply,cartSum,C,e,CharTwo.neg_eq] at h0 h1 h2 h4 h5
  simp only [CharTwo.two_eq_zero,zero_mul,zero_add,add_zero] at h0 h1 h2 h4 h5
  have z0 : Y.1 0 = 0 := h1
  have z1 : Y.1 1 = Y.1 2 + Y.1 4 := by
    rw [add_assoc,CharTwo.add_eq_zero] at h0
    exact h0
  have z3 : Y.1 3 = 0 := by simpa [z0] using h2
  have z5 : Y.1 5 = 0 := by simpa [z0] using h4
  have z6 : Y.1 6 = Y.1 4 := (CharTwo.add_eq_zero.mp h5).symm
  funext i
  fin_cases i <;> simp [H,z0,z1,z3,z5,z6,hy]

end MovingContact

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

def pack (r : D) : ℤ :=
  10000000*r 0 + 1000000*r 1 + 100000*r 2 + 10000*r 3 + 1000*r 4 + 100*r 5 + 10*r 6 + r 7

def decode (z : ℤ) : D :=
  ![z/10000000 % 10, z/1000000 % 10, z/100000 % 10, z/10000 % 10, z/1000 % 10, z/100 % 10, z/10 % 10, z % 10]

def unpack (z : ℤ) : D := if z < 0 then -decode (-z) else decode z

lemma pack_neg (s : D) : pack (-s) = -pack s := by simp [pack]; ring
lemma pack_add (r s : D) : pack (r+s) = pack r + pack s := by simp [pack]; ring

private lemma pos_bounds (s : D) (hs : root s) (h : 0 ≤ s) (i : Fin 8) :
    0 ≤ s i ∧ s i ≤ 7 := ⟨h i, (root_bound hs i).2⟩

set_option maxHeartbeats 2000000 in
lemma decode_pos (s : D) (hs : root s) (h : 0 ≤ s) : decode (pack s) = s := by
  have h0 := pos_bounds s hs h 0
  have h1 := pos_bounds s hs h 1
  have h2 := pos_bounds s hs h 2
  have h3 := pos_bounds s hs h 3
  have h4 := pos_bounds s hs h 4
  have h5 := pos_bounds s hs h 5
  have h6 := pos_bounds s hs h 6
  have h7 := pos_bounds s hs h 7
  funext i
  fin_cases i <;> norm_num [decode,pack] <;> omega

private lemma pack_pos (s : D) (hs : root s) (h : 0 ≤ s) : 0 < pack s := by
  have h0 := pos_bounds s hs h 0
  have h1 := pos_bounds s hs h 1
  have h2 := pos_bounds s hs h 2
  have h3 := pos_bounds s hs h 3
  have h4 := pos_bounds s hs h 4
  have h5 := pos_bounds s hs h 5
  have h6 := pos_bounds s hs h 6
  have h7 := pos_bounds s hs h 7
  by_contra! hbad
  unfold pack at hbad
  exact root_ne_zero hs (by funext i; fin_cases i <;> norm_num <;> omega)

lemma id_pack (r : D) (hr : root r) : unpack (pack r) = r := by
  rcases root_sign hr with h|h
  · have hh := pack_pos (-r) ((root_neg_iff _).mpr hr) (neg_nonneg.mpr h)
    rw [pack_neg] at hh
    rw [unpack, ite_eq_left (by omega : pack r < 0), ← pack_neg,
      decode_pos _ ((root_neg_iff _).mpr hr) (neg_nonneg.mpr h), neg_neg]
  · rw [unpack, ite_eq_right (not_lt.mpr (pack_pos r hr h).le), decode_pos r hr h]

def norm (r : D) : ℤ :=
  r 0*r 0 + r 1*r 1 + r 2*r 2 + r 3*r 3 + r 4*r 4 + r 5*r 5 + r 6*r 6 + r 7*r 7 -
  r 0*r 1 - r 0*r 2 - r 2*r 3 - r 0*r 4 - r 4*r 5 - r 5*r 6 - r 6*r 7

lemma norm_root (r : D) : norm r = 1 ↔ root r := by
  have h : b r r = 2 * norm r := by
    norm_num [b, C, sumEight, norm]
    ring
  rw [root, h]
  omega

lemma root_eq {r s : D} (hr : root r) (hs : root s) : r = s ↔ pack r = pack s :=
  ⟨congrArg pack, fun h => (id_pack _ hr).symm.trans ((congrArg unpack h).trans (id_pack _ hs))⟩

def cm (Y : M k) (z : ℤ) := cf (unpack z) Y

def get (c : ℤ → k) (r : D) : k := if norm r = 1 then c (pack r) else 0

lemma cf_get (Y : M k) (r : D) : cf r Y = get (cm Y) r := by
  unfold get
  by_cases hr : root r
  · rw [ite_eq_left ((norm_root _).mpr hr), cm, id_pack _ hr]
  · rw [ite_eq_right (mt (norm_root _).mp hr), cf_nonroot _ hr]


end MovingContact.XCalc
end

namespace MovingContact.XCalc

def codes : List ℤ := [1, 10, 11, 100, 110, 111, 1000, 1100, 1110, 1111, 10000, 100000, 110000, 1000000, 10000000, 10001000, 10001100, 10001110, 10001111, 10100000, 10101000, 10101100, 10101110, 10101111, 10110000, 10111000, 10111100, 10111110, 10111111, 11000000, 11001000, 11001100, 11001110, 11001111, 11100000, 11101000, 11101100, 11101110, 11101111, 11110000, 11111000, 11111100, 11111110, 11111111, 21101000, 21101100, 21101110, 21101111, 21102100, 21102110, 21102111, 21102210, 21102211, 21102221, 21111000, 21111100, 21111110, 21111111, 21112100, 21112110, 21112111, 21112210, 21112211, 21112221, 21211000, 21211100, 21211110, 21211111, 21212100, 21212110, 21212111, 21212210, 21212211, 21212221, 31212100, 31212110, 31212111, 31212210, 31212211, 31212221, 31213210, 31213211, 31213221, 31213321, 32212100, 32212110, 32212111, 32212210, 32212211, 32212221, 32213210, 32213211, 32213221, 32213321, 42213210, 42213211, 42213221, 42213321, 42214321, 42313210, 42313211, 42313221, 42313321, 42314321, 42323210, 42323211, 42323221, 42323321, 42324321, 52314321, 52324321, 52424321, 53314321, 53324321, 53424321, 63424321, 63425321, 63425421, 63425431, 63425432]

end MovingContact.XCalc

namespace MovingContact.XCalc

private lemma simple_in (i : Fin 8) : pack (e i) ∈ codes := by
  fin_cases i <;> decide +kernel

-- Check closure under all simple root additions that preserve squared norm two.
set_option maxHeartbeats 2000000 in
private lemma closed_in : ∀ z ∈ codes, ∀ i : Fin 8, C (decode z) i = -1 →
    z + pack (e i) ∈ codes := by
  decide +kernel

private lemma pack_pos_in {s : D} (hs : root s) (hp : 0 ≤ s) : pack s ∈ codes := by
  suffices ∀ (n : ℕ) (r : D), root r → 0 ≤ r → ht r ≤ n → pack r ∈ codes by
    exact this (ht s).toNat s hs hp (by omega)
  intro n
  induction n with
  | zero =>
    intro r hr hp hu
    have hz : r = 0 := by
      funext i
      have hle : r i ≤ ht r := Finset.single_le_sum (f := r)
        (fun j _ => hp j) (Finset.mem_univ i)
      have hn : 0 ≤ r i := hp i
      change r i = 0
      omega
    exact (root_ne_zero hr hz).elim
  | succ n ih =>
    intro r hr hp hu
    obtain ⟨i,hi⟩ : ∃ i, 0 < r i * C r i := by
      by_contra! he
      have hle : b r r ≤ 0 := Finset.sum_nonpos (fun i _ => he i)
      unfold root at hr
      omega
    by_cases h : r = e i
    · rw [h]
      exact simple_in i
    have hn : 0 ≤ r i := hp i
    have hci : C r i = 1 := by
      have hl : 0 < C r i := pos_of_mul_pos_right hi hn
      have hu := b_le_one hr (root_e i) h
      rw [b_e_right] at hu
      omega
    have hr' := (root_sub_iff hr (root_e i)).mpr ((b_e_right r i).trans hci)
    have hp' : 0 ≤ r - e i := by
      intro j
      change (0:ℤ) ≤ r j - e i j
      by_cases hji : j = i
      · subst j
        rw [hci,mul_one] at hi
        simp [e]
        omega
      · simpa [e, hji] using (show 0 ≤ r j from hp j)
    have hm := ih _ hr' hp' (by rw [ht_sub, ht_e]; omega)
    have hc : C (decode (pack (r-e i))) i = -1 := by
      rw [decode_pos _ hr' hp', ← b_e_right, b_sub_left, b_e_right,
        hci, show b (e i) (e i) = 2 from root_e i]
      decide
    have hm' := closed_in _ hm i hc
    rwa [← pack_add, sub_add_cancel] at hm'

private lemma reduce_sign (P : ℤ → Prop) (hp : ∀ z ∈ codes, P z ∧ P (-z))
    (s : D) (hs : root s) : P (pack s) := by
  rcases root_sign hs with hn | hn
  · have h := (hp _ (pack_pos_in ((root_neg_iff _).mpr hs) (neg_nonneg.mpr hn))).2
    rwa [pack_neg, neg_neg] at h
  · exact (hp _ (pack_pos_in hs hn)).1

set_option maxHeartbeats 2000000 in
lemma tag_induction (P : ℤ → Prop)
    (h1 : P 1 ∧ P (-1))
    (h10 : P 10 ∧ P (-10))
    (h11 : P 11 ∧ P (-11))
    (h100 : P 100 ∧ P (-100))
    (h110 : P 110 ∧ P (-110))
    (h111 : P 111 ∧ P (-111))
    (h1000 : P 1000 ∧ P (-1000))
    (h1100 : P 1100 ∧ P (-1100))
    (h1110 : P 1110 ∧ P (-1110))
    (h1111 : P 1111 ∧ P (-1111))
    (h10000 : P 10000 ∧ P (-10000))
    (h100000 : P 100000 ∧ P (-100000))
    (h110000 : P 110000 ∧ P (-110000))
    (h1000000 : P 1000000 ∧ P (-1000000))
    (h10000000 : P 10000000 ∧ P (-10000000))
    (h10001000 : P 10001000 ∧ P (-10001000))
    (h10001100 : P 10001100 ∧ P (-10001100))
    (h10001110 : P 10001110 ∧ P (-10001110))
    (h10001111 : P 10001111 ∧ P (-10001111))
    (h10100000 : P 10100000 ∧ P (-10100000))
    (h10101000 : P 10101000 ∧ P (-10101000))
    (h10101100 : P 10101100 ∧ P (-10101100))
    (h10101110 : P 10101110 ∧ P (-10101110))
    (h10101111 : P 10101111 ∧ P (-10101111))
    (h10110000 : P 10110000 ∧ P (-10110000))
    (h10111000 : P 10111000 ∧ P (-10111000))
    (h10111100 : P 10111100 ∧ P (-10111100))
    (h10111110 : P 10111110 ∧ P (-10111110))
    (h10111111 : P 10111111 ∧ P (-10111111))
    (h11000000 : P 11000000 ∧ P (-11000000))
    (h11001000 : P 11001000 ∧ P (-11001000))
    (h11001100 : P 11001100 ∧ P (-11001100))
    (h11001110 : P 11001110 ∧ P (-11001110))
    (h11001111 : P 11001111 ∧ P (-11001111))
    (h11100000 : P 11100000 ∧ P (-11100000))
    (h11101000 : P 11101000 ∧ P (-11101000))
    (h11101100 : P 11101100 ∧ P (-11101100))
    (h11101110 : P 11101110 ∧ P (-11101110))
    (h11101111 : P 11101111 ∧ P (-11101111))
    (h11110000 : P 11110000 ∧ P (-11110000))
    (h11111000 : P 11111000 ∧ P (-11111000))
    (h11111100 : P 11111100 ∧ P (-11111100))
    (h11111110 : P 11111110 ∧ P (-11111110))
    (h11111111 : P 11111111 ∧ P (-11111111))
    (h21101000 : P 21101000 ∧ P (-21101000))
    (h21101100 : P 21101100 ∧ P (-21101100))
    (h21101110 : P 21101110 ∧ P (-21101110))
    (h21101111 : P 21101111 ∧ P (-21101111))
    (h21102100 : P 21102100 ∧ P (-21102100))
    (h21102110 : P 21102110 ∧ P (-21102110))
    (h21102111 : P 21102111 ∧ P (-21102111))
    (h21102210 : P 21102210 ∧ P (-21102210))
    (h21102211 : P 21102211 ∧ P (-21102211))
    (h21102221 : P 21102221 ∧ P (-21102221))
    (h21111000 : P 21111000 ∧ P (-21111000))
    (h21111100 : P 21111100 ∧ P (-21111100))
    (h21111110 : P 21111110 ∧ P (-21111110))
    (h21111111 : P 21111111 ∧ P (-21111111))
    (h21112100 : P 21112100 ∧ P (-21112100))
    (h21112110 : P 21112110 ∧ P (-21112110))
    (h21112111 : P 21112111 ∧ P (-21112111))
    (h21112210 : P 21112210 ∧ P (-21112210))
    (h21112211 : P 21112211 ∧ P (-21112211))
    (h21112221 : P 21112221 ∧ P (-21112221))
    (h21211000 : P 21211000 ∧ P (-21211000))
    (h21211100 : P 21211100 ∧ P (-21211100))
    (h21211110 : P 21211110 ∧ P (-21211110))
    (h21211111 : P 21211111 ∧ P (-21211111))
    (h21212100 : P 21212100 ∧ P (-21212100))
    (h21212110 : P 21212110 ∧ P (-21212110))
    (h21212111 : P 21212111 ∧ P (-21212111))
    (h21212210 : P 21212210 ∧ P (-21212210))
    (h21212211 : P 21212211 ∧ P (-21212211))
    (h21212221 : P 21212221 ∧ P (-21212221))
    (h31212100 : P 31212100 ∧ P (-31212100))
    (h31212110 : P 31212110 ∧ P (-31212110))
    (h31212111 : P 31212111 ∧ P (-31212111))
    (h31212210 : P 31212210 ∧ P (-31212210))
    (h31212211 : P 31212211 ∧ P (-31212211))
    (h31212221 : P 31212221 ∧ P (-31212221))
    (h31213210 : P 31213210 ∧ P (-31213210))
    (h31213211 : P 31213211 ∧ P (-31213211))
    (h31213221 : P 31213221 ∧ P (-31213221))
    (h31213321 : P 31213321 ∧ P (-31213321))
    (h32212100 : P 32212100 ∧ P (-32212100))
    (h32212110 : P 32212110 ∧ P (-32212110))
    (h32212111 : P 32212111 ∧ P (-32212111))
    (h32212210 : P 32212210 ∧ P (-32212210))
    (h32212211 : P 32212211 ∧ P (-32212211))
    (h32212221 : P 32212221 ∧ P (-32212221))
    (h32213210 : P 32213210 ∧ P (-32213210))
    (h32213211 : P 32213211 ∧ P (-32213211))
    (h32213221 : P 32213221 ∧ P (-32213221))
    (h32213321 : P 32213321 ∧ P (-32213321))
    (h42213210 : P 42213210 ∧ P (-42213210))
    (h42213211 : P 42213211 ∧ P (-42213211))
    (h42213221 : P 42213221 ∧ P (-42213221))
    (h42213321 : P 42213321 ∧ P (-42213321))
    (h42214321 : P 42214321 ∧ P (-42214321))
    (h42313210 : P 42313210 ∧ P (-42313210))
    (h42313211 : P 42313211 ∧ P (-42313211))
    (h42313221 : P 42313221 ∧ P (-42313221))
    (h42313321 : P 42313321 ∧ P (-42313321))
    (h42314321 : P 42314321 ∧ P (-42314321))
    (h42323210 : P 42323210 ∧ P (-42323210))
    (h42323211 : P 42323211 ∧ P (-42323211))
    (h42323221 : P 42323221 ∧ P (-42323221))
    (h42323321 : P 42323321 ∧ P (-42323321))
    (h42324321 : P 42324321 ∧ P (-42324321))
    (h52314321 : P 52314321 ∧ P (-52314321))
    (h52324321 : P 52324321 ∧ P (-52324321))
    (h52424321 : P 52424321 ∧ P (-52424321))
    (h53314321 : P 53314321 ∧ P (-53314321))
    (h53324321 : P 53324321 ∧ P (-53324321))
    (h53424321 : P 53424321 ∧ P (-53424321))
    (h63424321 : P 63424321 ∧ P (-63424321))
    (h63425321 : P 63425321 ∧ P (-63425321))
    (h63425421 : P 63425421 ∧ P (-63425421))
    (h63425431 : P 63425431 ∧ P (-63425431))
    (h63425432 : P 63425432 ∧ P (-63425432))
    (s : D) (hs : root s) : P (pack s) := by
  refine reduce_sign P ?_ s hs
  simp only [codes, List.forall_mem_cons]
  exact ⟨h1, h10, h11, h100, h110, h111,
    h1000, h1100, h1110, h1111, h10000, h100000, h110000,
    h1000000, h10000000, h10001000, h10001100, h10001110, h10001111, h10100000,
    h10101000, h10101100, h10101110, h10101111, h10110000, h10111000, h10111100,
    h10111110, h10111111, h11000000, h11001000, h11001100, h11001110, h11001111,
    h11100000, h11101000, h11101100, h11101110, h11101111, h11110000, h11111000,
    h11111100, h11111110, h11111111, h21101000, h21101100, h21101110, h21101111,
    h21102100, h21102110, h21102111, h21102210, h21102211, h21102221, h21111000,
    h21111100, h21111110, h21111111, h21112100, h21112110, h21112111, h21112210,
    h21112211, h21112221, h21211000, h21211100, h21211110, h21211111, h21212100,
    h21212110, h21212111, h21212210, h21212211, h21212221, h31212100, h31212110,
    h31212111, h31212210, h31212211, h31212221, h31213210, h31213211, h31213221,
    h31213321, h32212100, h32212110, h32212111, h32212210, h32212211, h32212221,
    h32213210, h32213211, h32213221, h32213321, h42213210, h42213211, h42213221,
    h42213321, h42214321, h42313210, h42313211, h42313221, h42313321, h42314321,
    h42323210, h42323211, h42323221, h42323321, h42324321, h52314321, h52324321,
    h52424321, h53314321, h53324321, h53424321, h63424321, h63425321, h63425421,
    h63425431, h63425432, by simp⟩

end MovingContact.XCalc

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

def supp7 : List ℤ := [(-42323210), (-42313210), (-32212210), (-31213210), (-32212100), (-31212110), (-21212210), (-21211100), (-21112100), (-21111110), (-21102210), (-21102100), (-21101110), (-21101000), (-11101100), (-11001110), (-10101110), (-11001100), (-10101100), (-10001110), (-11001000), (-10101000), (-10001100), (-1110), (-11000000), (-10100000), (-10001000), (-1100), (-110), (-10000000), (-1000000), (-100000), (-1000), (-100), (-10), 10101000, 11001000, 11100000, 10101110, 11001110, 11101100, 21101000, 10000, 10111000, 11110000, 10111110, 11111100, 21111000, 21112110, 21211110, 21212100, 42323210]

def val7 (v : Fin 24 → k) (t : ℤ) : k :=
  if t = (-42323210) then v 0 else
  if t = (-42313210) then v 1 else
  if t = (-32212210) then v 2 else
  if t = (-31213210) then v 2 else
  if t = (-32212100) then v 3 else
  if t = (-31212110) then v 3 else
  if t = (-21212210) then v 3 else
  if t = (-21211100) then v 4 else
  if t = (-21112100) then v 4 else
  if t = (-21111110) then v 4 else
  if t = (-21102210) then v 5 else
  if t = (-21102100) then v 6 else
  if t = (-21101110) then v 6 else
  if t = (-21101000) then v 7 + v 8 else
  if t = (-11101100) then v 7 + v 8 else
  if t = (-11001110) then v 7 else
  if t = (-10101110) then v 8 else
  if t = (-11001100) then v 9 else
  if t = (-10101100) then v 9 else
  if t = (-10001110) then v 9 else
  if t = (-11001000) then v 10 else
  if t = (-10101000) then v 10 else
  if t = (-10001100) then v 10 else
  if t = (-1110) then v 10 else
  if t = (-11000000) then v 11 else
  if t = (-10100000) then v 11 else
  if t = (-10001000) then v 11 else
  if t = (-1100) then v 11 else
  if t = (-110) then v 11 else
  if t = (-10000000) then v 12 else
  if t = (-1000000) then v 12 else
  if t = (-100000) then v 12 else
  if t = (-1000) then v 12 else
  if t = (-100) then v 12 else
  if t = (-10) then v 12 else
  if t = 10101000 then v 15 else
  if t = 11001000 then v 15 else
  if t = 11100000 then v 15 else
  if t = 10101110 then v 16 else
  if t = 11001110 then v 16 else
  if t = 11101100 then v 16 else
  if t = 21101000 then v 16 else
  if t = 10000 then v 17 else
  if t = 10111000 then v 18 else
  if t = 11110000 then v 18 else
  if t = 10111110 then v 19 else
  if t = 11111100 then v 19 else
  if t = 21111000 then v 19 else
  if t = 21112110 then v 20 else
  if t = 21211110 then v 20 else
  if t = 21212100 then v 20 else
  if t = 42323210 then v 21 else 0

def fs7 (v : Fin 24 → k) (t : ℤ) : k :=
  if t ∈ supp7 then val7 v t else 0

lemma good7 : ∀ s ∈ supp7, norm (unpack s) = 1 ∧ pack (unpack s) = s := by decide

lemma nd7 : supp7.Nodup := by decide

def supp8 : List ℤ := [(-63425432), (-63425431), (-53324321), (-52424321), (-42323221), (-42313321), (-42214321), (-32212211), (-31213211), (-31212221), (-42323210), (-32212210), (-31213210), (-32212100), (-31212110), (-21212210), (-21211110), (-21112110), (-21102210), (-21211100), (-21112100), (-21111110), (-21211000), (-21111100), (-21102100), (-21101110), (-21101000), (-11111000), (-11101100), (-11001110), (-11110000), (-11001100), (-10111000), (-10101100), (-10001110), (-11000000), (-10100000), (-10001000), (-110000), (-1100), (-110), (-10000000), (-1000000), (-100000), (-10000), (-1000), (-100), (-10), 10101000, 11001000, 11100000, 10101110, 11001110, 11101100, 21101000, 21102210, 21112110, 21211110, 21212100, 1, 10101111, 11001111, 21102211, 21112111, 21211111, 31213221, 32212221, 32213211, 63425432]

def val8 (v : Fin 24 → k) (t : ℤ) : k :=
  if t = (-63425432) then v 0 else
  if t = (-63425431) then v 1 else
  if t = (-53324321) then v 2 else
  if t = (-52424321) then v 2 else
  if t = (-42323221) then v 3 else
  if t = (-42313321) then v 3 else
  if t = (-42214321) then v 3 else
  if t = (-32212211) then v 4 else
  if t = (-31213211) then v 4 else
  if t = (-31212221) then v 4 else
  if t = (-42323210) then v 5 else
  if t = (-32212210) then v 6 else
  if t = (-31213210) then v 6 else
  if t = (-32212100) then v 7 else
  if t = (-31212110) then v 7 else
  if t = (-21212210) then v 7 else
  if t = (-21211110) then v 8 else
  if t = (-21112110) then v 8 else
  if t = (-21102210) then v 8 else
  if t = (-21211100) then v 9 else
  if t = (-21112100) then v 9 else
  if t = (-21111110) then v 9 else
  if t = (-21211000) then v 10 else
  if t = (-21111100) then v 10 else
  if t = (-21102100) then v 10 else
  if t = (-21101110) then v 10 else
  if t = (-21101000) then v 11 else
  if t = (-11111000) then v 11 else
  if t = (-11101100) then v 11 else
  if t = (-11001110) then v 11 else
  if t = (-11110000) then v 12 else
  if t = (-11001100) then v 12 else
  if t = (-10111000) then v 12 else
  if t = (-10101100) then v 12 else
  if t = (-10001110) then v 12 else
  if t = (-11000000) then v 13 else
  if t = (-10100000) then v 13 else
  if t = (-10001000) then v 13 else
  if t = (-110000) then v 13 else
  if t = (-1100) then v 13 else
  if t = (-110) then v 13 else
  if t = (-10000000) then v 14 else
  if t = (-1000000) then v 14 else
  if t = (-100000) then v 14 else
  if t = (-10000) then v 14 else
  if t = (-1000) then v 14 else
  if t = (-100) then v 14 else
  if t = (-10) then v 14 else
  if t = 10101000 then v 16 else
  if t = 11001000 then v 16 else
  if t = 11100000 then v 16 else
  if t = 10101110 then v 17 else
  if t = 11001110 then v 17 else
  if t = 11101100 then v 17 else
  if t = 21101000 then v 17 else
  if t = 21102210 then v 18 else
  if t = 21112110 then v 18 else
  if t = 21211110 then v 18 else
  if t = 21212100 then v 18 else
  if t = 1 then v 19 else
  if t = 10101111 then v 20 else
  if t = 11001111 then v 20 else
  if t = 21102211 then v 21 else
  if t = 21112111 then v 21 else
  if t = 21211111 then v 21 else
  if t = 31213221 then v 22 else
  if t = 32212221 then v 22 else
  if t = 32213211 then v 22 else
  if t = 63425432 then v 23 else 0

def fs8 (v : Fin 24 → k) (t : ℤ) : k :=
  if t ∈ supp8 then val8 v t else 0

lemma good8 : ∀ s ∈ supp8, norm (unpack s) = 1 ∧ pack (unpack s) = s := by decide

lemma nd8 : supp8.Nodup := by decide


end MovingContact.XCalc
end
