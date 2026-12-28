import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Descent
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Poles

-- Rational.Hexagon.Data
section

/-!
Data for a modification of the six groups in Sun, 2612.05565v1,
Appendix B. The three stars have centres a, b, c. The last three groups
are singletons d, e, f.  K is either absent or included in the c group.
-/

namespace Hqq17.Hexagon

open HqqPT HqqPT.Stars Finset

def base (J R K : Finset ℕ) (c d e f : ℕ) : Finset ℕ :=
  insert f (insert e (insert d (insert c (J ∪ R ∪ K))))

def groups (J R K : Finset ℕ) (c d e f : ℕ) : Fin 6 → Finset ℕ :=
  ![J, R, insert c K, {d}, {e}, {f}]

def centers (a b c d e f : ℕ) : Fin 6 → ℕ := ![a,b,c,d,e,f]

structure Pivots (J R K : Finset ℕ) (a b c d e f : ℕ) : Prop where
  ja : a ∈ J
  rb : b ∈ R
  pc : c.Prime ∧ c % 8 = 3 ∧ c ∉ J ∪ R ∪ K
  pd : d.Prime ∧ d % 8 = 1 ∧ d ∉ insert c (J ∪ R ∪ K)
  pe : e.Prime ∧ e % 8 = 3 ∧ e ∉ insert d (insert c (J ∪ R ∪ K))
  pf : f.Prime ∧ f % 8 = 3 ∧ f ∉ insert e (insert d (insert c (J ∪ R ∪ K)))
  jc : (∑ x ∈ J, bit x c) = 1
  jd : (∑ x ∈ J, bit x d) = 0
  je : (∑ x ∈ J, bit x e) = 1
  jf : (∑ x ∈ J, bit x f) = 0
  rc : (∑ x ∈ R, bit x c) = 0
  rd : (∑ x ∈ R, bit x d) = 1
  re : (∑ x ∈ R, bit x e) = 0
  rf : (∑ x ∈ R, bit x f) = 1
  kd : (∑ x ∈ K, bit x d) = 1
  ke : (∑ x ∈ K, bit x e) = 0
  kf : (∑ x ∈ K, bit x f) = 1
  cd : bit c d = 0
  ce : bit c e = 0
  cf : bit c f = 0
  de : bit d e = 0
  df : bit d f = 0
  ef : bit e f = 0
  jleaf : ∀ x ∈ J, x ≠ a →
    bit x c = 1 + bit x 2 ∧ bit x d = bit x 2 ∧ bit x e = 0 ∧ bit x f = 0
  rleaf : ∀ x ∈ R, x ≠ b →
    bit x c = 1 ∧ bit x d = 0 ∧ bit x e = 0 ∧ bit x f = 0
  kleaf : ∀ x ∈ K, bit x d = bit x f

/-- The original prime sets are pairwise disjoint. -/
structure Old (J R K : Finset ℕ) : Prop where
  jr : Disjoint J R
  jk : Disjoint J K
  rk : Disjoint R K
  odd : ∀ x ∈ J ∪ R ∪ K, x.Prime ∧ x ≠ 2

def ChoosePivots : Prop :=
  ∀ {J R K : Finset ℕ}, Old J R K → J.Nonempty → R.Nonempty → K.Nonempty →
    ∃ a b c d e f : ℕ, Pivots J R K a b c d e f

structure Arms (J R T L : Finset ℕ) (a b c d e f : ℕ) : Prop where
  neutral : Neutral (base J R T c d e f ∪ L) L
  side : ∀ i, Side (base J R T c d e f ∪ L) (groups J R T c d e f i) L
    (centers a b c d e f i)
  cover : ∀ l ∈ L,
    (∃ x, Link (base J R T c d e f ∪ L) J L a x l) ∨
    (∃ x, Link (base J R T c d e f ∪ L) R L b x l) ∨
    (∃ x, Link (base J R T c d e f ∪ L) (insert c T) L c x l) ∨
    Pin (base J R T c d e f ∪ L) c l

def ChooseArms : Prop :=
  ∀ {J R K : Finset ℕ} {a b c d e f : ℕ}, Old J R K → Pivots J R K a b c d e f →
    ∃ L : Finset ℕ, Disjoint (base J R K c d e f) L ∧
      (∀ l ∈ L, Nat.Prime l ∧ l % 8 = 1) ∧
      ∀ T : Finset ℕ, T = ∅ ∨ T = K → Arms J R T L a b c d e f

end Hqq17.Hexagon

end

-- Rational.Hexagon.Extended
section

/-!
Modified network for Sun, 2612.05565v1, Appendix B. The exceptional
prime 43 splits off from R. Group 7 is present before adjoining K,
and empty afterwards. The upper right entries of the matrix use this
order: J, R without 43, {c} ∪ Kₜ, {d}, {e}, {f}, {43}, Pₜ.
-/

namespace Hqq17.Hexagon

open HqqPT HqqPT.Stars Finset

def extY : Fin 8 → F₂ := ![1,1,1,0,1,1,1,0]
def extZ : Fin 8 → F₂ := ![0,1,1,0,1,1,1,0]

def extEdge (t : F₂) : Fin 8 → Fin 8 → F₂ :=
  ![![0,1,1,0,1,0,1,0],
    ![0,0,0,0,0,0,1,1+t],
    ![0,1,0,t,0,t,1,0],
    ![0,0,t,0,0,0,1,0],
    ![0,1,1,0,0,0,1,0],
    ![1,1,1+t,0,1,0,0,0],
    ![0,0,0,1,0,1,0,1+t],
    ![0,1+t,0,0,0,0,1+t,0]]

def extRow (t : F₂) (A : Fin 8 → F₂) (i : Fin 8) : F₂ :=
  ∑ j : Fin 8, extEdge t i j * (A i + A j)

def extSystem (t : F₂) (A B : Fin 8 → F₂) : Prop :=
  (t = 1 → A 7 = 0 ∧ B 7 = 0) ∧
  ∀ i, extRow t A i = extY i * B i ∧
    extRow t B i = extY i * B i + extZ i * A i

def extFirst (t : F₂) : Fin 8 → F₂ := ![1,0,0,0,0,0,0,1+t]
def extSecond (t : F₂) : Fin 8 → F₂ := ![0,1+t,0,1,0,1,1+t,0]

/-- R always denotes R₂ here, so the whole original support is insert 43 R. -/
structure XOld (J R K P : Finset ℕ) : Prop extends Old J R K where
  sep : Disjoint (J ∪ R ∪ K) P
  oddP : ∀ x ∈ P, x.Prime ∧ x ≠ 2
  fresh : 43 ∉ J ∪ R ∪ K ∪ P

def originals (J R K P : Finset ℕ) := insert 43 (J ∪ R ∪ K ∪ P)

def extBase (J R K P : Finset ℕ) (c d e f : ℕ) : Finset ℕ :=
  insert f (insert e (insert d (insert c (originals J R K P))))

def extGroups (J R T U : Finset ℕ) (c d e f : ℕ) : Fin 8 → Finset ℕ :=
  ![J, R, insert c T, {d}, {e}, {f}, {43}, U]

def extCenters (a b c d e f g : ℕ) : Fin 8 → ℕ := ![a,b,c,d,e,f,43,g]

/-- The first two inputs a and b are in J and R₂, and g is in P. -/
structure XPivots (J R K P : Finset ℕ) (a b c d e f g : ℕ) : Prop where
  ja : a ∈ J
  rb : b ∈ R
  pg : g ∈ P
  pc : c.Prime ∧ c % 8 = 3 ∧ c ∉ originals J R K P
  pd : d.Prime ∧ d % 8 = 1 ∧ d ∉ insert c (originals J R K P)
  pe : e.Prime ∧ e % 8 = 3 ∧ e ∉ insert d (insert c (originals J R K P))
  pf : f.Prime ∧ f % 8 = 3 ∧ f ∉ insert e (insert d (insert c (originals J R K P)))
  jc : (∑ x ∈ J, bit x c) = 1
  jd : (∑ x ∈ J, bit x d) = 0
  je : (∑ x ∈ J, bit x e) = 1
  jf : (∑ x ∈ J, bit x f) = 0
  rc : (∑ x ∈ R, bit x c) = 0
  rd : (∑ x ∈ R, bit x d) = 0
  re : (∑ x ∈ R, bit x e) = 0
  rf : (∑ x ∈ R, bit x f) = 0
  kd : (∑ x ∈ K, bit x d) = 1
  ke : (∑ x ∈ K, bit x e) = 0
  kf : (∑ x ∈ K, bit x f) = 1
  pc0 : (∑ x ∈ P, bit x c) = 0
  pd0 : (∑ x ∈ P, bit x d) = 0
  pe0 : (∑ x ∈ P, bit x e) = 0
  pf0 : (∑ x ∈ P, bit x f) = 0
  fixed : bit 43 c = 0 ∧ bit 43 d = 1 ∧ bit 43 e = 0 ∧ bit 43 f = 1
  cd : bit c d = 0
  ce : bit c e = 0
  cf : bit c f = 0
  de : bit d e = 0
  df : bit d f = 0
  ef : bit e f = 0
  jleaf : ∀ x ∈ J, x ≠ a →
    bit x c = 1 + bit x 2 ∧ bit x d = bit x 2 ∧ bit x e = 0 ∧ bit x f = 0
  rleaf : ∀ x ∈ R, x ≠ b →
    bit x c = 1 ∧ bit x d = 0 ∧ bit x e = 0 ∧ bit x f = 0
  kleaf : ∀ x ∈ K, bit x d = bit x f
  pleaf : ∀ x ∈ P, x ≠ g →
    bit x c = 1 + bit x 2 ∧ bit x d = (∑ q ∈ insert 43 R, bit x q) + bit x 2 ∧
      bit x e = 0 ∧ bit x f = 0

def ChooseXPivots : Prop :=
  ∀ {J R K P : Finset ℕ}, XOld J R K P → J.Nonempty → R.Nonempty → K.Nonempty →
    P.Nonempty → ∃ a b c d e f g : ℕ, XPivots J R K P a b c d e f g

structure XArms (J R T U L : Finset ℕ) (a b c d e f g : ℕ) : Prop where
  neutral : Neutral (extBase J R T U c d e f ∪ L) L
  side : ∀ i, (extGroups J R T U c d e f i).Nonempty →
    Side (extBase J R T U c d e f ∪ L) (extGroups J R T U c d e f i) L
      (extCenters a b c d e f g i)
  cover : ∀ l ∈ L,
    (∃ x, Link (extBase J R T U c d e f ∪ L) J L a x l) ∨
    (∃ x, Link (extBase J R T U c d e f ∪ L) R L b x l) ∨
    (∃ x, Link (extBase J R T U c d e f ∪ L) (insert c T) L c x l) ∨
    (∃ x, Link (extBase J R T U c d e f ∪ L) U L g x l) ∨
    (∃ x ∈ insert c T, Pin (extBase J R T U c d e f ∪ L) x l)

def ChooseXArms : Prop :=
  ∀ {J R K P : Finset ℕ} {a b c d e f g : ℕ}, XOld J R K P → K.Nonempty →
    XPivots J R K P a b c d e f g →
    ∃ L : Finset ℕ, Disjoint (extBase J R K P c d e f) L ∧
      (∀ l ∈ L, Nat.Prime l ∧ l % 8 = 1) ∧
      XArms J R ∅ P L a b c d e f g ∧ XArms J R K ∅ L a b c d e f g

end Hqq17.Hexagon

end

-- Rational.Hexagon.Inputs
section

/-!
Arithmetic input to the two modified networks. The fourth parameter is
the positive squarefree representative of the extra coefficient. Only
its support occurs, and only in the first system.
-/

namespace Hqq17.Hexagon

open HqqPT HqqPT.Stars Finset

structure Inputs (j k r β : ℕ) : Prop where
  input : Input j k
  hk : 1 < k
  rsq : Squarefree r
  r8 : r % 8 = 1
  jr : j.Coprime r
  kr : k.Coprime r
  hrj : ∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (r : ZMod p)
  hkr : ∀ p : ℕ, Nat.Prime p → p ∣ r → IsSquare (k : ZMod p)
  hjr : ∀ p : ℕ, Nat.Prime p → p ∣ r → IsSquare (j : ZMod p)
  fixed : 43 ∣ r
  rest : IsSquare ((r / 43 : ℕ) : ZMod 43)
  hβ : 1 < β
  bsq : Squarefree β
  b8 : β % 8 = 1
  jb : j.Coprime β
  kb : k.Coprime β
  rb : r.Coprime β
  hbj : ∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (β : ZMod p)
  hbr : ∀ p : ℕ, Nat.Prime p → p ∣ r → bit p β = negBit p

def Result (j k r β : ℕ) : Prop :=
  ∃ m E F : ℕ, 0 < m ∧ E ∣ j*β*m ∧ F ∣ j*m*k ∧
    Squarefree (j*β*m) ∧ Squarefree (j*m*k) ∧
    (j*β*m) % 8 = 5 ∧ (j*m*k) % 8 = 5 ∧
    Both (j*β*m) (j*β) E ∧ Both (j*m*k) j F ∧ IsSquare ((E : ℚ) * F / r)

end Hqq17.Hexagon

end

-- Rational.Hexagon.ExtendedValues
section

/-!
The support R in the network is the support of r/43. Its two total
characters are 1. In particular, it is nonempty. The two reciprocal
characters between the full support of r and J are imposed pointwise.
-/

namespace Hqq17.Hexagon
open Finset HqqPT HqqPT.Stars

theorem prime43 : Nat.Prime 43 := by decide
theorem y43 : negBit 43 = 1 := by rw [negBit_mod prime43 (by decide)]; decide
theorem z43 : bit 43 2 = 1 := by rw [bit_two_mod prime43 (by decide)]; decide

structure XValues (J R K P : Finset ℕ) : Prop extends XOld J R K P where
  jy : ∑ x ∈ J, negBit x = 1
  jz : ∑ x ∈ J, bit x 2 = 0
  ry : ∑ x ∈ R, negBit x = 1
  rz : ∑ x ∈ R, bit x 2 = 1
  ky : ∑ x ∈ K, negBit x = 0
  kz : ∑ x ∈ K, bit x 2 = 0
  py : ∑ x ∈ P, negBit x = 0
  pz : ∑ x ∈ P, bit x 2 = 0
  fixed0 : (∑ x ∈ R, bit 43 x) = 0
  jr0 : ∀ x ∈ J, ∑ q ∈ insert 43 R, bit x q = 0
  rj0 : ∀ x ∈ insert 43 R, ∑ q ∈ J, bit x q = 0
  jk0 : ∀ x ∈ J, ∑ q ∈ K, bit x q = 0
  kj0 : ∀ x ∈ K, ∑ q ∈ J, bit x q = 0
  rk0 : ∀ x ∈ insert 43 R, ∑ q ∈ K, bit x q = 0
  jp0 : ∀ x ∈ J, ∑ q ∈ P, bit x q = 0
  rp : ∀ x ∈ insert 43 R, ∑ q ∈ P, bit x q = negBit x

private theorem chars {M N : ℕ} (hs : Squarefree N) (h : M.Coprime N)
    (x : ℕ) (hx : x ∈ M.primeFactors) :
    ∑ q ∈ N.primeFactors, bit x q = bit x N := by
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hx
  exact bit_factor_sum pr hs (fun hn => (Nat.not_coprime_of_dvd_of_dvd pr.one_lt hd hn) h)

private theorem zero_chars {M N : ℕ} (hs : Squarefree N) (h : M.Coprime N)
    (hv : ∀ p : ℕ, Nat.Prime p → p ∣ M → IsSquare (N : ZMod p)) :
    ∀ p ∈ M.primeFactors, ∑ q ∈ N.primeFactors, bit p q = 0 := by
  intro p hp
  rw [chars hs h p hp, bit, ite_eq_left (hv p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp))]

namespace Inputs
variable {j k r β : ℕ} (h : Inputs j k r β)
include h

theorem split43 :
    r.primeFactors = insert 43 (r / 43).primeFactors ∧ 43 ∉ (r / 43).primeFactors := by
  have hmul := Nat.mul_div_cancel' h.fixed
  have hs : Squarefree (43 * (r / 43)) := by rw [hmul]; exact h.rsq
  have co := Nat.coprime_of_squarefree_mul hs
  constructor
  · calc
      r.primeFactors = (43 * (r / 43)).primeFactors := by rw [hmul]
      _ = insert 43 (r / 43).primeFactors := by
        rw [co.primeFactors_mul, prime43.primeFactors, singleton_union]
  · intro hx
    exact (prime43.coprime_iff_not_dvd.mp co) (Nat.dvd_of_mem_primeFactors hx)

theorem values : XValues j.primeFactors (r / 43).primeFactors k.primeFactors β.primeFactors := by
  have hj := h.input.jsq
  have hk := h.input.ksq
  have hjk := h.input.disj
  have hjr := (Nat.disjoint_primeFactors hj.ne_zero h.rsq.ne_zero).mpr h.jr
  have hrk := (Nat.disjoint_primeFactors h.rsq.ne_zero hk.ne_zero).mpr h.kr.symm
  have hjb := (Nat.disjoint_primeFactors hj.ne_zero h.bsq.ne_zero).mpr h.jb
  have hkb := (Nat.disjoint_primeFactors hk.ne_zero h.bsq.ne_zero).mpr h.kb
  have hrb := (Nat.disjoint_primeFactors h.rsq.ne_zero h.bsq.ne_zero).mpr h.rb
  obtain ⟨hs,hn⟩ := h.split43
  rw [hs, disjoint_insert_right] at hjr
  rw [hs, disjoint_insert_left] at hrk hrb
  have h8 := h.r8
  have hb8 := h.b8
  have hk8 := h.input.k8
  have old : XOld j.primeFactors (r / 43).primeFactors k.primeFactors β.primeFactors := by
    refine ⟨⟨hjr.2, hjk, hrk.2, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact h.input.old x (mem_union_left _ hx)
      · have hd : x ∣ r := (Nat.dvd_of_mem_primeFactors hx).trans (Nat.div_dvd_of_dvd h.fixed)
        exact ⟨Nat.prime_of_mem_primeFactors hx, (Nat.odd_iff.mpr (by omega)).ne_two_of_dvd_nat hd⟩
      · exact h.input.old x (mem_union_right _ hx)
    · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hjb,hrb.2⟩,hkb⟩
    · intro x hx
      have hd := Nat.dvd_of_mem_primeFactors hx
      exact ⟨Nat.prime_of_mem_primeFactors hx, (Nat.odd_iff.mpr (by omega)).ne_two_of_dvd_nat hd⟩
    · simp [hjr.1, hrk.1, hrb.1, hn]
  have ry := negBit_prod h.rsq (by omega)
  have rz := twoBit_prod h.rsq (by omega)
  rw [hs, sum_insert hn, y43, ite_eq_right (by omega), CharTwo.add_eq_zero] at ry
  rw [hs, sum_insert hn, z43, ite_eq_right (by omega), CharTwo.add_eq_zero] at rz
  refine ⟨old, h.input.y, h.input.z, ry.symm, rz.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    zero_chars hk h.input.cop h.input.jk, zero_chars hj h.input.cop.symm h.input.kj,
    ?_, zero_chars h.bsq h.jb h.hbj, ?_⟩
  · rw [negBit_prod hk (by omega), ite_eq_right (by omega)]
  · rw [twoBit_prod hk (by omega), ite_eq_right (by omega)]
  · rw [negBit_prod h.bsq (by omega), ite_eq_right (by omega)]
  · rw [twoBit_prod h.bsq (by omega), ite_eq_right (by omega)]
  · have hd := Nat.div_dvd_of_dvd h.fixed
    have ht := h.rsq.squarefree_of_dvd hd
    have ne : ¬ 43 ∣ r / 43 := fun h' => hn (Nat.mem_primeFactors.mpr ⟨prime43,h',ht.ne_zero⟩)
    rw [bit_factor_sum prime43 ht ne, bit, ite_eq_left h.rest]
  · rw [← hs]
    exact zero_chars h.rsq h.jr h.hrj
  · rw [← hs]
    exact zero_chars hj h.jr.symm h.hjr
  · rw [← hs]
    exact zero_chars hk h.kr.symm h.hkr
  · rw [← hs]
    intro p hp
    rw [chars h.bsq h.rb p hp, h.hbr p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]

end Inputs

end Hqq17.Hexagon

end

-- Rational.Hexagon.ExtendedMatrix
section

/-!
The last two positions are the single prime 43 and the support of the
extra coefficient. In the second system the last position is empty.
-/

namespace Hqq17.Hexagon
open HqqPT.Stars

set_option maxHeartbeats 1200000 in
/-- At t=0 row 7 equates the two portions of the sign class. At t=1
rows 1 and 6 distinguish their labels using the orientation at 43. -/
theorem extSolve {t : F₂} {A B : Fin 8 → F₂} (h : extSystem t A B) :
    ∀ i, A i = extFirst t i * A 0 ∧ B i = extSecond t i * A 0 := by
  obtain ⟨empty,h⟩ := h
  have choices : ∀ u : F₂, u = 0 ∨ u = 1 := by decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  clear h
  rcases choices t with rfl|rfl <;> clear choices
  · clear empty
    simp [extRow,extEdge,extY,extZ,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
    intro i
    fin_cases i <;> simp [extFirst, extSecond] <;> grind only
  · specialize empty rfl
    simp [extRow,extEdge,extY,extZ,Fin.sum_univ_succ,cancel] at h0 h1 h2 h3 h4 h5 h6
    clear h7
    intro i
    fin_cases i <;> simp [extFirst, extSecond,cancel] <;> grind only

end Hqq17.Hexagon

end

-- Rational.Hexagon.Contract
section

/-!
Contraction of eight blocks with neutral auxiliary primes. This extends
HqqPairedTwists.Stars.block_sum: inside one block all labels are equal
and the total contribution from the inserted vertices vanishes.
An empty block contributes zero and its representative is set to zero.
-/

namespace Hqq17.Hexagon

open Finset HqqPT HqqPT.Stars

structure Blocks (S L : Finset ℕ) (G : Fin 8 → Finset ℕ) (C : Fin 8 → ℕ) (t : F₂) : Prop where
  inside : ∀ i, G i ⊆ S
  aux : L ⊆ S
  split : ∀ g : ℕ → F₂, ∑ p ∈ S, g p = (∑ i, ∑ p ∈ G i, g p) + ∑ p ∈ L, g p
  head : (G 0).Nonempty
  absent : t = 1 → G 7 = ∅
  side : ∀ i, (G i).Nonempty → Side S (G i) L (C i)
  neutral : Neutral S L
  neg : ∀ i, ∑ p ∈ G i, negBit p = extY i
  two : ∀ i, ∑ p ∈ G i, bit p 2 = extZ i
  matrix : ∀ i j, i ≠ j → cross (G i) (G j) = extEdge t i j

namespace Blocks

variable {S L : Finset ℕ} {G : Fin 8 → Finset ℕ} {C : Fin 8 → ℕ} {t : F₂}
    (b : Blocks S L G C t) {A B : ℕ → F₂}

def rep (G : Fin 8 → Finset ℕ) (C : Fin 8 → ℕ) (A : ℕ → F₂) (i : Fin 8) : F₂ :=
  if (G i).Nonempty then A (C i) else 0

include b

theorem constant (hz : ∀ l ∈ L, row S A l = 0) (i : Fin 8) (p : ℕ) (hp : p ∈ G i) :
    A p = rep G C A i := by
  have hne : (G i).Nonempty := ⟨p,hp⟩
  rw [rep, if_pos hne]
  exact (b.side i hne).constant (b.inside i) hz p hp

theorem row_eq (hz : ∀ l ∈ L, row S A l = 0) {i : Fin 8} {p : ℕ} (hp : p ∈ G i) :
    row S A p =
      (∑ j, (∑ q ∈ G j, bit p q) * (rep G C A i + rep G C A j)) + row L A p := by
  rw [row, b.split]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro q hq
  rw [b.constant hz i p hp, b.constant hz j q hq]

theorem aggregate (hz : ∀ l ∈ L, row S A l = 0) (i : Fin 8) :
    ∑ p ∈ G i, row S A p = extRow t (rep G C A) i := by
  have haux : ∑ p ∈ G i, row L A p = 0 := by
    rcases (G i).eq_empty_or_nonempty with he | hn
    · rw [he, sum_empty]
    · exact (b.side i hn).aux_sum (b.inside i) b.neutral hz
  rw [sum_congr rfl (fun p hp => b.row_eq hz (i := i) hp), sum_add_distrib,
    haux, add_zero, sum_comm]
  unfold extRow
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  change cross (G i) (G j) * (rep G C A i + rep G C A j) = extEdge t i j * (rep G C A i + rep G C A j)
  by_cases he : i = j
  · rw [he, cancel, mul_zero, mul_zero]
  · rw [b.matrix i j he]

theorem contract (h : Equations S A B) :
    ∀ i, ∀ p ∈ G i, A p = extFirst t i * A (C 0) ∧ B p = extSecond t i * A (C 0) := by
  obtain ⟨za, zb⟩ := b.neutral.zero_rows b.aux h
  have he : extSystem t (rep G C A) (rep G C B) := by
    constructor
    · intro ht
      simp [rep, b.absent ht]
    intro i
    rw [← b.aggregate za, ← b.aggregate zb, ← b.neg, ← b.two, sum_mul, sum_mul,
      ← sum_add_distrib]
    constructor
    · refine sum_congr rfl fun p hp => ?_
      rw [(h p (b.inside i hp)).1, b.constant zb i p hp]
    · refine sum_congr rfl fun p hp => ?_
      rw [(h p (b.inside i hp)).2, b.constant zb i p hp, b.constant za i p hp]
  intro i p hp
  rw [b.constant za i p hp, b.constant zb i p hp]
  have h0 : rep G C A 0 = A (C 0) := if_pos b.head
  simpa only [h0] using extSolve he i

/-- Recover an inserted prime's label from the row of its leaf. -/
theorem leaf {i : Fin 8} {x l : ℕ} (link : Link S (G i) L (C i) x l)
    {V : Fin 8 → F₂} {c : F₂}
    (hc : ∀ j, ∀ p ∈ G j, A p = V j * c) :
    row S A x =
      (∑ j, (∑ q ∈ G j, bit x q) * (V i * c + V j * c)) + (V i * c + A l) := by
  rw [row, b.split]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [sum_mul]
    apply sum_congr rfl
    intro q hq
    rw [hc i x link.leaf, hc j q hq]
  · rw [sum_eq_single_of_mem l link.aux (by
      intro q hq hn
      rw [link.unique q hq, ite_eq_right hn, zero_mul]), link.unique l link.aux,
      ite_eq_left rfl, one_mul, hc i x link.leaf]

end Blocks
end Hqq17.Hexagon

end

-- Rational.Hexagon.Groups
section

/-!
The compressed network. For a single orientation of each edge we sum
the prescribed bits. In particular, 43 and R both point towards J.
Reciprocity gives every other entry, without hypotheses on K against P.
-/

namespace Hqq17.Hexagon
open Finset HqqPT HqqPT.Stars

variable {J R K P T U L : Finset ℕ} {a b c d e f g : ℕ} {t : F₂}

def Mode (T U K P : Finset ℕ) (t : F₂) : Prop :=
  (T = ∅ ∧ U = P ∧ t = 0) ∨ (T = K ∧ U = ∅ ∧ t = 1)

namespace Mode
variable (m : Mode T U K P t)
include m

theorem sub : T ⊆ K := by
  rcases m with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> simp

theorem subU : U ⊆ P := by
  rcases m with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> simp

theorem absent (ht : t = 1) : U = ∅ := by
  rcases m with ⟨_,_,rfl⟩ | ⟨_,rfl,_⟩
  · exact (zero_ne_one ht).elim
  · rfl

theorem old_sub : originals J R T U ⊆ originals J R K P :=
  insert_subset_insert _ (union_subset_union (union_subset_union (Subset.refl _) m.sub) m.subU)

theorem base_sub : extBase J R T U c d e f ⊆ extBase J R K P c d e f :=
  insert_subset_insert _ (insert_subset_insert _ (insert_subset_insert _ (insert_subset_insert _
    m.old_sub)))

theorem jp (v : XValues J R K P) (x : ℕ) (hx : x ∈ J) :
    ∑ q ∈ U, bit x q = 0 := by
  rcases m with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
  · exact v.jp0 x hx
  · simp

theorem rp (v : XValues J R K P) (x : ℕ) (hx : x ∈ insert 43 R) :
    ∑ q ∈ U, bit x q = (1+t) * negBit x := by
  rcases m with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [v.rp x hx, cancel]

theorem jk (v : XValues J R K P) (x : ℕ) (hx : x ∈ J) :
    ∑ q ∈ T, bit x q = 0 := by
  rcases m with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · simp
  · exact v.jk0 x hx

theorem rk (v : XValues J R K P) (x : ℕ) (hx : x ∈ insert 43 R) :
    ∑ q ∈ T, bit x q = 0 := by
  rcases m with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · simp
  · exact v.rk0 x hx

end Mode

theorem groups_inside (i : Fin 8) : extGroups J R T U c d e f i ⊆ extBase J R T U c d e f := by
  intro p hp
  fin_cases i <;> simp [extGroups, extBase, originals] at hp ⊢ <;> grind only

theorem groups_cover {q : ℕ} (hq : q ∈ extBase J R T U c d e f) :
    ∃ i, q ∈ extGroups J R T U c d e f i := by
  simp only [extBase, originals, mem_insert, mem_union] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | (((h | h) | h) | h)
  · exact ⟨5,mem_singleton_self _⟩
  · exact ⟨4,mem_singleton_self _⟩
  · exact ⟨3,mem_singleton_self _⟩
  · exact ⟨2,mem_insert_self _ _⟩
  · exact ⟨6,mem_singleton_self _⟩
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,mem_insert_of_mem h⟩
  · exact ⟨7,h⟩

/-- Order in which the construction prescribes characters. -/
private def rank : Fin 8 → Fin 8 := ![2,1,4,5,6,7,0,3]

private theorem cross_sum {U V : Finset ℕ} (h : Disjoint U V)
    (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≠ 2) (hv : ∀ p ∈ V, Nat.Prime p ∧ p ≠ 2) :
    cross U V + cross V U = (∑ p ∈ U, negBit p) * ∑ q ∈ V, negBit q := by
  unfold cross
  rw [sum_comm (s := V) (t := U), ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  exact bit_recip (hu p hp).1 (hv q hq).1 (hu p hp).2 (hv q hq).2
    (fun e => disjoint_left.mp h hp (e.symm ▸ hq))

namespace XPivots

variable (pv : XPivots J R K P a b c d e f g) (v : XValues J R K P) (m : Mode T U K P t)

include pv in
theorem fresh (ht : T ⊆ K) (hu : U ⊆ P) :
    c ∉ originals J R T U ∧ d ∉ insert c (originals J R T U) ∧
    e ∉ insert d (insert c (originals J R T U)) ∧
    f ∉ insert e (insert d (insert c (originals J R T U))) := by
  have h : originals J R T U ⊆ originals J R K P :=
    insert_subset_insert _ (union_subset_union (union_subset_union (Subset.refl _) ht) hu)
  have hc := insert_subset_insert c h
  have hd := insert_subset_insert d hc
  exact ⟨fun he => pv.pc.2.2 (h he), fun he => pv.pd.2.2 (hc he),
    fun he => pv.pe.2.2 (hd he), fun he => pv.pf.2.2 (insert_subset_insert e hd he)⟩

include pv in
theorem base_odd (o : XOld J R K P) :
    ∀ x ∈ extBase J R K P c d e f, Nat.Prime x ∧ x ≠ 2 := by
  simp only [extBase, originals, forall_mem_insert, forall_mem_union]
  exact ⟨⟨pv.pf.1, by have := pv.pf.2.1; omega⟩, ⟨pv.pe.1, by have := pv.pe.2.1; omega⟩,
    ⟨pv.pd.1, by have := pv.pd.2.1; omega⟩, ⟨pv.pc.1, by have := pv.pc.2.1; omega⟩,
    ⟨prime43, by decide⟩, by simpa only [forall_mem_union] using o.odd, o.oddP⟩

include pv m in
theorem not_mem : c ∉ T := fun h =>
  (pv.fresh m.sub m.subU).1 (mem_insert_of_mem (mem_union_left _ (mem_union_right _ h)))

include pv v m

theorem partition (hl : Disjoint (extBase J R K P c d e f) L) (w : ℕ → F₂) :
    ∑ p ∈ extBase J R T U c d e f ∪ L, w p =
      (∑ i, ∑ p ∈ extGroups J R T U c d e f i, w p) + ∑ p ∈ L, w p := by
  obtain ⟨hc,hd,he,hf⟩ := pv.fresh m.sub m.subU
  have ht := union_subset_union (Subset.refl (J ∪ R)) m.sub
  have hu := v.sep.mono ht m.subU
  have h43 : 43 ∉ J ∪ R ∪ T ∪ U := fun h => v.fresh (union_subset_union ht m.subU h)
  rw [sum_union (hl.mono_left m.base_sub), extBase, sum_insert hf, sum_insert he,
    sum_insert hd, sum_insert hc, originals, sum_insert h43, sum_union hu,
    sum_union ((disjoint_union_left.mpr ⟨v.jk, v.rk⟩).mono_right m.sub), sum_union v.jr]
  simp [Fin.sum_univ_succ, extGroups, sum_insert (pv.not_mem m)]
  abel

theorem signs :
    (∀ i, ∑ p ∈ extGroups J R T U c d e f i, negBit p = extY i) ∧
    (∀ i, ∑ p ∈ extGroups J R T U c d e f i, bit p 2 = extZ i) := by
  have hc := pv.not_mem m
  have ht : (∑ p ∈ T, negBit p) = 0 ∧ (∑ p ∈ T, bit p 2) = 0 ∧
      (∑ p ∈ U, negBit p) = 0 ∧ (∑ p ∈ U, bit p 2) = 0 := by
    rcases m with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp [v.ky, v.kz, v.py, v.pz]
  have sign (x : ℕ) (h : x.Prime) (h8 : x % 8 = 3) :
      negBit x = 1 ∧ bit x 2 = 1 := by
    rw [negBit_mod h (by omega), bit_two_mod h (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
    exact ⟨rfl,rfl⟩
  obtain ⟨yc,zc⟩ := sign c pv.pc.1 pv.pc.2.1
  obtain ⟨ye,ze⟩ := sign e pv.pe.1 pv.pe.2.1
  obtain ⟨yf,zf⟩ := sign f pv.pf.1 pv.pf.2.1
  have hd := pv.pd.2.1
  have yd : negBit d = 0 := by rw [negBit_mod pv.pd.1 (by omega), ite_eq_right (by omega)]
  have zd : bit d 2 = 0 := by rw [bit_two_mod pv.pd.1 (by omega), ite_eq_right (by omega)]
  constructor <;> intro i <;> fin_cases i <;>
    simp [extGroups, extY, extZ, sum_insert hc, ht, yc, ye, yf, yd, zc, ze, zf, zd,
      v.jy, v.jz, v.ry, v.rz, y43, z43]

set_option maxHeartbeats 1200000 in
theorem directed : ∀ i j : Fin 8, rank i < rank j →
    cross (extGroups J R T U c d e f i) (extGroups J R T U c d e f j) = extEdge t i j := by
  have hc := pv.not_mem m
  have hrj : cross R J = 0 := sum_eq_zero fun x hx => v.rj0 x (mem_insert_of_mem hx)
  have hjc : cross J (insert c T) = 1 := by
    unfold cross
    simp only [sum_insert hc, sum_add_distrib, pv.jc, sum_eq_zero (m.jk v), add_zero]
  have hrc : cross R (insert c T) = 0 := by
    have hz : cross R T = 0 := sum_eq_zero fun x hx => m.rk v x (mem_insert_of_mem hx)
    unfold cross at hz ⊢
    simp only [sum_insert hc, sum_add_distrib, pv.rc, hz, add_zero]
  have hju : cross J U = 0 := sum_eq_zero (m.jp v)
  have hru : cross R U = 1 + t := by
    unfold cross
    rw [sum_congr rfl (fun x hx => m.rp v x (mem_insert_of_mem hx)), ← mul_sum, v.ry, mul_one]
  have hk : (∑ p ∈ T, bit p d) = t ∧ (∑ p ∈ T, bit p e) = 0 ∧
      (∑ p ∈ T, bit p f) = t := by
    rcases m with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩
    · simp
    · exact ⟨pv.kd,pv.ke,pv.kf⟩
  have hu : cross U (insert c T) = 0 ∧ (∑ p ∈ U, bit p d) = 0 ∧
      (∑ p ∈ U, bit p e) = 0 ∧ (∑ p ∈ U, bit p f) = 0 := by
    rcases m with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp [cross,pv.pc0,pv.pd0,pv.pe0,pv.pf0]
  have h43 := mem_insert_self 43 R
  have col (V : Finset ℕ) (q : ℕ) : cross V {q} = ∑ p ∈ V, bit p q := by simp [cross]
  have single (V : Finset ℕ) (q : ℕ) : cross {q} V = ∑ p ∈ V, bit q p := by simp [cross]
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
  all_goals
    simp [extGroups, extEdge, hrj, hjc, hrc, hju, hru, col, single, sum_insert hc, hk, hu,
      v.rj0 43 h43, v.fixed0, m.rk v 43 h43, m.rp v 43 h43, y43, pv.fixed,
      pv.jd, pv.je, pv.jf, pv.rd, pv.re, pv.rf, pv.cd, pv.ce, pv.cf, pv.de, pv.df, pv.ef]

set_option maxHeartbeats 800000 in
theorem separate : ∀ i j : Fin 8, i ≠ j →
    Disjoint (extGroups J R T U c d e f i) (extGroups J R T U c d e f j) := by
  obtain ⟨hc,hd,he,hf⟩ := pv.fresh m.sub m.subU
  have ht := union_subset_union (Subset.refl (J ∪ R)) m.sub
  have hu := v.sep.mono ht m.subU
  have h43 : 43 ∉ J ∪ R ∪ T ∪ U := fun h => v.fresh (union_subset_union ht m.subU h)
  simp only [originals, mem_insert, mem_union, not_or] at hc hd he hf h43
  simp only [disjoint_union_left] at hu
  have sep : ∀ i j : Fin 8, i < j →
      Disjoint (extGroups J R T U c d e f i) (extGroups J R T U c d e f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      simp [extGroups, disjoint_insert_right, disjoint_insert_left, disjoint_singleton_right,
        disjoint_singleton_left, hc, hd, he, hf, hu, h43, v.jr, v.jk.mono_right m.sub,
        v.rk.mono_right m.sub, Ne.symm he.1, Ne.symm hf.1, Ne.symm hf.2.1,
        Ne.symm hc.1, Ne.symm hd.2.1, Ne.symm he.2.2.1, Ne.symm hf.2.2.2.1]
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact sep _ _ h
  · exact (sep _ _ h).symm

omit pv v m in
private theorem rank_ne : ∀ i j : Fin 8, i ≠ j → rank i ≠ rank j := by decide

omit pv v m in
set_option maxHeartbeats 1200000 in
private theorem reciprocity : ∀ t : F₂, ∀ i j : Fin 8, i ≠ j →
    extEdge t i j + extEdge t j i = extY i * extY j := by decide

theorem blocks (hl : Disjoint (extBase J R K P c d e f) L) (ar : XArms J R T U L a b c d e f g) :
    Blocks (extBase J R T U c d e f ∪ L) L (extGroups J R T U c d e f)
      (extCenters a b c d e f g) t := by
  obtain ⟨hy,hz⟩ := pv.signs v m
  refine ⟨fun i => (groups_inside i).trans subset_union_left, subset_union_right,
    pv.partition v m hl, ⟨a,pv.ja⟩, m.absent, ar.side, ar.neutral, hy, hz, ?_⟩
  intro i j hn
  rcases lt_or_gt_of_ne (rank_ne i j hn) with hij | hij
  · exact pv.directed v m i j hij
  have ho (i) : ∀ p ∈ extGroups J R T U c d e f i, Nat.Prime p ∧ p ≠ 2 :=
    fun p hp => pv.base_odd v.toXOld p (m.base_sub (groups_inside i hp))
  have h := cross_sum (pv.separate v m i j hn) (ho i) (ho j)
  rw [hy, hy, pv.directed v m j i hij] at h
  exact add_right_cancel (h.trans (reciprocity t i j hn).symm)

end XPivots
end Hqq17.Hexagon

end

-- Rational.Hexagon.Leaves
section

/-!
Labels at the inserted vertices. At an R leaf the contribution of P
is its sign bit in the first system and zero in the second. This matches
the change of the second label on R, including primes 3 modulo 4.
At a P leaf the prescribed d entry compensates the entire R character.
-/

namespace Hqq17.Hexagon
open Finset HqqPT HqqPT.Stars

variable {J R K P T U L : Finset ℕ} {a b c d e f g : ℕ} {t : F₂}
    {A B : ℕ → F₂}

set_option maxHeartbeats 1100000 in
theorem XPivots.auxiliary (pv : XPivots J R K P a b c d e f g) (v : XValues J R K P)
    (m : Mode T U K P t) (hl : Disjoint (extBase J R K P c d e f) L)
    (ar : XArms J R T U L a b c d e f g)
    (h : Equations (extBase J R T U c d e f ∪ L) A B) :
    ∀ l ∈ L, A l = 0 ∧ B l = 0 := by
  let S := extBase J R T U c d e f ∪ L
  let G := extGroups J R T U c d e f
  have bg := pv.blocks v m hl ar
  have ca : ∀ i, ∀ q ∈ G i, A q = extFirst t i * A a := fun i q hq => (bg.contract h i q hq).1
  have cb : ∀ i, ∀ q ∈ G i, B q = extSecond t i * A a := fun i q hq => (bg.contract h i q hq).2
  have hct := pv.not_mem m
  have hn : 43 ∉ R := by
    intro hr
    exact v.fresh (mem_union_left _ (mem_union_left _ (mem_union_right _ hr)))
  intro l hmem
  have eqn {i : Fin 8} {x : ℕ} (hx : Link S (G i) L (extCenters a b c d e f g i) x l) :
      (∑ j, (∑ q ∈ G j, bit x q) * (extFirst t i * A a + extFirst t j * A a)) +
          (extFirst t i * A a + A l) = negBit x * (extSecond t i * A a) ∧
      (∑ j, (∑ q ∈ G j, bit x q) * (extSecond t i * A a + extSecond t j * A a)) +
          (extSecond t i * A a + B l) =
        negBit x * (extSecond t i * A a) + bit x 2 * (extFirst t i * A a) := by
    have he := h x (bg.inside i hx.leaf)
    rw [bg.leaf hx ca, bg.leaf hx cb, ca i x hx.leaf, cb i x hx.leaf] at he
    exact he
  rcases ar.cover l hmem with ⟨x,hx⟩ | ⟨x,hx⟩ | ⟨x,hx⟩ | ⟨x,hx⟩ | ⟨x,hx,pin⟩
  · obtain ⟨ec,ed,ee,ef⟩ := pv.jleaf x hx.leaf hx.diff
    have hr := v.jr0 x hx.leaf
    rw [sum_insert hn, CharTwo.add_eq_zero] at hr
    have he := eqn (i := 0) hx
    simp [G, extGroups, Fin.sum_univ_succ, extFirst, extSecond, sum_insert hct,
      hr, m.jk v x hx.leaf, m.jp v x hx.leaf, ec, ed, ee, ef, cancel] at he
    grind only
  · obtain ⟨ec,ed,ee,ef⟩ := pv.rleaf x hx.leaf hx.diff
    have hr : x ∈ insert 43 R := mem_insert_of_mem hx.leaf
    have he := eqn (i := 1) hx
    simp [G, extGroups, Fin.sum_univ_succ, extFirst, extSecond, sum_insert hct,
      v.rj0 x hr, m.rk v x hr, m.rp v x hr, ec, ed, ee, ef, cancel] at he
    rcases m with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> grind only
  · have hxT := (mem_insert.mp hx.leaf).resolve_left hx.diff
    have he := eqn (i := 2) hx
    have ht : t = 1 := by
      rcases m with ⟨rfl,_,_⟩ | ⟨_,_,ht⟩
      · exact (notMem_empty _ hxT).elim
      · exact ht
    simp [G, extGroups, Fin.sum_univ_succ, extFirst, extSecond, ht, v.kj0 x (m.sub hxT),
      pv.kleaf x (m.sub hxT), cancel] at he
    exact he
  · obtain ⟨ec,ed,ee,ef⟩ := pv.pleaf x (m.subU hx.leaf) hx.diff
    have he := eqn (i := 7) hx
    rw [sum_insert hn] at ed
    rcases m with ⟨ht,_,ht0⟩ | ⟨_,hu,_⟩
    · simp [G, extGroups, Fin.sum_univ_succ, extFirst, extSecond, ht0, ht,
        ec, ed, ee, ef, cancel] at he
      grind only
    · exact (notMem_empty _ (hu ▸ hx.leaf)).elim
  · obtain ⟨za,zb⟩ := ar.neutral.zero_rows bg.aux h
    have ea := row_pin pin (bg.inside 2 hx) A
    have eb := row_pin pin (bg.inside 2 hx) B
    rw [za _ hmem, ca 2 _ hx] at ea
    rw [zb _ hmem, cb 2 _ hx] at eb
    simpa [extFirst, extSecond] using And.intro ea.symm eb.symm

end Hqq17.Hexagon

end

-- Rational.Hexagon.Arms.Assign
section

/-!
Subdivided stars as in Bhargava–Burungale, 2611.16130v2, Theorem 2.3.
The first two private lemmas are taken from HqqPairedTwists.BuildNetwork.
Here the same choice of primes must realize two different restrictions
of a single incidence relation, including one column with three endpoints
for each noncentral vertex of the disappearing group.
-/

namespace Hqq17.Hexagon.ArmBuild

open HqqPT HqqPT.Stars Finset

private theorem bit_symm_of_one_mod_eight {q p : ℕ}
    (hq : q.Prime) (h8 : q % 8 = 1) (hp : p.Prime) (hp2 : p ≠ 2) :
    bit q p = bit p q := by
  by_cases he : q = p
  · rw [he]
  have hq2 : q ≠ 2 := by omega
  have hn : negBit q = 0 := by
    rw [negBit_mod hq hq2, ite_eq_right (by omega : q % 4 ≠ 3)]
  rw [← CharTwo.add_eq_zero, bit_recip hq hp hq2 hp2 he, hn, zero_mul]

/-- Keep the original vertices R fixed throughout the induction on the labels T.
Each new prime realizes its prescribed column on R and has zero symbol against
all primes chosen in earlier steps. -/
private theorem assign_primes (R : Finset ℕ) (hp : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 2)
    (g : ℕ → ℕ → ZMod 2) (T : Finset ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑T ∧ Disjoint R (T.image f) ∧
      (∀ l ∈ T.image f, Nat.Prime l ∧ l % 8 = 1) ∧
      (∀ l ∈ T.image f, ∀ t ∈ T.image f, bit l t = 0) ∧
      (∀ x ∈ T, ∀ p ∈ R, bit p (f x) = g x p) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨f, hinj, hd, hprime, hiso, hadj⟩ := ih
    have hodd : ∀ p ∈ T.image f, Nat.Prime p ∧ p ≠ 2 := by
      intro p h
      obtain ⟨hpr, h8⟩ := hprime p h
      exact ⟨hpr, by omega⟩
    have hall : ∀ p ∈ R ∪ T.image f, Nat.Prime p ∧ p ≠ 2 := by
      intro p h
      exact (Finset.mem_union.mp h).elim (hp p) (hodd p)
    obtain ⟨q, hq, h8, hnew, hbits⟩ := choose_prime (R ∪ T.image f) hall
      (fun p => if p ∈ R then g x p else 0) 1 (Or.inl rfl)
    simp only [Finset.mem_union, not_or] at hnew
    have hzero (t : ℕ) (ht : t ∈ T.image f) : bit t q = 0 := by
      rw [hbits t (Finset.mem_union.mpr (.inr ht)), ite_eq_right (Finset.disjoint_right.mp hd ht)]
    let f' := Function.update f x q
    have hfx : f' x = q := Function.update_self x q f
    have same : Set.EqOn f f' ↑T := by
      intro y hy
      have hyx : y ≠ x := by
        rintro rfl
        exact hx hy
      exact (Function.update_of_ne hyx q f).symm
    refine ⟨f', ?_⟩
    rw [Finset.image_insert, hfx, ← Finset.image_congr same]
    refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨hnew.1, hd⟩, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert (show x ∉ (T : Set ℕ) from hx)]
      refine ⟨hinj.congr same, ?_⟩
      rw [hfx, ← Finset.coe_image, ← Finset.image_congr same]
      exact hnew.2
    · rw [Finset.forall_mem_insert]
      exact ⟨⟨hq, h8⟩, hprime⟩
    · simp only [Finset.forall_mem_insert]
      refine ⟨⟨by simp [bit], ?_⟩, fun l hl => ⟨hzero l hl, hiso l hl⟩⟩
      intro t ht
      rw [bit_symm_of_one_mod_eight hq h8 (hodd t ht).1 (hodd t ht).2, hzero t ht]
    · intro y hy p hpr
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [hfx, hbits p (Finset.mem_union.mpr (.inl hpr)), ite_eq_left hpr]
      · rw [← same hy, hadj y hy p hpr]

/-- Each label x in T supplies one new prime φ x. Its neighbours on the
full ground set O ∪ L are precisely the prescribed endpoints E x. -/
structure Wiring (O T L : Finset ℕ) (E : ℕ → Finset ℕ) (φ : ℕ → ℕ) : Prop where
  apart : Disjoint O L
  primes : ∀ l ∈ L, Nat.Prime l ∧ l % 8 = 1
  image : L = T.image φ
  inj : Set.InjOn φ ↑T
  neutral : Neutral (O ∪ L) L
  adj : ∀ x ∈ T, ∀ p ∈ O ∪ L, bit (φ x) p = if p ∈ E x then 1 else 0

theorem wire (O T : Finset ℕ) (E : ℕ → Finset ℕ)
    (hp : ∀ p ∈ O, Nat.Prime p ∧ p ≠ 2) (he : ∀ x ∈ T, E x ⊆ O) :
    ∃ L φ, Wiring O T L E φ := by
  obtain ⟨φ, hi, hd, hpr, hz, ha⟩ := assign_primes O hp
    (fun x p => if p ∈ E x then 1 else 0) T
  have hn : Neutral (O ∪ T.image φ) (T.image φ) := by
    constructor
    · intro l hl
      obtain ⟨hlp, h8⟩ := hpr l hl
      have hl2 : l ≠ 2 := by omega
      rw [negBit_mod hlp hl2, bit_two_mod hlp hl2, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact ⟨rfl,rfl⟩
    · intro l hl p h
      rcases mem_union.mp h with h | h
      · exact (bit_symm_of_one_mod_eight (hpr l hl).1 (hpr l hl).2 (hp p h).1 (hp p h).2).symm
      · rw [hz p h l hl, hz l hl p h]
  refine ⟨T.image φ, φ, hd, hpr, rfl, hi, hn, ?_⟩
  intro x hx p h
  have hl := mem_image_of_mem φ hx
  rcases mem_union.mp h with ho | ht
  · rw [← hn.symm _ hl _ h, ha x hx p ho]
  · rw [hz _ hl p ht, ite_eq_right (fun a => disjoint_right.mp hd ht (he x hx a))]

namespace Wiring

variable {O T L S : Finset ℕ} {E : ℕ → Finset ℕ} {φ : ℕ → ℕ}
    {x y : ℕ} (w : Wiring O T L E φ)

include w

theorem aux (hx : x ∈ T) : φ x ∈ L :=
  w.image.symm ▸ mem_image_of_mem φ hx

theorem source (hl : y ∈ L) : ∃ x ∈ T, φ x = y := by
  rw [w.image] at hl
  exact mem_image.mp hl

theorem restrict (hs : S ⊆ O ∪ L) : Neutral S L :=
  ⟨w.neutral.values, fun l hl p hp => w.neutral.symm l hl p (hs hp)⟩

/-- Leaf x sees its own prime. For any other label the incidence
can be checked on the full list of endpoints, before restriction. -/
theorem at_leaf (hx : x ∈ T) (ho : x ∈ O) (hy : y ∈ T)
    (he : x ∈ E y ↔ x = y) :
    bit x (φ y) = if φ y = φ x then 1 else 0 := by
  have hi : φ y = φ x ↔ x = y :=
    ⟨fun e => (w.inj hy hx e).symm, fun e => congrArg φ e.symm⟩
  have hm : x ∈ O ∪ L := mem_union_left _ ho
  rw [w.neutral.symm _ (w.aux hy) x hm, w.adj y hy x hm]
  simp only [he, hi]

end Wiring

end Hqq17.Hexagon.ArmBuild

end

-- Rational.Hexagon.Arms.Pattern
section

/-!
The two restrictions of the auxiliary-prime construction for the
eight groups of HqqSeventeen.Hexagon.Extended (after Sun, 2612.05565v1,
Appendix B). Each K label sees c and itself. Each noncentral P label
sees g, itself and κ ∈ K. Removing K or P therefore leaves every
auxiliary prime with either two visible endpoints or a single pin.
-/

namespace Hqq17.Hexagon.ArmBuild

open HqqPT HqqPT.Stars Finset

def labels (J R K P : Finset ℕ) (a b g : ℕ) :=
  J.erase a ∪ R.erase b ∪ K ∪ P.erase g

def ends (J R K : Finset ℕ) (a b c g κ x : ℕ) : Finset ℕ :=
  if x ∈ J then {a,x} else if x ∈ R then {b,x} else if x ∈ K then {c,x} else {g,x,κ}

abbrev Net (J R K P L : Finset ℕ) (a b c d e f g κ : ℕ) (φ : ℕ → ℕ) :=
  Wiring (extBase J R K P c d e f) (labels J R K P a b g) L (ends J R K a b c g κ) φ

variable {J R K P T U L : Finset ℕ} {a b c d e f g κ x y : ℕ} {φ : ℕ → ℕ}

private theorem base_odd (o : XOld J R K P) (v : XPivots J R K P a b c d e f g) :
    ∀ p ∈ extBase J R K P c d e f, Nat.Prime p ∧ p ≠ 2 := by
  have hc := v.pc.2.1
  have hd := v.pd.2.1
  have he := v.pe.2.1
  have hf := v.pf.2.1
  simp only [extBase, originals, forall_mem_insert]
  refine ⟨⟨v.pf.1, by omega⟩, ⟨v.pe.1, by omega⟩, ⟨v.pd.1, by omega⟩,
    ⟨v.pc.1, by omega⟩, by decide, ?_⟩
  intro p hp
  exact (mem_union.mp hp).elim (o.odd p) (o.oddP p)

theorem label_mem (hx : x ∈ labels J R K P a b g) : x ∈ J ∪ R ∪ K ∪ P :=
  (union_subset_union (union_subset_union (union_subset_union (erase_subset a J)
    (erase_subset b R)) (Subset.refl K)) (erase_subset g P)) hx

theorem build (o : XOld J R K P) (v : XPivots J R K P a b c d e f g) (hk : κ ∈ K) :
    ∃ L φ, Net J R K P L a b c d e f g κ φ := by
  refine wire _ _ _ (base_odd o v) ?_
  intro x hx q hq
  have hx' := label_mem hx
  have ha := v.ja
  have hb := v.rb
  have hg := v.pg
  simp only [extBase, originals, mem_insert, mem_union] at hx' ⊢
  unfold ends at hq
  split_ifs at hq <;> simp only [mem_insert, mem_singleton] at hq <;> grind

/-- Only the leaves present in a given state are labels for two-ended links. -/
def State (K P T U : Finset ℕ) : Prop :=
  (T = ∅ ∧ U = P) ∨ (T = K ∧ U = ∅)

theorem State.sub (s : State K P T U) : T ⊆ K ∧ U ⊆ P := by
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem State.inside (s : State K P T U) :
    extBase J R T U c d e f ∪ L ⊆ extBase J R K P c d e f ∪ L :=
  union_subset_union (insert_subset_insert _ (insert_subset_insert _ (insert_subset_insert _
    (insert_subset_insert _ (insert_subset_insert _
      (union_subset_union (union_subset_union (Subset.refl _) s.sub.1) s.sub.2)))))) (Subset.refl _)

theorem State.active (s : State K P T U) :
    labels J R T U a b g ⊆ labels J R K P a b g :=
  union_subset_union (union_subset_union (Subset.refl _) s.sub.1) (erase_subset_erase _ s.sub.2)

variable (o : XOld J R K P) (v : XPivots J R K P a b c d e f g) (hk : κ ∈ K)
    (w : Net J R K P L a b c d e f g κ φ)

include o v in
theorem noncentral (hx : x ∈ labels J R K P a b g) :
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ g := by
  have ha := v.ja
  have hb := v.rb
  have hg := v.pg
  have hc := v.pc.2.2
  have hjr := disjoint_left.mp o.jr
  have hjk := disjoint_left.mp o.jk
  have hrk := disjoint_left.mp o.rk
  have hp := disjoint_left.mp o.sep
  simp only [labels, originals, mem_erase, mem_insert, mem_union] at hx hc hp
  grind

include o v w in
theorem hidden (hx : x ∈ K ∪ P) (hn : x ∉ T ∪ U) :
    x ∉ extBase J R T U c d e f ∪ L := by
  have h0 : x ∈ J ∪ R ∪ K ∪ P := by
    rcases mem_union.mp hx with h | h <;> simp [h]
  have hl := disjoint_left.mp w.apart (show x ∈ extBase J R K P c d e f by
    simp only [extBase, originals, mem_insert, h0, or_true])
  have hc := v.pc.2.2
  have hd := v.pd.2.2
  have he := v.pe.2.2
  have hf := v.pf.2.2
  have h43 := o.fresh
  have hjk := disjoint_left.mp o.jk
  have hrk := disjoint_left.mp o.rk
  have hp := disjoint_left.mp o.sep
  simp only [extBase, originals, mem_insert, mem_union] at hx hn h0 hc hd he hf h43 hp ⊢
  grind

include o v hk w in
/-- In each state a visible leaf has a unique incident prime among the
visible links. The prime left by a disappearing P label is treated
separately since it can still be incident to κ. -/
theorem unique_active (s : State K P T U) (hx : x ∈ labels J R T U a b g)
    (hy : y ∈ labels J R T U a b g) :
    bit x (φ y) = if φ y = φ x then 1 else 0 := by
  have hx' := s.active hx
  have h0 := label_mem hx'
  have ho : x ∈ extBase J R K P c d e f := by
    simp only [extBase, originals, mem_insert, h0, or_true]
  apply w.at_leaf hx' ho (s.active hy)
  obtain ⟨ha,hb,hc,hg⟩ := noncentral o v hx'
  unfold ends
  split_ifs with hj hr hk' <;> simp only [mem_insert, mem_singleton, ha, hb, hc, hg, false_or]
  have hn : x ≠ κ := by
    have hjk := disjoint_left.mp o.jk
    have hrk := disjoint_left.mp o.rk
    have hp := disjoint_left.mp o.sep
    have hxx := label_mem hx
    have hyy := label_mem hy
    simp only [mem_union] at hxx hyy hp
    rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [notMem_empty, or_false] at hxx hyy <;> grind
  simp [hn]

include o in
theorem ends_r (hx : x ∈ R) : ends J R K a b c g κ x = {b,x} := by
  simp [ends, hx, disjoint_right.mp o.jr hx]

include o in
theorem ends_k (hx : x ∈ K) : ends J R K a b c g κ x = {c,x} := by
  simp [ends, hx, disjoint_right.mp o.jk hx, disjoint_right.mp o.rk hx]

include o in
theorem ends_p (hx : x ∈ P) : ends J R K a b c g κ x = {g,x,κ} := by
  have hs := disjoint_right.mp o.sep hx
  simp only [mem_union, not_or] at hs
  simp [ends, hs]

def live (J R T U : Finset ℕ) (a b g : ℕ) (φ : ℕ → ℕ) :=
  (labels J R T U a b g).image φ

include o v hk w in
theorem links (s : State K P T U) :
    let S := extBase J R T U c d e f ∪ L
    let M := live J R T U a b g φ
    (∀ x ∈ J.erase a, Link S J M a x (φ x)) ∧
    (∀ x ∈ R.erase b, Link S R M b x (φ x)) ∧
    (∀ x ∈ T, Link S (insert c T) M c x (φ x)) ∧
    (∀ x ∈ U.erase g, Link S U M g x (φ x)) := by
  let S := extBase J R T U c d e f ∪ L
  let M := live J R T U a b g φ
  have make {V : Finset ℕ} {z x : ℕ} (hx : x ∈ labels J R T U a b g)
      (hv : x ∈ V) (hn : x ≠ z)
      (he : ∀ q ∈ S, q ∈ ends J R K a b c g κ x ↔ q = z ∨ q = x) :
      Link S V M z x (φ x) := by
    refine ⟨hv, hn, mem_image_of_mem φ hx, ?_, ?_⟩
    · intro q hq
      rw [w.adj x (s.active hx) q (s.inside hq)]
      simp only [he q hq]
    · intro l hl
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
      exact unique_active o v hk w s hx hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hn,hj⟩ := mem_erase.mp hx
    apply make (mem_union_left _ (mem_union_left _ (mem_union_left _ hx))) hj hn
    intro q _
    simp [ends,hj]
  · intro x hx
    obtain ⟨hn,hr⟩ := mem_erase.mp hx
    apply make (mem_union_left _ (mem_union_left _ (mem_union_right _ hx))) hr hn
    intro q _
    simp [ends_r o hr]
  · intro x hx
    have ht : x ∈ labels J R T U a b g := by simp [labels,hx]
    apply make ht (mem_insert_of_mem hx) (noncentral o v (s.active ht)).2.2.1
    intro q _
    simp [ends_k o (s.sub.1 hx)]
  · intro x hx
    obtain ⟨hn,hu⟩ := mem_erase.mp hx
    apply make (mem_union_right _ hx) hu hn
    have hκ : κ ∉ T ∪ U := by
      have np := disjoint_left.mp o.sep (mem_union_right _ hk)
      rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [np]
      · exact (notMem_empty _ hu).elim
    intro q hq
    have hne : q ≠ κ := fun he => hidden o v w (mem_union_left _ hk) hκ (he ▸ hq)
    simp [ends_p o (s.sub.2 hu), hne]

include o v hk w in
theorem pins (s : State K P T U) (l : ℕ) (hl : l ∈ L) (hm : l ∉ live J R T U a b g φ) :
    ∃ z ∈ insert c T, Pin (extBase J R T U c d e f ∪ L) z l := by
  obtain ⟨x,hx,rfl⟩ := w.source hl
  have hnx : x ∉ labels J R T U a b g := fun h => hm (mem_image_of_mem φ h)
  have adj (q : ℕ) (hq : q ∈ extBase J R T U c d e f ∪ L) :=
    w.adj x hx q (s.inside hq)
  simp only [labels, mem_union, mem_erase] at hx hnx
  rcases s with ⟨ht,hu⟩ | ⟨ht,hu⟩ <;> subst T <;> subst U
  · have hxk : x ∈ K := by grind
    have hp := disjoint_left.mp o.sep (mem_union_right _ hxk)
    have hns := hidden (T := ∅) (U := P) o v w (mem_union_left _ hxk) (by simp [hp])
    refine ⟨c, mem_insert_self _ _, ?_⟩
    intro q hq
    have hne : q ≠ x := fun he => hns (he ▸ hq)
    simp only [adj q hq, ends_k o hxk, mem_insert, mem_singleton, hne, or_false]
  · have hxp : x ∈ P := by grind
    have hide (y : ℕ) (hy : y ∈ P) : y ∉ extBase J R K ∅ c d e f ∪ L := by
      have hnk : y ∉ K := fun h => disjoint_right.mp o.sep hy (mem_union_right _ h)
      exact hidden o v w (mem_union_right _ hy) (by simp [hnk])
    refine ⟨κ, mem_insert_of_mem hk, ?_⟩
    intro q hq
    have hne : q ≠ x := fun he => hide x hxp (he ▸ hq)
    have hng : q ≠ g := fun he => hide g v.pg (he ▸ hq)
    simp only [adj q hq, ends_p o hxp, mem_insert, mem_singleton, hne, hng, false_or]

end Hqq17.Hexagon.ArmBuild

end

-- Rational.Hexagon.Arms
section

/-!
The two views of the eight-group network in Hexagon.Extended.
The active links in each view join two members of a single block.
The remaining primes are pinned to a vertex of the c block.
-/

namespace Hqq17.Hexagon

open HqqPT HqqPT.Stars Finset

namespace ArmBuild

variable {J R K P T U L M S : Finset ℕ} {a b c d e f g κ x y l : ℕ} {φ : ℕ → ℕ}

set_option maxHeartbeats 600000 in
/-- A pair of endpoints in one of the four stars has the same membership
in each of the eight blocks, including the four fixed singleton blocks. -/
private theorem together (o : XOld J R K P) (v : XPivots J R K P a b c d e f g)
    (s : State K P T U) (i : Fin 8)
    (h : (x ∈ J ∧ y ∈ J) ∨ (x ∈ R ∧ y ∈ R) ∨
      (x ∈ insert c T ∧ y ∈ insert c T) ∨ (x ∈ U ∧ y ∈ U)) :
    x ∈ extGroups J R T U c d e f i ↔ y ∈ extGroups J R T U c d e f i := by
  have ht : ∀ q ∈ T, q ∈ K := fun _ hq => s.sub.1 hq
  have hu : ∀ q ∈ U, q ∈ P := fun _ hq => s.sub.2 hq
  have hjr := disjoint_left.mp o.jr
  have hjk := disjoint_left.mp o.jk
  have hrk := disjoint_left.mp o.rk
  have hp := disjoint_left.mp o.sep
  have hc := v.pc.2.2
  have hd := v.pd.2.2
  have he := v.pe.2.2
  have hf := v.pf.2.2
  have h43 := o.fresh
  simp only [originals, mem_insert, mem_union] at h hp hc hd he hf h43
  fin_cases i <;> simp [extGroups] <;> grind

private theorem inside (i : Fin 8) :
    extGroups J R T U c d e f i ⊆ extBase J R T U c d e f ∪ L := by
  intro q hq
  fin_cases i <;> simp [extGroups, extBase, originals] at hq ⊢ <;> grind

private theorem support_pair {V W : Finset ℕ} (hw : W ⊆ S) (h : Link S V M a x l)
    (he : a ∈ W ↔ x ∈ W) :
    (∀ q ∈ W, bit l q = 0) ∨ (∀ q ∈ S, q ∉ W → bit l q = 0) := by
  by_cases ha : a ∈ W
  · right
    intro q hq hn
    rw [h.pair q hq, ite_eq_right]
    rintro (rfl | rfl)
    · exact hn ha
    · exact hn (he.mp ha)
  · left
    intro q hq
    rw [h.pair q (hw hq), ite_eq_right]
    rintro (rfl | rfl)
    · exact ha hq
    · exact ha (he.mpr hq)

def Covered (S J R T U M : Finset ℕ) (a b c g : ℕ) : Prop :=
  ∀ l ∈ M,
    (∃ x, Link S J M a x l) ∨
    (∃ x, Link S R M b x l) ∨
    (∃ x, Link S (insert c T) M c x l) ∨
    (∃ x, Link S U M g x l)

variable (o : XOld J R K P) (v : XPivots J R K P a b c d e f g)
    (hk : κ ∈ K) (w : Net J R K P L a b c d e f g κ φ) (s : State K P T U)

include o v hk w s

theorem cover :
    Covered (extBase J R T U c d e f ∪ L) J R T U (live J R T U a b g φ) a b c g := by
  obtain ⟨hj,hr,ht,hu⟩ := links o v hk w s
  intro l hl
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  simp only [labels, mem_union] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact .inl ⟨x,hj x hx⟩
  · exact .inr (.inl ⟨x,hr x hx⟩)
  · exact .inr (.inr (.inl ⟨x,ht x hx⟩))
  · exact .inr (.inr (.inr ⟨x,hu x hx⟩))

theorem sides (i : Fin 8) (hi : (extGroups J R T U c d e f i).Nonempty) :
    Side (extBase J R T U c d e f ∪ L) (extGroups J R T U c d e f i)
      (live J R T U a b g φ) (extCenters a b c d e f g i) := by
  have center : U.Nonempty → g ∈ U := by
    rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun _ => v.pg
    · simp
  obtain ⟨hj,hr,ht,hu⟩ := links o v hk w s
  constructor
  · fin_cases i <;> simp [extGroups, extCenters, v.ja, v.rb] at hi ⊢
    exact center hi
  · intro x hx hn
    refine ⟨φ x, ?_⟩
    fin_cases i
    · exact hj x (mem_erase.mpr ⟨hn,hx⟩)
    · exact hr x (mem_erase.mpr ⟨hn,hx⟩)
    · exact ht x ((mem_insert.mp hx).resolve_left hn)
    · exact (hn (mem_singleton.mp hx)).elim
    · exact (hn (mem_singleton.mp hx)).elim
    · exact (hn (mem_singleton.mp hx)).elim
    · exact (hn (mem_singleton.mp hx)).elim
    · exact hu x (mem_erase.mpr ⟨hn,hx⟩)
  · intro l hl
    rcases cover o v hk w s l hl with ⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩
    · exact support_pair (inside i) h (together o v s i (.inl ⟨v.ja,h.leaf⟩))
    · exact support_pair (inside i) h (together o v s i (.inr (.inl ⟨v.rb,h.leaf⟩)))
    · exact support_pair (inside i) h
        (together o v s i (.inr (.inr (.inl ⟨mem_insert_self _ _,h.leaf⟩))))
    · exact support_pair (inside i) h
        (together o v s i (.inr (.inr (.inr ⟨center ⟨x,h.leaf⟩,h.leaf⟩))))

end ArmBuild

/-- Removing the one-ended columns leaves an ordinary network on M.
All columns in L, including the pins, still satisfy reciprocity on
the full vertex set. -/
def PinnedArms (J R T U L : Finset ℕ) (a b c d e f g : ℕ) : Prop :=
  Neutral (extBase J R T U c d e f ∪ L) L ∧
  ∃ M ⊆ L, XArms J R T U M a b c d e f g ∧
    ∀ l ∈ L, l ∉ M → ∃ z ∈ insert c T, Pin (extBase J R T U c d e f ∪ L) z l

namespace ArmBuild

variable {J R K P T U L M S S' V : Finset ℕ} {a b c d e f g κ x l : ℕ} {φ : ℕ → ℕ}

private theorem restrict_link (hs : S' ⊆ S) (h : Link S V M a x l) :
    Link S' V M a x l :=
  ⟨h.leaf, h.diff, h.aux, fun q hq => h.pair q (hs hq), h.unique⟩

private theorem restrict_side (hs : S' ⊆ S) (h : Side S V M a) :
    Side S' V M a := by
  refine ⟨h.center, ?_, ?_⟩
  · intro x hx hn
    obtain ⟨l,hl⟩ := h.connected x hx hn
    exact ⟨l,restrict_link hs hl⟩
  · intro l hl
    exact (h.supported l hl).imp_right fun e q hq => e q (hs hq)

theorem view (o : XOld J R K P) (v : XPivots J R K P a b c d e f g)
    (hk : κ ∈ K) (w : Net J R K P L a b c d e f g κ φ) (s : State K P T U) :
    PinnedArms J R T U L a b c d e f g := by
  let M := live J R T U a b g φ
  have hm : M ⊆ L := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact w.aux (s.active hx)
  have hs : extBase J R T U c d e f ∪ M ⊆ extBase J R T U c d e f ∪ L :=
    union_subset_union (Subset.refl _) hm
  have hn : Neutral (extBase J R T U c d e f ∪ L) L := w.restrict s.inside
  refine ⟨hn, M, hm, ?_, pins o v hk w s⟩
  refine ⟨⟨fun l hl => hn.values l (hm hl), fun l hl p hp => hn.symm l (hm hl) p (hs hp)⟩,
    fun i hi => restrict_side hs (sides o v hk w s i hi), ?_⟩
  intro l hl
  rcases cover o v hk w s l hl with ⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩ | ⟨x,h⟩
  · exact .inl ⟨x, restrict_link hs h⟩
  · exact .inr (.inl ⟨x, restrict_link hs h⟩)
  · exact .inr (.inr (.inl ⟨x, restrict_link hs h⟩))
  · exact .inr (.inr (.inr (.inl ⟨x, restrict_link hs h⟩)))

end ArmBuild

theorem choosePinnedArms {J R K P : Finset ℕ} {a b c d e f g : ℕ} (o : XOld J R K P)
    (hK : K.Nonempty) (v : XPivots J R K P a b c d e f g) :
    ∃ L : Finset ℕ, Disjoint (extBase J R K P c d e f) L ∧
      (∀ l ∈ L, Nat.Prime l ∧ l % 8 = 1) ∧
      PinnedArms J R ∅ P L a b c d e f g ∧ PinnedArms J R K ∅ L a b c d e f g := by
  obtain ⟨κ,hk⟩ := hK
  obtain ⟨L,φ,w⟩ := ArmBuild.build o v hk
  exact ⟨L, w.apart, w.primes, ArmBuild.view o v hk w (.inl ⟨rfl,rfl⟩),
    ArmBuild.view o v hk w (.inr ⟨rfl,rfl⟩)⟩

namespace PinnedArms

variable {J R T U L : Finset ℕ} {a b c d e f g : ℕ} {A B : ℕ → F₂}

/-- In the equations every removed prime has the same two labels as
its sole neighbour. By reciprocity the removed summands in all retained
rows vanish. In particular it suffices to solve the usual star system
on the retained vertices and copy the labels to the pins. -/
theorem reduce (ar : PinnedArms J R T U L a b c d e f g)
    (h : Equations (extBase J R T U c d e f ∪ L) A B) :
    ∃ M ⊆ L, XArms J R T U M a b c d e f g ∧
      Equations (extBase J R T U c d e f ∪ M) A B ∧
      ∀ l ∈ L, l ∉ M → ∃ z ∈ insert c T, A l = A z ∧ B l = B z := by
  let S := extBase J R T U c d e f ∪ L
  obtain ⟨hn, M, hm, core, pin⟩ := ar
  have sub : extBase J R T U c d e f ∪ M ⊆ S := union_subset_union (Subset.refl _) hm
  obtain ⟨ha,hb⟩ := hn.zero_rows subset_union_right h
  have equal {l z : ℕ} (hl : l ∈ L) (hz : z ∈ insert c T) (e : Pin S z l)
      (F : ℕ → F₂) (hF : row S F l = 0) : F l = F z := by
    have hzs : z ∈ S := by
      simp only [S,extBase,originals,mem_union,mem_insert] at hz ⊢
      grind
    exact CharTwo.add_eq_zero.mp ((row_pin e hzs F).symm.trans hF)
  refine ⟨M, hm, core, ?_, ?_⟩
  · intro p hp
    have hs := sub hp
    have eq (F : ℕ → F₂) (hF : ∀ l ∈ L, row S F l = 0) :
        row (extBase J R T U c d e f ∪ M) F p = row S F p := by
      unfold row
      apply sum_subset sub
      intro l hls hno
      have hl := (mem_union.mp hls).resolve_left (fun h => hno (mem_union_left _ h))
      obtain ⟨z,hz,e⟩ := pin l hl (fun h => hno (mem_union_right _ h))
      rw [hn.symm l hl p hs, e p hs]
      by_cases he : p = z
      · rw [he, equal hl hz e F (hF l hl), cancel, mul_zero]
      · rw [ite_eq_right he, zero_mul]
    rw [eq A ha, eq B hb]
    exact h p hs
  · intro l hl hno
    obtain ⟨z,hz,e⟩ := pin l hl hno
    exact ⟨z,hz,equal hl hz e A (ha l hl),equal hl hz e B (hb l hl)⟩

end PinnedArms

namespace ArmBuild

/-- The unrestricted uniqueness in Stars.Link would force P to have
no noncentral vertex: a first-state P link would have to be a pin
at a K leaf in the other state, contradicting that leaf's unique link. -/
theorem forced_center {J R K P L : Finset ℕ} {a b c d e f g : ℕ}
    (o : XOld J R K P) (v : XPivots J R K P a b c d e f g)
    (pre : XArms J R ∅ P L a b c d e f g) (post : XArms J R K ∅ L a b c d e f g) :
    ∀ x ∈ P, x = g := by
  intro x hx
  by_contra hn
  let S₀ := extBase J R ∅ P c d e f ∪ L
  let S₁ := extBase J R K ∅ c d e f ∪ L
  have sp : Side S₀ P L g := pre.side 7 (show P.Nonempty from ⟨x,hx⟩)
  obtain ⟨l,h⟩ := sp.connected x hx hn
  have off {p : ℕ} (hs : p ∈ S₀) (hp : p ∉ P) : bit l p = 0 := by
    rw [h.pair p hs, ite_eq_right]
    rintro (rfl | rfl)
    · exact hp v.pg
    · exact hp hx
  have ca : a ∉ P := disjoint_left.mp o.sep (by simp [v.ja])
  have cb : b ∉ P := disjoint_left.mp o.sep (by simp [v.rb])
  have cc : c ∉ P := fun hm => v.pc.2.2 (by simp [originals,hm])
  have ha := off (p := a) (by simp [S₀,extBase,originals,v.ja]) ca
  have hb := off (p := b) (by simp [S₀,extBase,originals,v.rb]) cb
  have hc := off (p := c) (by simp [S₀,extBase]) cc
  have hc' : c ∈ S₁ := by simp [S₁,extBase]
  rcases post.cover l h.aux with ⟨y,e⟩ | ⟨y,e⟩ | ⟨y,e⟩ | ⟨y,e⟩ | ⟨z,hz,pin⟩
  · have he := e.pair a (by simp [extBase,originals,v.ja])
    simp [ha] at he
  · have he := e.pair b (by simp [extBase,originals,v.rb])
    simp [hb] at he
  · have he := e.pair c hc'
    simp [hc] at he
  · exact notMem_empty y e.leaf
  · have hzc : z ≠ c := by
      intro hzc
      have he := pin c hc'
      rw [ite_eq_left hzc.symm,hc] at he
      exact zero_ne_one he
    have sk : Side S₁ (insert c K) L c :=
      post.side 2 (show (insert c K).Nonempty from ⟨c,mem_insert_self _ _⟩)
    obtain ⟨m,hm⟩ := sk.connected z hz hzc
    have hz' : z ∈ S₁ := by
      simp only [S₁,extBase,originals,mem_union,mem_insert] at hz ⊢
      grind
    have he := hm.unique l h.aux
    rw [post.neutral.symm l h.aux z hz', pin z hz', ite_eq_left rfl] at he
    have eq : l = m := by
      by_contra ne
      rw [ite_eq_right ne] at he
      exact one_ne_zero he
    subst m
    have hit := hm.pair c hc'
    simp [hc] at hit

theorem incompatible (hp : ChooseXPivots) : ¬ ChooseXArms := by
  have old : XOld {3} {5} {7} {11,13} := by
    refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, ?_, by decide⟩
    · simp only [forall_mem_union,mem_singleton,forall_eq]
      decide
    · simp only [forall_mem_insert,mem_singleton,forall_eq]
      decide
  have hk : ({7} : Finset ℕ).Nonempty := ⟨7,by decide⟩
  obtain ⟨a,b,c,d,e,f,g,v⟩ := hp old ⟨3,by decide⟩ ⟨5,by decide⟩ hk ⟨11,by decide⟩
  intro choose
  obtain ⟨L,_,_,pre,post⟩ := choose old hk v
  have h := forced_center old v pre post
  exact (by decide : (11 : ℕ) ≠ 13) ((h 11 (by decide)).trans (h 13 (by decide)).symm)

end ArmBuild

end Hqq17.Hexagon

end

-- Rational.Hexagon.Conclusion
section

/-! Recover both square classes from the block representatives. -/

namespace Hqq17.Hexagon
open Finset HqqPT HqqPT.Stars

def marked (R : Finset ℕ) (d f : ℕ) (t : F₂) : Finset ℕ :=
  insert f (insert d (if t = 0 then insert 43 R else ∅))

variable {J R K P T U L : Finset ℕ} {a b c d e f g : ℕ} {t : F₂}

private theorem mark_view (q : ℕ) :
    q ∈ marked R d f t ↔ q = f ∨ q = d ∨ t = 0 ∧ (q = 43 ∨ q ∈ R) := by
  by_cases h : t = 0 <;> simp [marked, h]

private theorem pattern (i : Fin 8) (t : F₂) (h : t = 1 → i ≠ 7) :
    extFirst t i = (if i = 0 ∨ i = 7 then 1 else 0) ∧
    extSecond t i = (if i = 5 ∨ i = 3 ∨ t = 0 ∧ (i = 6 ∨ i = 1) then 1 else 0) := by
  revert h
  revert t i
  decide

theorem XPivots.both (pv : XPivots J R K P a b c d e f g) (v : XValues J R K P)
    (m : Mode T U K P t) (hl : Disjoint (extBase J R K P c d e f) L)
    (ar : PinnedArms J R T U L a b c d e f g)
    {N j E : ℕ} (hN : N.primeFactors = extBase J R T U c d e f ∪ L)
    (hj : j.primeFactors = J ∪ U) (hE : E.primeFactors = marked R d f t) :
    Both N j E := by
  intro A B
  rw [hN]
  intro h
  -- A pin at a K leaf can coexist with its ordinary two-ended link.
  -- Remove the pins before using uniqueness of the link at that leaf.
  obtain ⟨M,sub,core,eqn,pins⟩ := ar.reduce h
  have hmain := (pv.blocks v m (hl.mono_right sub) core).contract eqn
  have haux : ∀ l ∈ L, A l = 0 ∧ B l = 0 := by
    intro l hmem
    by_cases hM : l ∈ M
    · exact pv.auxiliary v m (hl.mono_right sub) core eqn l hM
    obtain ⟨z,hz,ha,hb⟩ := pins l hmem hM
    rw [ha,hb]
    simpa [extFirst, extSecond] using hmain 2 z hz
  let G := extGroups J R T U c d e f
  have all : ∀ q ∈ extBase J R T U c d e f ∪ L,
      A q = Descent.label j q * A a ∧ B q = Descent.label E q * A a := by
    intro q hq
    simp only [Descent.label, hj, hE, mark_view, mem_union]
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨i,hi⟩ := groups_cover hq
      have mem (k : Fin 8) : q ∈ G k ↔ i = k := by
        constructor
        · intro hk
          by_contra hn
          exact disjoint_left.mp (pv.separate v m i k hn) hi hk
        · rintro rfl
          exact hi
      have h7 : t = 1 → i ≠ 7 := by
        intro ht he
        have hu : q ∈ U := (mem 7).mpr he
        rw [m.absent ht] at hu
        exact notMem_empty q hu
      have j0 : q ∈ J ↔ i = 0 := mem 0
      have r1 : q ∈ R ↔ i = 1 := mem 1
      have d3 : q = d ↔ i = 3 := mem_singleton.symm.trans (mem 3)
      have f5 : q = f ↔ i = 5 := mem_singleton.symm.trans (mem 5)
      have w6 : q = 43 ↔ i = 6 := mem_singleton.symm.trans (mem 6)
      have u7 : q ∈ U ↔ i = 7 := mem 7
      simp only [j0, u7, f5, d3, w6, r1, ← (pattern i t h7).1, ← (pattern i t h7).2]
      exact hmain i q hi
    · have hn := disjoint_right.mp (hl.mono_left m.base_sub) hq
      simp only [extBase, originals, mem_insert, mem_union, not_or] at hn
      simpa [hn] using haux q hq
  have binary : ∀ u : F₂, u = 0 ∨ u = 1 := by decide
  rcases binary (A a) with ha | ha
  · left
    simpa only [ha, mul_zero] using all
  · right
    simpa only [ha, mul_one] using all

end Hqq17.Hexagon

end

-- Rational.Hexagon.Areas
section

/-!
Take the product of the vertices in each network, just as in
HqqPairedTwists.Areas. The common factor is r(df)(ce) times the product
of all auxiliary primes. The extra coefficient and k occur on opposite
sides, so that their supports never interact in a row.
-/

namespace Hqq17.Hexagon
open Finset HqqPT HqqPT.Stars

variable {J R K P T U L : Finset ℕ} {a b c d e f g j k r β : ℕ} {t : F₂}

theorem XPivots.area (pv : XPivots J R K P a b c d e f g) (v : XValues J R K P)
    (s : Mode T U K P t) (hl : Disjoint (extBase J R K P c d e f) L)
    (pl : ∀ l ∈ L, Nat.Prime l ∧ l % 8 = 1)
    {N : ℕ} (hn : N = (∏ x ∈ J, x) * (43 * ∏ x ∈ R, x) *
      (∏ x ∈ T, x) * (∏ x ∈ U, x) * (c*d*e*f) * (∏ x ∈ L, x)) :
    Squarefree N ∧ N.primeFactors = extBase J R T U c d e f ∪ L := by
  have sub := union_subset_union (Subset.refl (J ∪ R)) s.sub
  have h43 : 43 ∉ J ∪ R ∪ T ∪ U := fun h => v.fresh (union_subset_union sub s.subU h)
  obtain ⟨hc,hd,he,hf⟩ := pv.fresh s.sub s.subU
  have eq : N = ∏ p ∈ extBase J R T U c d e f ∪ L, p := by
    rw [hn, prod_union (hl.mono_left s.base_sub), extBase, prod_insert hf, prod_insert he,
      prod_insert hd, prod_insert hc, originals, prod_insert h43, prod_union (v.sep.mono sub s.subU),
      prod_union ((disjoint_union_left.mpr ⟨v.jk, v.rk⟩).mono_right s.sub), prod_union v.jr]
    ac_rfl
  have fact : N.primeFactors = extBase J R T U c d e f ∪ L := by
    rw [eq]
    apply Nat.primeFactors_prod
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (pv.base_odd v.toXOld p (s.base_sub hp)).1
    · exact (pl p hp).1
  exact ⟨by simpa only [fact, ← eq] using Nat.squarefree_prod_primeFactors N, fact⟩

theorem Inputs.result (h : Inputs j k r β) (chooseP : ChooseXPivots) :
    Result j k r β := by
  have v := h.values
  have hj8 := h.input.j8
  have hR : (r / 43).primeFactors.Nonempty := by
    by_contra he
    have hy := v.ry
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hy
    exact zero_ne_one hy
  have hK := Nat.nonempty_primeFactors.mpr h.hk
  obtain ⟨a,b,c,d,e,f,g,pv⟩ := chooseP v.toXOld (Nat.nonempty_primeFactors.mpr (by omega))
    hR hK (Nat.nonempty_primeFactors.mpr h.hβ)
  obtain ⟨L,hl,pl,ar0,ar1⟩ := choosePinnedArms v.toXOld hK pv
  let m := r * (d*f) * (c*e) * (∏ l ∈ L, l)
  have hr : (43 * ∏ x ∈ (r / 43).primeFactors, x) = r := by
    rw [Nat.prod_primeFactors_of_squarefree (h.rsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h.fixed))]
    exact Nat.mul_div_cancel' h.fixed
  have firstMode : Mode ∅ β.primeFactors k.primeFactors β.primeFactors 0 :=
    Or.inl ⟨rfl,rfl,rfl⟩
  have secondMode : Mode k.primeFactors ∅ k.primeFactors β.primeFactors 1 :=
    Or.inr ⟨rfl,rfl,rfl⟩
  obtain ⟨sq0,supp0⟩ := pv.area v firstMode hl pl (N := j*β*m) (by
    rw [Nat.prod_primeFactors_of_squarefree h.input.jsq, hr, prod_empty,
      Nat.prod_primeFactors_of_squarefree h.bsq, mul_one]
    unfold m
    ac_rfl)
  obtain ⟨sq1,supp1⟩ := pv.area v secondMode hl pl (N := j*m*k) (by
    rw [Nat.prod_primeFactors_of_squarefree h.input.jsq, hr,
      Nat.prod_primeFactors_of_squarefree h.input.ksq, prod_empty, mul_one]
    unfold m
    ac_rfl)
  have hL8 : (∏ l ∈ L, l) % 8 = 1 := by
    change (∏ l ∈ L, l) ≡ 1 [MOD 8]
    exact Nat.ModEq.prod_one fun l hmem => (pl l hmem).2
  have hdf : (d*f) % 8 = 3 := by rw [Nat.mul_mod, pv.pd.2.1, pv.pf.2.1]
  have hce : (c*e) % 8 = 1 := by rw [Nat.mul_mod, pv.pc.2.1, pv.pe.2.1]
  have hm8 : m % 8 = 3 := by
    unfold m
    rw [Nat.mul_mod, Nat.mul_mod (r * (d*f)), Nat.mul_mod r, h.r8, hdf, hce, hL8]
  have hdF : (d*f).primeFactors = insert f ({d} : Finset ℕ) := by
    rw [Nat.primeFactors_mul pv.pd.1.ne_zero pv.pf.1.ne_zero,
      pv.pd.1.primeFactors, pv.pf.1.primeFactors, union_comm, singleton_union]
  refine ⟨m, r*(d*f), d*f, by omega, ?_, ?_, sq0, sq1, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨j*β*(c*e)*(∏ l ∈ L, l), by unfold m; ac_rfl⟩
  · exact ⟨j*r*(c*e)*(∏ l ∈ L, l)*k, by unfold m; ac_rfl⟩
  · rw [Nat.mul_mod, Nat.mul_mod j β, hj8, h.b8, hm8]
  · rw [Nat.mul_mod, Nat.mul_mod j m, hj8, hm8, h.input.k8]
  · apply pv.both v firstMode hl ar0 supp0 h.jb.primeFactors_mul
    rw [Nat.primeFactors_mul h.rsq.ne_zero (mul_ne_zero pv.pd.1.ne_zero pv.pf.1.ne_zero),
      hdF, h.split43.1, union_comm, insert_union, singleton_union]
    simp [marked]
  · apply pv.both v secondMode hl ar1 supp1 (union_empty _).symm
    simp [marked, hdF]
  · have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast h.rsq.ne_zero
    refine ⟨(d : ℚ) * f, ?_⟩
    push_cast
    field_simp

end Hqq17.Hexagon

end

-- Rational.Hexagon.Pivots
section

/-!
Four uses of the prescribed-symbol prime theorem. In each original block
one distinguished entry absorbs the parity constraint on its column.
The only mark in K used by either of the two changing columns is k₀.
-/

namespace Hqq17.Hexagon
open HqqPT HqqPT.Stars Finset

variable {J R K P S : Finset ℕ} {a b k₀ g : ℕ}

private def fill (V : Finset ℕ) (v : ℕ) (sum : F₂) (f : ℕ → F₂) (x : ℕ) :=
  if x = v then sum + ∑ y ∈ V.erase v, f y else f x

private theorem fill_total {v : ℕ} {V : Finset ℕ} {f : ℕ → F₂} {s : F₂} {q : ℕ}
    (h : v ∈ V) (hf : ∀ x ∈ V, bit x q = fill V v s f x) :
    ∑ x ∈ V, bit x q = s := by
  have he : (∑ x ∈ V.erase v, bit x q) = ∑ x ∈ V.erase v, f x := by
    apply sum_congr rfl
    intro x hx
    rw [hf x (mem_erase.mp hx).2,fill,ite_eq_right (mem_erase.mp hx).1]
  rw [← add_sum_erase V _ h, hf v h,he,fill,ite_eq_left rfl,add_assoc,cancel,add_zero]

private structure Column (J R K P : Finset ℕ) (a b k₀ g q : ℕ) (j k v : F₂)
    (fJ fR fP : ℕ → F₂) : Prop where
  jt : (∑ x ∈ J, bit x q) = j
  rt : (∑ x ∈ R, bit x q) = 0
  kt : (∑ x ∈ K, bit x q) = k
  pt : (∑ x ∈ P, bit x q) = 0
  fixed : bit 43 q = v
  jl : ∀ x ∈ J, x ≠ a → bit x q = fJ x
  rl : ∀ x ∈ R, x ≠ b → bit x q = fR x
  kl : ∀ x ∈ K, bit x q = fill K k₀ k (fun _ => 0) x
  pl : ∀ x ∈ P, x ≠ g → bit x q = fP x

private def OddSet (V : Finset ℕ) : Prop := ∀ p ∈ V, p.Prime ∧ p ≠ 2

private theorem original_odd (o : XOld J R K P) : OddSet (originals J R K P) := by
  intro p hp
  rcases mem_insert.mp hp with rfl | h
  · decide
  exact (mem_union.mp h).elim (o.odd p) (o.oddP p)

private theorem adjoin {p : ℕ} (h : OddSet S) (hp : p.Prime) (hr : p % 8 = 1 ∨ p % 8 = 3) :
    OddSet (insert p S) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | he
  · exact ⟨hp,by omega⟩
  exact h x he

private theorem column (o : XOld J R K P) (ha : a ∈ J) (hb : b ∈ R)
    (hk : k₀ ∈ K) (hg : g ∈ P) (hs : OddSet S) (hi : originals J R K P ⊆ S)
    (r : ℕ) (hr : r = 1 ∨ r = 3) (j k v : F₂) (fJ fR fP : ℕ → F₂) :
    ∃ q : ℕ, (q.Prime ∧ q % 8 = r ∧ q ∉ S) ∧
      (∀ x ∈ S, x ∉ originals J R K P → bit x q = 0) ∧ Column J R K P a b k₀ g q j k v fJ fR fP := by
  let f (x : ℕ) :=
    if x = 43 then v
    else if x ∈ J then fill J a j fJ x
    else if x ∈ R then fill R b 0 fR x
    else if x ∈ K then fill K k₀ k (fun _ => 0) x
    else if x ∈ P then fill P g 0 fP x
    else 0
  obtain ⟨q,hq,h8,hn,he⟩ := choose_prime S hs f r hr
  have hx (x : ℕ) (h : x ∈ J ∪ R ∪ K ∪ P) : bit x q = f x ∧ x ≠ 43 :=
    ⟨he x (hi (mem_insert_of_mem h)), fun h' => o.fresh (h' ▸ h)⟩
  have ej (x : ℕ) (h : x ∈ J) : bit x q = fill J a j fJ x := by
    obtain ⟨e,ne⟩ := hx x (by simp [h])
    simp [e,f,ne,h]
  have er (x : ℕ) (h : x ∈ R) : bit x q = fill R b 0 fR x := by
    obtain ⟨e,ne⟩ := hx x (by simp [h])
    simp [e,f,ne,h,disjoint_left.mp o.jr.symm h]
  have ek (x : ℕ) (h : x ∈ K) : bit x q = fill K k₀ k (fun _ => 0) x := by
    obtain ⟨e,ne⟩ := hx x (by simp [h])
    simp [e,f,ne,h,disjoint_left.mp o.jk.symm h,disjoint_left.mp o.rk.symm h]
  have ep (x : ℕ) (h : x ∈ P) : bit x q = fill P g 0 fP x := by
    obtain ⟨e,ne⟩ := hx x (by simp [h])
    have hl := disjoint_left.mp o.sep.symm h
    simp only [mem_union,not_or] at hl
    simp [e,f,ne,h,hl]
  refine ⟨q,⟨hq,h8,hn⟩,?_,fill_total ha ej,fill_total hb er,fill_total hk ek,
    fill_total hg ep,?_,?_,?_,ek,?_⟩
  · intro x h nh
    rw [he x h]
    simp only [originals,mem_insert,mem_union,not_or] at nh
    simp [f,nh]
  · rw [he 43 (hi (mem_insert_self _ _))]
    simp [f]
  · intro x hm h
    exact (ej x hm).trans (ite_eq_right h)
  · intro x hm h
    exact (er x hm).trans (ite_eq_right h)
  · intro x hm h
    exact (ep x hm).trans (ite_eq_right h)

theorem chooseXPivots : ChooseXPivots := by
  intro J R K P o hJ hR hK hP
  obtain ⟨a,ha⟩ := hJ
  obtain ⟨b,hb⟩ := hR
  obtain ⟨k₀,hk⟩ := hK
  obtain ⟨g,hg⟩ := hP
  have ho := original_odd o
  let U := originals J R K P
  obtain ⟨c,hc,_,C⟩ := column o ha hb hk hg ho (Subset.refl _)
    3 (.inr rfl) 1 0 0 (fun x => 1+bit x 2) (fun _ => 1) (fun x => 1+bit x 2)
  have hc' := adjoin ho hc.1 (.inr hc.2.1)
  have ic : U ⊆ insert c U := subset_insert c U
  obtain ⟨d,hd,hd0,D⟩ := column o ha hb hk hg hc' ic
    1 (.inl rfl) 0 1 1 (fun x => bit x 2) (fun _ => 0)
      (fun x => (∑ q ∈ insert 43 R, bit x q) + bit x 2)
  have hd' := adjoin hc' hd.1 (.inl hd.2.1)
  have id' : U ⊆ insert d (insert c U) := ic.trans (subset_insert _ _)
  obtain ⟨e,he,he0,E⟩ := column o ha hb hk hg hd' id'
    3 (.inr rfl) 1 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have he' := adjoin hd' he.1 (.inr he.2.1)
  have ie : U ⊆ insert e (insert d (insert c U)) := id'.trans (subset_insert _ _)
  obtain ⟨f,hf,hf0,F⟩ := column o ha hb hk hg he' ie
    3 (.inr rfl) 0 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have dn : d ∉ U := fun h => hd.2.2 (ic h)
  have en : e ∉ U := fun h => he.2.2 (id' h)
  refine ⟨a,b,c,d,e,f,g,ha,hb,hg,hc,hd,he,hf,C.jt,D.jt,E.jt,F.jt,C.rt,D.rt,E.rt,F.rt,
    D.kt,E.kt,F.kt,C.pt,D.pt,E.pt,F.pt,⟨C.fixed,D.fixed,E.fixed,F.fixed⟩,
    hd0 c (by simp) hc.2.2,he0 c (by simp) hc.2.2,hf0 c (by simp) hc.2.2,
    he0 d (by simp) dn,hf0 d (by simp) dn,hf0 e (by simp) en,?_,?_,?_,?_⟩
  · exact fun x h n => ⟨C.jl x h n,D.jl x h n,E.jl x h n,F.jl x h n⟩
  · exact fun x h n => ⟨C.rl x h n,D.rl x h n,E.rl x h n,F.rl x h n⟩
  · exact fun x h => (D.kl x h).trans (F.kl x h).symm
  · exact fun x h n => ⟨C.pl x h n,D.pl x h n,E.pl x h n,F.pl x h n⟩

end Hqq17.Hexagon

end

-- Rational.Hexagon
section

/-!
Two simultaneous descent networks, adapting Sun, 2612.05565v1, Appendix B.
The vertex 43 is separated from the other primes of r. The first network
uses the extra coefficient β while the second uses k in its place.
-/

namespace Hqq17
open Hexagon

theorem hexagon {j k r β : ℕ} (h : Hexagon.Inputs j k r β) : Hexagon.Result j k r β :=
  h.result chooseXPivots

end Hqq17

end
