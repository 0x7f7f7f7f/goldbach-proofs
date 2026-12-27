import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RowsOfPrimes

section
noncomputable section

/-! # Finite sieve and additive energy

To estimate equal-difference quadruples we sum products of centered local tests.
CRT makes distinct products orthogonal over complete periods. The support of a
product is truncated by its modulus, and its logarithmic moment bounds the loss.

## Periodic products on a four-dimensional integer box
-/

namespace HqqTwin.RowProof

open Finset

abbrev Vec := Fin 4 → ℕ

def box (n : ℕ) : Finset Vec := Fintype.piFinset fun _ => range n

lemma mem_box {n : ℕ} {x : Vec} : x ∈ box n ↔ ∀ i, x i < n := by
  simp only [box, Fintype.mem_piFinset, mem_range]

lemma card_box (n : ℕ) : (box n).card = n^4 := by
  simp [box, Fintype.card_piFinset]

def modulus (S : Finset ℕ) : ℕ := ∏ l ∈ S, l

def AllPrime (S : Finset ℕ) : Prop := ∀ l ∈ S, Nat.Prime l

lemma modulus_pos {S : Finset ℕ} (h : AllPrime S) : 0 < modulus S :=
  prod_pos fun l hl => (h l hl).pos

lemma modulus_inj {S T : Finset ℕ} (h : AllPrime S) (h' : AllPrime T)
    (he : modulus S = modulus T) : S = T :=
  (Nat.primeFactors_prod h).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod h'))

def Period (l : ℕ) (f : Vec → ℝ) : Prop :=
  ∀ x y : Vec, (∀ i, x i ≡ y i [MOD l]) → f x = f y

private def reduceFin {S : Finset ℕ} (h : AllPrime S)
    (v : Fin (modulus S)) (l : S) : Fin l.val :=
  ⟨v.val % l.val, Nat.mod_lt _ (h _ l.property).pos⟩

private lemma reduce_bij {S : Finset ℕ} (h : AllPrime S) :
    Function.Bijective (reduceFin h) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro v
    have hz : ∀ l : S, l ∈ univ → l.val ≠ 0 := fun l _ => (h _ l.property).ne_zero
    have hc : Set.Pairwise (↑(univ : Finset S) : Set S)
        (fun i j : S => Nat.Coprime i.val j.val) := by
      intro i _ j _ hij
      exact (Nat.coprime_primes (h _ i.property) (h _ j.property)).mpr
        (fun he => hij (Subtype.ext he))
    let a := fun l : S => (v l).val
    let n := Nat.chineseRemainderOfFinset a Subtype.val univ hz hc
    have hn : n.val < modulus S := by
      have ht := Nat.chineseRemainderOfFinset_lt_prod a Subtype.val hz hc
      rw [show (∏ l : S, l.val) = modulus S from prod_coe_sort S (fun i => i)] at ht
      exact ht
    refine ⟨⟨n.val, hn⟩, ?_⟩
    funext l
    apply Fin.ext
    change n.val % l.val = (v l).val
    exact Eq.trans (n.property l (mem_univ _)) (Nat.mod_eq_of_lt (v l).isLt)
  · rw [Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (prod_coe_sort S (fun i => i)).symm

private def cubeEquiv (n : ℕ) : (Fin 4 → Fin n) ≃ ↥(box n) where
  toFun x := ⟨fun i => (x i).val, mem_box.mpr fun i => (x i).isLt⟩
  invFun x i := ⟨x.val i, mem_box.mp x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma box_sum (n : ℕ) (f : Vec → ℝ) :
    ∑ x ∈ box n, f x = ∑ x : Fin 4 → Fin n, f (fun i => (x i).val) := by
  rw [← sum_attach]
  exact (Fintype.sum_equiv (cubeEquiv n) _ _ (fun _ => rfl)).symm

/-- CRT for arbitrary products of local factors. -/
lemma crt_sum {S : Finset ℕ} (h : AllPrime S) (f : ℕ → Vec → ℝ)
    (hf : ∀ l ∈ S, Period l (f l)) :
    ∑ x ∈ box (modulus S), ∏ l ∈ S, f l x = ∏ l ∈ S, ∑ x ∈ box l, f l x := by
  let e : (Fin 4 → Fin (modulus S)) ≃ (∀ l : S, Fin 4 → Fin l.val) :=
    (Equiv.piCongrRight (fun _ : Fin 4 => Equiv.ofBijective (reduceFin h) (reduce_bij h))).trans
      (Equiv.piComm (fun (_ : Fin 4) (l : S) => Fin l.val))
  let g := fun (l : S) (x : Fin 4 → Fin l.val) => f l.val (fun i => (x i).val)
  have hr : (∏ l ∈ S, ∑ x ∈ box l, f l x) = ∏ l : S, ∑ x, g l x := by
    rw [← prod_coe_sort S (fun l => ∑ x ∈ box l, f l x)]
    exact prod_congr rfl (fun l _ => box_sum _ _)
  rw [hr, Fintype.prod_sum, box_sum]
  apply Fintype.sum_equiv e
  intro x
  rw [← prod_coe_sort S (fun l => f l (fun i => (x i).val))]
  apply prod_congr rfl
  intro l _
  apply hf _ l.property
  intro i
  change (x i).val % l.val = ((x i).val % l.val) % l.val
  rw [Nat.mod_mod]

private def blocks (m d : ℕ) :
    ((Fin 4 → Fin m) × (Fin 4 → Fin d)) ≃ (Fin 4 → Fin (m*d)) :=
  (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => Fin m) (fun _ => Fin d)).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv)

lemma tiled_sum (m d : ℕ) (f : Vec → ℝ) (hf : Period d f) :
    ∑ x ∈ box (m*d), f x = (m : ℝ)^4 * ∑ x ∈ box d, f x := by
  rw [box_sum, box_sum]
  have he : (∑ x : (Fin 4 → Fin m) × (Fin 4 → Fin d), f (fun i => (x.2 i).val)) =
      ∑ x : Fin 4 → Fin (m*d), f (fun i => (x i).val) := by
    apply Fintype.sum_equiv (blocks m d)
    intro x
    apply hf
    intro i
    change (x.2 i).val ≡ (x.2 i).val + d * (x.1 i).val [MOD d]
    simp [Nat.ModEq]
  rw [← he, Fintype.sum_prod_type]
  simp [nsmul_eq_mul]

lemma box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n :=
  fun _ hx => mem_box.mpr fun i => lt_of_lt_of_le (mem_box.mp hx i) h

/-- For nonnegative mean the incomplete boundary only costs its volume. -/
lemma periodic_upper (n d : ℕ) (hd : 0 < d) (f : Vec → ℝ) (hf : Period d f)
    (hb : ∀ x, f x ≤ 1) (u : ℝ) (hu : 0 ≤ u)
    (he : ∑ x ∈ box d, f x = (d : ℝ)^4 * u) :
    ∑ x ∈ box n, f x ≤ (n : ℝ)^4 * u + 4*(n : ℝ)^3*d := by
  let m := n/d
  have hmn : m*d ≤ n := Nat.div_mul_le_self n d
  have hlt : n < m*d + d := by
    have h := Nat.mod_lt n hd
    have heq := Nat.mod_add_div n d
    unfold m
    rw [Nat.mul_comm (n/d) d]
    omega
  rw [← sum_sdiff (box_mono hmn), tiled_sum m d f hf, he, ← mul_assoc, ← mul_pow]
  have hsub : (∑ x ∈ box n \ box (m*d), f x) ≤ ((n : ℝ)^4 - ((m : ℝ)*d)^4) := by
    calc
      _ ≤ ∑ _x ∈ box n \ box (m*d), (1 : ℝ) := sum_le_sum (fun x _ => hb x)
      _ = _ := by
        have hcard := card_le_card (box_mono hmn)
        rw [card_box, card_box] at hcard
        rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (box_mono hmn),
          card_box, card_box, Nat.cast_sub hcard]
        push_cast
        rfl
  have hle : (m : ℝ)*d ≤ n := by exact_mod_cast hmn
  have hl : (n : ℝ) - m*d ≤ d := by
    rw [sub_le_iff_le_add']
    exact_mod_cast hlt.le
  have hbound : (n : ℝ)^4 - ((m : ℝ)*d)^4 ≤ 4*(n : ℝ)^3*d := by
    set y := (m : ℝ)*d
    have hy : 0 ≤ y := by unfold y; positivity
    have hsum : (n : ℝ)^3 + (n : ℝ)^2*y + n*y^2 + y^3 ≤ 4*(n : ℝ)^3 := by
      linarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg (n : ℝ)),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hle 2) (Nat.cast_nonneg (α := ℝ) n),
        pow_le_pow_left₀ hy hle 3]
    calc
      _ = ((n : ℝ)-y)*((n : ℝ)^3 + (n : ℝ)^2*y + n*y^2 + y^3) := by ring
      _ ≤ (d : ℝ) * (4*(n : ℝ)^3) := mul_le_mul hl hsum (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  exact (add_le_add (hsub.trans hbound)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 4) hu)).trans_eq
      (add_comm _ _)

end HqqTwin.RowProof


/-! Orthogonality in a complete period -/

namespace HqqTwin.RowProof

open Finset

/-- Each local test is centered and has the indicated second moment. -/
structure LocalSystem (P : Finset ℕ) (f : ℕ → Vec → ℝ) (h : ℕ → ℝ) : Prop where
  primes : AllPrime P
  period : ∀ l ∈ P, Period l (f l)
  norm : ∀ l ∈ P, ∀ x, |f l x| ≤ 1
  nonneg : ∀ l ∈ P, 0 ≤ h l
  centered : ∀ l ∈ P, ∑ x ∈ box l, f l x = 0
  square : ∀ l ∈ P, ∑ x ∈ box l, (f l x)^2 = (l : ℝ)^4 * h l

def level (P : Finset ℕ) (Z : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun S => modulus S ≤ Z)

lemma mem_level {P S : Finset ℕ} {Z : ℕ} : S ∈ level P Z ↔ S ⊆ P ∧ modulus S ≤ Z := by
  simp only [level, mem_filter, mem_powerset]

def mass (P : Finset ℕ) (h : ℕ → ℝ) (Z : ℕ) :=
  ∑ S ∈ level P Z, ∏ l ∈ S, h l

def term (f : ℕ → Vec → ℝ) (S : Finset ℕ) (x : Vec) := ∏ l ∈ S, f l x

variable {P S T : Finset ℕ} {f : ℕ → Vec → ℝ} {h : ℕ → ℝ} {Z : ℕ}

lemma card_level_le (hp : AllPrime P) (Z : ℕ) : (level P Z).card ≤ Z := by
  have hc : (level P Z).card ≤ (Ioc 0 Z).card := by
    apply card_le_card_of_injOn modulus
    · intro S hS
      obtain ⟨hs,hm⟩ := mem_level.mp hS
      exact mem_Ioc.mpr ⟨modulus_pos (fun l hl => hp l (hs hl)),hm⟩
    · intro S hS T hT he
      exact modulus_inj (fun l hl => hp l ((mem_level.mp hS).1 hl))
        (fun l hl => hp l ((mem_level.mp hT).1 hl)) he
  simpa using hc

private lemma term_period (sys : LocalSystem P f h) (hs : S ⊆ P) {d : ℕ}
    (hd : ∀ l ∈ S, l ∣ d) : Period d (term f S) := by
  intro x y he
  exact prod_congr rfl fun l hl =>
    sys.period l (hs hl) x y (fun i => (he i).of_dvd (hd l hl))

private lemma term_norm (sys : LocalSystem P f h) (hs : S ⊆ P) (x : Vec) :
    |term f S x| ≤ 1 := by
  rw [term, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun l hl => sys.norm l (hs hl) x)

private lemma prod_ind (f : ℕ → Vec → ℝ) (S U : Finset ℕ) (hs : S ⊆ U) (x : Vec) :
    (∏ l ∈ U, if l ∈ S then f l x else 1) = term f S x := by
  rw [← prod_filter]
  have he : U.filter (fun l => l ∈ S) = S := by
    ext l
    rw [mem_filter]
    exact ⟨fun h => h.2, fun hl => ⟨hs hl,hl⟩⟩
  rw [he, term]

private lemma orthogonal0 (sys : LocalSystem P f h) (hs : S ⊆ P) (ht : T ⊆ P)
    (hne : ¬ S ⊆ T) :
    ∑ x ∈ box (modulus (S ∪ T)), term f S x * term f T x = 0 := by
  obtain ⟨l,hl,hlt⟩ := not_subset.mp hne
  let g := fun i x => (if i ∈ S then f i x else 1) * (if i ∈ T then f i x else 1)
  have hh : S ∪ T ⊆ P := union_subset hs ht
  have hg : ∀ i ∈ S ∪ T, Period i (g i) := by
    intro i hi x y he
    unfold g
    rw [sys.period i (hh hi) x y he]
  have he (x : Vec) : term f S x * term f T x = ∏ i ∈ S ∪ T, g i x := by
    unfold g
    rw [prod_mul_distrib, prod_ind f S _ subset_union_left, prod_ind f T _ subset_union_right]
  simp_rw [he]
  rw [crt_sum (fun i hi => sys.primes i (hh hi)) g hg]
  apply prod_eq_zero (mem_union_left T hl)
  simpa only [g, ite_eq_left hl, ite_eq_right hlt, mul_one] using sys.centered l (hs hl)

private lemma orthogonal (sys : LocalSystem P f h) (hs : S ⊆ P) (ht : T ⊆ P) :
    (∑ x ∈ box (modulus (S ∪ T)), term f S x * term f T x) =
      (modulus (S ∪ T) : ℝ)^4 * (if S = T then ∏ l ∈ S, h l else 0) := by
  split_ifs with he
  · subst T
    rw [union_idempotent]
    have hh : AllPrime S := fun l hl => sys.primes l (hs hl)
    have hg : ∀ l ∈ S, Period l (fun x => (f l x)^2) :=
      fun l hl x y heq => congrArg (fun z : ℝ => z^2) (sys.period l (hs hl) x y heq)
    simp only [term, ← sq, ← prod_pow]
    rw [crt_sum hh (fun l x => (f l x)^2) hg]
    calc
      _ = ∏ l ∈ S, (l : ℝ)^4 * h l :=
        prod_congr rfl fun l hl => sys.square l (hs hl)
      _ = _ := by rw [prod_mul_distrib, prod_pow, modulus, Nat.cast_prod]
  · rw [mul_zero]
    by_cases hst : S ⊆ T
    · have hts : ¬ T ⊆ S := fun h' => he (Subset.antisymm hst h')
      rw [union_comm]
      simpa only [mul_comm] using orthogonal0 sys ht hs hts
    · exact orthogonal0 sys hs ht hst

private lemma cross_upper (sys : LocalSystem P f h) (hS : S ∈ level P Z)
    (hT : T ∈ level P Z) (n : ℕ) :
    (∑ x ∈ box n, term f S x * term f T x) ≤
    (n : ℝ)^4 * (if S = T then ∏ l ∈ S, h l else 0) + 4*(n : ℝ)^3*(Z : ℝ)^2 := by
  obtain ⟨hs,hzs⟩ := mem_level.mp hS
  obtain ⟨ht,hzt⟩ := mem_level.mp hT
  have hu : AllPrime (S ∪ T) := fun l hl => sys.primes l (union_subset hs ht hl)
  have hd : modulus (S ∪ T) ≤ Z^2 := by
    have hi : AllPrime (S ∩ T) := fun l hl => sys.primes l (hs (mem_inter.mp hl).1)
    calc
      _ ≤ modulus (S ∪ T) * modulus (S ∩ T) := Nat.le_mul_of_pos_right _ (modulus_pos hi)
      _ = modulus S * modulus T := prod_union_inter
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul hzs hzt
  refine (periodic_upper n _ (modulus_pos hu) (fun x => term f S x * term f T x)
    ?_ ?_ _ ?_ (orthogonal sys hs ht)).trans ?_
  · intro x y he
    change term f S x * term f T x = term f S y * term f T y
    rw [term_period sys hs (fun l hl => dvd_prod_of_mem (fun j => j) (mem_union_left T hl)) x y he,
        term_period sys ht (fun l hl => dvd_prod_of_mem (fun j => j) (mem_union_right S hl)) x y he]
  · intro x
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (term_norm sys hs x)).trans (term_norm sys ht x)
  · split
    · exact prod_nonneg fun l hl => sys.nonneg l (hs hl)
    · exact le_rfl
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity))

/-- Squaring the truncated orthogonal sum costs only one main term per subset. -/
theorem orthogonal_upper (sys : LocalSystem P f h) (n Z : ℕ) (A : Finset Vec)
    (hA : A ⊆ box n) (hgood : ∀ x ∈ A, ∀ l ∈ P, f l x = h l) :
    (A.card : ℝ) * (mass P h Z)^2 ≤
      (n : ℝ)^4 * mass P h Z + 4*(n : ℝ)^3*(Z : ℝ)^4 := by
  let W := fun x => ∑ S ∈ level P Z, term f S x
  have hw (x) (hx : x ∈ A) : W x = mass P h Z :=
    sum_congr rfl fun S hs => prod_congr rfl fun l hl => hgood _ hx l ((mem_level.mp hs).1 hl)
  have hcard : ((level P Z).card : ℝ) ≤ Z := by exact_mod_cast card_level_le sys.primes Z
  calc
    _ = ∑ x ∈ A, (W x)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => by rw [hw x hx]
    _ ≤ ∑ x ∈ box n, (W x)^2 := sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
    _ = ∑ S ∈ level P Z, ∑ T ∈ level P Z, ∑ x ∈ box n, term f S x * term f T x := by
      simp only [W, sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun T _ => sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ S ∈ level P Z, ∑ T ∈ level P Z,
        ((n : ℝ)^4 * (if S = T then ∏ l ∈ S, h l else 0) + 4*(n : ℝ)^3*(Z : ℝ)^2) :=
      sum_le_sum fun _ hs => sum_le_sum fun _ ht => cross_upper sys hs ht n
    _ = (n : ℝ)^4 * mass P h Z + 4*(n : ℝ)^3*(Z : ℝ)^2*((level P Z).card : ℝ)^2 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mass]
      have he : (∑ S ∈ level P Z, ∑ T ∈ level P Z, if S = T then ∏ l ∈ S, h l else 0) =
          ∑ S ∈ level P Z, ∏ l ∈ S, h l := by
        apply sum_congr rfl
        intro S hs
        simp [hs]
      rw [he]
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard 2)
        (by positivity : 0 ≤ 4*(n : ℝ)^3*(Z : ℝ)^2)
      exact hh.trans_eq (by ring)

end HqqTwin.RowProof


/-! The logarithmic cost of truncation -/

namespace HqqTwin.RowProof

open Finset Real

variable {P : Finset ℕ} {h : ℕ → ℝ} {Y : ℕ}

private lemma twice_factorial (l : ℕ) (hl : Nat.Prime l) (hy : l ≤ Y) :
    (Y : ℝ) / l ≤ 2 * ((Nat.factorial Y).factorization l : ℝ) := by
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl.pos
  have hq : Y / l ≤ (Nat.factorial Y).factorization l := by
    rw [Nat.factorization_factorial hl (show Nat.log l Y < Nat.log l Y + 2 by omega)]
    have hi : 1 ∈ Ico 1 (Nat.log l Y + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa only [pow_one] using
      (single_le_sum (f := fun i => Y / l ^ i) (fun _ _ => Nat.zero_le _) hi)
  rw [div_le_iff₀ hp]
  have hpos := Nat.div_pos hy hl.pos
  have hlt := Nat.mod_lt Y hl.pos
  have hmul := Nat.mul_le_mul_right l (show 1 ≤ Y / l by omega)
  rw [one_mul] at hmul
  have he := Nat.mod_add_div Y l
  rw [mul_comm l] at he
  have ht := Nat.mul_le_mul_right l hq
  exact_mod_cast (show Y ≤ 2 * (Nat.factorial Y).factorization l * l by
    rw [mul_assoc]; omega)

lemma prime_log_upper (hp : AllPrime P) (hb : ∀ l ∈ P, l ≤ Y) (hy : 0 < Y) :
    ∑ l ∈ P, log (l : ℝ) / l ≤ 2 * log (Y : ℝ) := by
  let F := Nat.factorial Y
  have hsub : P ⊆ F.primeFactors := fun l hl =>
    Nat.mem_primeFactors.mpr ⟨hp l hl, Nat.dvd_factorial (hp l hl).pos (hb l hl),
      Nat.factorial_ne_zero _⟩
  have hsum : ∑ l ∈ F.primeFactors, (F.factorization l : ℝ) * log (l : ℝ) = log (F : ℝ) := by
    rw [log_nat_eq_sum_factorization F, Finsupp.sum, Nat.support_factorization]
  apply le_of_mul_le_mul_left _ (show 0 < (Y : ℝ) by positivity)
  calc
    _ = ∑ l ∈ P, ((Y : ℝ) / l) * log (l : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ l ∈ P, 2 * ((F.factorization l : ℝ) * log (l : ℝ)) := by
      refine sum_le_sum fun l hl => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (twice_factorial l (hp l hl) (hb l hl))
        (log_nonneg (by exact_mod_cast (hp l hl).one_lt.le))
    _ ≤ ∑ l ∈ F.primeFactors, 2 * ((F.factorization l : ℝ) * log (l : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
      have hl' := (Nat.mem_primeFactors.mp hl).1
      have : 0 ≤ log (l : ℝ) := log_nonneg (by exact_mod_cast hl'.one_lt.le)
      positivity
    _ = 2 * log (F : ℝ) := by rw [← mul_sum, hsum]
    _ ≤ 2 * log ((Y : ℝ)^Y) := by
      have : 0 < F := Nat.factorial_pos _
      exact mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow Y)) (by norm_num)
    _ = _ := by rw [log_pow]; ring

def full (P : Finset ℕ) (h : ℕ → ℝ) := ∏ l ∈ P, (1 + h l)

lemma full_ge_one (hh : ∀ l ∈ P, 0 ≤ h l) : 1 ≤ full P h :=
  one_le_prod₀ fun l hl => le_add_of_nonneg_right (hh l hl)

private lemma log_moment (hp : AllPrime P) (hh : ∀ l ∈ P, 0 ≤ h l) :
    (∑ S ∈ P.powerset, (∏ l ∈ S, h l) * log (modulus S : ℝ)) ≤
    full P h * ∑ l ∈ P, h l * log (l : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert a P ha ih =>
    have hp' : AllPrime P := fun l hl => hp l (mem_insert_of_mem hl)
    have hh' : ∀ l ∈ P, 0 ≤ h l := fun l hl => hh l (mem_insert_of_mem hl)
    have hap := (hp a (mem_insert_self a P)).pos
    have han := hh a (mem_insert_self a P)
    have hlog : 0 ≤ log (a : ℝ) := log_nonneg (by exact_mod_cast hap)
    have hF : 0 ≤ full P h := le_trans zero_le_one (full_ge_one hh')
    let L := ∑ S ∈ P.powerset, (∏ l ∈ S, h l) * log (modulus S : ℝ)
    have he : (∑ S ∈ P.powerset, (∏ l ∈ insert a S, h l) * log (modulus (insert a S) : ℝ)) =
        h a * log (a : ℝ) * full P h + h a * L := by
      unfold L full
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hs := mem_powerset.mp hS
      have haS := notMem_mono hs ha
      have hpos := modulus_pos (S := S) (fun l hl => hp' l (hs hl))
      have hm : modulus (insert a S) = a * modulus S := prod_insert haS
      rw [prod_insert haS, hm, Nat.cast_mul, log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert ha, he, sum_insert ha,
      show full (insert a P) h = (1+h a) * full P h from prod_insert ha]
    change L + _ ≤ _
    have hi := mul_le_mul_of_nonneg_left (ih hp' hh') (show 0 ≤ 1+h a by positivity)
    have hu : 0 ≤ (h a)^2 * full P h * log (a : ℝ) := by positivity
    unfold L
    linarith only [hi, hu]

lemma mass_lower (hp : AllPrime P) (hb : ∀ l ∈ P, l ≤ Y) (hy : 1 < Y)
    (hh : ∀ l ∈ P, 0 ≤ h l) (hu : ∀ l ∈ P, h l ≤ 16 / l) :
    full P h ≤ 2 * mass P h (Y^64) := by
  have hs : ∑ l ∈ P, h l * log (l : ℝ) ≤ 32 * log (Y : ℝ) := by
    calc
      _ ≤ ∑ l ∈ P, 16 * (log (l : ℝ) / l) := by
        refine sum_le_sum fun l hl => ?_
        exact (mul_le_mul_of_nonneg_right (hu l hl)
          (log_nonneg (by exact_mod_cast (hp l hl).one_lt.le) : 0 ≤ log (l : ℝ))).trans_eq
            (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [prime_log_upper hp hb (by omega : 0 < Y)]
  have hf : 0 ≤ full P h := le_trans zero_le_one (full_ge_one hh)
  have hm := (log_moment hp hh).trans (mul_le_mul_of_nonneg_left hs hf)
  have hcut : full P h * log ((Y : ℝ)^64) ≤
      mass P h (Y^64) * log ((Y : ℝ)^64) +
        ∑ S ∈ P.powerset, (∏ l ∈ S, h l) * log (modulus S : ℝ) := by
    unfold full mass level
    rw [prod_one_add, sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    have hs' := mem_powerset.mp hS
    have hw : 0 ≤ ∏ l ∈ S, h l := prod_nonneg fun l hl => hh l (hs' hl)
    have hd := modulus_pos (S := S) (fun l hl => hp l (hs' hl))
    split
    · exact le_add_of_nonneg_right (mul_nonneg hw (log_nonneg (by exact_mod_cast hd)))
    · rename_i hbig
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) (by exact_mod_cast (not_le.mp hbig).le)) hw
  rw [log_pow] at hcut
  norm_num only [Nat.cast_ofNat] at hcut
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hy) : 0 < log (Y : ℝ))
  linarith only [hcut, hm]

end HqqTwin.RowProof


/-! The shear (t,u,v) ↦ (t,2t+u,4t+v) separates all eight slopes. -/

namespace HqqTwin.RowProof

open Finset

variable {l : ℕ}

private def code : Fin 8 → ℕ := ![6,4,7,3,9,1,10,0]

private def rate (l : ℕ) (i : Fin 8) : ZMod l := (code i : ZMod l) - 5

private lemma rate_inj (hl : 10 < l) : Function.Injective (rate l) := by
  have hb : ∀ i, code i ≤ 10 := by decide
  have hinj : ∀ i j, code i = code j → i = j := by decide
  intro i j he
  have heq : (code i : ZMod l) = (code j : ZMod l) := sub_left_inj.mp he
  have he' := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ((hb i).trans_lt hl), ZMod.val_natCast_of_lt ((hb j).trans_lt hl)]
    at he'
  exact hinj i j he'

private def shift (i : Fin 8) (u v : ZMod l) : ZMod l :=
  ![0,0,u,-u,v,-v,u+v,-(u+v)] i

private def form (i : Fin 8) (t u v : ZMod l) : ZMod l :=
  rate l i * t + shift i u v

private abbrev Source (l : ℕ) := Fin 8 × ZMod l × ZMod l × ZMod l

private def point (c : ZMod l) (w : Source l) : Vec :=
  let (i,t,u,v) := w
  ![(c * form i t u v).val, t.val, (2*t+u).val, (4*t+v).val]

def bad (c : ZMod l) : Finset Vec :=
  if h : l = 0 then ∅ else
    letI : NeZero l := ⟨h⟩
    univ.image (point c)

private lemma bad_eq [NeZero l] (c : ZMod l) : bad c = univ.image (point c) := by
  simp only [bad, dite_eq_right (NeZero.ne l)]

lemma bad_subset [NeZero l] (c : ZMod l) : bad c ⊆ box l := by
  rw [bad_eq]
  intro x hx
  obtain ⟨⟨i,t,u,v⟩,_,rfl⟩ := mem_image.mp hx
  apply mem_box.mpr
  intro j
  fin_cases j <;> exact ZMod.val_lt _

private def collision [Fact l.Prime] (w : Fin 8 × Fin 8 × ZMod l × ZMod l) : Source l :=
  let (i,j,u,v) := w
  (i,(shift j u v - shift i u v) / (rate l i - rate l j),u,v)

private lemma almost_inj [Fact l.Prime] (hl : 10 < l) {c : ZMod l} (hc : c ≠ 0) :
    Set.InjOn (point c) (↑((univ : Finset (Source l)) \ univ.image collision)) := by
  rintro ⟨i,t,u,v⟩ hi ⟨j,t',u',v'⟩ _ he
  have ht : t = t' := ZMod.val_injective l (congrFun he 1)
  subst t'
  have hu : 2*t + u = 2*t + u' := ZMod.val_injective l (congrFun he 2)
  have hv : 4*t + v = 4*t + v' := ZMod.val_injective l (congrFun he 3)
  obtain rfl := add_left_cancel hu
  obtain rfl := add_left_cancel hv
  have hform : c * form i t u v = c * form j t u v := ZMod.val_injective l (congrFun he 0)
  have hf := mul_left_cancel₀ hc hform
  by_cases hij : i = j
  · rw [hij]
  exfalso
  refine (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j,u,v),mem_univ _,?_⟩)
  have hne := sub_ne_zero.mpr ((rate_inj hl).ne hij)
  have ht' : (shift j u v - shift i u v) / (rate l i - rate l j) = t := by
    rw [div_eq_iff hne]
    unfold form at hf
    linear_combination -hf
  simp only [collision, ht']

theorem bad_card [Fact l.Prime] (hl : 10 < l) {c : ZMod l} (hc : c ≠ 0) :
    (bad c).card ≤ 8 * l^3 ∧ 8 * l^3 ≤ (bad c).card + 64 * l^2 := by
  have he : (univ : Finset (Source l)).card = 8 * l^3 := by
    simp only [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  have he' : (univ : Finset (Fin 8 × Fin 8 × ZMod l × ZMod l)).card = 64 * l^2 := by
    simp only [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  rw [← he, ← he', bad_eq]
  refine ⟨card_image_le, (card_le_card_sdiff_add_card (t := univ.image (collision (l := l)))).trans
    (Nat.add_le_add ?_ card_image_le)⟩
  exact card_le_card_of_injOn (point c) (fun w _ => mem_image_of_mem _ (mem_univ w))
    (almost_inj hl hc)

def residue (l : ℕ) (x : Vec) : Vec := fun i => x i % l

lemma residue_eq {x : Vec} (hx : x ∈ box l) : residue l x = x :=
  funext fun i => Nat.mod_eq_of_lt (mem_box.mp hx i)

private lemma form_sq (i : Fin 8) (t u v : ZMod l) :
    (form i t u v)^2 = t^2 ∨ (form i t u v)^2 = (2*t+u)^2 ∨
    (form i t u v)^2 = (4*t+v)^2 ∨ (form i t u v)^2 = ((2*t+u)+(4*t+v)-t)^2 := by
  fin_cases i
  · left; simp [form, rate, code, shift]; ring
  · left; simp [form, rate, code, shift]; ring
  · right; left; simp [form, rate, code, shift]; ring
  · right; left; simp [form, rate, code, shift]; ring
  · right; right; left; simp [form, rate, code, shift]; ring
  · right; right; left; simp [form, rate, code, shift]; ring
  · right; right; right; simp [form, rate, code, shift]; ring
  · right; right; right; simp [form, rate, code, shift]; ring

theorem outside_bad [NeZero l] {c : ZMod l} {p : ℕ} (hc : c^2 = -(p : ZMod l))
    (x : Vec)
    (h1 : (x 0 : ZMod l)^2 + p * (x 1 : ZMod l)^2 ≠ 0)
    (h2 : (x 0 : ZMod l)^2 + p * (x 2 : ZMod l)^2 ≠ 0)
    (h3 : (x 0 : ZMod l)^2 + p * (x 3 : ZMod l)^2 ≠ 0)
    (h4 : (x 0 : ZMod l)^2 + p * ((x 2 : ZMod l) + x 3 - x 1)^2 ≠ 0) :
    residue l x ∉ bad c := by
  rw [bad_eq]
  intro hx
  obtain ⟨⟨i,t,u,v⟩,_,he⟩ := mem_image.mp hx
  have ht (j : Fin 4) : (x j : ZMod l) = ((point c (i,t,u,v) j : ℕ) : ZMod l) := by
    rw [he, residue, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
  have ha : (x 0 : ZMod l) = c * form i t u v := (ht 0).trans (ZMod.natCast_zmod_val _)
  have hb : (x 1 : ZMod l) = t := (ht 1).trans (ZMod.natCast_zmod_val _)
  have hd : (x 2 : ZMod l) = 2*t+u := (ht 2).trans (ZMod.natCast_zmod_val _)
  have he' : (x 3 : ZMod l) = 4*t+v := (ht 3).trans (ZMod.natCast_zmod_val _)
  rw [ha, mul_pow, hc] at h1 h2 h3 h4
  rcases form_sq i t u v with h|h|h|h
  · exact h1 (by rw [hb,h]; ring)
  · exact h2 (by rw [hd,h]; ring)
  · exact h3 (by rw [he',h]; ring)
  · exact h4 (by rw [hb,hd,he',h]; ring)

end HqqTwin.RowProof


/-! Sifting primes -/

namespace HqqTwin.RowProof

open Finset

open scoped Classical in
def pool (p Y : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter fun l => l.Prime ∧ 2*p < l ∧ IsSquare (-(p : ZMod l))

def root (p l : ℕ) : ZMod l := Classical.epsilon fun c : ZMod l => c^2 = -(p : ZMod l)

variable {p Y l : ℕ}

lemma mem_pool : l ∈ pool p Y ↔ 1 ≤ l ∧ l ≤ Y ∧ l.Prime ∧ 2*p < l ∧
    IsSquare (-(p : ZMod l)) := by
  simp only [pool, mem_filter, mem_Icc, and_assoc]

lemma pool_prime (hl : l ∈ pool p Y) : l.Prime := (mem_pool.mp hl).2.2.1

lemma pool_large (hl : l ∈ pool p Y) : 2*p < l := (mem_pool.mp hl).2.2.2.1

lemma root_sq (hl : l ∈ pool p Y) : (root p l)^2 = -(p : ZMod l) := by
  obtain ⟨c,hc⟩ := (mem_pool.mp hl).2.2.2.2
  exact Classical.epsilon_spec (p := fun c : ZMod l => c^2 = -(p : ZMod l))
    ⟨c, (sq c).trans hc.symm⟩

lemma cast_ne_zero {a : ℕ} (ha : 0 < a) (hal : a < l) : (a : ZMod l) ≠ 0 := by
  intro he
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hal, ZMod.val_zero] at h
  omega

lemma root_ne_zero (hp : 0 < p) (hl : l ∈ pool p Y) : root p l ≠ 0 := by
  have hb := pool_large hl
  have hn : (p : ZMod l) ≠ 0 := cast_ne_zero hp (by omega)
  intro he
  simpa [he, hn] using root_sq hl

end HqqTwin.RowProof

/-! The local weights and their moments -/

namespace HqqTwin.RowProof
open Finset

def removed (p l : ℕ) : ℝ := (bad (root p l)).card

def odds (p l : ℕ) : ℝ := removed p l / ((l : ℝ)^4 - removed p l)

def test (p l : ℕ) (x : Vec) : ℝ :=
  if residue l x ∈ bad (root p l) then -1 else odds p l

variable {p l Y : ℕ}

lemma removed_nonneg (p l : ℕ) : 0 ≤ removed p l := Nat.cast_nonneg _

lemma removed_bounds (hp : 25 < p) (hl : l ∈ pool p Y) :
    removed p l ≤ 8 * (l : ℝ)^3 ∧ 8 * (l : ℝ)^3 ≤ removed p l + 64 * (l : ℝ)^2 := by
  let : Fact l.Prime := ⟨pool_prime hl⟩
  have hb := pool_large hl
  unfold removed
  exact_mod_cast bad_card (by omega : 10 < l) (root_ne_zero (by omega) hl)

lemma denom_pos (hp : 25 < p) (hl : l ∈ pool p Y) :
    0 < (l : ℝ)^4 - removed p l := by
  have hb := pool_large hl
  have ht : (8 : ℝ) < l := by exact_mod_cast (by omega : 8 < l)
  have ht' : 0 < (l : ℝ) := by linarith
  apply sub_pos.mpr
  apply (removed_bounds hp hl).1.trans_lt
  simpa only [pow_succ (l : ℝ) 3, mul_comm] using
    mul_lt_mul_of_pos_right ht (show 0 < (l : ℝ)^3 by positivity)

lemma odds_nonneg (hp : 25 < p) (hl : l ∈ pool p Y) : 0 ≤ odds p l :=
  div_nonneg (removed_nonneg p l) (denom_pos hp hl).le

lemma odds_upper (hp : 25 < p) (hl : l ∈ pool p Y) : odds p l ≤ 16 / (l : ℝ) := by
  have hb := pool_large hl
  have ht : (16 : ℝ) ≤ l := by exact_mod_cast (by omega : 16 ≤ l)
  have ht' : 0 < (l : ℝ) := by linarith
  rw [odds, div_le_div_iff₀ (denom_pos hp hl) ht']
  have h := (removed_bounds hp hl).1
  linarith only [h, mul_le_mul_of_nonneg_right h ht'.le,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (l : ℝ)^3 by positivity)]

lemma odds_lower (hp : 25 < p) (hl : l ∈ pool p Y) :
    8 / (l : ℝ) ≤ odds p l + 64 / (l : ℝ)^2 := by
  have ht : 0 < (l : ℝ) := by exact_mod_cast (pool_prime hl).pos
  have h : removed p l / (l : ℝ)^4 ≤ odds p l :=
    div_le_div_of_nonneg_left (removed_nonneg _ _) (denom_pos hp hl)
      (sub_le_self _ (removed_nonneg _ _))
  apply le_trans _ (add_le_add h (le_refl _))
  field_simp
  linarith only [(removed_bounds hp hl).2]

private lemma centered_test (hp : 25 < p) (hl : l ∈ pool p Y) :
    ∑ x ∈ box l, test p l x = 0 := by
  let : Fact l.Prime := ⟨pool_prime hl⟩
  have he : (∑ x ∈ box l, test p l x) =
      ∑ x ∈ box l, (odds p l - if x ∈ bad (root p l) then 1 + odds p l else 0) := by
    refine sum_congr rfl fun x hx => ?_
    rw [test, residue_eq hx]
    split <;> ring
  have hf : (box l).filter (fun x => x ∈ bad (root p l)) = bad (root p l) := by
    ext x
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨bad_subset _ h,h⟩⟩
  rw [he, sum_sub_distrib, ← sum_filter, hf, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_box, Nat.cast_pow]
  change (l : ℝ)^4 * odds p l - removed p l * (1 + odds p l) = 0
  have hd := denom_pos hp hl
  unfold odds
  field_simp
  ring

theorem test_system (hp : 25 < p) (Y : ℕ) :
    LocalSystem (pool p Y) (test p) (odds p) := by
  refine ⟨fun _ hl => pool_prime hl, ?_, ?_, fun _ hl => odds_nonneg hp hl,
    fun _ hl => centered_test hp hl, ?_⟩
  · intro l _ x y he
    have hr : residue l x = residue l y := funext fun i => he i
    rw [test, test, hr]
  · intro l hl x
    have hb := pool_large hl
    have ht : (16 : ℝ) ≤ l := by exact_mod_cast (by omega : 16 ≤ l)
    rw [test]
    split
    · norm_num
    rw [abs_of_nonneg (odds_nonneg hp hl)]
    exact (odds_upper hp hl).trans ((div_le_one (by linarith)).mpr ht)
  · intro l hl
    have he (x) : (test p l x)^2 = (odds p l - 1) * test p l x + odds p l := by
      unfold test
      split <;> ring
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, centered_test hp hl, mul_zero, zero_add,
      sum_const, nsmul_eq_mul, card_box, Nat.cast_pow]

private lemma entry_nonzero {x a b : ℕ} (hxy : Y ≤ x^2) (hl : l ∈ pool p Y)
    (h : Entry p x a b) : (a : ZMod l)^2 + p * (b : ZMod l)^2 ≠ 0 := by
  let : Fact l.Prime := ⟨pool_prime hl⟩
  have hlt := pool_large hl
  obtain ⟨q,m,hq,hq',hm,hm',he⟩ := h
  have hq0 : (q : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle := ((mem_pool.mp hl).2.1.trans hxy).trans_lt hq'
    exact hle.ne (((Nat.prime_dvd_prime_iff_eq (pool_prime hl) hq.qp).mp hd))
  have hm0 : (m : ZMod l) ≠ 0 := cast_ne_zero hm (by omega)
  have h20 : (2 : ZMod l) ≠ 0 := by
    exact_mod_cast (cast_ne_zero (by decide : 0 < 2) (by omega : 2 < l))
  have he' := congrArg (fun n : ℕ => (n : ZMod l)) he
  push_cast at he'
  rw [he']
  exact mul_ne_zero (mul_ne_zero h20 hq0) (pow_ne_zero _ hm0)

/-- Every genuine equal-difference quadruple is good at every screening prime. -/
lemma quadruple_good {x a b₁ b₂ b₃ b₄ : ℕ} (hxy : Y ≤ x^2) (hl : l ∈ pool p Y)
    (h1 : Entry p x a b₁) (h2 : Entry p x a b₂) (h3 : Entry p x a b₃)
    (h4 : Entry p x a b₄) (he : b₁+b₄ = b₂+b₃) :
    test p l ![a,b₁,b₂,b₃] = odds p l := by
  let : Fact l.Prime := ⟨pool_prime hl⟩
  apply ite_eq_right
  apply outside_bad (root_sq hl) _ (entry_nonzero hxy hl h1)
    (entry_nonzero hxy hl h2) (entry_nonzero hxy hl h3)
  have he' : (b₂ : ZMod l) + b₃ - b₁ = b₄ := by
    rw [← Nat.cast_add, ← he, Nat.cast_add, add_sub_cancel_left]
  change (a : ZMod l)^2 + p * ((b₂ : ZMod l) + b₃ - b₁)^2 ≠ 0
  rw [he']
  exact entry_nonzero hxy hl h4

end HqqTwin.RowProof


/-! From the split prime product to the fourth power of a logarithm -/

namespace HqqTwin.RowProof

open Finset Filter Real

variable {p l Y : ℕ}

private lemma fourth_factor (hp : 25 < p) (hl : l ∈ pool p Y) :
    (1 + 2 / ((l : ℝ) - 1))^4 ≤
      (1 + odds p l) * exp (256 * (1 / (l : ℝ)^2)) := by
  have hb := pool_large hl
  have ht : (4 : ℝ) ≤ l := by exact_mod_cast (by omega : 4 ≤ l)
  have hl0 : 0 < (l : ℝ) := by linarith
  have hm : 0 < (l : ℝ) - 1 := by linarith
  let r := 2 / ((l : ℝ) - 1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r ≤ 4 / (l : ℝ) := by
    unfold r
    rw [div_le_div_iff₀ hm hl0]
    linarith
  have hr1 : r ≤ 1 := hu.trans ((div_le_one hl0).mpr ht)
  have hlin : 4*r ≤ 8/(l : ℝ) + 16/(l : ℝ)^2 := by
    unfold r
    field_simp
    linarith
  have hsq : r^2 ≤ 16 / (l : ℝ)^2 := by
    simpa only [div_pow, show (4 : ℝ)^2 = 16 by norm_num] using pow_le_pow_left₀ hr hu 2
  have h3 : r^3 ≤ r^2 := pow_le_pow_of_le_one hr hr1 (by decide)
  have h4 : r^4 ≤ r^2 := pow_le_pow_of_le_one hr hr1 (by decide)
  have hm' := odds_nonneg hp hl
  calc
    (1+r)^4 ≤ 1 + 4*r + 11*r^2 := by linarith only [h3,h4]
    _ ≤ 1 + odds p l + 256 * (1 / (l : ℝ)^2) := by
      have hlow := odds_lower hp hl
      simp only [div_eq_mul_inv] at hlin hsq hlow ⊢
      linarith only [hlin,hsq,hlow]
    _ ≤ (1 + odds p l) * (256 * (1 / (l : ℝ)^2) + 1) := by
      linarith only [show 0 ≤ odds p l * (256 * (1 / (l : ℝ)^2)) by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

private def loss : ℝ := exp (256 * ∑' n : ℕ, 1 / (n : ℝ)^2)

private lemma full_comparison (hp : 25 < p) (Y : ℕ) :
    (∏ l ∈ pool p Y, (1 + 2 / ((l : ℝ) - 1)))^4 ≤ full (pool p Y) (odds p) * loss := by
  have hh : 0 ≤ full (pool p Y) (odds p) :=
    zero_le_one.trans (full_ge_one (fun _ hl => odds_nonneg hp hl))
  rw [← prod_pow]
  calc
    _ ≤ ∏ l ∈ pool p Y, (1 + odds p l) * exp (256 * (1 / (l : ℝ)^2)) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun _ hl => fourth_factor hp hl)
    _ = full (pool p Y) (odds p) *
        exp (256 * ∑ l ∈ pool p Y, 1 / (l : ℝ)^2) := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, full]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hh
      unfold loss
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
          (fun _ _ => by positivity)) (by norm_num)

/-- The exact interface supplied by the split prime product estimate. -/
def ProductLower (p : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
    c * log Y ≤ ∏ l ∈ pool p Y, (1 + 2 / ((l : ℝ) - 1))

theorem mass_growth (hp : 25 < p) (h : ProductLower p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      (log Y)^4 ≤ C * mass (pool p Y) (odds p) (Y^64) := by
  obtain ⟨c,hc,he⟩ := h
  have hpos : 0 < loss := exp_pos _
  refine ⟨2*loss / c^4, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop 1] with Y hy hy1
  have hy' : 0 ≤ log (Y : ℝ) := log_nonneg (by exact_mod_cast hy1.le)
  have hmass := mass_lower (P := pool p Y) (h := odds p) (fun _ hl => pool_prime hl)
    (fun _ hl => (mem_pool.mp hl).2.1) hy1 (fun _ hl => odds_nonneg hp hl)
    (fun _ hl => odds_upper hp hl)
  have hh := (pow_le_pow_left₀ (mul_nonneg hc.le hy') hy 4).trans
    ((full_comparison hp Y).trans (mul_le_mul_of_nonneg_right hmass hpos.le))
  rw [mul_pow] at hh
  field_simp
  linarith only [hh]

end HqqTwin.RowProof


/-! Two Cauchy inequalities and a common row of large difference set. -/

namespace HqqTwin.RowProof
open Finset

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def diff (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - z.2

def differences (C : Finset ℕ) : Finset ℤ := (C ×ˢ C).image diff

def quads (C : Finset ℕ) : Finset Quad :=
  ((C ×ˢ C) ×ˢ (C ×ˢ C)).filter fun z => diff z.1 = diff z.2

lemma mem_quads {b₁ b₂ b₃ b₄ : ℕ} {C : Finset ℕ} :
    ((b₁,b₂),(b₃,b₄)) ∈ quads C ↔
    b₁ ∈ C ∧ b₂ ∈ C ∧ b₃ ∈ C ∧ b₄ ∈ C ∧ b₁ + b₄ = b₂ + b₃ := by
  rw [quads, mem_filter, mem_product, mem_product, mem_product]
  change (((b₁ ∈ C ∧ b₂ ∈ C) ∧ b₃ ∈ C ∧ b₄ ∈ C) ∧
    (b₁ : ℤ) - b₂ = (b₃ : ℤ) - b₄) ↔ _
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,h3,h4⟩,he⟩
    exact ⟨h1,h2,h3,h4,by omega⟩
  · rintro ⟨h1,h2,h3,h4,he⟩
    exact ⟨⟨⟨h1,h2⟩,h3,h4⟩,by omega⟩

private lemma row_energy (C : Finset ℕ) :
    (C.card : ℝ)^4 ≤ ((differences C).card : ℝ) * (quads C).card := by
  let F := fun d => (C ×ˢ C).filter fun z => diff z = d
  have hc : C.card^2 = ∑ d ∈ differences C, (F d).card := by
    rw [sq, ← card_product]
    exact card_eq_sum_card_image diff (C ×ˢ C)
  have he : (quads C).card = ∑ d ∈ differences C, (F d).card^2 := by
    have hs : Set.MapsTo (fun z : Quad => diff z.1) (↑(quads C)) (↑(differences C)) :=
      fun _ hz => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [card_eq_sum_card_fiberwise hs]
    refine sum_congr rfl fun d _ => ?_
    have hq : (quads C).filter (fun z => diff z.1 = d) = F d ×ˢ F d := by
      ext z
      simp only [quads, F, mem_filter, mem_product]
      grind
    rw [hq, card_product, sq]
  have hc' : (C.card : ℝ)^2 = ∑ d ∈ differences C, ((F d).card : ℝ) := by exact_mod_cast hc
  have he' : ((quads C).card : ℝ) =
      ∑ d ∈ differences C, ((F d).card : ℝ)^2 := by exact_mod_cast he
  rw [show (C.card : ℝ)^4 = ((C.card : ℝ)^2)^2 by ring, hc', he']
  exact sq_sum_le_card_mul_sum_sq

def total (p x : ℕ) : ℝ := ∑ a ∈ range (size p x), ((row p x a).card : ℝ)

def allQuads (p x : ℕ) : Finset (Σ _ : ℕ, Quad) :=
  (range (size p x)).sigma fun a => quads (row p x a)

/-- Maximize the number of differences after both Cauchy steps. -/
theorem large_row (p x : ℕ) :
    ∃ a < size p x, (total p x)^4 ≤
      (size p x : ℝ)^3 * ((differences (row p x a)).card : ℝ) * (allQuads p x).card := by
  let R := range (size p x)
  let D := fun a => (differences (row p x a)).card
  let B := fun a => ((row p x a).card : ℝ)
  have hR : R.Nonempty := ⟨0, mem_range.mpr (by unfold size; omega)⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image R D hR
  refine ⟨a,mem_range.mp ha,?_⟩
  have h1 : (total p x)^2 ≤ (size p x : ℝ) * ∑ b ∈ R, (B b)^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := R) (f := B)
    rw [show R.card = size p x from card_range _] at h
    exact h
  have h2 : (∑ b ∈ R, (B b)^2)^2 ≤ (size p x : ℝ) * ∑ b ∈ R, (B b)^4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := R) (f := fun b => (B b)^2)
    rw [show R.card = size p x from card_range _] at h
    refine h.trans_eq (congrArg (fun t : ℝ => (size p x : ℝ) * t) ?_)
    exact sum_congr rfl fun _ _ => by ring
  have h3 : (∑ b ∈ R, (B b)^4) ≤ (D a : ℝ) * (allQuads p x).card := by
    rw [allQuads, card_sigma, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun b hb => (row_energy _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax b hb) (by positivity)
  calc
    _ = ((total p x)^2)^2 := by ring
    _ ≤ ((size p x : ℝ) * ∑ b ∈ R, (B b)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = (size p x : ℝ)^2 * (∑ b ∈ R, (B b)^2)^2 := by rw [mul_pow]
    _ ≤ (size p x : ℝ)^2 * ((size p x : ℝ) * ((D a : ℝ) * (allQuads p x).card)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        (by positivity)
    _ = _ := by unfold D; ring

def intRow (C : Finset ℕ) := C.image fun b : ℕ => (b : ℤ)

lemma int_differences (C : Finset ℕ) :
    (intRow C ×ˢ intRow C).image (fun z => z.1 - z.2) = differences C := by
  ext d
  constructor
  · intro hd
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(m,n),mem_product.mpr ⟨hm,hn⟩,rfl⟩
  · intro hd
    obtain ⟨⟨m,n⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hn⟩ := mem_product.mp h
    exact mem_image.mpr ⟨((m : ℤ),(n : ℤ)),mem_product.mpr
      ⟨mem_image_of_mem _ hm,mem_image_of_mem _ hn⟩,rfl⟩

theorem row_witness {p x a K : ℕ} (hp : p.Prime) (j : ∀ q : ℕ, Pair p q → Joint p q)
    (ha : a < size p x) (hd : size p x ≤ K * (differences (row p x a)).card) :
    0 < a ∧ a ≤ size p x ∧ (∀ b ∈ intRow (row p x a), |b| ≤ size p x ∧
      Slopes (p : ℚ) ((b : ℚ)/a)) ∧ size p x ≤ K *
        ((intRow (row p x a) ×ˢ intRow (row p x a)).image (fun z => z.1 - z.2)).card := by
  rw [int_differences]
  refine ⟨?_,ha.le,?_,hd⟩
  · have hn : 0 < (differences (row p x a)).card := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hd
      omega
    obtain ⟨d,hd'⟩ := card_pos.mp hn
    obtain ⟨z,hz,_⟩ := mem_image.mp hd'
    exact (mem_row.mp (mem_product.mp hz).1).2.1
  · intro b hb
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hb
    obtain ⟨hlt,ha',q,k,hq,_,hk,_,he⟩ := mem_row.mp hm
    rw [Int.cast_natCast, abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨by exact_mod_cast hlt.le, slope_of_repr (j q hq) hp.pos ha' hk he⟩

end HqqTwin.RowProof


/-! From the energy estimate to Rows -/

namespace HqqTwin.RowProof

open Finset Filter Real

variable {p x Y : ℕ}

private def encodeQuad (w : Σ _ : ℕ, Quad) : Vec :=
  ![w.1, w.2.1.1, w.2.1.2, w.2.2.1]

private lemma encode_inj (p x : ℕ) : Set.InjOn encodeQuad (↑(allQuads p x)) := by
  rintro ⟨a,⟨b₁,b₂⟩,b₃,b₄⟩ h ⟨a',⟨b₁',b₂'⟩,b₃',b₄'⟩ h' he
  have ht := (mem_quads.mp (mem_sigma.mp h).2).2.2.2.2
  have ht' := (mem_quads.mp (mem_sigma.mp h').2).2.2.2.2
  have ha : a = a' := congrFun he 0
  have h1 : b₁ = b₁' := congrFun he 1
  have h2 : b₂ = b₂' := congrFun he 2
  have h3 : b₃ = b₃' := congrFun he 3
  have h4 : b₄ = b₄' := by omega
  rw [ha,h1,h2,h3,h4]

private lemma quad_bound (hl : 25 < p) (hxy : Y ≤ x^2) (Z : ℕ) :
    ((allQuads p x).card : ℝ) * (mass (pool p Y) (odds p) Z)^2 ≤
    (size p x : ℝ)^4 * mass (pool p Y) (odds p) Z +
      4 * (size p x : ℝ)^3 * (Z : ℝ)^4 := by
  rw [← card_image_of_injOn (encode_inj p x)]
  apply orthogonal_upper (test_system hl Y)
  · intro v hv
    obtain ⟨⟨a,⟨b₁,b₂⟩,b₃,b₄⟩,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hq⟩ := mem_sigma.mp hw
    obtain ⟨h1,h2,h3,_,_⟩ := mem_quads.mp hq
    apply mem_box.mpr
    intro i
    fin_cases i
    · exact mem_range.mp ha
    · exact (mem_row.mp h1).1
    · exact (mem_row.mp h2).1
    · exact (mem_row.mp h3).1
  · intro v hv l hl'
    obtain ⟨⟨a,⟨b₁,b₂⟩,b₃,b₄⟩,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2,h3,h4,he⟩ := mem_quads.mp (mem_sigma.mp hw).2
    exact quadruple_good hxy hl' (mem_row.mp h1).2.2 (mem_row.mp h2).2.2
      (mem_row.mp h3).2.2 (mem_row.mp h4).2.2 he

private lemma simplify_bound {A G n z : ℝ} (hn : 0 ≤ n) (hg : 1 ≤ 2*G)
    (hz : z^4 ≤ n) (hb : A * G^2 ≤ n^4*G + 4*n^3*z^4) :
    A * G ≤ 9*n^4 := by
  apply le_of_mul_le_mul_right _ (show 0 < G by linarith)
  linarith only [hb, mul_le_mul_of_nonneg_left hg (show 0 ≤ n^4 by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ n^3 by positivity)]

private lemma size_ge (hp : 0 < p) (x : ℕ) : x ≤ size p x :=
  (Nat.le_mul_of_pos_left x (show 0 < 6*p by positivity)).trans (Nat.le_succ _)

/-- Fourth moment estimate at a cofinal sequence of integer scales. -/
theorem energy_bound (hl : 25 < p) (h : ProductLower p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      ((allQuads p (Y^256)).card : ℝ) * (log Y)^4 ≤ C * (size p (Y^256) : ℝ)^4 := by
  obtain ⟨C,hC,hc⟩ := mass_growth hl h
  refine ⟨9*C,by positivity,?_⟩
  filter_upwards [hc, eventually_gt_atTop 1] with Y hy hy1
  let x := Y^256
  let G := mass (pool p Y) (odds p) (Y^64)
  have hyx : Y ≤ x := Nat.le_self_pow (by decide : 256 ≠ 0) Y
  have hxy : Y ≤ x^2 := hyx.trans (Nat.le_self_pow two_ne_zero x)
  have hG : 1 ≤ 2*G :=
    (full_ge_one (P := pool p Y) (h := odds p) (fun _ h' => odds_nonneg hl h')).trans
      (mass_lower (fun _ h' => pool_prime h') (fun _ h' => (mem_pool.mp h').2.1)
        hy1 (fun _ h' => odds_nonneg hl h') (fun _ h' => odds_upper hl h'))
  have hz : ((Y^64 : ℕ) : ℝ)^4 ≤ (size p x : ℝ) := by
    exact_mod_cast (show (Y^64)^4 ≤ size p x by
      rw [← pow_mul]
      exact size_ge (by omega) x)
  have hb := simplify_bound (Nat.cast_nonneg _) hG hz (quad_bound hl hxy (Y^64))
  calc
    _ ≤ ((allQuads p x).card : ℝ) * (C * G) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = C * (((allQuads p x).card : ℝ) * G) := by ring
    _ ≤ C * (9 * (size p x : ℝ)^4) := mul_le_mul_of_nonneg_left hb hC.le
    _ = 9*C * (size p x : ℝ)^4 := by ring

private lemma log_scale (hy : 1 < Y) :
    log (4 * ((Y^256 : ℕ) : ℝ)^2) ≤ 514 * log (Y : ℝ) := by
  have hy' : (2 : ℝ) ≤ Y := by exact_mod_cast hy
  have h4 : log 4 ≤ 2 * log (Y : ℝ) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ (Y : ℝ)^2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at h
    exact h
  rw [Nat.cast_pow, log_mul (by norm_num) (by positivity), log_pow, log_pow]
  push_cast
  linarith only [h4]

private lemma count_scale {c T : ℝ} (hc : 0 < c) (ht : 0 ≤ T) (hx : 1 ≤ x)
    (h : c * (x : ℝ)^2 ≤ T * log (4 * (x : ℝ)^2))
    (hy : log (4 * (x : ℝ)^2) ≤ 514 * log (Y : ℝ)) (p : ℕ) :
    (c / (514 * (6*(p : ℝ)+1)^2)) * (size p x : ℝ)^2 ≤ T * log (Y : ℝ) := by
  let B := 6*(p : ℝ)+1
  have hb : 0 < B := by unfold B; positivity
  have hn : (size p x : ℝ) ≤ B*x := by
    unfold size B
    push_cast
    linarith only [show (1 : ℝ) ≤ x by exact_mod_cast hx]
  calc
    _ ≤ c / (514*B^2) * (B*x)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
    _ = c * (x : ℝ)^2 / 514 := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by norm_num)]
      exact (h.trans (mul_le_mul_of_nonneg_left hy ht)).trans_eq (by ring)

private lemma combine {n D T A L c C K : ℝ}
    (hn : 0 < n) (hd : 0 ≤ D) (hc : 0 < c) (hk : C / c^4 < K)
    (hl : c*n^2 ≤ T*L) (he : A*L^4 ≤ C*n^4) (hb : T^4 ≤ n^3*D*A) :
    n ≤ K*D := by
  apply le_of_mul_le_mul_left _ (show 0 < c^4*n^7 by positivity)
  calc
    _ = (c*n^2)^4 := by ring
    _ ≤ (T*L)^4 := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ n^3*D*A*L^4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = n^3*D*(A*L^4) := by ring
    _ ≤ n^3*D*(C*n^4) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ n^3*D*((K*c^4)*n^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((div_lt_iff₀ (by positivity)).mp hk).le (by positivity)) (by positivity)
    _ = _ := by ring

theorem rows_of_product {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5)
    (j : ∀ q : ℕ, Pair p q → Joint p q) (h : ProductLower p) : Rows p := by
  obtain ⟨c,hc,hcount⟩ := row_lower hp hl hm
  obtain ⟨C,hC,he⟩ := energy_bound hl h
  let d := c / (514 * (6*(p : ℝ)+1)^2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (C / d^4)
  have hk : 0 < (K : ℝ) := lt_trans (by positivity) hK
  refine ⟨K,by exact_mod_cast hk,?_⟩
  intro N₀
  obtain ⟨M,hM⟩ := eventually_atTop.mp hcount
  obtain ⟨Y,henergy,hlarge,hM',hy⟩ := (he.and ((eventually_ge_atTop N₀).and
    ((eventually_ge_atTop M).and (eventually_gt_atTop 1)))).exists
  let x := Y^256
  have hyx : Y ≤ x := Nat.le_self_pow (by decide : 256 ≠ 0) Y
  have hn := size_ge hp.pos x
  have hnt : 0 < (size p x : ℝ) := by exact_mod_cast (by omega : 0 < size p x)
  have hlow : d * (size p x : ℝ)^2 ≤ total p x * log (Y : ℝ) :=
    count_scale hc (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by omega)
      (hM x (hM'.trans hyx)) (log_scale hy) p
  obtain ⟨a,ha,hbig⟩ := large_row p x
  have hdiff : (size p x : ℝ) ≤ (K : ℝ) * (differences (row p x a)).card :=
    combine hnt (by positivity) hd hK hlow henergy hbig
  exact ⟨size p x,a,intRow (row p x a),hlarge.trans (hyx.trans hn),
    row_witness hp j ha (by exact_mod_cast hdiff)⟩

end HqqTwin.RowProof
end
end
