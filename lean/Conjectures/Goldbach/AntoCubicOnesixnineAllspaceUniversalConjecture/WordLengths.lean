import Mathlib
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FieldSupply
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.AlphabetProof
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FourierTools
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part006

section

/-!
# Fourth moment by three projections

For a zero-sum quadruple each real projection has two comparable largest
entries. Two of those three pairs have a common vertex. Either they share
only the vertex, costing two one-dimensional counts, or they are the same
edge, costing one two-dimensional count. The fourth entry is forced.
-/

namespace Cubic169.Fourth
open Finset
open scoped Classical
noncomputable section

abbrev I := Fin 4
abbrev J := Fin 3

def near (a b : ℝ) : Prop := |a| ≤ 3 * |b| ∧ |b| ≤ 3 * |a|

lemma pair {f : I → ℝ} (hz : ∑ i, f i = 0) :
    ∃ a b : I, a ≠ b ∧ near (f a) (f b) := by
  obtain ⟨a,ha,ha'⟩ := exists_max_image univ (fun i => |f i|) univ_nonempty
  let T : Finset I := univ.erase a
  have ht : T.card = 3 := by simp [T,card_erase_of_mem ha,I]
  obtain ⟨b,hb,hb'⟩ := exists_max_image T (fun i => |f i|) (card_pos.mp (by omega))
  refine ⟨a,b,(mem_erase.mp hb).1.symm,?_,?_⟩
  · have he : ∑ i ∈ T, f i = -f a := eq_neg_of_add_eq_zero_left ((sum_erase_add _ f ha).trans hz)
    calc
      _ = |∑ i ∈ T, f i| := by rw [he,abs_neg]
      _ ≤ ∑ i ∈ T, |f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ T, |f b| := sum_le_sum hb'
      _ = _ := by rw [sum_const,ht]; norm_num
  · have h : |f b| ≤ |f a| := ha' b (mem_univ b)
    linarith [abs_nonneg (f a)]

lemma two_pairs (f : J → I → ℝ) (hz : ∀ j, ∑ i, f j i = 0) :
    ∃ (i j : J) (a b c : I), i ≠ j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      near (f i a) (f i b) ∧ (near (f j a) (f j b) ∨ near (f j a) (f j c)) := by
  choose u v huv h using fun j => pair (hz j)
  let A : J × Bool → I := fun (j,e) => if e then u j else v j
  have hedge (j : J) (e : Bool) : ∃ b, A (j,e) ≠ b ∧ near (f j (A (j,e))) (f j b) := by
    cases e
    · exact ⟨u j,(huv j).symm,(h j).symm⟩
    · exact ⟨v j,huv j,h j⟩
  obtain ⟨⟨i,r⟩,⟨j,s⟩,hd,he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt A (by simp [I,J])
  have hij : i ≠ j := by
    rintro rfl
    cases r <;> cases s <;> simp [A,huv i,(huv i).symm] at hd he
  obtain ⟨b,hb,h₁⟩ := hedge i r
  obtain ⟨c,hc,h₂⟩ := hedge j s
  rw [← he] at hc h₂
  by_cases hbc : b = c
  · subst c
    suffices ∃ d : I, A (i,r) ≠ d ∧ b ≠ d by
      obtain ⟨d,had,hbd⟩ := this
      exact ⟨i,j,_,b,d,hij,hb,had,hbd,h₁,Or.inl h₂⟩
    exact (show ∀ a b : Fin 4, ∃ d, a ≠ d ∧ b ≠ d by decide) _ _
  · exact ⟨i,j,_,b,c,hij,hb,hc,hbc,h₁,Or.inr h₂⟩

variable {X G : Type*} [AddCommGroup G] [Fintype X]

omit [Fintype X] in
lemma determined (v : X → G) (hv : Function.Injective v)
    {u w : I → X} (hu : ∑ k, v (u k) = 0) (hw : ∑ k, v (w k) = 0)
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u a = w a) (hb : u b = w b) (hc : u c = w c) : u = w := by
  funext k
  by_cases hk : k = a ∨ k = b ∨ k = c
  · rcases hk with rfl|rfl|rfl <;> assumption
  push Not at hk
  have he : ∑ j ∈ univ.erase k, v (u j) = ∑ j ∈ univ.erase k, v (w j) := by
    apply sum_congr rfl
    intro j hj
    have hsub : ({a,b,c} : Finset I) ⊆ univ.erase k := by
      simp [Finset.insert_subset_iff, hk.1.symm,hk.2.1.symm,hk.2.2.symm]
    have heq : ({a,b,c} : Finset I) = univ.erase k := by
      apply eq_of_subset_of_card_le hsub
      simp [card_erase_of_mem,hab,hac,hbc,I]
    rw [← heq] at hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> simp_all only
  apply hv
  apply add_left_cancel (a := ∑ j ∈ univ.erase k, v (u j))
  calc
    _ = 0 := (sum_erase_add _ (fun i => v (u i)) (mem_univ k)).trans hu
    _ = _ := by rw [he]; exact ((sum_erase_add _ (fun i => v (w i)) (mem_univ k)).trans hw).symm

def close (f : J → X → ℝ) (i : J) (x : X) : Finset X :=
  univ.filter fun y => near (f i x) (f i y)

variable {v : X → G} {f : J → X → ℝ} {B C : ℕ}

lemma triple_bound (hv : Function.Injective v) (U : Finset (I → X))
    (hs : ∀ u ∈ U, ∑ t, v (u t) = 0) {a b c : I}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S T : X → Finset X) (h : ∀ u ∈ U, u b ∈ S (u a) ∧ u c ∈ T (u a))
    {k : ℕ} (hk : ∀ x, (S x).card * (T x).card ≤ k) :
    U.card ≤ k * Fintype.card X := by
  rw [← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := fun u => u a) (fun _ _ => mem_univ _) k
  intro x _
  refine le_trans ?_ (hk x)
  rw [← card_product]
  apply card_le_card_of_injOn (fun u => (u b,u c))
  · intro u hu
    obtain ⟨hu,hx⟩ := mem_filter.mp hu
    exact mem_product.mpr (hx ▸ h u hu)
  · intro u hu w hw he
    obtain ⟨hu,hx⟩ := mem_filter.mp hu
    obtain ⟨hw,hy⟩ := mem_filter.mp hw
    exact determined v hv (hs u hu) (hs w hw) hab hac hbc (hx.trans hy.symm)
      (congrArg Prod.fst he) (congrArg Prod.snd he)

abbrev Labels := J × J × I × I × I

def slice (U : Finset (I → X)) (f : J → X → ℝ) (p : Labels) : Finset (I → X) :=
  let (i,j,a,b,c) := p
  if i ≠ j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
    U.filter fun u => u b ∈ close f i (u a) ∧
      (u b ∈ close f j (u a) ∨ u c ∈ close f j (u a))
  else ∅

lemma slice_bound (hv : Function.Injective v) (U : Finset (I → X))
    (hs : ∀ u ∈ U, ∑ t, v (u t) = 0)
    (h₁ : ∀ i x, (close f i x).card ≤ B)
    (h₂ : ∀ i j, i ≠ j → ∀ x, (close f i x ∩ close f j x).card ≤ C)
    (p : Labels) :
    (slice U f p).card ≤ C * Fintype.card X * Fintype.card X + B*B*Fintype.card X := by
  rcases p with ⟨i,j,a,b,c⟩
  dsimp only [slice]
  split
  · next h =>
    obtain ⟨hij,hab,hac,hbc⟩ := h
    let S := U.filter fun u => u b ∈ close f i (u a) ∩ close f j (u a)
    let T := U.filter fun u => u b ∈ close f i (u a) ∧ u c ∈ close f j (u a)
    have hsub : (U.filter fun u => u b ∈ close f i (u a) ∧
        (u b ∈ close f j (u a) ∨ u c ∈ close f j (u a))) ⊆ S ∪ T := by
        intro u hu
        simp only [S,T,mem_filter,mem_union,mem_inter] at hu ⊢
        tauto
    apply (card_le_card hsub).trans
    apply (card_union_le S T).trans
    apply Nat.add_le_add
    · apply triple_bound hv S (fun u hu => hs u (mem_filter.mp hu).1) hab hac hbc
        (fun x => close f i x ∩ close f j x) (fun _ => univ)
      · exact fun u hu => ⟨(mem_filter.mp hu).2,mem_univ _⟩
      · exact fun x => Nat.mul_le_mul (h₂ i j hij x) (le_of_eq card_univ)
    · apply triple_bound hv T (fun u hu => hs u (mem_filter.mp hu).1) hab hac hbc
        (close f i) (close f j)
      · exact fun u hu => (mem_filter.mp hu).2
      · exact fun x => Nat.mul_le_mul (h₁ i x) (h₁ j x)
  · simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem quad_count (hv : Function.Injective v) (U : Finset (I → X))
    (hs : ∀ u ∈ U, ∑ t, v (u t) = 0)
    (hp : ∀ u ∈ U, ∀ i, ∑ t, f i (u t) = 0)
    (h₁ : ∀ i x, (close f i x).card ≤ B)
    (h₂ : ∀ i j, i ≠ j → ∀ x, (close f i x ∩ close f j x).card ≤ C) :
    U.card ≤ 576 * (C * Fintype.card X * Fintype.card X + B*B*Fintype.card X) := by
  have hsub (A : Finset Labels) (hA : ∀ p, p ∈ A) : U ⊆ A.biUnion (slice U f) := by
    intro u hu
    obtain ⟨i,j,a,b,c,hij,hab,hac,hbc,h₃,h₄⟩ :=
      two_pairs (fun i k => f i (u k)) (hp u hu)
    apply mem_biUnion.mpr
    refine ⟨(i,j,a,b,c),hA _,?_⟩
    simp only [slice,ite_eq_left (show i ≠ j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c from ⟨hij,hab,hac,hbc⟩),
      mem_filter,close,mem_univ,true_and,hu,h₃,h₄]
  have hu : (univ : Finset Labels).card = 576 := by simp [Labels,I,J]
  rw [← hu]
  refine (card_le_card (hsub _ mem_univ)).trans ?_
  apply card_biUnion_le_card_mul
  exact fun p _ => slice_bound hv U hs h₁ h₂ p

end
end Cubic169.Fourth

end

section

/-!
# Size of one and two strips in the real cubic unit triangle

The signed real embeddings have product of absolute values one. Two
coordinates within a factor of three restrict every point to a box with
product of half-widths 81. Subdividing that box into at most 11³ subboxes leaves
at most one point in each, by the integral norm of the difference.
-/

namespace Cubic169.Fourth

open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {f : J → X → ℝ}

def calibrated (f : J → X → ℝ) : Prop :=
  (∀ x, ∏ l, |f l x| = 1) ∧
  ∀ x y, x ≠ y → 1 ≤ ∏ l, |f l x - f l y|

omit [Fintype X] in
lemma nonzero (h : calibrated f) (i : J) (x : X) : f i x ≠ 0 := by
  intro he
  have hz := prod_eq_zero (mem_univ i) (f := fun j => |f j x|) (by rw [he,abs_zero])
  rw [h.1 x] at hz
  exact one_ne_zero hz

omit [Fintype X] in
lemma few (h : calibrated f) (U : Finset X)
    {s : J → ℝ} (hs : ∀ i, 0 < s i) (hb : ∏ i, s i ≤ 81)
    (hu : ∀ x ∈ U, ∀ i, |f i x| ≤ s i) : U.card ≤ 1331 := by
  let tag (x : X) (i : J) := ⌊5*f i x/s i⌋
  let A : Finset ℤ := Icc (-5) 5
  let V := Fintype.piFinset (fun _ : J => A)
  have hc : V.card = 1331 := by
    simp [V,A,Fintype.card_piFinset,J,Int.card_Icc]
  rw [← hc]
  apply card_le_card_of_injOn tag
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hl,hr⟩ := abs_le.mp (hu x hx i)
    show ⌊5*f i x/s i⌋ ∈ Icc (-5:ℤ) 5
    rw [mem_Icc, Int.le_floor, ← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    exact ⟨(le_div_iff₀ (hs i)).mpr (by linarith),
      (div_lt_iff₀ (hs i)).mpr (by linarith [hs i])⟩
  · intro x _ y _ he
    by_contra hxy
    have hb' (i : J) : 5 * |f i x - f i y| ≤ s i := by
      have hfl : ⌊5*f i x/s i⌋ = ⌊5*f i y/s i⌋ := congrFun he i
      have hh (u v : ℝ) (he : ⌊5*u/s i⌋ = ⌊5*v/s i⌋) : 5*u ≤ 5*v+s i := by
        have hw := Int.lt_floor_add_one (5*u/s i)
        rw [he] at hw
        have hh := hw.trans_le (add_le_add_left (Int.floor_le (5*v/s i)) 1)
        rw [div_add_one (hs i).ne', div_lt_div_iff_of_pos_right (hs i)] at hh
        exact hh.le
      have hh₁ := hh _ _ hfl
      have hh₂ := hh _ _ hfl.symm
      rcases le_total (f i x) (f i y) with hl | hl
      · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
        linarith
    have hk := (prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (abs_nonneg _)) (fun i _ => hb' i)).trans hb
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hk
    linarith [h.2 x y hxy]

lemma three (g : J → ℝ) {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∏ l, g l = g i*g j*g k := by
  have he : ({i,j,k} : Finset J) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hij,hik,hjk,J]
  rw [← he,prod_insert (by simp [hij,hik]),prod_insert (by simp [hjk]),prod_singleton,
    mul_assoc]

omit [Fintype X] in
lemma box (h : calibrated f) (U : Finset X) {i j : J} (hij : i ≠ j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ x ∈ U, near (f i x) a ∧ near (f j x) b) : U.card ≤ 1331 := by
  obtain ⟨k,hik,hjk⟩ :=
    (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  let s := fun l => if l = i then 3*a else if l = j then 3*b else 9/(a*b)
  apply few h U (s := s)
  · intro l
    unfold s
    split_ifs <;> positivity
  · rw [three s hij hik hjk]
    simp only [s,ite_true,ite_eq_right hij.symm,ite_eq_right hik.symm,ite_eq_right hjk.symm]
    apply le_of_eq
    field_simp
    ring
  intro x hx l
  have hu' := hu x hx
  unfold near at hu'
  rw [abs_of_pos ha,abs_of_pos hb] at hu'
  have hall : l = i ∨ l = j ∨ l = k :=
    (show ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l=i ∨ l=j ∨ l=k by decide)
      i j k l hij hik hjk
  rcases hall with rfl|rfl|rfl
  · simpa only [s,ite_true] using hu'.1.1
  · simpa only [s,ite_eq_right hij.symm,ite_true] using hu'.2.1
  simp only [s,ite_eq_right hik.symm,ite_eq_right hjk.symm]
  have heq := (three (fun n => |f n x|) hij hik hjk).symm.trans (h.1 x)
  apply (le_div_iff₀ (by positivity : 0 < a*b)).mpr
  calc
    _ ≤ |f l x| * (3*|f i x| * (3*|f j x|)) := by gcongr; exact hu'.1.2; exact hu'.2.2
    _ = 9 * (|f i x| * |f j x| * |f l x|) := by ring
    _ = 9 := by rw [heq,mul_one]

theorem pair_strip (h : calibrated f) (i j : J) (hij : i ≠ j) (x : X) :
    (close f i x ∩ close f j x).card ≤ 1331 := by
  apply box h _ hij (abs_pos.mpr (nonzero h i x)) (abs_pos.mpr (nonzero h j x))
  intro y hy
  simp only [mem_inter,close,mem_filter,mem_univ,true_and] at hy
  simpa only [near,abs_abs] using And.intro hy.1.symm hy.2.symm

lemma log_window {x : ℝ} (hx : x ≠ 0) {b : ℤ} (hb : ⌊Real.log |x|⌋ = b) :
    near x (Real.exp b) := by
  unfold near
  rw [abs_of_pos (Real.exp_pos _)]
  have hl := Int.floor_le (Real.log |x|)
  have hh := Int.lt_floor_add_one (Real.log |x|)
  rw [hb] at hl hh
  have he := Real.exp_le_exp.mpr hl
  have he' := Real.exp_lt_exp.mpr hh
  rw [Real.exp_log (abs_pos.mpr hx)] at he he'
  rw [Real.exp_add] at he'
  refine ⟨he'.le.trans ?_,by linarith [abs_nonneg x]⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

theorem one_strip (h : calibrated f) {K : ℕ} (hk : ∀ i x, |Real.log (|f i x|)| ≤ (K:ℝ))
    (i : J) (x : X) : (close f i x).card ≤ 1331 * (2*K+1) := by
  obtain ⟨j,hij⟩ := (show ∀ i : Fin 3, ∃ j, i ≠ j by decide) i
  have hc : (Icc (-(K:ℤ)) K).card = 2*K+1 := by
    rw [Int.card_Icc]; omega
  rw [← hc]
  apply card_le_mul_card_image_of_maps_to (f := fun y => ⌊Real.log |f j y|⌋)
  · intro y _
    obtain ⟨hl,hr⟩ := abs_le.mp (hk j y)
    rw [mem_Icc,Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    exact ⟨hl,by linarith⟩
  intro b _
  apply box h _ hij (abs_pos.mpr (nonzero h i x)) (Real.exp_pos (b:ℝ))
  intro y hy
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  have hn := (mem_filter.mp hy).2
  exact ⟨by simpa only [near,abs_abs] using hn.symm,log_window (nonzero h j y) hb⟩

end
end Cubic169.Fourth

end

section

/-!
Uniform separation of one coordinate in a discrete additive semigroup in
the plane, along unbounded integer scales. No basis of the semigroup is
needed. The same scales will work for cyclic rotations of the coordinates.
-/

namespace CubicCount
open Finset
open scoped Classical

structure Isolated (P : ℝ → ℝ → Prop) : Prop where
  zero : P 0 0
  add : ∀ {x y u v}, P x y → P u v → P (x+u) (y+v)
  gap : ∀ {x y u v}, P x y → P u v → |x-u| ≤ 1/100 → |y-v| ≤ 1/100 → x = u ∧ y = v

namespace Isolated
variable {P : ℝ → ℝ → Prop} (h : Isolated P)

include h in
theorem scale {x y : ℝ} (hp : P x y) (n : ℕ) : P (n*x) (n*y) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => simpa [Nat.cast_add,add_mul] using h.add ih hp

private theorem det {x y u v a b c d : ℝ} (hne : a ≠ c ∨ b ≠ d)
    (hx : a*x+b*u=c*x+d*u) (hy : a*y+b*v=c*y+d*v) : x*v = u*y := by
  rcases hne with h|h
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination v*hx - u*hy
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination x*hy - y*hx

private theorem slice_card (q : ℕ) (hq : 1 ≤ q) :
    (Icc (-(400000*(q:ℤ)^2)) (400000*(q:ℤ)^2)).card <
      ((range (1000*q+1)) ×ˢ (range (1000*q+1))).card := by
  rw [Int.card_Icc,card_product,card_range]
  rw [show 400000*(q:ℤ)^2+1 - -(400000*(q:ℤ)^2) = ↑(800000*q^2+1:ℕ) by
        push_cast; ring,Int.toNat_natCast]
  nlinarith

private theorem span_bd {x u t : ℝ} {q : ℕ} (hx : |x| ≤ t) (hu : |u| ≤ t)
    {a b : ℕ} (ha : a ≤ 1000*q) (hb : b ≤ 1000*q) :
    |(a:ℝ)*x+(b:ℝ)*u| ≤ 2000*q*t := by
  apply (abs_add_le _ _).trans
  simp only [abs_mul,Nat.abs_cast]
  calc
    _ ≤ 1000*q*t+1000*q*t := by
      gcongr <;> first | exact_mod_cast ha | exact_mod_cast hb
    _ = _ := by ring

include h in
theorem collinear {x y u v : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hp : P x y) (hr : P u v) (hx : |x| ≤ 1/(1000000*q))
    (hu : |u| ≤ 1/(1000000*q)) (hy : |y| ≤ 2*q) (hv : |v| ≤ 2*q) :
    x*v = u*y := by
  let A := range (1000*q+1) ×ˢ range (1000*q+1)
  let X := fun a : ℕ × ℕ => (a.1:ℝ)*x + (a.2:ℝ)*u
  let Y := fun a : ℕ × ℕ => (a.1:ℝ)*y + (a.2:ℝ)*v
  have hp' (a : ℕ × ℕ) : P (X a) (Y a) := h.add (h.scale hp a.1) (h.scale hr a.2)
  have ha (a : ℕ × ℕ) (he : a ∈ A) : a.1 ≤ 1000*q ∧ a.2 ≤ 1000*q := by
    simpa [A] using he
  have hx' (a : ℕ × ℕ) (he : a ∈ A) : |X a| ≤ 1/200 := by
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    apply (span_bd hx hu (ha _ he).1 (ha _ he).2).trans
    field_simp
    norm_num
  have hmap (a : ℕ × ℕ) (he : a ∈ A) :
      ⌊100 * Y a⌋ ∈ Icc (-(400000*(q:ℤ)^2)) (400000*(q:ℤ)^2) := by
    have ht : |Y a| ≤ 2000*q*(2*q) := span_bd hy hv (ha _ he).1 (ha _ he).2
    rw [mem_Icc,Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    constructor <;> linarith
  obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun a => ⌊100*Y a⌋) (slice_card q hq) (fun i hi => hmap i hi)
  have h₁ : |X a - X b| ≤ 1/100 := by
    apply (abs_sub _ _).trans
    linarith [hx' a ha,hx' b hb]
  have h₂ : |Y a - Y b| ≤ 1/100 := by
    have h₁ := Int.floor_le (100 * Y a)
    have h₂ := Int.lt_floor_add_one (100 * Y a)
    rw [he] at h₁ h₂
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (100 * Y b),Int.lt_floor_add_one (100 * Y b)]
  have hxy := h.gap (hp' a) (hp' b) h₁ h₂
  apply det _ hxy.1 hxy.2
  exact_mod_cast (not_and_or.mp (mt Prod.ext_iff.mpr hne))

include h in
/-- At arbitrarily large integer scales q, every point in the |y| ≤ q
strip has zero first coordinate or first coordinate of size ≫ 1/q. -/
theorem arbitrarily_large (m : ℕ) :
    ∃ q : ℕ, m+1 ≤ q ∧ ∀ x y, P x y → |y| ≤ q → x ≠ 0 → 1/(1000000*q) ≤ |x| := by
  by_contra hbad
  push Not at hbad
  choose! x y hp hy hx hb using hbad
  let z := m+1
  have link (q : ℕ) (hq : m+1 ≤ q) : x q * y (q+1) = x (q+1) * y q := by
    have hq' : m+1 ≤ q+1 := by omega
    have hR : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    apply h.collinear (q:=q) (by omega) (hp q hq) (hp _ hq') (hb _ hq).le
    · apply (hb _ hq').le.trans
      push_cast
      gcongr
      linarith
    · exact (hy _ hq).trans (by linarith)
    · apply (hy _ hq').trans
      push_cast
      linarith
  have hall (q : ℕ) (hq : z ≤ q) : y q = x q * (y z / x z) := by
    induction q, hq using Nat.le_induction with
    | base => rw [mul_div_cancel₀ _ (hx z le_rfl)]
    | succ q hq ih =>
      apply mul_left_cancel₀ (hx q hq)
      rw [link q hq,ih]
      ring
  let r := y z / x z
  obtain ⟨q,hq⟩ := exists_nat_gt (|r|+z+1)
  have hq' : z ≤ q := by exact_mod_cast
    (show (z:ℝ) ≤ q by linarith [abs_nonneg r])
  have hq'' : 1 ≤ (q:ℝ) := by linarith [(show 0 ≤ (z:ℝ) from Nat.cast_nonneg z),abs_nonneg r]
  have h1 : |x q| ≤ 1/100 := by
    apply (hb _ hq').le.trans
    gcongr
    linarith
  have h2 : |y q| ≤ 1/100 := by
    rw [hall q hq',abs_mul]
    apply (mul_le_mul_of_nonneg_right (hb _ hq').le (abs_nonneg _)).trans
    change (1/(1000000 * (q:ℝ))) * |r| ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [(show 0 ≤ (z:ℝ) from Nat.cast_nonneg z)]
  exact hx q hq' (h.gap (hp _ hq') h.zero (by simpa using h1) (by simpa using h2)).1

end Isolated
end CubicCount

/-!
The cyclic rotation gives the same unbounded sequence of separation
scales on all three axes. Squaring removes any ambiguity of signs.
-/

namespace Cubic169.Word
open Finset
open scoped Classical

variable {t : ℝ} (h : t^3 = t^2+4*t+1) {x y : Triple}

noncomputable def logAt (t : ℝ) (i : Fin 3) (x : Triple) :=
  Real.log |realPlaces t i x|

def unitPoint (t : ℝ) (a b : ℝ) := ∃ x : Triple, (normForm x).natAbs = 1 ∧
  logAt t 0 x = a ∧ logAt t 1 x = b

theorem unit_mul (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1) :
    (normForm (prod x y)).natAbs = 1 := by
  rw [norm_prod, Int.natAbs_mul,hx,hy]

include h in
theorem place_ne (hx : (normForm x).natAbs = 1) (i : Fin 3) : realPlaces t i x ≠ 0 := by
  intro he
  have hz := Finset.prod_eq_zero (mem_univ i)
    (f:=fun j => |realPlaces t j x|) (by rw [he,abs_zero])
  exact one_ne_zero ((places_unit h hx).symm.trans hz)

include h in
theorem place_inj (i : Fin 3) : Function.Injective (realPlaces t i) := by
  intro x y he
  by_contra hxy
  have hz := Finset.prod_eq_zero (mem_univ i)
    (f:=fun j => |realPlaces t j x - realPlaces t j y|) (by rw [he,sub_self,abs_zero])
  exact not_le.mpr zero_lt_one ((places_separate h hxy).trans_eq hz)

include h in
theorem logAt_mul (hx : (normForm x).natAbs = 1)
    (hy : (normForm y).natAbs = 1) (i : Fin 3) :
    logAt t i (prod x y) = logAt t i x + logAt t i y := by
  unfold logAt
  rw [places_mul h,abs_mul, Real.log_mul (abs_ne_zero.mpr (place_ne h hx i))
    (abs_ne_zero.mpr (place_ne h hy i))]

include h in
theorem logAt_sum (hx : (normForm x).natAbs = 1) :
    logAt t 0 x + logAt t 1 x + logAt t 2 x = 0 := by
  rw [← Fin.sum_univ_three (fun i => logAt t i x)]
  unfold logAt
  rw [← Real.log_prod (fun i _ => abs_ne_zero.mpr (place_ne h hx i)),
    places_unit h hx, Real.log_one]

private theorem small_squares {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : |Real.log a - Real.log b| ≤ 1/50) : |a^2-b^2| ≤ (1/2) * b^2 := by
  have hlog : |Real.log (a^2/b^2)| ≤ 1/10 := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      ← mul_sub, abs_mul]
    norm_num
    linarith
  obtain ⟨hl,hr⟩ := abs_le.mp hlog
  have hu := (Real.exp_le_exp.mpr hr).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have hl' := Real.add_one_le_exp (Real.log (a^2/b^2))
  rw [Real.exp_log (by positivity)] at hu hl'
  have h₁ := (div_le_iff₀ (by positivity : 0 < b^2)).mp hu
  have h₂ := (le_div_iff₀ (by positivity : 0 < b^2)).mp
    (show 9/10 ≤ a^2/b^2 by linarith)
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg b]

include h in
theorem logAt_close (hx : (normForm x).natAbs = 1)
    (hy : (normForm y).natAbs = 1)
    (hc : ∀ i : Fin 3, |logAt t i x - logAt t i y| ≤ 1/50) :
    ∀ i, logAt t i x = logAt t i y := by
  have hh (i : Fin 3) :
      |realPlaces t i (prod x x) - realPlaces t i (prod y y)| ≤
        (1/2)*|realPlaces t i y|^2 := by
    have hh := small_squares (abs_pos.mpr (place_ne h hx i))
      (abs_pos.mpr (place_ne h hy i)) (hc i)
    rw [places_mul h,places_mul h,← pow_two,← pow_two]
    simpa only [sq_abs] using hh
  have he : prod x x = prod y y := by
    by_contra hne
    have hh' := (places_separate h hne).trans
      (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hh i))
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      prod_pow,places_unit h hy] at hh'
    norm_num at hh'
  intro i
  have hi := congrArg (realPlaces t i) he
  rw [places_mul h,places_mul h,← pow_two,← pow_two] at hi
  exact congrArg Real.log ((sq_eq_sq_iff_abs_eq_abs _ _).mp hi)

include h in
theorem unit_isolated : CubicCount.Isolated (unitPoint t) := by
  constructor
  · exact ⟨one,norm_one ▸ by decide,by simp [logAt,realPlaces,ev,one],
      by simp [logAt,realPlaces,ev,rotation,rotate,one]⟩
  · rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨_,unit_mul hx hy,logAt_mul h hx hy _,logAt_mul h hx hy _⟩
  · rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩ h₁ h₂
    have hs := logAt_sum h hx
    have ht := logAt_sum h hy
    have hc : ∀ i : Fin 3, |logAt t i x - logAt t i y| ≤ 1/50 := by
      intro i
      fin_cases i
      · exact h₁.trans (by norm_num)
      · exact h₂.trans (by norm_num)
      · change |logAt t 2 x - logAt t 2 y| ≤ _
        obtain ⟨ha,hb⟩ := abs_le.mp h₁
        obtain ⟨hc,hd⟩ := abs_le.mp h₂
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨logAt_close h hx hy hc 0,logAt_close h hx hy hc 1⟩


def scaleGood (t : ℝ) (q : ℕ) := 1 ≤ q ∧
  ∀ a b, unitPoint t a b → |b| ≤ q → a ≠ 0 → 1/(1000000*q) ≤ |a|

include h in
theorem scaleGood_exists (m : ℕ) : ∃ q : ℕ, m+1 ≤ q ∧ scaleGood t q := by
  obtain ⟨q,hq,hg⟩ := (unit_isolated h).arbitrarily_large m
  exact ⟨q,hq,by omega,hg⟩

def reciprocal (x : Triple) := prod (rotate x) (rotate (rotate x))

theorem reciprocal_unit (hx : (normForm x).natAbs = 1) :
    (normForm (reciprocal x)).natAbs = 1 := by
  apply unit_mul <;> simpa only [norm_rotate] using hx

include h in
theorem logAt_reciprocal (hx : (normForm x).natAbs = 1) (i : Fin 3) :
    logAt t i (reciprocal x) = -logAt t i x := by
  apply eq_neg_of_add_eq_zero_right
  rw [← logAt_mul h hx (reciprocal_unit hx),reciprocal,norm_identity]
  rcases Int.natAbs_eq_iff.mp hx with he|he <;> rw [he] <;>
    fin_cases i <;> norm_num [logAt,realPlaces,ev,rotation,rotate]

def next (i : Fin 3) : Fin 3 := i+1

theorem rotate_places (t : ℝ) (i : Fin 3) (x : Triple) :
    realPlaces t i (rotate x) = realPlaces t (next i) x := by
  fin_cases i
  · rfl
  · rfl
  · exact congrArg (ev t) (rotate_cube x)

theorem unitPoint_at (t : ℝ) (hx : (normForm x).natAbs = 1) (i : Fin 3) :
    unitPoint t (logAt t i x) (logAt t (next i) x) := by
  fin_cases i
  · exact ⟨x,hx,rfl,rfl⟩
  · exact ⟨rotate x,by simpa only [norm_rotate] using hx,rfl,rfl⟩
  · refine ⟨rotate (rotate x),by simpa only [norm_rotate] using hx,rfl,?_⟩
    change Real.log |ev t (rotate (rotate (rotate x)))| = Real.log |ev t x|
    rw [rotate_cube]

include h in
theorem logAt_gap {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 3) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q)
    (he : logAt t i x ≠ logAt t i y) :
    1/(1000000*q) ≤ |logAt t i x - logAt t i y| := by
  have hp := unitPoint_at t (unit_mul hx (reciprocal_unit hy)) i
  rw [logAt_mul h hx (reciprocal_unit hy), logAt_mul h hx (reciprocal_unit hy),
      logAt_reciprocal h hy, logAt_reciprocal h hy,← sub_eq_add_neg,← sub_eq_add_neg] at hp
  exact hq.2 _ _ hp hs (sub_ne_zero.mpr he)


private theorem rel_smaller {a b Q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 < Q) (hs : 1/Q ≤ |Real.log a - Real.log b|) :
    b ≤ (Q+1) * |a-b| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)),neg_sub,
    ← Real.log_div (ha.trans_le hab).ne' ha.ne'] at hs
  have he := hs.trans (Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha))
  rw [le_sub_iff_add_le] at he
  rw [abs_of_nonpos (sub_nonpos.mpr hab)]
  field_simp at he
  linarith

private theorem relative {a b Q : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ b) (hq : 0 < Q)
    (hs : Real.log |a| ≠ Real.log |b| → 1/Q ≤ abs (Real.log |a| - Real.log |b|)) :
    |a| ≤ (Q+1) * |a-b| := by
  by_cases he : Real.log |a| = Real.log |b|
  · have ht : |a| = |b| := Real.log_injOn_pos (abs_pos.mpr ha) (abs_pos.mpr hb) he
    have hn := (abs_eq_abs.mp ht).resolve_left hne
    rw [show a-b = 2*a by linarith,abs_mul,abs_of_pos (show 0 < (2:ℝ) by norm_num)]
    nlinarith [abs_nonneg a]
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by positivity))
  rcases le_total |a| |b| with hr|hr
  · exact hr.trans (rel_smaller (abs_pos.mpr ha) hr hq (hs he))
  · rw [abs_sub_comm |a|]
    exact rel_smaller (abs_pos.mpr hb) hr hq
      ((hs he).trans_eq (abs_sub_comm _ _))

noncomputable def ratio (q : ℕ) : ℝ := 1000000*(q:ℝ)+1

include h in
theorem place_relative {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 3) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q) (hne : x ≠ y) :
    |realPlaces t i x| ≤ ratio q * |realPlaces t i x - realPlaces t i y| := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.1
  exact relative (Q:=1000000*(q:ℝ)) (place_ne h hx i) (place_ne h hy i) (fun he => hne (place_inj h i he))
    (by positivity) (logAt_gap h hq hx hy i hs)

include h in
theorem place_relative_add {q : ℕ} (hq : scaleGood t q)
    (hx : (normForm x).natAbs = 1) (hy : (normForm y).natAbs = 1)
    (i : Fin 3) (hs : |logAt t (next i) x - logAt t (next i) y| ≤ q) (hne : x ≠ -y) :
    |realPlaces t i x| ≤ ratio q * |realPlaces t i x + realPlaces t i y| := by
  have hy' : (normForm (-y)).natAbs = 1 := by simpa using hy
  have hs' : |logAt t (next i) x - logAt t (next i) (-y)| ≤ q := by
    simpa [logAt] using hs
  simpa only [map_neg, sub_neg_eq_add] using place_relative h hq hx hy' i hs' hne

end Cubic169.Word

/-!
Integer bins on the logarithmic axes, with a fixed multiplicity bound
on every pair of bins. Only the size and diameter of the unit pool enter.
-/

namespace Cubic169.Word
open Finset
open scoped Classical

variable {U : Type*} [Fintype U] {v : U → Triple} {t D : ℝ} {q m s n : ℕ}

structure Window (t : ℝ) (q : ℕ) (v : U → Triple) : Prop where
  root : t^3 = t^2+4*t+1
  inj : Function.Injective v
  unit : ∀ x, (normForm (v x)).natAbs = 1
  size : ∀ i x, 2 * |logAt t i (v x)| ≤ q

noncomputable def bin (t : ℝ) (v : U → Triple) (i : Fin 3) (x : U) :=
  ⌊logAt t i (v x)⌋

def around (s : ℕ) (b : ℤ) := Icc (b-(s:ℤ)) (b+(s:ℤ))

theorem around_card (s : ℕ) (b : ℤ) : (around s b).card = 2*s+1 := by
  unfold around
  rw [Int.card_Icc]
  omega

def width (s : ℕ) := 11979 * (2*s+1)

theorem width_pos (s : ℕ) : 0 < width s := by unfold width; positivity

theorem width_large (s : ℕ) : 11979 ≤ width s := by unfold width; omega

private theorem bin_bound {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (he : |a| ≤ D*|b|) :
    ⌊Real.log |a|⌋ ≤ ⌊Real.log |b|⌋+(s:ℤ) := by
  have hl := Real.log_le_log (abs_pos.mpr ha) he
  rw [Real.log_mul hd.ne' (abs_ne_zero.mpr hb)] at hl
  rw [← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  linarith [Int.lt_floor_add_one (Real.log |b|)]

namespace Window
variable (H : Window t q v)

omit [Fintype U] in
include H in
theorem calibrated : Fourth.calibrated (fun i x => realPlaces t i (v x)) :=
  ⟨fun x => places_unit H.root (H.unit x),
    fun _ _ h => places_separate H.root (H.inj.ne h)⟩

include H in
theorem joint (i j : Fin 3) (hne : i ≠ j) (a b : ℤ) :
    (univ.filter fun x => bin t v i x = a ∧ bin t v j x = b).card ≤ 1331 := by
  apply Fourth.box H.calibrated _ hne (Real.exp_pos (a:ℝ)) (Real.exp_pos (b:ℝ))
  intro x hx
  obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
  exact ⟨Fourth.log_window (place_ne H.root (H.unit x) _) ha,
    Fourth.log_window (place_ne H.root (H.unit x) _) hb⟩

include H in
theorem at_most (i j : Fin 3) (hne : i ≠ j) (T : Finset U) (A B : Finset ℤ)
    (hA : ∀ x ∈ T, bin t v i x ∈ A) (hB : ∀ x ∈ T, bin t v j x ∈ B) :
    T.card ≤ 1331 * (A.card * B.card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun x => (bin t v i x,bin t v j x))
    (fun x hx => mem_product.mpr ⟨hA _ hx,hB _ hx⟩)
  rintro ⟨a,b⟩ _
  apply le_trans _ (H.joint i j hne a b)
  apply card_le_card
  exact fun _ hx => mem_filter.mpr ⟨mem_univ _,Prod.mk.inj (mem_filter.mp hx).2⟩

omit [Fintype U] in
include H in
theorem fits (i : Fin 3) (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (x y : U)
    (he : CubicCount.Near D (realPlaces t i (v x)) (realPlaces t i (v y))) :
    bin t v i x ∈ around s (bin t v i y) := by
  have h₁ := place_ne H.root (H.unit x) i
  have h₂ := place_ne H.root (H.unit y) i
  exact mem_Icc.mpr ⟨sub_le_iff_le_add.mpr (bin_bound h₂ h₁ hd hs he.2),
    bin_bound h₁ h₂ hd hs he.1⟩

omit [Fintype U] in
include H in
theorem mem (i : Fin 3) (x : U) : bin t v i x ∈ around q 0 := by
  have hh := H.size i x
  unfold bin around
  rw [mem_Icc, Int.le_floor,← Int.lt_add_one_iff,Int.floor_lt]
  push_cast
  constructor <;> linarith [le_abs_self (logAt t i (v x)),neg_le_abs (logAt t i (v x)),
    (show 0 ≤ (q:ℝ) by positivity)]

include H in
theorem bins (hq : 1 ≤ q) (i : Fin 3) :
    (univ.image (bin t v i)).card ≤ width s * q := by
  have h : univ.image (bin t v i) ⊆ around q 0 := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact H.mem i x
  apply (card_le_card h).trans
  rw [around_card]
  exact le_trans (by omega : 2*q+1 ≤ 11979*q) (Nat.mul_le_mul_right _ (width_large s))

include H in
theorem total : Fintype.card U ≤ 1331 * ((2*q+1)*(2*q+1)) := by
  rw [← card_univ]
  have hh := H.at_most 0 1 (by decide) univ (around q 0) (around q 0)
    (fun x _ => H.mem 0 x) (fun x _ => H.mem 1 x)
  rwa [around_card] at hh

include H in
theorem total_bound (hq : 1 ≤ q) : Fintype.card U ≤ width s * q^2 := by
  apply H.total.trans
  calc
    _ ≤ 1331 * ((3*q)*(3*q)) := by gcongr <;> omega
    _ = 11979 * q^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (width_large s)

include H in
theorem strip (hq : 1 ≤ q) (i : Fin 3) (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (y : U) :
    (univ.filter fun x => CubicCount.Near D (realPlaces t i (v x))
       (realPlaces t i (v y))).card ≤ width s * q := by
  obtain ⟨j,hij⟩ := (show ∀ i : Fin 3, ∃ j, i ≠ j by decide) i
  apply (H.at_most i j hij _ (around s (bin t v i y)) (around q 0)
    (fun x hx => H.fits i hd hs _ _ (mem_filter.mp hx).2) (fun x _ => H.mem j x)).trans
  rw [around_card,around_card]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : 2*q+1 ≤ 3*q))).trans
  unfold width
  nlinarith

noncomputable def axis (H : Window t q v) (hq : 1 ≤ q)
    (hd : 0 < D) (hs : Real.log D ≤ (s:ℝ)) (i : Fin 3) :
    CubicCount.Axis (fun x => realPlaces t i (v x)) D q (width s) where
  bin := bin t v i
  around := around s
  bins := H.bins hq i
  band := by intro b; rw [around_card]; unfold width; omega
  fits := H.fits i hd hs
  strip := H.strip hq i hd hs
  total := H.total_bound hq

omit [Fintype U] in
include H in
theorem span (i : Fin 3) (x y : U) :
    |logAt t i (v x) - logAt t i (v y)| ≤ q := by
  apply (abs_sub _ _).trans
  linarith [H.size i x,H.size i y]

omit [Fintype U] in
include H in
theorem relative (hq : scaleGood t q) (i : Fin 3) :
    CubicCount.Separated (fun x => realPlaces t i (v x)) (ratio q) :=
  ⟨(place_inj H.root i).comp H.inj, fun x y h => place_relative H.root hq
    (H.unit x) (H.unit y) i (H.span _ _ _) (H.inj.ne h)⟩

omit [Fintype U] in
include H in
theorem true_opp {x y : U} (he : realPlaces t 0 (v x) + realPlaces t 0 (v y) = 0) :
    v x + v y = 0 := by
  apply place_inj H.root 0
  rw [map_zero,map_add]
  exact he

omit [Fintype U] in
include H in
theorem same_opp {x y : U} (he : realPlaces t 0 (v x) + realPlaces t 0 (v y) = 0)
    (i : Fin 3) : realPlaces t i (v x) + realPlaces t i (v y) = 0 := by
  rw [← map_add,H.true_opp he,map_zero]

omit [Fintype U] in
include H in
theorem relative_add (hq : scaleGood t q) (i : Fin 3) (x y : U)
    (hne : realPlaces t 0 (v x) + realPlaces t 0 (v y) ≠ 0) :
    |realPlaces t i (v x)| ≤ ratio q *
      |realPlaces t i (v x) + realPlaces t i (v y)| := by
  apply place_relative_add H.root hq (H.unit x) (H.unit y) i (H.span _ _ _)
  rintro he
  rw [he,map_neg,neg_add_cancel] at hne
  exact hne rfl

end Window

noncomputable def gapSize (n q : ℕ) := (4*(n:ℝ)+8) * ratio q

theorem gapScale (n q : ℕ) : CubicCount.Scale n (ratio q) (gapSize n q) :=
  ⟨by unfold ratio; linarith [(show 0 ≤ (q:ℝ) by positivity)],le_rfl⟩

structure Budget (n q s N : ℕ) : Prop where
  log_gap : Real.log (gapSize n q) ≤ (s:ℝ)
  space : (width s)^30 * q^9 * (2*(n+1))^20 * (n+2)^5 ≤ N^5

noncomputable def Window.alphabet (H : Window t q v) (hq : scaleGood t q)
    (h : Budget n q s (Fintype.card U)) : CubicCount.Alphabet U n where
  f := fun x => realPlaces t 0 (v x)
  g := fun x => realPlaces t 1 (v x)
  R := ratio q
  D := gapSize n q
  L := q
  W := width s
  first := H.axis hq.1 (gapScale n q).pos h.log_gap 0
  second := H.axis hq.1 (gapScale n q).pos h.log_gap 1
  joint := fun a b => (H.joint 0 1 (by decide) a b).trans
    ((by decide : 1331 ≤ 11979).trans (width_large s))
  scale := gapScale n q
  sep₁ := H.relative hq 0
  sep₂ := H.relative hq 1
  hL := hq.1
  hW := width_pos s
  opp := fun _ _ he => H.same_opp he 1
  rel₁ := H.relative_add hq 0
  rel₂ := H.relative_add hq 1
  room := h.space

theorem Window.vanishes (H : Window t q v) (hq : scaleGood t q)
    (h : Budget n q s (Fintype.card U)) {w : ℕ → U}
    (hz : ∑ i ∈ range n, v (w i) = 0) : (H.alphabet hq h).Vanishes w := by
  change (∑ i ∈ range n, realPlaces t 0 (v (w i))) = 0 ∧
      (∑ i ∈ range n, realPlaces t 1 (v (w i))) = 0
  rw [← map_sum,hz,map_zero,← map_sum,hz,map_zero]
  exact ⟨rfl,rfl⟩

end Cubic169.Word

/-!
The local frequency multiplicity is bounded by growing a fiber through
short powers of a unit. Distinct local residues of those powers guarantee
disjoint translates. The same argument works for arbitrary shaped windows.
-/

namespace Cubic169.Word
open Finset
open scoped Classical

variable {U K : Type*} [Fintype U] [Field K] {v : U → Triple} {t : ℝ}
  {q m s n : ℕ} {u z : Triple}

def power (u : Triple) : ℕ → Triple
  | 0 => one
  | n+1 => prod u (power u n)

theorem power_unit (hu : (normForm u).natAbs = 1) (n : ℕ) :
    (normForm (power u n)).natAbs = 1 := by
  induction n with
  | zero => simp [power]
  | succ n ih => exact unit_mul hu ih

theorem logAt_power (h : t^3 = t^2+4*t+1) (hu : (normForm u).natAbs = 1) (i : Fin 3) (n : ℕ) :
    logAt t i (power u n) = n * logAt t i u := by
  induction n with
  | zero => fin_cases i <;> norm_num [power,logAt,realPlaces,ev,rotation,rotate,one]
  | succ n ih =>
    rw [power, logAt_mul h hu (power_unit hu _), ih]
    push_cast
    ring

structure Residue (K : Type*) [Field K] where
  map : Triple →+ K
  one : map one = 1
  mul : ∀ a b, map (prod a b) = map a * map b

namespace Residue
variable (ρ : Residue K)

theorem unit_ne (hu : (normForm u).natAbs = 1) : ρ.map u ≠ 0 := by
  obtain ⟨v,hv,_⟩ := inverse_exists hu
  intro h
  have he := ρ.mul v u
  rw [hv,ρ.one,h,mul_zero] at he
  exact one_ne_zero he

theorem map_power (u : Triple) (n : ℕ) : ρ.map (power u n) = ρ.map u ^ n := by
  induction n with
  | zero => rw [power,ρ.one,pow_zero]
  | succ n ih => rw [power,ρ.mul,ih,pow_succ']

structure Long (ρ : Residue K) (t : ℝ) (q m : ℕ) (u : Triple) : Prop where
  unit : (normForm u).natAbs = 1
  size : ∀ i, 2 * m * |logAt t i u| ≤ q
  order : m ≤ orderOf (ρ.map u)

variable {ρ}

theorem Long.inj (h : ρ.Long t q m u) :
    Function.Injective (fun i : Fin m => ρ.map (power u i.val)) := by
  intro i j he
  simp only [map_power] at he
  exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_le h.order) (j.isLt.trans_le h.order) he)

theorem Long.fiber_window (h : ρ.Long t q m u) (H : Window t q v)
    (hz : ρ.map z ≠ 0) (b : K) :
    Window t (2*q) (fun a :
        (univ.filter fun x => ρ.map (prod z (v x)) = b) × Fin m =>
      prod (power u a.2.val) (v a.1.val)) := by
  refine ⟨H.root,?_,fun a => unit_mul (power_unit h.unit _) (H.unit _),?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    change prod (power u i.val) (v x.val) = prod (power u j.val) (v y.val) at he
    have he' : ρ.map (v x.val) = ρ.map (v y.val) := by
      apply mul_left_cancel₀ hz
      rw [← ρ.mul,← ρ.mul,(mem_filter.mp x.property).2,(mem_filter.mp y.property).2]
    have hh := congrArg ρ.map he
    rw [ρ.mul,ρ.mul,he'] at hh
    have hij : i = j := h.inj (mul_right_cancel₀ (ρ.unit_ne (H.unit _)) hh)
    subst j
    obtain ⟨r,hr,_⟩ := inverse_exists (power_unit h.unit i.val)
    have ht := congrArg (prod r) he
    rw [← prod_assoc,← prod_assoc,hr,one_prod,one_prod] at ht
    exact Prod.ext (Subtype.ext (H.inj ht)) rfl
  · rintro i ⟨x,j⟩
    change 2 * |logAt t i (prod (power u j.val) (v x.val))| ≤ (↑(2*q:ℕ):ℝ)
    rw [logAt_mul H.root (power_unit h.unit _) (H.unit _),logAt_power H.root h.unit]
    push_cast
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [abs_mul,Nat.abs_cast]
    have hle : 2 * (j.val:ℝ) * |logAt t i u| ≤ q := by
      apply le_trans _ (h.size i)
      gcongr
      exact j.isLt.le
    linarith [H.size i x.val]

theorem Long.fiber (h : ρ.Long t q m u) (H : Window t q v) (hz : ρ.map z ≠ 0)
    (hm : 0 < m) (hq : 1 ≤ q) (b : K) :
    (univ.filter fun x => ρ.map (prod z (v x)) = b).card ≤ 33275*q^2 / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hc := (h.fiber_window H hz b).total
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hc
  apply hc.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 2*(2*q)+1 ≤ 5*q)
    (by omega : 2*(2*q)+1 ≤ 5*q))).trans
  exact le_of_eq (by ring)

theorem Long.local_bound (h : ρ.Long t q m u) (H : Window t q v)
    (hz : ρ.map z ≠ 0) (hm : 0 < m) (hq : scaleGood t q)
    (hb : Budget n q s (Fintype.card U)) (hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m) :
    (H.alphabet hq hb).Local (fun x => ρ.map (prod z (v x))) := by
  refine ⟨?_,_,h.fiber H hz hm hq.1,?_⟩
  · intro x y he
    rw [ρ.mul,ρ.mul,← mul_add,← map_add,H.true_opp he,map_zero,mul_zero]
  · apply Nat.le_of_mul_le_mul_right _ hm
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans hf

end Residue
end Cubic169.Word

/-!
One choice of geometric parameters for all short lengths. The letter tags
are arbitrary finite residue homomorphisms, applied after multiplication
by the prescribed displacement z.
-/

namespace Cubic169.Word
open Finset
open scoped Classical

variable {U ι : Type*} [Fintype U] {v : U → Triple} {t : ℝ}
  {q m s n k N l : ℕ} {u z : Triple}

theorem Budget.mono (h : Budget n q s N) (hl : l ≤ n) : Budget l q s N := by
  refine ⟨(Real.log_le_log (gapScale l q).pos ?_).trans h.log_gap,?_⟩
  · unfold gapSize ratio
    gcongr
  · apply le_trans _ h.space
    gcongr

theorem Budget.of_size {A : ℕ} (hq : 1 ≤ q)
    (hl : Real.log (gapSize n q) ≤ (s:ℝ)) (hN : q^2 ≤ A*N)
    (hr : (width s)^30 * (2*(n+1))^20 * (n+2)^5 * A^5 ≤ q) :
    Budget n q s N := by
  have ha : 0 < A := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at hN
    exact (show 0 < q^2 from by positivity).not_ge hN
  refine ⟨hl,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < A^5)
  calc
    _ = ((width s)^30 * (2*(n+1))^20 * (n+2)^5 * A^5)*q^9 := by ring
    _ ≤ q*q^9 := Nat.mul_le_mul_right _ hr
    _ = (q^2)^5 := by ring
    _ ≤ (A*N)^5 := Nat.pow_le_pow_left hN _
    _ = _ := by ring

theorem fiber_room {A : ℕ} (hN : q^2 ≤ A*N)
    (hM : 33275 * A * (n+2)^6 ≤ m) : (n+2)^6 * (33275*q^2) ≤ N*m := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)).trans
  apply le_trans _ (Nat.mul_le_mul_left N hM)
  exact le_of_eq (by ring)

variable {α : Type*} [Nonempty U] {X : ℕ → α → U} {T : Finset α}

theorem Window.raw (H : Window t q v) (hq : scaleGood t q)
    (hb : Budget l q s (Fintype.card U)) (hN : n ≤ l)
    (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * (T.card:ℝ) ≤ (64 * a^2 * Fintype.card U * ((n:ℝ)+1))^k :=
  (H.alphabet hq (hb.mono hN)).normalized_raw_zero a hn hinj
    (fun x hx => H.vanishes hq _ (hz x hx))

variable {K : ι → Type*} [∀ i, Field (K i)] {ρ : ∀ i, Residue (K i)}

def tags (ρ : ∀ i, Residue (K i)) (z : Triple) (v : U → Triple) (x : U) (i : ι) :=
  (ρ i).map (prod z (v x))

structure Suitable (v : U → Triple) (ρ : ∀ i, Residue (K i)) (z : Triple)
    (t : ℝ) (q s l m : ℕ) (u : Triple) : Prop where
  window : Window t q v
  good : scaleGood t q
  budget : Budget l q s (Fintype.card U)
  long : ∀ i, (ρ i).Long t q m u
  displacement : ∀ i, (ρ i).map z ≠ 0
  positive : 0 < m
  room : (l+2)^6 * (33275*q^2) ≤ Fintype.card U * m

open CubicCount

theorem Suitable.compressed [Fintype ι] [DecidableEq ι] [∀ i,Fintype (K i)]
    (h : Suitable v ρ z t q s l m u) (hB : 0 < reciprocalSum K)
    (hN : n ≤ l) (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ T, ∑ i ∈ range n, v (X i x) = 0) :
    a^n * ((∑ x ∈ T, ((origins (tags ρ z v) n (fun i => X i x)).card:ℝ)) /
      Fintype.card (∀ i, K i)) ≤
      ((n:ℝ)+2)^2 * Alphabet.weightMax n (Real.exp (-(reciprocalSum K))) *
        (Alphabet.decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k := by
  have hf : (n+2)^6 * (33275*q^2) ≤ Fintype.card U * m := by
    apply le_trans _ h.room
    gcongr
  exact (h.window.alphabet h.good (h.budget.mono hN)).normalized_compressed_zero
    (tag:=tags ρ z v) a hB (fun i => (h.long i).local_bound h.window
      (h.displacement i) h.positive h.good (h.budget.mono hN) hf) hn hinj
    (fun x hx => h.window.vanishes h.good _ (hz x hx))

end Cubic169.Word

end

section

/-!
# An explicit fourth-moment inequality for cubic unit sums

Orthogonality is needed only at the nonzero four-term sums. The result
applies at fixed additive translates and for sums over a single residue
field whenever reduction introduces no extra four-term relation.
-/

namespace Cubic169.Fourth

open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def relations (v : X → Triple) : Finset (I → X) :=
  univ.filter fun w => ∑ i, v (w i) = 0

def budget (K d : ℕ) : ℕ :=
  576 * (1331 * d * d + (1331*(2*K+1)) * (1331*(2*K+1)) * d)

theorem energy {v : X → Triple} (hv : Function.Injective v)
    (hn : ∀ x, (normForm (v x)).natAbs = 1)
    {t : ℝ} (ht : t^3 = t^2+4*t+1) {K : ℕ}
    (hk : ∀ i x, |Real.log (|realPlaces t i (v x)|)| ≤ (K:ℝ)) :
    (relations v).card ≤ budget K (Fintype.card X) := by
  let f : J → X → ℝ := fun i x => realPlaces t i (v x)
  have h : calibrated f :=
    ⟨fun x => places_unit ht (hn x),fun _ _ hxy => places_separate ht (hv.ne hxy)⟩
  have hz : ∀ w ∈ relations v, ∑ i, v (w i) = 0 := fun _ hw => (mem_filter.mp hw).2
  apply quad_count hv (relations v) hz _ (one_strip h hk) (pair_strip h)
  intro w hw i
  change ∑ k, realPlaces t i (v (w k)) = 0
  rw [← map_sum,hz w hw,map_zero]

lemma fourth_expand (v : X → Triple) (e : Equiv.Perm X) (he : ∀ x, v (e x) = -v x)
    (χ : AddChar Triple ℂ) (hχ : ∀ x, ‖χ (v x)‖ = 1) :
    (↑(‖∑ x, χ (v x)‖ ^ 4) : ℂ) = ∑ w : I → X, χ (∑ i, v (w i)) := by
  let z := ∑ x, χ (v x)
  have hz : conj z = z := by
    unfold z
    rw [map_sum]
    apply Fintype.sum_equiv e
    intro x
    rw [he,AddChar.map_neg_eq_inv,Complex.inv_eq_conj (hχ x)]
  have hs : (↑(‖z‖ ^ 2) : ℂ) = z^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hz,sq]
  calc
    _ = (↑(‖z‖ ^ 2) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow,← pow_mul]
    _ = (∑ x, χ (v x)) ^ 4 := by rw [hs,← pow_mul]
    _ = _ := by
      rw [Fintype.sum_pow]
      apply sum_congr rfl
      intro w _
      simp [I, Fin.sum_univ_succ, Fin.prod_univ_succ, AddChar.map_add_eq_mul]

theorem moment_identity (v : X → Triple) (e : Equiv.Perm X)
    (he : ∀ x, v (e x) = -v x) (χ : Y → AddChar Triple ℂ)
    (hχ : ∀ y x, ‖χ y (v x)‖ = 1)
    (ho : ∀ w : I → X, ∑ i, v (w i) ≠ 0 → ∑ y, χ y (∑ i, v (w i)) = 0) :
    ∑ y, ‖∑ x, χ y (v x)‖ ^ 4 =
      ((relations v).card : ℝ) * (Fintype.card Y : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [fourth_expand v e he _ (hχ _)]
  rw [sum_comm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  calc
    _ = ∑ w : I → X, if (∑ i, v (w i)) = 0 then (Fintype.card Y : ℂ) else 0 := by
      apply sum_congr rfl
      intro w _
      split
      · next h => simp [h]
      · next h => exact ho w h
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem moment {v : X → Triple} (hv : Function.Injective v)
    (hn : ∀ x, (normForm (v x)).natAbs = 1)
    {t : ℝ} (ht : t^3 = t^2+4*t+1) {K : ℕ}
    (hk : ∀ i x, |Real.log (|realPlaces t i (v x)|)| ≤ (K:ℝ))
    (e : Equiv.Perm X) (he : ∀ x, v (e x) = -v x) (χ : Y → AddChar Triple ℂ)
    (hχ : ∀ y x, ‖χ y (v x)‖ = 1)
    (ho : ∀ w : I → X, ∑ i, v (w i) ≠ 0 → ∑ y, χ y (∑ i, v (w i)) = 0) :
    ∑ y, ‖∑ x, χ y (v x)‖ ^ 4 ≤
      (budget K (Fintype.card X) : ℝ) * (Fintype.card Y : ℝ) := by
  rw [moment_identity v e he χ hχ ho]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (energy hv hn ht hk)) (by positivity)

end
end Cubic169.Fourth

end

section

/-!
Fourier coefficient domination of finite matrix symbols. Products of
symbols are controlled entry by entry by the convolution of their
nonnegative majorants. The matrices need not commute.
-/

namespace Cubic169.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

/-- The complex number b is real and bounds the modulus of a. -/
structure Cap (a b : ℂ) : Prop where
  val : (b.re:ℂ) = b
  le : ‖a‖ ≤ b.re

namespace Cap
variable {a b c d : ℂ}

theorem nn (h : Cap a b) : 0 ≤ b.re := (norm_nonneg _).trans h.le

theorem norm (h : Cap a b) : ‖b‖ = b.re := by
  calc
    ‖b‖ = ‖(b.re:ℂ)‖ := by rw [h.val]
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h.nn]

theorem of_real {r : ℝ} (h : ‖a‖ ≤ r) : Cap a (r:ℂ) := ⟨rfl,h⟩

theorem of_nn {r : ℝ} (h : 0 ≤ r) : Cap (r:ℂ) r := by
  apply of_real
  rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h]

theorem zero : Cap 0 0 := ⟨by simp,by simp⟩
theorem one : Cap 1 1 := ⟨by simp,by simp⟩

theorem right (h : Cap a b) : Cap b b := ⟨h.val,h.norm.le⟩

theorem trans (h : Cap a b) (k : Cap b c) : Cap a c :=
  ⟨k.val,h.le.trans ((Complex.re_le_norm _).trans k.le)⟩

theorem add (h : Cap a b) (k : Cap c d) : Cap (a+c) (b+d) := by
  have he : b+d = ((b.re+d.re:ℝ):ℂ) := by rw [Complex.ofReal_add,h.val,k.val]
  rw [he]
  exact of_real ((norm_add_le _ _).trans (add_le_add h.le k.le))

theorem mul (h : Cap a b) (k : Cap c d) : Cap (a*c) (b*d) := by
  have he : b*d = ((b.re*d.re:ℝ):ℂ) := by rw [Complex.ofReal_mul,h.val,k.val]
  rw [he]
  apply of_real
  rw [norm_mul]
  exact mul_le_mul h.le k.le (norm_nonneg _) h.nn

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, Cap (f i) (g i)) :
    Cap (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [Complex.re_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => (h i hi).val
  · rw [Complex.re_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).le)

theorem eq_zero (h : Cap a 0) : a = 0 :=
  norm_le_zero_iff.mp (by simpa using h.le)

end Cap

abbrev Symbol (Γ H : Type*) [AddCommGroup Γ] := AddChar Γ ℂ → Matrix H H ℂ

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ]
  {A B C D : Symbol Γ H}

/-- Entrywise inverse Fourier coefficient. -/
def coeff (A : Symbol Γ H) (g : Γ) (x y : H) :=
  synth (fun ξ => A ξ x y) g

def Major (A B : Symbol Γ H) : Prop :=
  ∀ g x y, Cap (coeff A g x y) (coeff B g x y)

theorem mean_apply {ι : Type*} (s : Finset ι) (A : ι → Matrix H H ℂ) (x y : H) :
    (𝔼 i ∈ s, A i) x y = 𝔼 i ∈ s, A i x y := by
  rw [expect, Matrix.smul_apply,Matrix.sum_apply]
  rfl

theorem coeff_mean (A : Symbol Γ H) (x y : H) :
    coeff A 0 x y = (𝔼 ξ, A ξ) x y := by
  simp [coeff,synth,mean_apply]

@[simp] theorem coeff_zero (g : Γ) (x y : H) : coeff 0 g x y = 0 := by simp [coeff,synth]

theorem coeff_one [DecidableEq H] (g : Γ) (x y : H) :
    coeff 1 g x y = if g = 0 ∧ x = y then 1 else 0 := by
  by_cases h : x = y
  · simp only [coeff,Pi.one_apply,Matrix.one_apply,ite_eq_left h]
    simp only [h,and_true]
    exact synth_one g
  · simp [coeff,synth,h]

theorem coeff_add (A B : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (A+B) g x y = coeff A g x y + coeff B g x y := by
  simp only [coeff,synth,Pi.add_apply,Matrix.add_apply,add_mul,expect_add_distrib]

theorem coeff_scale (a : ℂ) (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (a • A) g x y = a * coeff A g x y := by
  simp only [coeff,synth,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_expect]

theorem coeff_sum (s : Finset ι) (A : ι → Symbol Γ H) (g : Γ) (x y : H) :
    coeff (∑ i ∈ s, A i) g x y = ∑ i ∈ s, coeff (A i) g x y := by
  simp only [coeff,synth,Finset.sum_apply,Matrix.sum_apply,sum_mul,expect_sum_comm]

theorem coeff_mul [Fintype H] (A B : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (A*B) g x y = ∑ z, ∑ u, coeff A u x z * coeff B (g-u) z y := by
  have he (z : H) := synth_mul (fun ξ => A ξ x z) (fun ξ => B ξ z y) g
  simp only [coeff,synth,Pi.mul_apply,Matrix.mul_apply,sum_mul,expect_sum_comm]
  apply sum_congr rfl
  intro z _
  exact he z

namespace Major

theorem right (h : Major A B) : Major B B :=
  fun g x y => (h g x y).right

theorem trans (h : Major A B) (k : Major B C) : Major A C :=
  fun g x y => (h g x y).trans (k g x y)

theorem zero : Major (0 : Symbol Γ H) 0 := by
  intro g x y
  rw [coeff_zero]
  exact Cap.zero

theorem one [DecidableEq H] : Major (1 : Symbol Γ H) 1 := by
  intro g x y
  rw [coeff_one]
  split
  · exact Cap.one
  · exact Cap.zero

theorem add (h : Major A B) (k : Major C D) : Major (A+C) (B+D) := by
  intro g x y
  rw [coeff_add,coeff_add]
  exact (h g x y).add (k g x y)

theorem scale (h : Major A B) {a : ℝ} (ha : 0 ≤ a) : Major ((a:ℂ) • A) ((a:ℂ) • B) := by
  intro g x y
  rw [coeff_scale,coeff_scale]
  exact (Cap.of_nn ha).mul (h g x y)

theorem sum {s : Finset ι} {f g : ι → Symbol Γ H} (h : ∀ i ∈ s, Major (f i) (g i)) :
    Major (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro u x y
  rw [coeff_sum,coeff_sum]
  exact Cap.sum fun i hi => h i hi u x y

theorem mul [Fintype H] (h : Major A B) (k : Major C D) : Major (A*C) (B*D) := by
  intro g x y
  rw [coeff_mul,coeff_mul]
  exact Cap.sum fun z _ => Cap.sum fun u _ => (h u x z).mul (k (g-u) z y)

theorem pow [Fintype H] [DecidableEq H] (h : Major A B) (n : ℕ) :
    Major (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Major
end
end Cubic169.Small

end

section

/-!
Averaging over shifts multiplies each Fourier coefficient by the
corresponding scalar character average. This applies to any finite
mixture, including mixtures of different residue-character lines.
-/

namespace Cubic169.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H ι : Type*} [AddCommGroup Γ] [Fintype Γ]
  {A B C : Symbol Γ H} {d e ε : ℝ}

def shift (ψ : AddChar Γ ℂ) (A : Symbol Γ H) : Symbol Γ H := fun ξ => A (ξ+ψ)

theorem coeff_shift (ψ : AddChar Γ ℂ) (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (shift ψ A) g x y = ψ g * coeff A g x y := by
  have he := Equiv.sum_comp (Equiv.addRight ψ)
    (fun ξ => A ξ x y * ξ (-g))
  simp only [coeff, synth, shift, expect_eq_sum_div_card]
  rw [← he,← mul_div_assoc,mul_sum]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro ξ _
  change _ = ψ g * (A (ξ + ψ) x y * (ξ+ψ) (-g))
  rw [AddChar.add_apply]
  rw [show ψ g * (A (ξ+ψ) x y * (ξ (-g) * ψ (-g))) =
    A (ξ+ψ) x y * ξ (-g) * (ψ g * ψ (-g)) by ring,
    ← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one,mul_one]

def multiplier (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ) (g : Γ) :=
  ∑ i ∈ s, (w i:ℂ) * p i g

def mix (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ) (A : Symbol Γ H) :
    Symbol Γ H := ∑ i ∈ s, (w i:ℂ) • shift (p i) A

theorem coeff_mix (s : Finset ι) (p : ι → AddChar Γ ℂ) (w : ι → ℝ)
    (A : Symbol Γ H) (g : Γ) (x y : H) :
    coeff (mix s p w A) g x y = multiplier s p w g * coeff A g x y := by
  rw [mix, coeff_sum, multiplier,sum_mul]
  simp only [coeff_scale, coeff_shift,mul_assoc]

omit [Fintype Γ] in
theorem multiplier_zero {s : Finset ι} (p : ι → AddChar Γ ℂ) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) : multiplier s p w 0 = 1 := by
  simp [multiplier,← Complex.ofReal_sum,hw]

theorem point_mean {A : Symbol Γ H} (hn : ∀ g, g ≠ 0 → ∀ x y, coeff A g x y = 0)
    (ξ : AddChar Γ ℂ) : A ξ = 𝔼 ψ, A ψ := by
  apply Matrix.ext
  intro x y
  rw [← coeff_mean]
  have he : (∑ g, coeff A g x y * ξ g) = A ξ x y := wave_synth (fun ψ => A ψ x y) ξ
  rw [← he,sum_eq_single 0]
  · rw [AddChar.map_zero_eq_one,mul_one]
  · exact fun g _ h => by rw [hn g h,zero_mul]
  · simp

variable {s : Finset ι} {p : ι → AddChar Γ ℂ} {w : ι → ℝ}

theorem mix_eq_mean (hw : ∑ i ∈ s, w i = 1)
    (hz : ∀ g, g ≠ 0 → ∀ x y, coeff A g x y ≠ 0 → multiplier s p w g = 0)
    (ξ : AddChar Γ ℂ) : mix s p w A ξ = 𝔼 ψ, A ψ := by
  have h : ∀ g, g ≠ 0 → ∀ x y, coeff (mix s p w A) g x y = 0 := by
    intro g hg x y
    rw [coeff_mix]
    by_cases he : coeff A g x y = 0
    · rw [he,mul_zero]
    · rw [hz g hg x y he,zero_mul]
  rw [point_mean h]
  apply Matrix.ext
  intro x y
  rw [← coeff_mean,← coeff_mean,coeff_mix,multiplier_zero _ hw,one_mul]

variable [DecidableEq H]

/-- Bound for the diagonal and exact vanishing off the diagonal after averaging. -/
def MeanCap (A : Symbol Γ H) (d : ℝ) : Prop :=
  ∀ x y, ‖coeff A 0 x y‖ ≤ if x = y then d else 0

theorem MeanCap.mono (h : MeanCap A d) (he : d ≤ e) : MeanCap A e := by
  intro x y
  exact (h x y).trans (by split <;> simp [he])

theorem MeanCap.of_major (h : MeanCap B d) (hh : Major A B) : MeanCap A d := by
  intro x y
  exact (hh 0 x y).le.trans ((Complex.re_le_norm _).trans (h x y))

theorem MeanCap.add (h : MeanCap A d) (k : MeanCap B e) : MeanCap (A+B) (d+e) := by
  intro x y
  rw [coeff_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (h x y) (k x y)).trans
  split <;> simp

theorem MeanCap.scale (h : MeanCap A d) (he : 0 ≤ e) : MeanCap ((e:ℂ) • A) (e*d) := by
  intro x y
  rw [coeff_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  apply (mul_le_mul_of_nonneg_left (h x y) he).trans
  split <;> simp

theorem MeanCap.sum {f : ι → Symbol Γ H} {b : ι → ℝ} (h : ∀ i ∈ s, MeanCap (f i) (b i)) :
    MeanCap (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  intro x y
  rw [coeff_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i hi => h i hi x y).trans
  by_cases he : x = y <;> simp [he]

theorem MeanCap.zero : MeanCap (0 : Symbol Γ H) 0 := by
  intro x y
  simp

theorem MeanCap.one : MeanCap (1 : Symbol Γ H) 1 := by
  intro x y
  rw [coeff_one]
  by_cases he : x = y <;> simp [he]

theorem Major.averaged (h : Major A B) (he : 0 ≤ ε)
    (hm : MeanCap A d) (hw : ∑ i ∈ s, w i = 1)
    (hh : ∀ g, g ≠ 0 → ∀ x y, coeff B g x y ≠ 0 → ‖multiplier s p w g‖ ≤ ε) :
    Major (mix s p w A) ((d:ℂ) • (1 : Symbol Γ H) + (ε:ℂ) • B) := by
  intro g x y
  rw [coeff_mix,coeff_add,coeff_scale,coeff_scale, coeff_one]
  by_cases hg : g = 0
  · subst g
    rw [multiplier_zero _ hw,one_mul]
    have hz : Cap (coeff A 0 x y) ((d:ℂ) * if (0:Γ) = 0 ∧ x = y then 1 else 0) := by
      have hh' := Cap.of_real (hm x y)
      by_cases hxy : x = y <;> simpa [hxy] using hh'
    have hh' : Cap 0 ((ε:ℂ) * coeff B 0 x y) :=
      by simpa only [zero_mul] using (show Cap 0 (ε:ℂ) from Cap.of_real (by simpa using he)).mul (h.right 0 x y)
    simpa only [add_zero] using hz.add hh'
  simp only [hg,false_and,ite_false,mul_zero,zero_add]
  by_cases hz : coeff B g x y = 0
  · have hz' := (show Cap (coeff A g x y) 0 from hz ▸ h g x y).eq_zero
    rw [hz,hz',mul_zero,mul_zero]
    exact Cap.zero
  exact (Cap.of_real (hh g hg x y hz)).mul (h g x y)

end
end Cubic169.Small

end

section

/-!
The zero coefficient of a mixed product is bounded using the moments of
one uncompressed symbol. At each stage we only retain the running exponent
of that symbol. The scalar binomial factor accounts for the zero blocks.
-/

namespace Cubic169.Small
open Finset Fejer
open scoped Classical BigOperators ComplexConjugate
noncomputable section

variable {Γ H ι ι' : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype H] [DecidableEq H]
  {D A : Symbol Γ H} {d e R : ℝ} {n l : ℕ} {s : Finset ι} {u : ι → ℕ} {c : ι → ℝ}

/-- An arbitrary positive mixture of even powers. -/
def blend (s : Finset ι) (u : ι → ℕ) (c : ι → ℝ) (D : Symbol Γ H) :=
  ∑ i ∈ s, (c i:ℂ) • D^(2*u i)

theorem Major.blend (h : Major D D) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Major (blend s u c D) (blend s u c D) :=
  Major.sum fun i hi => (h.pow _).scale (hc i hi)

theorem extend_powers (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e) (a b : ℕ) (hab : b+a*l ≤ n*l) :
    MeanCap (D^(2*b) * ((d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D)^a)
      (R^b * (d + e * (∑ i ∈ s, c i * R^(u i)))^a) := by
  induction a generalizing b with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,mul_one]
    exact hD _ (by omega)
  | succ a ih =>
    rw [Nat.succ_mul] at hab
    let B := (d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D
    let r := d + e * ∑ i ∈ s, c i * R^(u i)
    have h₁ : MeanCap ((d:ℂ) • (D^(2*b) * B^a)) (d * (R^b * r^a)) :=
      (ih b (by omega)).scale hd
    have h₂ : MeanCap ((e:ℂ) • (D^(2*b) * blend s u c D * B^a))
        (e * (∑ i ∈ s, c i * (R^(b+u i) * r^a))) := by
      apply MeanCap.scale _ he
      unfold blend
      rw [Finset.mul_sum,Finset.sum_mul]
      apply MeanCap.sum
      intro i hi
      rw [mul_smul_comm,smul_mul_assoc,← pow_add,← Nat.mul_add]
      exact (ih (b+u i) (by have := hu _ hi; omega)).scale (hc _ hi)
    rw [pow_succ',← mul_assoc,mul_add,add_mul,mul_smul_comm,mul_one,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
    apply (h₁.add h₂).mono
    apply le_of_eq
    change d * (R^b * r^a) + e * (∑ i ∈ s, c i * (R^(b+u i) * r^a)) = R^b * r^(a+1)
    rw [show (∑ i ∈ s, c i * (R^(b+u i) * r^a)) =
      (∑ i ∈ s, c i * R^(u i)) * (R^b * r^a) from by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [pow_add]
        ring]
    rw [pow_succ]
    unfold r
    ring

theorem blend_power_bound (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : Major A ((d:ℂ) • (1 : Symbol Γ H) + (e:ℂ) • blend s u c D)) :
    MeanCap (A^n) ((d + e * (∑ i ∈ s, c i * R^(u i)))^n) := by
  apply MeanCap.of_major _ (h.pow _)
  simpa only [Nat.mul_zero,pow_zero,one_mul] using
    extend_powers hD hc hu hd he n 0 (by omega)

theorem blend_support {g : Γ} {x y : H} (h : coeff (blend s u c D) g x y ≠ 0) :
    ∃ i ∈ s, coeff (D^(2*u i)) g x y ≠ 0 := by
  by_contra! hn
  apply h
  rw [blend,coeff_sum]
  exact sum_eq_zero fun i hi => by rw [coeff_scale,hn i hi,mul_zero]

variable {t : Finset ι'} {p : ι' → AddChar Γ ℂ} {w : ι' → ℝ}

theorem secondary_estimate (hD : ∀ k ≤ n*l, MeanCap (D^(2*k)) (R^k))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, u i ≤ l)
    (hd : 0 ≤ d) (he : 0 ≤ e) (ha : MeanCap A d)
    (h : Major A (blend s u c D))
    (hw : ∑ i ∈ t, w i = 1)
    (hh : ∀ i ∈ s, ∀ g, g ≠ 0 → ∀ x y, coeff (D^(2*u i)) g x y ≠ 0 →
      ‖multiplier t p w g‖ ≤ e) :
    MeanCap ((mix t p w A)^n) ((d + e * (∑ i ∈ s, c i * R^(u i)))^n) := by
  apply blend_power_bound hD hc hu hd he
  apply h.averaged he ha hw
  intro g hg x y hy
  obtain ⟨i,hi,hc'⟩ := blend_support hy
  exact hh i hi g hg x y hc'

end
end Cubic169.Small

end

section

/-!
Finite row data for the two frequency ranges. We use the conventions and
charged row weights of Seven, Parts 004–006 (@zhengjieji, Apache-2.0).
The internal coordinate can be any finite type.
-/

namespace Cubic169.Fock
open Finset Seven Edge Supply
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix
noncomputable section

variable {P Γ H : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] (π : ∀ p, Γ →+ F p)

def mean (p : P) (u : SieveRow F → H → ℂ) (y : SieveRow F) : H → ℂ :=
  𝔼 v, u (rowWrite F p y v)

def Fixed (Φ : P → Small.Symbol Γ H) : Prop :=
  ∀ p ξ (v : AddChar (F p) ℂ), Φ p (ξ + v.compAddMonoidHom (π p)) = Φ p ξ

variable [Fintype H]

def Local (a r c : ℝ) (T : Small.Symbol Γ H) (Φ : P → Small.Symbol Γ H) : Prop :=
  ∀ (β : AddChar Γ ℂ) (u : SieveRow F → H → ℂ),
    (∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) →
    (∑ y, ∑ i, ‖u y i‖^2) / 2 ≤
      ((∑ y, ∑ i, ‖u y i‖^2) -
        r * ∑ y, (star (u y) ⬝ᵥ (T (β+rowShift F π y) *ᵥ u y)).re) +
        c * ∑ p, ∑ y, ∑ i, ‖(Φ p (β+rowShift F π y) *ᵥ mean F p u y) i‖^2

def ScalarLocal (a r c : ℝ) (Ψ : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ) : Prop :=
  ∀ (β : AddChar Γ ℂ) (u : SieveSpace F),
    (∀ y, u y ≠ 0 → bill F (rowActive F y) ≤ a) →
    ‖u‖^2 / 2 ≤ ‖u‖^2 +
      c * (∑ p, ‖rowCut F (fun x => φ p (β + rowShift F π x)) (rowMean F p u)‖^2) -
      r * ‖rowCut F (fun x => Ψ (β + rowShift F π x)) u‖^2

def axis (N : ℕ) (i : Fin 3) : Grid N →+ ZMod N where
  toFun x := if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
  map_zero' := by simp
  map_add' x y := by
    split <;> simp
    split <;> rfl

def step (N : ℕ) [NeZero N] (i : Fin 3) : Freq N :=
  ZMod.stdAddChar.compAddMonoidHom (axis N i)

variable [∀ p, Nontrivial (F p)]

structure Scale (L a S r c : ℝ) : Prop where
  large : 1000000 ≤ L
  first : L / 1000 ≤ a
  last : a ≤ L / 300
  small : 1000 * Real.log L ≤ S
  cut : S ≤ a / 1000
  charges : ∀ p, 1000 * Real.log L ≤ charge F p ∧ charge F p ≤ S
  mass : sieveB F ≤ a / 200
  gain : 1 ≤ r
  gain_le : r ≤ Real.exp (a / 1000)
  penalty : 0 ≤ c
  penalty_le : c ≤ L^32

variable {N : ℕ} [NeZero N] (q : ∀ p, Grid N →+ F p)

structure Residues (B : ℕ) (L : ℝ) : Prop where
  onto : Function.Surjective (fun z : Triple => fun p => q p (reduce N z))
  divisors : ∀ x : Triple, x ≠ 0 → ‖x‖ ≤ B →
    ((sieveBad F q (reduce N x)).card : ℝ) ≤ L^2

structure Symbols [DecidableEq H] (a S r c : ℝ)
    (T : Small.Symbol (Grid N) H) (Φ : P → Small.Symbol (Grid N) H) : Prop where
  dimension : (Fintype.card H:ℝ) ≤ Real.exp (a / 1000)
  target : ∀ β, 0 ≤ T β ∧ T β ≤ 1
  mask : ∀ p β, 0 ≤ Φ p β ∧ Φ p β ≤ 1
  fixed : Fixed F q Φ
  rare : ∀ p, ‖𝔼 β, Φ p β ^ 4‖ ≤ Real.exp (-50*S)
  lower : Local F q a r c T Φ
  target_step : ∀ β i, ‖T (β + step N i) - T β‖ ≤ Real.exp (a / 1000) / N
  mask_step : ∀ p β i, ‖Φ p (β + step N i) - Φ p β‖ ≤ Real.exp (a / 1000) / N

structure ScalarSymbols (a S r c : ℝ)
    (Ψ : Freq N → ℝ) (φ : P → Freq N → ℝ) : Prop where
  target : ∀ β, |Ψ β| ≤ 1
  mask : ∀ p β, |φ p β| ≤ 1
  fixed : FibreConstant F q φ
  rare : ∀ p, (𝔼 β, φ p β ^ 4) ≤ Real.exp (-50*S)
  lower : ScalarLocal F q a r c Ψ φ
  target_step : ∀ β i, |Ψ (β + step N i) - Ψ β| ≤ Real.exp (a / 2000) / N
  mask_step : ∀ p β i, |φ p (β + step N i) - φ p β| ≤ Real.exp (a / 2000) / N

def packet (W : Finset Triple) (f : Triple → Triple → H → ℂ)
    (x : Triple) (ξ : Freq N) : H → ℂ :=
  ∑ w ∈ W, ξ (reduce N w) • f x w

def WindowBound (B : ℕ) (a r : ℝ) (W : Finset Triple)
    (f : Triple → Triple → H → ℂ) (T : Small.Symbol (Grid N) H) : Prop :=
  (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N,
    (star (packet W f x ξ) ⬝ᵥ (T ξ *ᵥ packet W f x ξ)).re) ≤
    r⁻¹ * (𝔼 x ∈ box3 (2*B), 𝔼 ξ : Freq N, ∑ i, ‖packet W f x ξ i‖^2) +
      (W.card:ℝ)^2 * Real.exp (-0.018*a)

end
end Cubic169.Fock

end
