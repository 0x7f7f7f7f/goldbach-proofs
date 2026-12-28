import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalFiniteFrames
-- SPDX-License-Identifier: Apache-2.0

section
/-! An initial frame with guard digits on both sides of the cutoff. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

namespace Start
open Finset
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {a l : ℕ}

abbrev Tail (M : ℕ) := Fin M ⊕ Fin M
abbrev Index (r M : ℕ) := Slot r M (Tail M)

def base (q r M : ℕ) [NeZero q] : Frame q (Sheet q r M) r M (Tail M) where
  front x := x.1.1
  tail x := Sum.elim (code q M x.1.2) (code q M x.2)
  inj x y h k := Prod.ext (Prod.ext h ((code q M).injective
    (funext fun i => congrFun k (.inl i)))) ((code q M).injective
    (funext fun i => congrFun k (.inr i)))
  card := by
    rw [card_page]
    simp [Tail,count,add_mul,add_assoc]

def kept (k : ℕ) : Finset (Tail M) :=
  Finset.univ.disjSum (univ.filter (fun j => k ≤ j.val))

lemma card_kept (k : ℕ) : (kept k : Finset (Tail M)).card = M + (M-k) := by
  have e := card_slots (L := M) (τ := Unit) k (0 : Fin 1)
  rw [slots,card_map] at e
  rw [kept,card_disjSum,card_univ,Fintype.card_fin,e]

lemma kept_mono {i j : ℕ} (h : i ≤ j) : (kept j : Finset (Tail M)) ⊆ kept i := by
  rintro (k|k) <;> simp [kept]
  exact h.trans

def stamp (s a : ℕ) (j : Tail M) :=
  if j ∈ kept (s+a) then 0 else if j ∈ kept (s-a) then 1 else 2

def main (s a : ℕ) : Finset (Index r M) := univ.disjSum (kept (s-a))
def sel (s a l : ℕ) : Trial.Side r → Finset (Index r M)
  | none => (∅ : Finset _).disjSum (kept (s+a))
  | some i => slots l i

lemma main_time (k : Index r M) :
    k ∈ main s a ↔ time (stamp s a) k ≤ M*r + 1 := by
  rcases k with ⟨⟨i,j⟩⟩ | ⟨k⟩
  · have ht := tick_lt i j.isLt
    simp [main,time]
    omega
  simp [main,time,stamp]
  split
  next h => simp [kept_mono (by omega : s-a ≤ s+a) h]
  split <;> simp_all

lemma aux_time (k : Index r M) :
    k ∈ sel s a l none ↔ time (stamp s a) k = M*r := by
  rcases k with ⟨⟨i,j⟩⟩ | ⟨k⟩
  · simp [sel,time,(tick_lt i j.isLt).ne]
  by_cases h : k ∈ kept (s+a) <;> by_cases g : k ∈ kept (s-a) <;> simp [sel,time,stamp,h,g]

lemma sel_sub (i : Trial.Side r) : (sel s a l i : Finset (Index r M)) ⊆ main s a := by
  intro k hk
  cases i with
  | none => exact (main_time _).mpr (by rw [(aux_time _).mp hk];omega)
  | some i =>
    obtain ⟨j,_,rfl⟩ := mem_slots.mp hk
    simp [main]

lemma disjoint : Pairwise fun i j : Trial.Side r =>
    Disjoint (sel s a l i : Finset (Index r M)) (sel s a l j) := by
  have e (i : Fin r) : Disjoint (sel s a l none : Finset (Index r M)) (sel s a l (some i)) := by
    rw [Finset.disjoint_left]
    intro k hk hj
    obtain ⟨j,_,rfl⟩ := mem_slots.mp hj
    simp [sel] at hk
  rintro (_|i) (_|j) hij
  · contradiction
  · exact e _
  · exact (e _).symm
  · exact disjoint_slots _ (fun h => hij (congrArg some h))

lemma main_length (hs : s+H=M) (ha : a ≤ s) :
    (main s a : Finset (Index r M)).card = count r M (H+a) := by
  rw [main,card_disjSum,card_kept,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,count,add_mul,one_mul]
  omega

lemma budget (hs : s+H=M) (ha : a ≤ H) (hl : l ≤ M) :
    (∑ i, ((sel s a l i : Finset (Index r M)).card : ℝ)) =
      (count r M (H+a):ℝ) - ((r*l + 2*a : ℕ) : ℝ) := by
  rw [Fintype.sum_option]
  simp only [sel,card_disjSum,card_empty,zero_add,card_kept,card_slots,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,count]
  rw [Nat.cast_add,Nat.cast_sub (by omega : s+a ≤ M),Nat.cast_sub hl]
  push_cast
  have he : (s:ℝ) + H = M := by exact_mod_cast hs
  linarith only [he]

end Start

end
end HeckeResearch.Readings.Word
end

section
/-! Reading the initial full block and its smaller auxiliary word. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

namespace Start
open Finset
variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {a l : ℕ}

def full (q r M s a : ℕ) [NeZero q] : Obs (Sheet q r M) :=
  ofCode (base q r M).code (main s a)

def aux (q r M s a : ℕ) [NeZero q] : Obs (Sheet q r M) :=
  ofCode (base q r M).code (sel s a 0 none)

lemma fullCode :
    DigitEncoded (base q r M).code (time (stamp s a)) (full q r M s a) (main s a) := by
  refine ⟨?_,_,ofCode_rel _ _,fun _ _ _ => Iff.rfl⟩
  intro i j h hi
  rwa [main_time,← h,← main_time]

lemma auxCode :
    DigitEncoded (base q r M).code (time (stamp s a)) (aux q r M s a) (sel s a l none) := by
  refine ⟨?_,_,ofCode_rel _ _,fun _ _ _ => Iff.rfl⟩
  intro i j h hi
  rwa [aux_time,← h,← aux_time (l := l)]

lemma kept_iff (k : ℕ) (hk : k ≤ M) (x y : Sheet q r M) :
    (∀ j ∈ kept k, (base q r M).code x (.inr j) = (base q r M).code y (.inr j)) ↔
    x.1.2 = y.1.2 ∧ high k (M-k) x.2 = high k (M-k) y.2 := by
  rw [high_iff _ _ (Nat.add_sub_of_le hk)]
  constructor
  · intro e
    exact ⟨(code q M).injective (funext fun i => e (.inl i) (by simp [kept])),
      fun j hj hj' => e (.inr ⟨j,hj'⟩) (by simpa [kept])⟩
  rintro ⟨hu,ht⟩ (j|j) hj
  · exact congrArg (fun v => code q M v j) hu
  exact ht j (by simpa [kept] using hj) j.isLt

lemma full_rel (hk : s-a ≤ M) (x y : Sheet q r M) :
    full q r M s a x y ↔ x.1.1 = y.1.1 ∧ x.1.2 = y.1.2 ∧
      high (s-a) (M-(s-a)) x.2 = high (s-a) (M-(s-a)) y.2 := by
  rw [full,ofCode_rel,← kept_iff _ hk]
  constructor
  · intro e
    exact ⟨funext fun i => eq_of_digit fun j hj => e (.inl (i,⟨j,hj⟩)) (by simp [main]),
      fun j hj => e (.inr j) (by simpa [main])⟩
  rintro ⟨hf,ht⟩ (⟨⟨i,j⟩⟩|j) hj
  · exact congrArg (fun v => digit v j.val) (congrFun hf i)
  exact ht j (by simpa [main] using hj)

lemma aux_rel (hk : s+a ≤ M) (x y : Sheet q r M) :
    aux q r M s a x y ↔ x.1.2 = y.1.2 ∧ high (s+a) (M-(s+a)) x.2 =
      high (s+a) (M-(s+a)) y.2 := by
  rw [aux,ofCode_rel,← kept_iff _ hk]
  refine ⟨fun e j hj => e (.inr j) (by simpa [sel]),?_⟩
  rintro h (i|j) hj
  · simp [sel] at hj
  exact h j (by simpa [sel] using hj)

end Start

end
end HeckeResearch.Readings.Word
end

section
/-! Near rows preserve the common prefixes by a unitriangular digit transformation. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {a l : ℕ} {Y Z : Type} {i : Fin r}

structure Row (q M : ℕ) {r : ℕ} (i : Fin r) where
  v : Front q r M
  parity : ∀ j, (q:W q M) ∣ v j - if j=i then 1 else 0

namespace Row
variable (R : Row q M i)

def transform (x : Front q r M) (j : Fin r) : W q M :=
  if j=i then R.v ⬝ᵥ x else x j

omit [NeZero q] in
lemma tri : Tri R.transform := by
  intro v w m h j
  unfold transform
  split
  · next he =>
    subst j
    rw [← dotProduct_sub]
    rw [show v i-w i=Pi.single i 1 ⬝ᵥ (v-w) by simp,← sub_dotProduct,pow_succ']
    refine Finset.dvd_sum (fun j _ => mul_dvd_mul ?_ (h j))
    simpa [Pi.single_apply] using R.parity j
  simp

def perm : Equiv.Perm (Front q r M) :=
  Equiv.ofBijective R.transform (Finite.injective_iff_bijective.mp R.tri.injective)

lemma perm_row (x : Front q r M) : R.perm x i = R.v ⬝ᵥ x := ite_eq_left rfl

def frame : Frame q (Sheet q r M) r M (Start.Tail M) :=
  { Start.base q r M with
    front x := R.transform x.1.1
    inj x y h k := (Start.base q r M).inj x y (R.tri.injective h) k }

def output (l : ℕ) := ofCode R.frame.code (slots l i)

lemma output_rel (hl : l ≤ M) (x y : Sheet q r M) :
    R.output l x y ↔ high l (M-l) (R.v ⬝ᵥ x.1.1) = high l (M-l) (R.v ⬝ᵥ y.1.1) := by
  rw [output,ofCode_rel,Frame.slots_iff hl]
  simp [frame,transform]

lemma encoded :
    DigitEncoded (Start.base q r M).code (time (Start.stamp s a))
      (R.output l) (Start.sel s a l (some i)) :=
  ⟨time_slots _, R.frame.code,ofCode_rel _ _,
    (Start.base q r M).prefix_tri R.frame R.tri (fun _ => rfl) _ (.inl rfl)⟩

end Row

namespace Start

variable [Fintype Y] [Fintype Z] {I : Type} {d ε V : ℝ}
  {g : Bip I (Fin r) Y Z d} {o : I × Y → Obs (Sheet q r M)}

theorem start (hs : s+H=M) (ha : a ≤ s) (ha' : a ≤ H) (hl : l ≤ M) (hb : b ≤ M)
    (R : (z : Fin r × Z) → Row q M z.1)
    (hd : ∀ y, (o y).Digits q (count r M H - b))
    (hm : ∀ y, Often V ε (full q r M s a) (o y))
    (hu : ∀ y, Often V ε (o y) (aux q r M s a))
    (hr : ∀ y z, 0 < g.f y z → Often V ε (o y) ((R z).output l)) :
    Nonempty (Trial.Start q (count r M (H+a)) (b+a) (r*l+2*a) V ε g o) := by
  refine ⟨{
    ι := Index r M
    base := (base q r M).code
    time := Word.time (stamp s a)
    u := main s a
    s := sel s a l
    main := full q r M s a
    aux := aux q r M s a
    row := fun z => (R z).output l
    length := main_length hs ha
    sub := sel_sub
    dis := disjoint
    budget := budget hs ha' hl
    size := ?_
    digits := ?_
    mainCode := fullCode
    auxCode := auxCode
    rowCode := fun z => (R z).encoded
    mainKeep := hm
    auxKeep := hu
    rowKeep := hr
  }⟩
  · unfold count
    rw [add_mul,one_mul]
    omega
  · intro y
    convert hd y using 1
    unfold count
    omega

end Start

end
end HeckeResearch.Readings.Word
end

section
/-! A uniform word lies close to a rounding boundary with probability at most four times the relative width. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {α : Type} [Fintype α] {w u : ℕ} {f : α → W q M}
open Finset

def Safe (w u t : ℕ) : Prop :=
  u ≤ t % w ∧ t % w + u < w

def Flat (f : α → W q M) : Prop := ∃ (β : Type) (e : α ≃ W q M × β), ∀ x, (e x).1 = f x

lemma danger (N : ℕ) [NeZero N] (hw : 0 < w) :
    Nat.card {x : ZMod N // ¬ Safe w u x.val} ≤ (N/w+1)*u*2 := by
  let V := (range (N/w+1)) ×ˢ (range u)
  let c (x : ℕ × ℕ) : ZMod N := ((x.2 + w*x.1 : ℕ) : ZMod N)
  let d (x : ℕ × ℕ) : ZMod N := ((w - 1 - x.2 + w*x.1 : ℕ) : ZMod N)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply le_trans (b := (V.image c ∪ V.image d).card)
  · apply card_le_card
    intro x hx
    have ht := (mem_filter.mp hx).2
    have hk : x.val/w ∈ range (N/w+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt x).le))
    have hm := Nat.mod_lt x.val hw
    rw [mem_union]
    by_cases e : x.val % w < u
    · left
      refine mem_image.mpr ⟨(x.val/w,x.val % w),mem_product.mpr ⟨hk,mem_range.mpr e⟩,?_⟩
      change ((x.val % w + w*(x.val/w) : ℕ) : ZMod N) = x
      rw [Nat.mod_add_div,ZMod.natCast_zmod_val]
    right
    have he : w - 1 - x.val % w < u := by unfold Safe at ht;omega
    refine mem_image.mpr ⟨(x.val/w,w-1-x.val % w),mem_product.mpr ⟨hk,mem_range.mpr he⟩,?_⟩
    change ((w - 1 - (w-1-x.val % w) + w*(x.val/w) : ℕ) : ZMod N) = x
    rw [show w-1-(w-1-x.val % w) = x.val % w by omega,Nat.mod_add_div,ZMod.natCast_zmod_val]
  apply (card_union_le ..).trans
  rw [mul_two]
  simp only [show (N/w+1)*u = V.card from by simp [V]]
  exact add_le_add card_image_le card_image_le

def edge (u w : ℕ) (f : α → W q M) := univ.filter (fun x => ¬ Safe w u (f x).val)

omit [NeZero q] in
lemma safe_of_not_mem {x : α} (h : x ∉ edge u w f) : Safe w u (f x).val := by
  simpa [edge] using h

lemma Flat.edge_card (hf : Flat f) (hw : 0 < w) (hw' : w ≤ q^M) :
    (edge u w f).card * w ≤ 4*u*Nat.card α := by
  obtain ⟨β,e,he⟩ := hf
  let B (x : W q M) := ¬ Safe w u x.val
  let E : {x // ¬ Safe w u (f x).val} ≃ {x : W q M // B x} × β :=
    (e.subtypeEquiv (q := fun a => B a.1) (fun x => by rw [he])).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  rw [edge,← Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_congr E,Nat.card_prod,
    Nat.card_congr e,Nat.card_prod,card]
  have h := danger (q^M) (u := u) hw
  have hb : (q^M/w+1)*w ≤ 2*q^M := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hw'
  calc
    _ ≤ ((q^M/w+1)*u*2)*Nat.card β*w :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = ((q^M/w+1)*w)*(2*u*Nat.card β) := by ring
    _ ≤ 2*q^M*(2*u*Nat.card β) := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

lemma Flat.edge_le [Nonempty α] (hf : Flat f) (hw : 0 < w) (hw' : w ≤ q^M) :
    Readings.mass (edge u w f) ≤ 4*u/(w:ℝ) := by
  unfold Readings.mass
  rw [div_le_div_iff₀ (by
      obtain ⟨β,e,h⟩ := hf
      exact_mod_cast (show 0 < Nat.card α by exact Nat.card_pos)) (by positivity)]
  exact_mod_cast hf.edge_card hw hw'

omit [NeZero q] in
lemma flat_clock : Flat (fun x : Sheet q r M => x.2) :=
  ⟨_,Equiv.prodComm _ _,fun _ => rfl⟩

omit [NeZero q] in
lemma flat_shift (F : Front q r M → W q M) :
    Flat (fun x : Sheet q r M => x.2 + F x.1.1) :=
  ⟨_,(slide F).trans (Equiv.prodComm _ _),fun _ => rfl⟩

lemma flat_row {i : Fin r} (R : Row q M i) :
    Flat (fun x : Sheet q r M => R.v ⬝ᵥ x.1.1) := by
  let e := (R.perm.trans (Equiv.piSplitAt i (fun _ => W q M)))
  let e' := (e.prodCongr (Equiv.refl (W q M))).trans (Equiv.prodAssoc _ _ _)
  exact ⟨_,((e'.prodCongr (Equiv.refl (W q M))).trans
    (Equiv.prodAssoc _ _ _)),fun x => R.perm_row _⟩

omit [Fintype α] in
lemma mass_union (A B : Finset α) :
    Readings.mass (A ∪ B) ≤ Readings.mass A + Readings.mass B := by
  unfold Readings.mass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_union_le A B

end
end HeckeResearch.Readings.Word
end

section
/-! Stability of rounded words under small integral perturbations. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {w u t : ℕ} {d : ℤ} {x y : W q M}

lemma Safe.divide (h : Safe w u t) (hd : |d| ≤ u) :
    ((t:ℤ)+d) / (w:ℤ) = ↑(t/w) := by
  obtain ⟨hl,hr⟩ := h
  have hw : (0:ℤ) < w := by omega
  have ht : (↑(t % w):ℤ) + ↑(t/w) * (w:ℤ) = t := by
    rw [mul_comm,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
  rw [Int.ediv_eq_iff_of_pos hw]
  rw [abs_le] at hd
  omega

lemma Safe.carry (h : Safe (q^s) u x.val) (hm : s ≤ M)
    (hd : |d| ≤ u) (hy : y = x + (d : W q M)) :
    (y.val : ℤ) = x.val + d := by
  have hq := NeZero.pos q
  have H := h.divide hd
  have hl : (0:ℤ) ≤ x.val + d := by
    have := Nat.mod_le x.val (q^s)
    rw [abs_le] at hd
    exact by have := h.1; omega
  have hr : (x.val:ℤ) + d < ↑(q^M) := by
    have he := val_div_lt (s := s) (b := M-s) x (by omega)
    have hx : ((x.val:ℤ)+d) / ↑(q^s) < ↑(q^(M-s)) := by
      rw [H]; exact_mod_cast he
    rw [Int.ediv_lt_iff_lt_mul (by positivity : (0:ℤ)<↑(q^s)),← Nat.cast_mul,
      ← pow_add,Nat.sub_add_cancel hm] at hx
    exact hx
  have he : y = (((x.val:ℤ)+d:ℤ) : W q M) := by rw [hy,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,ZMod.val_intCast,Int.emod_eq_of_lt hl hr]

lemma Safe.high (h : Safe (q^s) u x.val) (hm : s ≤ M)
    (hd : |d| ≤ u) (hy : y = x + (d : W q M)) (b : ℕ) :
    high s b x = high s b y := by
  have he : y.val / q^s = x.val / q^s := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_ediv,h.carry hm hd hy,h.divide hd]
  rw [Word.high,Word.high,he]

lemma difference (h : M ≤ s+b) (he : high s b x = high s b y) :
    |(y.val:ℤ) - x.val| ≤ ↑(q^s) := by
  have hs := pow_pos (NeZero.pos q) s
  have hx := low_add_high x h
  have hy := low_add_high y h
  rw [he] at hx
  have h₁ := ZMod.val_lt (low s x)
  have h₂ := ZMod.val_lt (low s y)
  rw [abs_le]
  omega

lemma subtract (x y : W q M) :
    y = x + (((y.val:ℤ)-x.val:ℤ):W q M) := by
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_sub_cancel]

end
end HeckeResearch.Readings.Word
end

section
/-! Recovering the actual observation and its auxiliary word away from carries. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {a l : ℕ} {V ε : ℝ}
  (P : Panel q r M b) (hs : s+H = M)
  (L : Front q r M) (J : ℤ)

structure Tolerance (q a : ℕ) (V ε : ℝ) : Prop where
  nn : 0 ≤ V
  small : 24*(V+1) ≤ ε*(q:ℝ)^a

lemma Tolerance.nonneg (h : Tolerance q a V ε) : 0 ≤ ε := by
  have hv := h.nn
  exact nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ 24*(V+1)).trans h.small)
    (pow_pos (by exact_mod_cast NeZero.pos q) _)

lemma Tolerance.allow {u w : ℕ} {α : Type} [Fintype α] [Nonempty α] {f : α → W q M}
    (h : Tolerance q a V ε) (hf : Flat f) (hw : 0 < w) (hw' : w ≤ q^M)
    (hu : u*q^a ≤ 3*w) : Readings.mass (edge u w f)*(V+1) ≤ ε/2 := by
  have hv := h.nn
  have hq := NeZero.pos q
  refine (mul_le_mul_of_nonneg_right (hf.edge_le hw hw') (by positivity : 0 ≤ V+1)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  have h₁ : (u:ℝ)*(q:ℝ)^a ≤ 3*w := by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ (pow_pos (by exact_mod_cast hq : (0:ℝ)<q) a)
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ V+1),
    mul_le_mul_of_nonneg_right h.small (by positivity : (0:ℝ) ≤ w)]

namespace Panel

lemma main_keep (ha : a ≤ s) (hv : Tolerance q a V ε) :
    Often V ε (Start.full q r M s a) (P.observe hs L J 0) := by
  let f (x : Sheet q r M) := x.2 + P.bias L J x.1.1
  have hw := pow_pos (NeZero.pos q) s
  have hw' := Nat.pow_le_pow_right (NeZero.pos q) (by omega : s ≤ M)
  have hu : q^(s-a)*q^a ≤ 3*q^s := by rw [← pow_add,Nat.sub_add_cancel ha];omega
  have hb := hv.allow (f := f) (flat_shift _) hw hw' hu
  refine ⟨_,?_,hb.trans (half_le_self hv.nonneg)⟩
  intro x hx y _ h
  obtain ⟨h₁,h₂,h₃⟩ := (Start.full_rel (by omega) x y).mp h
  rw [P.obs_zero]
  refine ⟨congrArg _ h₁,h₂,?_⟩
  apply (safe_of_not_mem hx).high (by omega : s ≤ M) (difference (by omega) h₃)
  unfold f
  rw [h₁,add_right_comm,← subtract]

def jump (v w : Front q r M) : ℤ := ((P.index w).val:ℤ) - (P.index v).val

lemma jump_le (v w : Front q r M) : |P.jump v w| ≤ ↑(q^b) := by
  have hx := ZMod.val_lt (P.index v)
  have hy := ZMod.val_lt (P.index w)
  rw [jump,abs_le]
  omega

lemma jump_cast (v w : Front q r M) :
    (P.jump v w:W q M) = P.coeff w - P.coeff v := by simp [jump,coeff]

lemma aux_keep (ha : a ≤ H) (hv : Tolerance q a V ε) (hJ : J.natAbs*q^b ≤ q^s) :
    Often V ε (P.observe hs L J 0) (Start.aux q r M s a) := by
  have hw := pow_pos (NeZero.pos q) (s+a)
  have hw' := Nat.pow_le_pow_right (NeZero.pos q) (by omega : s+a ≤ M)
  have hu : (3*q^s)*q^a ≤ 3*q^(s+a) := by rw [mul_assoc,pow_add]
  refine ⟨_,?_,(hv.allow flat_clock hw hw' hu).trans (half_le_self hv.nonneg)⟩
  intro x hx y _ h
  obtain ⟨h₁,h₂,h₃⟩ := (P.obs_zero hs L J x y).mp h
  rw [Start.aux_rel (by omega)]
  refine ⟨h₂,?_⟩
  let z (x : Sheet q r M) := x.2 + P.bias L J x.1.1
  let d := ((z y).val:ℤ) - (z x).val
  have hd : |d| ≤ ↑(q^s) := difference hs.ge h₃
  let b' := P.jump x.1.1 y.1.1
  have hj : |J*b'| ≤ ↑(q^s) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (P.jump_le _ _) (abs_nonneg J)).trans
    rw [← Int.natCast_natAbs,← Nat.cast_mul]
    exact_mod_cast hJ
  have he : |d + J*b'| ≤ ↑(3*q^s : ℕ) := (abs_add_le _ _).trans (by omega)
  apply (safe_of_not_mem hx).high (by omega : s+a ≤ M) he
  have e : z y = z x + (d:W q M) := subtract _ _
  dsimp only [z,b',bias] at e ⊢
  rw [h₁] at e
  rw [Int.cast_add,Int.cast_mul,jump_cast]
  linear_combination e

end Panel

namespace Panel
lemma row_keep {i : Fin r} (R : Row q M i) (hl : l ≤ M) (hv : Tolerance q a V ε)
    {c : ℤ} (hc : R.v ⬝ᵥ P.col = (c:W q M)) (hu : c.natAbs*q^b*q^a ≤ q^l) :
    Often V ε (P.observe hs L J 0) (R.output l) := by
  have hw := pow_pos (NeZero.pos q) l
  have hw' := Nat.pow_le_pow_right (NeZero.pos q) hl
  have hu' : c.natAbs*q^b*q^a ≤ 3*q^l := by omega
  refine ⟨_,?_,(hv.allow (flat_row R) hw hw' hu').trans (half_le_self hv.nonneg)⟩
  intro x hx y _ h
  obtain ⟨h₁,_,_⟩ := (P.obs_zero hs L J x y).mp h
  rw [R.output_rel hl]
  have hd : |c * P.jump x.1.1 y.1.1| ≤ ↑(c.natAbs*q^b : ℕ) := by
    rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (P.jump_le _ _) (abs_nonneg c)
  apply (safe_of_not_mem hx).high hl hd

  rw [Int.cast_mul,jump_cast,← hc]
  have he := congrArg (fun v => R.v ⬝ᵥ v) h₁
  dsimp only [offset] at he
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at he
  linear_combination -he

end Panel

end
end HeckeResearch.Readings.Word
end

section
/-! A concrete initial trial when the near edge labels have short integer representatives. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s a l : ℕ} {V ε : ℝ}
  {Y Z : Type} [Fintype Y] [Fintype Z] {d : ℝ}
  {g : Bip (Fin (r+1)) (Fin r) Y Z d}
  (P : Fin (r+1) × Y → Panel q r M b) (hs : s+H = M)

structure Entry (g : Bip (Fin (r+1)) (Fin r) Y Z d)
    (P : Fin (r+1) × Y → Panel q r M b) (a l : ℕ) where
  row : (z : Fin r × Z) → Row q M z.1
  short : ∀ y z, 0 < g.f y z → ∃ c : ℤ, (row z).v ⬝ᵥ (P y).col = (c:W q M) ∧
    c.natAbs*q^b*q^a ≤ q^l

lemma enter (R : Entry g P a l)
    (L : Fin (r+1) × Y → Front q r M) (J : Fin (r+1) × Y → ℤ)
    (ha : a ≤ s) (ha' : a ≤ H) (hl : l ≤ M) (hb : b ≤ M) (hv : Tolerance q a V ε)
    (hJ : ∀ y, (J y).natAbs*q^b ≤ q^s) :
    Nonempty (Trial.Start q (count r M (H+a)) (b+a) (r*l+2*a) V ε g
      fun y => (P y).observe hs (L y) (J y) 0) := by
  refine Start.start hs ha ha' hl hb R.row
    (fun y => (P y).obs_digits hs _ _ _) (fun y => (P y).main_keep hs _ _ ha hv)
    (fun y => (P y).aux_keep hs _ _ ha' hv (hJ y)) ?_
  intro y z hy
  obtain ⟨c,hc,hu⟩ := R.short y z hy
  exact (P y).row_keep hs _ _ (R.row z) hl hv hc hu

end
end HeckeResearch.Readings.Word
end

section
/-! Two margins that prevent wrapping and make the final shear exact on a cell. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {a l : ℕ} {V ε : ℝ}
  (P : Panel q r M b) (hs : s+H = M)
  (L : Front q r M) (J : ℤ)
variable {w c : ℕ}

structure Round (q s b M a w c : ℕ) (J : ℤ) : Prop where
  pos : 0 < w
  limit : w ≤ q^M
  margin : q^s*q^a ≤ w
  wrap : J.natAbs*q^b*q^a ≤ q^M
  match_int : (J - (w:ℤ)*c).natAbs*q^b ≤ q^s

omit [NeZero q] in
lemma multiple_bound {z m : ℤ} (hm : |m| ≤ ↑(q^b)) :
    |z*m| ≤ ↑(z.natAbs*q^b : ℕ) := by
  rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg z)

def wrapSize (q s b : ℕ) (J : ℤ) := q^s + J.natAbs*q^b

lemma Round.divide (h : Round q s b M a w c J) {x y : W q M}
    (hx : Safe (q^M) (wrapSize q s b J) x.val) (hx' : Safe w (2*q^s) x.val)
    {d m : ℤ} (hd : |d| ≤ ↑(q^s)) (hm : |m| ≤ ↑(q^b))
    (he : y = x + ((d+J*m:ℤ):W q M)) :
    (↑(y.val/w):ℤ) = ↑(x.val/w) + c*m := by
  have hh : |d+J*m| ≤ ↑(wrapSize q s b J) := by
    rw [wrapSize,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add hd (multiple_bound hm))
  have hv := hx.carry le_rfl hh he
  let e := d+(J-(w:ℤ)*c)*m
  have h₁ : |(J-(w:ℤ)*c)*m| ≤ ↑(q^s) :=
    (multiple_bound hm).trans (by exact_mod_cast h.match_int)
  have he' : |e| ≤ ↑(2*q^s:ℕ) := (abs_add_le ..).trans (by omega)
  have ht : (y.val:ℤ) = ((x.val:ℤ)+e) + w*(c*m) := by rw [hv];unfold e;ring
  rw [Int.natCast_ediv,ht,Int.add_mul_ediv_left _ _ (by exact_mod_cast h.pos.ne'),
    hx'.divide he']

def shear (w : ℕ) (z : W q M) : Equiv.Perm (Sheet q r M) :=
  Equiv.prodCongrLeft fun t => (Equiv.refl _).prodCongr
    (Equiv.subRight (↑(t.val/w) * z))

omit [NeZero q] in
lemma shear_snd (z : W q M) (x : Sheet q r M) :
    (shear w z x).1.2 = x.1.2 - ↑(x.2.val/w)*z := rfl

namespace Panel

lemma clock_step {x y : Sheet q r M}
    (ho : P.offset x.1.1 = P.offset y.1.1)
    (ht : P.signal (s := s) (H := H) L J x = P.signal (s := s) (H := H) L J y)
    (hM : M ≤ s+H) :
    ∃ d : ℤ, |d| ≤ ↑(q^s) ∧
      y.2 = x.2 + ((d+J*P.jump x.1.1 y.1.1:ℤ):W q M) := by
  let z (x : Sheet q r M) := x.2 + P.bias L J x.1.1
  let d := ((z y).val:ℤ) - (z x).val
  refine ⟨d,difference hM ht,?_⟩
  have e : z y = z x + (d:W q M) := subtract _ _
  dsimp only [z,bias] at e
  rw [ho] at e
  rw [Int.cast_add,Int.cast_mul,jump_cast]
  linear_combination e

lemma shear_rel {x y : Sheet q r M} {z : W q M} (h : Round q s b M a w c J)
    (hx : Safe (q^M) (wrapSize q s b J) x.2.val) (hx' : Safe w (2*q^s) x.2.val) :
    (P.observe hs L J 0).comap (shear w z) x y ↔ P.observe hs L J (c*z) x y := by
  rw [comap_rel,obs_zero,obs_rel]
  change (P.offset x.1.1 = P.offset y.1.1 ∧ _ ∧ P.signal (s := s) (H := H) L J x = P.signal (s := s) (H := H) L J y) ↔ _
  rw [and_congr_right_iff]
  intro ho
  rw [and_congr_left_iff]
  intro ht
  obtain ⟨d,hd,he⟩ := P.clock_step L J ho ht hs.ge
  have hu := congrArg (fun i : ℤ => (i:W q M)) (h.divide J hx hx' hd (P.jump_le _ _) he)
  rw [Int.cast_natCast,Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,jump_cast] at hu
  rw [shear_snd,shear_snd,hu,← sub_eq_zero,← sub_eq_zero (a := x.1.2 - P.coeff x.1.1 * (c*z))]
  convert Iff.rfl using 2
  ring

end Panel

namespace Panel

lemma shear_near (hv : Tolerance q a V ε) (h : Round q s b M a w c J) (z : W q M) :
    NearEq V ε ((P.observe hs L J 0).comap (shear w z)) (P.observe hs L J (c*z)) := by
  let A := edge (wrapSize q s b J) (q^M) (fun x : Sheet q r M => x.2)
  let B := edge (2*q^s) w (fun x : Sheet q r M => x.2)
  have hu : wrapSize q s b J * q^a ≤ 3*q^M := by
    rw [wrapSize,add_mul]
    have := h.margin.trans h.limit
    have := h.wrap
    omega
  have hu' : 2*q^s*q^a ≤ 3*w := by rw [mul_assoc]; have := h.margin;omega
  have hA : Readings.mass A * (V+1) ≤ ε/2 :=
    hv.allow flat_clock (pow_pos (NeZero.pos q) _) le_rfl hu
  have hB : Readings.mass B * (V+1) ≤ ε/2 :=
    hv.allow flat_clock h.pos h.limit hu'
  have e (x) (hx : x ∉ A ∪ B) (y) :
      (P.observe hs L J 0).comap (shear w z) x y ↔ P.observe hs L J (c*z) x y :=
    P.shear_rel hs L J h
      (safe_of_not_mem (fun hu : x ∈ A => hx (Finset.mem_union_left _ hu)))
      (safe_of_not_mem (fun hu : x ∈ B => hx (Finset.mem_union_right _ hu)))
  refine ⟨A ∪ B,fun x hx y _ => (e x hx y).mpr,fun x hx y _ => (e x hx y).mp,?_⟩
  have hn := hv.nn
  have hAB : Readings.mass (A ∪ B) ≤ Readings.mass A + Readings.mass B := by
    convert! mass_union A B using 4
  apply (mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ V+1)).trans
  rw [add_mul]
  exact (add_le_add hA hB).trans_eq (add_halves _)

end Panel

end
end HeckeResearch.Readings.Word
end
