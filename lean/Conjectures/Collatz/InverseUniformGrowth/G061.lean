import Conjectures.Collatz.InverseUniformGrowth.G044
import Conjectures.Collatz.InverseUniformGrowth.G074
import Conjectures.Collatz.InverseUniformGrowth.G088
section
 



noncomputable section

namespace Ternary.Clock

open Words

 
structure Alphabet (I : Type*) (l s : ℕ) where
  word : I → List ℕ
  valid : ∀ i, Valid (word i)
  length : ∀ i, (word i).length = l
  total : ∀ i, (word i).sum = s
  inj : Function.Injective word

def width (l : ℕ) := l+l+2

theorem width_pos (l : ℕ) : 0 < width l := by unfold width; omega

abbrev Repair (l : ℕ) := Fin (3 ^ width l)

def extra (l : ℕ) := 2 * 3 ^ width l

def base (s : ℕ) := s+s+8

variable {I : Type*} {l s : ℕ}

def first (u : Repair l) := 2 + 2 * u.val

def second (u : Repair l) := if u = 0 then 6 else 6 + extra l - 2 * u.val

def fee (u : Repair l) := if u = 0 then 0 else extra l

@[simp] theorem zero_fee (l : ℕ) : fee (0 : Repair l) = 0 := by simp [fee]

theorem second_pos (u : Repair l) : 0 < second u := by
  have hu := u.isLt
  unfold second extra
  split <;> omega

theorem second_sum (u : Repair l) : second u + 2 * u.val = 6 + fee u := by
  have hu := u.isLt
  unfold second fee extra
  split
  · subst u; simp
  · omega

theorem fee_le (u : Repair l) : fee u ≤ extra l := by unfold fee; split <;> omega

namespace Alphabet

variable (A : Alphabet I l s)

 
def packet (u : Repair l) (x y : I) : List ℕ :=
  (A.word y ++ A.word x) ++ [second u, first u]

theorem packet_valid (u : Repair l) (x y : I) : Valid (A.packet u x y) := by
  refine valid_append (valid_append (A.valid y) (A.valid x)) ?_
  simp [valid_cons,second_pos,first, show Valid [] by simp [Valid]]

@[simp] theorem packet_length (u : Repair l) (x y : I) :
    (A.packet u x y).length = width l := by simp [packet,A.length,width,add_assoc]

theorem packet_total (u : Repair l) (x y : I) :
    (A.packet u x y).sum = base s + fee u := by
  simp only [packet,List.sum_append,List.sum_cons,List.sum_nil,A.total,first,base]
  have := second_sum u
  omega

theorem packet_num (u : Repair l) (x y : I) :
    num (A.packet u x y) = 2^(s+s) * (2 ^ second u + 3) +
      9 * (2^s * num (A.word x) + 3^l * num (A.word y)) := by
  simp only [packet,num_append,List.sum_append,A.total,A.length,num_cons,
    List.length_cons,List.length_nil,num_nil,mul_zero,zero_add,pow_zero,mul_one,pow_one]
  rfl

theorem recover {u v : Repair l} {x y x' y' : I}
    (h : A.packet u x y = A.packet v x' y') : x = x' ∧ y = y' := by
  have he := List.append_inj_left h (by simp [A.length])
  obtain ⟨hy,hx⟩ := List.append_inj he (by simp [A.length])
  exact ⟨A.inj hx, A.inj hy⟩

 
def joint : Tile (Repair l) (I × I) (width l) (base s + extra l) where
  word u z := A.packet u z.1 z.2
  cost u := base s + fee u
  valid _ _ := A.packet_valid _ _ _
  length _ _ := A.packet_length _ _ _
  total _ _ := A.packet_total _ _ _
  bound u := Nat.add_le_add_left (fee_le u) _
  recover _ := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := A.recover h
    exact Prod.ext h₁ h₂

 
def side (row : Bool) : Tile (Repair l × I) I (width l) (base s + extra l) where
  word z i := if row then A.packet z.1 i z.2 else A.packet z.1 z.2 i
  cost z := base s + fee z.1
  valid z i := by split <;> exact A.packet_valid _ _ _
  length z i := by split <;> exact A.packet_length _ _ _
  total z i := by split <;> exact A.packet_total _ _ _
  bound z := Nat.add_le_add_left (fee_le z.1) _
  recover z := by
    intro i j h
    cases row
    · exact (A.recover h).2
    · exact (A.recover h).1

end Alphabet

end Ternary.Clock
end
end

section
 



noncomputable section

namespace Ternary.Clock

open Words Shortcut

def gap (t : ℕ) (w : List ℕ) : ℤ :=
  2^w.sum * (t : ℤ) - (num w : ℤ) - 3^w.length

def quotient (t : ℕ) (w : List ℕ) : ℤ := gap t w / 3^(w.length + 1)

theorem extended_iff (t : ℕ) (w : List ℕ) :
    extended t w ↔ (3 : ℤ)^(w.length+1) ∣ gap t w := by
  rw [extended, Nat.ModEq.comm, Nat.modEq_iff_dvd, gap, ← sub_add_eq_sub_sub]
  simp

theorem gap_quotient {t : ℕ} {w : List ℕ} (he : extended t w) :
    gap t w = 3^(w.length+1) * quotient t w :=
  (Int.mul_ediv_cancel' ((extended_iff ..).mp he)).symm

theorem gap_append (t : ℕ) (z w : List ℕ) :
    gap t (z ++ w) = 2^z.sum * gap t w + 3^w.length * gap 1 z := by
  simp only [gap, List.sum_append, List.length_append, num_append, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

theorem extended_append_iff {t : ℕ} {w : List ℕ} (he : extended t w) (z : List ℕ) :
    extended t (z ++ w) ↔
      (3 : ℤ)^(z.length+1) ∣ 3 * 2^z.sum * quotient t w + gap 1 z := by
  rw [extended_iff, List.length_append, gap_append, gap_quotient he,
    show z.length + w.length + 1 = w.length + (z.length + 1) by omega,
    pow_add, pow_succ (3 : ℤ) w.length,
    show (2:ℤ)^z.sum * (3^w.length * 3 * quotient t w) =
      3^w.length * (3 * 2^z.sum * quotient t w) by ring,← mul_add]
  exact mul_dvd_mul_iff_left (by positivity : (3 : ℤ)^w.length ≠ 0)

variable {I : Type*} {l s : ℕ}

private theorem boost (l : ℕ) (u : Repair l) (c : ℕ) :
    (2 : ℤ)^(c + fee u) ≡ 2^c [ZMOD 3^(width l+1)] := by
  by_cases h : u = 0
  · simp [h]
  · have he := Int.natCast_modEq_iff.mpr (same_multiplier (width l) c)
    simpa only [fee,h,↓reduceIte,extra,Nat.cast_pow,Nat.cast_ofNat] using he

private theorem second_mod (u : Repair l) :
    (2 : ℤ)^second u ≡ 2^6 * (1+3*(delta (width l) u).val) [ZMOD 3^(width l+1)] := by
  have hc := (by decide : Nat.Coprime 3 4).pow (width l+1) u.val
  have h : (2 : ℕ)^second u ≡ 2^6 * (1+3*(delta (width l) u).val) [MOD 3^(width l+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [mul_left_comm (4^_) (2^6), mul_comm (4^_) (2^_), show (4 : ℕ) = 2^2 from rfl,
      ← pow_mul, ← pow_add, second_sum]
    have he : 2 ^ (6 + fee u) ≡ 2 ^ 6 [MOD 3 ^ (width l+1)] := by
      by_cases hu : u = 0
      · rw [hu,zero_fee,add_zero]
      · simpa only [fee,hu,↓reduceIte,extra] using same_multiplier (width l) 6
    apply he.trans
    rw [pow_mul 2 2 u.val, show (2 : ℕ)^2 = 4 from rfl]
    simpa only [mul_one] using ((delta_spec _ u).mul_left (2^6)).symm
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    using Int.natCast_modEq_iff.mpr h

namespace Alphabet

variable (A : Alphabet I l s)

theorem packet_gap_dvd (x y : I) :
    (3 : ℤ) ∣ gap 1 (A.packet 0 x y) := by
  rw [gap, A.packet_total, zero_fee, add_zero, A.packet_length, A.packet_num]
  simp only [Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,mul_one,
    second,↓reduceIte,base,pow_add (2:ℤ) (s+s)]
  have h : (3 : ℤ) ∣ 3^width l := dvd_pow_self _ (width_pos l).ne'
  apply dvd_sub _ h
  refine ⟨(2:ℤ)^(s+s)*63 - 3*(2^s*(num (A.word x) : ℤ) + 3^l*(num (A.word y) : ℤ)),?_⟩
  ring

theorem packet_gap_shift (u : Repair l) (x y : I) (z : ℤ) :
    3 * 2^(A.packet u x y).sum * z + gap 1 (A.packet u x y) ≡
      3 * 2^base s * z + gap 1 (A.packet 0 x y) -
        3 * 2^(s+s+6) * (delta (width l) u).val [ZMOD 3^(width l+1)] := by
  have ht := boost l u (base s)
  have hh := ((ht.mul_left 3).mul_right z).add
    ((ht.sub ((((second_mod u).add_right 3).mul_left (2^(s+s))).add_right
      (9 * (2^s*(num (A.word x) : ℤ) + 3^l*(num (A.word y) : ℤ))))).sub_right (3^width l))
  simp only [gap,A.packet_total,A.packet_length,A.packet_num,zero_fee,add_zero,
    Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,mul_one]
  apply hh.trans
  rw [show second (0 : Repair l) = 6 by simp [second],pow_add (2:ℤ) (s+s) 6]
  apply congrArg (· % ((3:ℤ)^(width l+1)))
  ring

end Alphabet

end Ternary.Clock
end
end

section
 



noncomputable section

namespace Ternary.Clock

open Words Shortcut

variable {I : Type*} {l s : ℕ}

abbrev Digit (l : ℕ) := ZMod (3 ^ width l)

 
def repair (s : ℕ) (z : Digit l) : Repair l :=
  let c : Digit l := ↑(2 ^ (s+s+6) : ℕ)
  let v := c⁻¹ * z
  (Equiv.ofBijective (delta (width l)) (delta_bijective (width l))).symm ⟨v.val, ZMod.val_lt _⟩

theorem repair_spec (s : ℕ) (z : Digit l) :
    (↑(2 ^ (s+s+6) : ℕ) : Digit l) * ↑(delta (width l) (repair s z)).val = z := by
  let c : Digit l := ↑(2 ^ (s+s+6) : ℕ)
  let e := Equiv.ofBijective (delta (width l)) (delta_bijective (width l))
  let v := c⁻¹ * z
  change c * (↑(e (e.symm ⟨v.val,ZMod.val_lt _⟩)).val : Digit l) = z
  rw [e.apply_symm_apply]
  change c * (↑v.val : Digit l) = z
  rw [ZMod.natCast_zmod_val,show v = c⁻¹ * z from rfl,← mul_assoc]
  rw [ZMod.mul_inv_of_unit _ (unit_two _ _),one_mul]

@[simp] theorem repair_zero (s l : ℕ) : repair s (0 : Digit l) = 0 := by
  apply (delta_bijective (width l)).injective
  have h := repair_spec s (0 : Digit l)
  rw [← mul_zero (↑(2 ^ (s+s+6) : ℕ) : Digit l)] at h
  have hh := (unit_two _ _).mul_left_cancel h
  have h0 := delta_spec (width l) 0
  simp only [Fin.val_zero,pow_zero,one_mul] at h0
  rw [pow_succ'] at h0
  have h₁ : 1 + 3*(delta (width l) 0).val ≡ 1 + 3*0 [MOD 3*3^width l] := by
    simpa only [mul_zero,add_zero] using h0
  have h₂ := (h₁.add_left_cancel' 1).mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
  have h₃ : (↑(delta (width l) 0).val : Digit l) = 0 := by
    simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff ..).mpr h₂
  apply Fin.ext
  rw [mul_zero] at hh
  exact ((ZMod.natCast_eq_natCast_iff ..).mp (hh.trans h₃.symm)).eq_of_lt_of_lt
    (Fin.isLt _) (Fin.isLt _)

namespace Alphabet

variable (A : Alphabet I l s)

 
def symbol (t : ℕ) (w : List ℕ) (x y : I) : Digit l :=
  ↑((2:ℤ)^base s * quotient t w + gap 1 (A.packet 0 x y) / 3)

 
theorem correct {t : ℕ} {w : List ℕ} (he : extended t w)
    (u : Repair l) (x y : I)
    (hz : (↑(2 ^ (s+s+6) : ℕ) : Digit l) * ↑(delta (width l) u).val = A.symbol t w x y) :
    extended t (A.packet u x y ++ w) := by
  rw [extended_append_iff he,packet_length]
  have hh := A.packet_gap_shift u x y (quotient t w)
  apply hh.dvd_iff.mpr
  let U : ℤ := 2^base s * quotient t w + gap 1 (A.packet 0 x y) / 3
  let V : ℤ := 2^(s+s+6) * (delta (width l) u).val
  have hm : V ≡ U [ZMOD (3:ℤ)^width l] := by
    have hcast : (↑V : Digit l) = ↑U := by
      simp only [V,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      simpa only [Nat.cast_pow,Nat.cast_ofNat,symbol,U] using hz
    rw [ZMod.intCast_eq_intCast_iff] at hcast
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hcast
  have h₁ := Int.modEq_iff_dvd.mp hm
  have h₂ := mul_dvd_mul_left (3:ℤ) h₁
  have h₃ := Int.mul_ediv_cancel' (A.packet_gap_dvd x y)
  rw [pow_succ']
  apply h₂.trans
  change 3*(U-V) ∣ _
  have eq : 3*(U-V) = 3*2^base s*quotient t w + gap 1 (A.packet 0 x y) -
      3*2^(s+s+6)*(delta (width l) u).val := by
    unfold U V
    rw [mul_sub,mul_add,h₃]
    ring
  exact dvd_of_eq eq

theorem repair_correct {t : ℕ} {w : List ℕ} (he : extended t w) (x y : I) :
    extended t (A.packet (repair s (A.symbol t w x y)) x y ++ w) :=
  A.correct he _ x y (repair_spec _ _)

end Alphabet

end Ternary.Clock
end
end

section
 



noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut

variable {I : Type*} {n l s : ℕ} (A : Alphabet I l s)

def build (c : Fin n → Repair l) (x y : Fin n → I) : List ℕ :=
  A.joint.pack c fun i => (x i,y i)

theorem build_valid (c : Fin n → Repair l) (x y : Fin n → I) : Valid (A.build c x y) :=
  A.joint.pack_valid _ _

@[simp] theorem build_length (c : Fin n → Repair l) (x y : Fin n → I) :
    (A.build c x y).length = width l * n := A.joint.pack_length _ _

theorem build_sum (c : Fin n → Repair l) (x y : Fin n → I) :
    (A.build c x y).sum = A.joint.time c := A.joint.pack_total _ _

@[simp] theorem build_zero (c : Fin 0 → Repair l) (x y : Fin 0 → I) :
    A.build c x y = [] := by simp [build,Tile.pack]

theorem build_push (c : Fin n → Repair l) (x y : Fin n → I) (u : Repair l) (i j : I) :
    A.build (Fin.snoc c u) (Fin.snoc x i) (Fin.snoc y j) =
      A.packet u i j ++ A.build c x y := by
  simp only [build,Tile.pack,List.ofFn_succ',List.concat_eq_append,Fin.snoc_castSucc,
    Fin.snoc_last,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.flatten_cons]
  rfl

theorem build_head (c : Fin (n+1) → Repair l) (x y : Fin (n+1) → I) :
    A.build c x y = A.build (Fin.tail c) (Fin.tail x) (Fin.tail y) ++
      A.packet (c 0) (x 0) (y 0) := by
  rw [build,Tile.pack_succ]
  rfl

theorem recover_inputs {c c' : Fin n → Repair l} {x y x' y' : Fin n → I}
    (h : A.build c x y = A.build c' x' y') : x = x' ∧ y = y' := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [build_head,build_head] at h
    obtain ⟨ht,hh⟩ := List.append_inj h (by simp)
    obtain ⟨hx,hy⟩ := ih ht
    obtain ⟨hi,hj⟩ := A.recover hh
    exact ⟨(Fin.cons_self_tail x).symm.trans (by rw [hi,hx,Fin.cons_self_tail]),
      (Fin.cons_self_tail y).symm.trans (by rw [hj,hy,Fin.cons_self_tail])⟩

theorem build_row (c : Fin n → Repair l) (x y : Fin n → I) :
    A.build c x y = (A.side true).pack (fun i => (c i,y i)) x := rfl

theorem build_column (c : Fin n → Repair l) (x y : Fin n → I) :
    A.build c x y = (A.side false).pack (fun i => (c i,x i)) y := rfl

theorem packet_add (u : Repair l) (x y X Y : I) :
    num (A.packet u x y) + num (A.packet u X Y) =
    num (A.packet u x Y) + num (A.packet u X y) := by
  simp only [packet_num]
  ring

theorem build_add (c : Fin n → Repair l) (x y X Y : Fin n → I) :
    num (A.build c x y) + num (A.build c X Y) =
    num (A.build c x Y) + num (A.build c X y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [build_head,num_append,A.packet_length,A.build_sum]
    have hp := A.packet_add (c 0) (x 0) (y 0) (X 0) (Y 0)
    have ht := ih (Fin.tail c) (Fin.tail x) (Fin.tail y) (Fin.tail X) (Fin.tail Y)
    linarith only [congrArg (fun z => 2^(A.joint.time (Fin.tail c)) * z) hp,
      congrArg (fun z => 3^width l * z) ht]

theorem quotient_add (t : ℕ) (c : Fin n → Repair l) (x y X Y : Fin n → I)
    (h : extended t (A.build c x y)) (h' : extended t (A.build c X Y))
    (hr : extended t (A.build c x Y)) (hc : extended t (A.build c X y)) :
    quotient t (A.build c x y) + quotient t (A.build c X Y) =
      quotient t (A.build c x Y) + quotient t (A.build c X y) := by
  have he : gap t (A.build c x y) + gap t (A.build c X Y) =
      gap t (A.build c x Y) + gap t (A.build c X y) := by
    simp only [gap,build_sum,build_length]
    have hh := congrArg (Nat.cast : ℕ → ℤ) (A.build_add c x y X Y)
    simp only [Nat.cast_add] at hh
    linarith only [hh]
  rw [gap_quotient h,gap_quotient h',gap_quotient hr,gap_quotient hc] at he
  simp only [build_length,← mul_add] at he
  exact mul_left_cancel₀ (by positivity) he

end Ternary.Clock.Alphabet
end
end

section
 



noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut

variable {I : Type*} {n r l s : ℕ} (A : Alphabet I l s)

theorem local_add (x y X Y : I) :
    gap 1 (A.packet 0 x y) / 3 + gap 1 (A.packet 0 X Y) / 3 =
    gap 1 (A.packet 0 x Y) / 3 + gap 1 (A.packet 0 X y) / 3 := by
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
  rw [mul_add,mul_add,Int.mul_ediv_cancel' (A.packet_gap_dvd x y),
    Int.mul_ediv_cancel' (A.packet_gap_dvd X Y),Int.mul_ediv_cancel' (A.packet_gap_dvd x Y),
    Int.mul_ediv_cancel' (A.packet_gap_dvd X y)]
  simp only [gap,packet_total,packet_length]
  have hh := congrArg (Nat.cast : ℕ → ℤ) (A.packet_add 0 x y X Y)
  simp only [Nat.cast_add] at hh
  linarith only [hh]

def cut (h : n ≤ r) (x : Fin r → I) := fun i : Fin n => x (i.castLE h)

theorem cut_next (h : n < r) (x : Fin r → I) :
    cut h x = Fin.snoc (cut h.le x) (x ⟨n,h⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem cut_self (x : Fin r → I) : cut le_rfl x = x := rfl

def readDigit (t : ℕ) (h : n < r) (c : Fin n → Repair l) (x y : Fin r → I) : Digit l :=
  A.symbol t (A.build c (cut h.le x) (cut h.le y)) (x ⟨n,h⟩) (y ⟨n,h⟩)

 
def live (t : ℕ) (h : n ≤ r) (c : Fin n → Repair l)
    (P Q : Finset (Fin r → I)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, extended t (A.build c (cut h x) (cut h y))

theorem digit_add {P Q : Finset (Fin r → I)} {t : ℕ} {h : n < r} {c : Fin n → Repair l}
    (he : A.live t h.le c P Q) {x y X Y} (hx : x ∈ P) (hy : y ∈ Q)
    (hX : X ∈ P) (hY : Y ∈ Q) :
    A.readDigit t h c x y + A.readDigit t h c X Y =
      A.readDigit t h c x Y + A.readDigit t h c X y := by
  have hh := A.quotient_add t c _ _ _ _ (he _ hx _ hy) (he _ hX _ hY)
    (he _ hx _ hY) (he _ hX _ hy)
  have hg := A.local_add (x ⟨n,h⟩) (y ⟨n,h⟩) (X ⟨n,h⟩) (Y ⟨n,h⟩)
  unfold readDigit symbol
  rw [← Int.cast_add,← Int.cast_add]
  apply congrArg (Int.cast : ℤ → Digit l)
  linarith only [hg,congrArg (fun z => (2:ℤ)^base s * z) hh]

theorem label_split {P Q : Finset (Fin r → I)} {t : ℕ} {h : n < r} {c : Fin n → Repair l}
    (he : A.live t h.le c P Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
    ∃ f g : (Fin r → I) → Digit l, ∀ x ∈ P, ∀ y ∈ Q,
      A.readDigit t h c x y = f x - g y := by
  obtain ⟨X,hX⟩ := hp
  obtain ⟨Y,hY⟩ := hq
  refine ⟨fun x => A.readDigit t h c x Y,
    fun y => A.readDigit t h c X Y - A.readDigit t h c X y,?_⟩
  intro x hx y hy
  have hh := A.digit_add (h := h) he hx hy hX hY
  apply add_right_cancel (b := A.readDigit t h c X Y)
  rw [hh]
  ring

theorem live_next {P Q : Finset (Fin r → I)} {t : ℕ} {h : n < r} {c : Fin n → Repair l}
    (he : A.live t h.le c P Q) (z : Digit l)
    (hz : ∀ x ∈ P, ∀ y ∈ Q, A.readDigit t h c x y = z) :
    A.live t h (Fin.snoc c (repair s z)) P Q := by
  intro x hx y hy
  rw [cut_next,cut_next,build_push,← hz x hx y hy]
  exact A.repair_correct (he x hx y hy) _ _

end Ternary.Clock.Alphabet
end
end
