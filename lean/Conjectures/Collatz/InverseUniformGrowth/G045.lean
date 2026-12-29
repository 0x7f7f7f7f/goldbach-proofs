import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
section
 



namespace Ternary.Words

 
def Valid (w : List ℕ) : Prop := ∀ e ∈ w, 0 < e

 
def num : List ℕ → ℕ
  | [] => 0
  | a :: w => 2 ^ a * num w + 3 ^ w.length

@[simp] theorem valid_cons {a : ℕ} {w : List ℕ} :
    Valid (a :: w) ↔ 0 < a ∧ Valid w := List.forall_mem_cons

@[simp] theorem num_nil : num [] = 0 := rfl

theorem num_cons (a : ℕ) (w : List ℕ) :
    num (a :: w) = 2 ^ a * num w + 3 ^ w.length := rfl

 
theorem num_append (u v : List ℕ) :
    num (u ++ v) = 2 ^ u.sum * num v + 3 ^ v.length * num u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, num_cons, ih, List.length_append, List.sum_cons, pow_add]
    ring

theorem odd_num_cons {a : ℕ} (ha : 0 < a) (w : List ℕ) :
    Odd (num (a :: w)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨k, hk⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := w.length)
  refine ⟨2 ^ b * num w + k, ?_⟩
  rw [num_cons, pow_succ, hk]
  ring

private theorem exp_eq {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b := by
  have h₁ : 2 ^ a ∣ 2 ^ b * y := h ▸ dvd_mul_right _ _
  have h₂ : 2 ^ b ∣ 2 ^ a * x := h.symm ▸ dvd_mul_right _ _
  have p := ((Nat.coprime_two_left.mpr hy).pow_left a).dvd_of_dvd_mul_right h₁
  have q := ((Nat.coprime_two_left.mpr hx).pow_left b).dvd_of_dvd_mul_right h₂
  exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp p)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp q)

 
theorem num_injective {u v : List ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (he : num u = num v) :
    u = v := by
  induction u generalizing v with
  | nil => simpa using hl.symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have huv := Nat.succ.inj hl
      rw [num_cons, num_cons, huv] at he
      have hh := Nat.add_right_cancel he
      rw [valid_cons] at hu hv
      simp only [List.sum_cons] at hs
      have hab : a = b := by
        cases u <;> cases v <;> simp only [List.length_nil, List.length_cons] at huv
        · simpa using hs
        · omega
        · omega
        · exact exp_eq (odd_num_cons (valid_cons.mp hu.2).1 _)
            (odd_num_cons (valid_cons.mp hv.2).1 _) hh
      subst b
      have huv' := ih hu.2 hv.2 huv (Nat.add_left_cancel hs)
        (Nat.mul_left_cancel (by positivity) hh)
      rw [huv']

 
theorem num_lt (w : List ℕ) : num w < 2 ^ w.sum * 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [num_cons, List.sum_cons, List.length_cons, pow_add, pow_succ]
    have h₁ := Nat.mul_lt_mul_of_pos_left ih (by positivity : 0 < 2 ^ a)
    have h₂ : 3 ^ w.length ≤ 2 ^ a * 2 ^ w.sum * 3 ^ w.length :=
      Nat.le_mul_of_pos_left _ (by positivity)
    linarith only [h₁, h₂, Nat.zero_le (3 ^ w.length)]

theorem num_lt_mod {w : List ℕ} {K m : ℕ} (hs : w.sum ≤ K * w.length)
    (hm : (K + 1) * w.length ≤ m) : num w < 3 ^ m := by
  apply (num_lt w).trans_le
  calc
    _ ≤ 3 ^ w.sum * 3 ^ w.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ (w.sum + w.length) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, one_mul] at hm; omega)

 
def residue (m : ℕ) (w : List ℕ) : ZMod (3 ^ m) :=
  (num w : ZMod (3 ^ m)) * ((↑(2 ^ w.sum : ℕ) : ZMod (3 ^ m)))⁻¹

theorem unit_two (m d : ℕ) : IsUnit (↑(2 ^ d : ℕ) : ZMod (3 ^ m)) := by
  exact ⟨ZMod.unitOfCoprime _ ((by decide : Nat.Coprime 2 3).pow d m),
    ZMod.coe_unitOfCoprime _ _⟩

theorem residue_clear (m : ℕ) (w : List ℕ) :
    residue m w * (↑(2 ^ w.sum : ℕ) : ZMod (3 ^ m)) = num w := by
  rw [residue, mul_assoc, ZMod.inv_mul_of_unit _ (unit_two _ _), mul_one]

 
theorem separation {u v : List ℕ} {K m : ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (hK : u.sum ≤ K * u.length)
    (hm : (K + 1) * u.length ≤ m) (hr : residue m u = residue m v) : u = v := by
  apply num_injective hu hv hl hs
  have h : (num u : ZMod (3 ^ m)) = num v := by
    rw [← residue_clear m u, ← residue_clear m v, hr, hs]
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact h.eq_of_lt_of_lt (num_lt_mod hK hm)
    (num_lt_mod (K := K) (by rw [← hs, ← hl]; exact hK) (by rw [← hl]; exact hm))

end Ternary.Words
end

section
 



namespace Ternary.Words

 
inductive Path : List ℕ → ℕ → ℕ → Prop where
  | nil {x} (odd : Odd x) : Path [] x x
  | cons {w e x y t} (pos : 0 < e) (odd : Odd x)
      (step : 2 ^ e * y = 3 * x + 1) (tail : Path w y t) :
      Path (e :: w) x t

variable {w u v : List ℕ} {x t y a : ℕ}

theorem Path.odd (h : Path w x t) : Odd x := by
  cases h with
  | nil p => exact p
  | cons _ p _ _ => exact p

theorem Path.valid (h : Path w x t) : Valid w := by
  induction h with
  | nil => simp [Valid]
  | cons p _ _ _ ih => exact valid_cons.mpr ⟨p, ih⟩

theorem Path.append (h : Path u x y) (h' : Path v y t) : Path (u ++ v) x t := by
  induction h with
  | nil => exact h'
  | cons p hx hxy _ ih => exact .cons p hx hxy (ih h')

 
theorem Path.affine (h : Path w x t) :
    2 ^ w.sum * t = 3 ^ w.length * x + num w := by
  induction h with
  | nil => simp
  | @cons w e x y t _ _ hxy _ ih =>
    rw [List.sum_cons, List.length_cons, num_cons, pow_add, mul_assoc, ih, pow_succ]
    calc
      _ = 3 ^ w.length * (2 ^ e * y) + 2 ^ e * num w := by ring
      _ = _ := by rw [hxy]; ring

theorem Path.unique_source (hu : Path w x t) (hv : Path w y t) :
    x = y :=
  Nat.mul_left_cancel (by positivity) (Nat.add_right_cancel (hu.affine.symm.trans hv.affine))

theorem Path.unique_word (hu : Path u x t) {z : ℕ} (hv : Path v x z)
    (hl : u.length = v.length) : u = v ∧ t = z := by
  induction hu generalizing v with
  | nil =>
    cases hv with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at hl
  | @cons w e x y t _ _ hxy hp ih =>
    cases hv with
    | nil => simp at hl
    | @cons w' e' _ y' _ _ _ hxy' hp' =>
      have he : e = e' := by
        have h₁ : 2 ^ e ∣ 2 ^ e' * y' := by rw [hxy', ← hxy]; exact dvd_mul_right _ _
        have h₂ : 2 ^ e' ∣ 2 ^ e * y := by rw [hxy, ← hxy']; exact dvd_mul_right _ _
        have p := ((Nat.coprime_two_left.mpr hp'.odd).pow_left e).dvd_of_dvd_mul_right h₁
        have q := ((Nat.coprime_two_left.mpr hp.odd).pow_left e').dvd_of_dvd_mul_right h₂
        exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp p)
          ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp q)
      subst e'
      have hy : y = y' := Nat.mul_left_cancel (by positivity) (hxy.trans hxy'.symm)
      subst y'
      obtain ⟨hh, ht⟩ := ih hp' (Nat.succ.inj hl)
      exact ⟨congrArg (List.cons e) hh, ht⟩

theorem residue_iff (w : List ℕ) (m t : ℕ) :
    residue m w = (t : ZMod (3 ^ m)) ↔ 2 ^ w.sum * t ≡ num w [MOD 3 ^ m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  constructor
  · intro e
    rw [← e, mul_comm, residue_clear]
  · intro e
    apply (unit_two m w.sum).mul_right_cancel
    rw [residue_clear, ← e, mul_comm]

theorem Path.residue_eq (h : Path w x t) :
    residue w.length w = (t : ZMod (3 ^ w.length)) := by
  rw [residue_iff, h.affine]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).add_right _ |>.trans
    (by rw [zero_add])

private theorem inverse_exists (ha : 0 < a) (ht : Odd t)
    (hc : 2 ^ a * t ≡ 1 [MOD 3]) :
    ∃ y, Odd y ∧ 2 ^ a * t = 3 * y + 1 := by
  have ht' : t % 2 = 1 := Nat.odd_iff.mp ht
  have he : 2 ∣ 2 ^ a * t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _
  have hp := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := a)) (show 0 < t by omega)
  change (2 ^ a * t) % 3 = 1 % 3 at hc
  refine ⟨(2 ^ a * t)/3, Nat.odd_iff.mpr ?_, ?_⟩ <;> omega

 
theorem path_of_modEq (hw : Valid w) (ht : Odd t)
    (hc : 2 ^ w.sum * t ≡ num w [MOD 3 ^ w.length]) : ∃ x, Path w x t := by
  induction w using List.reverseRecOn generalizing t with
  | nil => exact ⟨t, .nil ht⟩
  | append_singleton w a ih =>
    have hwa : Valid w ∧ 0 < a :=
      ⟨fun e he => hw e (List.mem_append_left _ he), hw a (by simp)⟩
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.length_append,
      List.length_cons, List.length_nil, num_append, num_cons, num_nil, mul_zero,
      pow_zero, zero_add, mul_one, pow_one, pow_add] at hc
    rw [mul_assoc, mul_comm (3 ^ w.length)] at hc
    have h3 := hc.of_mul_right (3 ^ w.length)
    have h4 : 2 ^ w.sum * (2 ^ a * t) ≡ 2 ^ w.sum * 1 [MOD 3] := by
      rw [mul_one]
      exact h3.trans (by simp [Nat.ModEq])
    have cop : Nat.Coprime 3 (2 ^ w.sum) := (by decide : Nat.Coprime 3 2).pow_right _
    obtain ⟨y,hy,eq⟩ := inverse_exists hwa.2 ht (h4.cancel_left_of_coprime cop)
    rw [eq, mul_add, mul_one, add_comm (2 ^ w.sum * _), ← mul_assoc,
      mul_comm (2 ^ w.sum) 3, mul_assoc] at hc
    have h5 := (hc.add_left_cancel' _).mul_left_cancel' (by decide : 3 ≠ 0)
    obtain ⟨x,hx⟩ := ih hwa.1 hy h5
    exact ⟨x,hx.append (.cons hwa.2 hy eq (.nil ht))⟩

 
theorem path_iff (hw : Valid w) (ht : Odd t) :
    (∃! x, Path w x t) ↔ residue w.length w = (t : ZMod (3 ^ w.length)) := by
  constructor
  · rintro ⟨x,hx,_⟩
    exact hx.residue_eq
  · intro h
    obtain ⟨x,hx⟩ := path_of_modEq hw ht ((residue_iff ..).mp h)
    exact ⟨x,hx,fun _ hy => hy.unique_source hx⟩

end Ternary.Words
end

section
 



namespace Ternary.Words

 
def low (m : ℕ) (w : List ℕ) : ℕ := (residue m w).val

 
def high (r m : ℕ) (w : List ℕ) : ℕ := low (r + m) w / 3 ^ r

theorem low_spec (w : List ℕ) (m : ℕ) :
    2 ^ w.sum * low m w ≡ num w [MOD 3 ^ m] :=
  (residue_iff ..).mp (ZMod.natCast_zmod_val _).symm

theorem split_low (r m : ℕ) (w : List ℕ) :
    low (r + m) w = low r w + 3 ^ r * high r m w := by
  have h := (low_spec w (r + m)).of_dvd (pow_dvd_pow 3 (Nat.le_add_right r m))
  have h' : low r w = low (r + m) w % 3 ^ r := by
    unfold low
    rw [(residue_iff ..).mpr h, ZMod.val_natCast]
    rfl
  rw [h', high, Nat.mod_add_div]

theorem low_append (u v : List ℕ) : low v.length (u ++ v) = low v.length v := by
  have h : 2 ^ (u ++ v).sum * low v.length v ≡ num (u ++ v) [MOD 3 ^ v.length] := by
    rw [List.sum_append, pow_add, mul_assoc, num_append]
    exact ((low_spec v v.length).mul_left _).trans (by simp [Nat.ModEq])
  unfold low
  rw [(residue_iff ..).mpr h, low, ZMod.natCast_zmod_val]

theorem high_congr (m : ℕ) (u v : List ℕ) :
    2 ^ v.sum * high v.length m (u ++ v) ≡
      2 ^ v.sum * high v.length m v + low m u [MOD 3 ^ m] := by
  have h₁ := low_spec (u ++ v) (v.length + m)
  have h₂ := (low_spec v (v.length + m)).mul_left (2 ^ u.sum)
  have h₃ := (low_spec u m).mul_left' (3 ^ v.length)
  rw [pow_add, num_append, List.sum_append, pow_add, mul_assoc] at h₁
  rw [pow_add] at h₂
  have h := h₁.trans (h₂.add h₃).symm
  rw [mul_left_comm (3 ^ v.length) (2 ^ u.sum), ← mul_add] at h
  replace h := h.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow v.length u.sum).mul_left
      ((by decide : Nat.Coprime 3 2).pow m u.sum))
  rw [split_low, split_low v.length m v, low_append, mul_add, mul_add,
    mul_left_comm (2 ^ v.sum) (3 ^ v.length), mul_left_comm (2 ^ v.sum) (3 ^ v.length), add_assoc, ← mul_add] at h
  exact (h.add_left_cancel' _).mul_left_cancel' (by positivity)

 
noncomputable def carryPerm (m : ℕ) (v : List ℕ) : Equiv.Perm (ZMod (3 ^ m)) :=
  ((Units.mulRight (unit_two m v.sum).unit).symm).trans
    (Equiv.addLeft (↑(high v.length m v)))

 
theorem high_append (m : ℕ) (u v : List ℕ) :
    (↑(high v.length m (u ++ v)) : ZMod (3 ^ m)) = carryPerm m v (residue m u) := by
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr (high_congr m u v)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, low, ZMod.natCast_zmod_val] at h
  let F := Units.mulRight (unit_two m v.sum).unit
  change _ = (↑(high v.length m v) : ZMod (3 ^ m)) + F.symm (residue m u)
  apply (unit_two m v.sum).mul_right_cancel
  rw [add_mul, mul_comm _ (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)), h,
    mul_comm (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)) (↑(high v.length m v) : ZMod (3 ^ m))]
  congr 1
  exact (F.apply_symm_apply (residue m u)).symm

 
theorem high_separation {u v : List ℕ} {K r m : ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (hK : u.sum ≤ K * u.length)
    (hm : (K + 1) * u.length ≤ r + m) (hr : low r u = low r v)
    (hh : high r m u = high r m v) : u = v := by
  apply separation hu hv hl hs hK hm
  apply ZMod.val_injective
  change low (r + m) u = low (r + m) v
  rw [split_low, split_low r m v, hr, hh]

end Ternary.Words
end
