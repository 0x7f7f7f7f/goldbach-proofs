import Conjectures.Collatz.InverseUniformGrowth.G048
section
 


noncomputable section

namespace Ternary

open Finset Real

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] {Q : Ω → ℝ}

 
def pair (X : Ω → α) (Y : Ω → β) (v : Ω) : α × β := (X v, Y v)

 
def SameInfo (A : Ω → α) (B : Ω → β) : Prop := ∀ u v, A u = A v ↔ B u = B v

 
def H (Q : Ω → ℝ) (X : Ω → α) : ℝ := ent (push X Q)

 
def cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (p : α) (x : β) : ℝ :=
  push (pair P X) Q (p,x) / push P Q p

 
def condH (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) : ℝ :=
  ∑ p, push P Q p * ent (cond Q P X p)

theorem push_sum (X : Ω → α) (Q : Ω → ℝ) (g : α → ℝ) :
    ∑ x, push X Q x * g x = ∑ v, Q v * g (X v) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype α] in
theorem push_pos (hQ : Law Q) (X : Ω → α) {v : Ω} (hv : 0 < Q v) :
    0 < push X Q (X v) := by
  apply sum_pos'
  · intro i _
    split
    · exact hQ.nonneg _
    · exact le_rfl
  · exact ⟨v, mem_univ _, by simp [hv]⟩

theorem H_eq (X : Ω → α) (Q : Ω → ℝ) :
    H Q X = -(∑ v, Q v * log (push X Q (X v))) := by
  rw [H, ent, push_sum X Q (fun x => log (push X Q x))]

omit [Fintype α] [Fintype β] in
theorem SameInfo.mass {X : Ω → α} {Y : Ω → β} (h : SameInfo X Y) (Q : Ω → ℝ) (v : Ω) :
    push X Q (X v) = push Y Q (Y v) := by
  apply sum_congr rfl
  intro w _
  simp only [h w v]

theorem SameInfo.H_eq {X : Ω → α} {Y : Ω → β} (h : SameInfo X Y) (Q : Ω → ℝ) :
    H Q X = H Q Y := by
  rw [Ternary.H_eq, Ternary.H_eq]
  simp only [h.mass Q]

omit [Fintype α] in
theorem left_push (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    left (push (pair X Y) Q) = push X Q := by
  funext x
  unfold left push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : X v = x <;> simp [pair, h]

omit [Fintype β] in
theorem right_push (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    right (push (pair X Y) Q) = push Y Q := by
  funext y
  unfold right push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h : Y v = y <;> simp [pair, h]

theorem mi_push (hQ : Law Q) (X : Ω → α) (Y : Ω → β) :
    mi (push (pair X Y) Q) = H Q X + H Q Y - H Q (pair X Y) := by
  rw [mi_ent (hQ.push _), left_push, right_push]
  rfl

theorem Law.cond (hQ : Law Q) (P : Ω → α) (X : Ω → β) {p : α}
    (hp : 0 < Ternary.push P Q p) : Law (Ternary.cond Q P X p) where
  nonneg x := div_nonneg ((hQ.push _).nonneg _) hp.le
  total := by
    simp only [Ternary.cond, div_eq_mul_inv, ← sum_mul]
    change Ternary.left (Ternary.push (pair P X) Q) p * _ = _
    rw [left_push, mul_inv_cancel₀ hp.ne']

omit [Fintype α] [Fintype β] in
theorem cond_pos (hQ : Law Q) (P : Ω → α) (X : Ω → β) {v : Ω} (hv : 0 < Q v) :
    0 < cond Q P X (P v) (X v) :=
  div_pos (push_pos hQ (pair P X) hv) (push_pos hQ P hv)

theorem cond_mul (hQ : Law Q) (P : Ω → α) (X : Ω → β) (p : α) (x : β) :
    push P Q p * cond Q P X p x = push (pair P X) Q (p,x) := by
  rcases ((hQ.push P).nonneg p).eq_or_lt with h | h
  · have hz : push (pair P X) Q (p,x) = 0 := by
      apply le_antisymm _ ((hQ.push _).nonneg _)
      by_contra! ht
      have hl := left_pos (hQ.push (pair P X)) ht
      rw [left_push] at hl
      exact hl.ne h
    rw [← h, zero_mul, hz]
  · exact mul_div_cancel₀ _ h.ne'

theorem cond_sum (hQ : Law Q) (P : Ω → α) (X : Ω → β) (g : α → β → ℝ) :
    (∑ p, push P Q p * ∑ x, cond Q P X p x * g p x) =
    ∑ v, Q v * g (P v) (X v) := by
  have he := push_sum (pair P X) Q (fun z => g z.1 z.2)
  rw [Fintype.sum_prod_type] at he
  simp only [mul_sum, ← mul_assoc, cond_mul hQ]
  exact he

 
theorem condH_eq (hQ : Law Q) (P : Ω → α) (X : Ω → β) :
    condH Q P X = H Q (pair P X) - H Q P := by
  have he : condH Q P X = -(∑ v, Q v * log (cond Q P X (P v) (X v))) := by
    simp only [condH, ent, mul_neg, sum_neg_distrib,
      cond_sum hQ P X (fun p x => log (cond Q P X p x))]
  rw [he, H_eq, H_eq, neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  change Q v * log (push (pair P X) Q (pair P X v) / push P Q (P v)) = _
  rw [Real.log_div (push_pos hQ (pair P X) hv).ne' (push_pos hQ P hv).ne', mul_sub]

omit [Fintype α] [Fintype β] in
theorem left_cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    left (cond Q P (pair X Y) p) = cond Q P X p := by
  funext x
  simp only [left, cond, div_eq_mul_inv, ← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v = p <;> by_cases hx : X v = x <;> simp [pair, hp, hx]

omit [Fintype α] [Fintype γ] in
theorem right_cond (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    right (cond Q P (pair X Y) p) = cond Q P Y p := by
  funext y
  simp only [right, cond, div_eq_mul_inv, ← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v = p <;> by_cases hy : Y v = y <;> simp [pair, hp, hy]

 
theorem cond_mi_eq (hQ : Law Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    ∑ p, push P Q p * mi (cond Q P (pair X Y) p) =
    condH Q P X + condH Q P Y - condH Q P (pair X Y) := by
  simp only [condH, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  rw [mi_ent (hQ.cond P _ hp), left_cond, right_cond, mul_sub, mul_add]

theorem cond_subadditive (hQ : Law Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    condH Q P (pair X Y) ≤ condH Q P X + condH Q P Y := by
  rw [← sub_nonneg, ← cond_mi_eq hQ]
  apply sum_nonneg
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  exact mul_nonneg hp.le (mi_nonneg (hQ.cond P _ hp))

 
theorem cond_mono (hQ : Law Q) {P : Ω → α} {A : Ω → β} (X : Ω → γ)
    (h : ∀ u v, P u = P v → A u = A v) : condH Q P X ≤ condH Q A X := by
  have h1 : SameInfo (pair A P) P := by
    intro u v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp, hp⟩⟩
  have h2 : SameInfo (pair A (pair P X)) (pair P X) := by
    intro u v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp.1, hp⟩⟩
  have he := cond_subadditive hQ A P X
  rw [condH_eq hQ A (pair P X), condH_eq hQ A P, h1.H_eq, h2.H_eq] at he
  rw [condH_eq hQ P X]
  linarith only [he]

end Ternary
end
end

section
 


noncomputable section

namespace Ternary

open Finset Real

variable {Ω α β γ α' β' τ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype α'] [Fintype β'] [Fintype τ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq α'] [DecidableEq β'] [DecidableEq τ] {Q : Ω → ℝ}

theorem mi_step (hQ : Law Q) {P : Ω → γ} {A : Ω → α} {B : Ω → β}
    {A' : Ω → α'} {B' : Ω → β'} {U X Y : Ω → τ}
    (hp : SameInfo P (pair A B))
    (ha : SameInfo A' (pair A U)) (hb : SameInfo B' (pair B Y))
    (hu : SameInfo (pair P U) (pair P X)) :
    ∑ p, push P Q p * mi (cond Q P (pair X Y) p) ≤
      mi (push (pair A' B') Q) - mi (push (pair A B) Q) := by
  have h1 := cond_mono hQ U (P := P) (A := A)
    (fun u v h => congrArg Prod.fst ((hp u v).mp h))
  have h2 := cond_mono hQ Y (P := P) (A := B)
    (fun u v h => congrArg Prod.snd ((hp u v).mp h))
  have he : SameInfo (pair A' B') (pair P (pair X Y)) := by
    intro u v
    have hp' := hp u v
    have ha' := ha u v
    have hb' := hb u v
    have hu' := hu u v
    simp only [pair, Prod.mk.injEq] at hp' ha' hb' hu' ⊢
    rw [ha', hb']
    constructor
    · rintro ⟨⟨hA,hU⟩,⟨hB,hY⟩⟩
      have h := hp'.mpr ⟨hA,hB⟩
      exact ⟨h, (hu'.mp ⟨h,hU⟩).2, hY⟩
    · rintro ⟨h, hX, hY⟩
      exact ⟨⟨(hp'.mp h).1, (hu'.mpr ⟨h,hX⟩).2⟩, (hp'.mp h).2, hY⟩
  rw [condH_eq hQ, condH_eq hQ, hu.H_eq, ← ha.H_eq] at h1
  rw [condH_eq hQ, condH_eq hQ, ← hb.H_eq] at h2
  rw [cond_mi_eq hQ, condH_eq hQ, condH_eq hQ, condH_eq hQ,
      mi_push hQ, mi_push hQ, he.H_eq, ← hp.H_eq]
  linarith only [h1, h2]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [Fintype γ] in
theorem cond_shear (P : Ω → γ) (X Y : Ω → G) (Q : Ω → ℝ) (p : γ) :
    shear (cond Q P (pair X Y) p) = cond Q P (pair (fun v => X v + Y v) Y) p := by
  funext z
  obtain ⟨x, y⟩ := z
  simp only [shear, cond]
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h : Y v = y <;> simp [pair, h, eq_sub_iff_add_eq]

omit [Fintype γ] [DecidableEq γ] [DecidableEq G] [Fintype Ω] in
theorem SameInfo.translate (P : Ω → γ) (X : Ω → G) (c : γ → G) :
    SameInfo (pair P (fun v => X v + c (P v))) (pair P X) := by
  intro u v
  by_cases h : P u = P v <;> simp [pair, h]

theorem sum_steps {f g : ℕ → ℝ} {n : ℕ} (h0 : 0 ≤ g 0)
    (h : ∀ i < n, f i ≤ g (i+1) - g i) :
    ∑ i ∈ range n, f i ≤ g n := by
  apply (sum_le_sum (s := range n) (fun i hi => h i (mem_range.mp hi))).trans
  rw [sum_range_sub]
  exact sub_le_self _ h0

end Ternary
end
end

section
 


noncomputable section

namespace Ternary.ModBlock

open Finset Real

variable {p m : ℕ} [NeZero p]

 
def low (k : ℕ) (x : ZMod (p^m)) : ZMod (p^k) := x.val

 
def block (k D : ℕ) (x : ZMod (p^m)) : ZMod (p^D) := ↑(x.val / p^k)

 
def carry {k : ℕ} (D : ℕ) (s : ZMod (p^k) × ZMod (p^k)) : ZMod (p^D) :=
  if p^k ≤ s.1.val + s.2.val then 1 else 0

theorem low_self (x : ZMod (p^m)) : low m x = x := ZMod.natCast_zmod_val x

theorem low_add {k : ℕ} (hk : k ≤ m) (x y : ZMod (p^m)) :
    low k (x+y) = low k x + low k y := by
  unfold low
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hk)

theorem block_add {k D : ℕ} (h : k + D ≤ m) (x y : ZMod (p^m)) :
    block k D (x+y) = block k D x + block k D y + carry D (low k x, low k y) := by
  have hk : 0 < p^k := pow_pos (NeZero.pos p) _
  have hmod (a : ℕ) : a % p^m / p^k % p^D = a / p^k % p^D := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a, ← pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)]
  have he : block k D (x+y) = (↑((x.val + y.val) / p^k) : ZMod (p^D)) := by
    unfold block
    rw [ZMod.natCast_eq_natCast_iff, ZMod.val_add]
    exact hmod _
  rw [he, Nat.add_div hk]
  simp only [block, carry, low, ZMod.val_natCast, Nat.cast_add]
  split <;> simp

omit [NeZero p] in
theorem low_split (k D : ℕ) (x y : ZMod (p^m)) :
    low (k+D) x = low (k+D) y ↔ low k x = low k y ∧ block k D x = block k D y := by
  simp only [low, block, ZMod.natCast_eq_natCast_iff, Nat.ModEq, pow_add]
  constructor
  · intro h
    have h1 := congrArg (fun a : ℕ => a % p^k) h
    have h2 := congrArg (fun a : ℕ => a / p^k) h
    simp only [Nat.mod_mul_right_mod] at h1
    simp only [Nat.mod_mul_right_div_self] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    rw [Nat.mod_mul, Nat.mod_mul (x := y.val), h1, h2]

variable {Ω : Type*}

omit [NeZero p] in
theorem low_decompose (X : Ω → ZMod (p^m)) {k l : ℕ} (hk : k ≤ l) :
    SameInfo (low l ∘ X) (pair (low k ∘ X) (block k (l-k) ∘ X)) := by
  intro u v
  simp only [Function.comp_apply, pair, Prod.mk.injEq]
  have hh := low_split k (l-k) (X u) (X v)
  rw [Nat.add_sub_of_le hk] at hh
  exact hh

theorem low_joint (X Y : Ω → ZMod (p^m)) {k : ℕ} (hk : k ≤ m) :
    SameInfo (pair (low k ∘ X) (low k ∘ Y))
      (pair (low k ∘ (fun v => X v + Y v)) (low k ∘ Y)) := by
  intro u v
  simp only [pair, Prod.mk.injEq, Function.comp_apply, low_add hk]
  by_cases h : low k (Y u) = low k (Y v) <;> simp [h]

 
def past (k : ℕ) (X Y : Ω → ZMod (p^m)) := pair (low k ∘ X) (low k ∘ Y)

 
def current (k D : ℕ) (X Y : Ω → ZMod (p^m)) := pair (block k D ∘ X) (block k D ∘ Y)

variable [Fintype Ω] {Q : Ω → ℝ}

theorem first_step (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {k l : ℕ} (hk : k ≤ l) :
    ∑ s, push (past k X Y) Q s *
        mi (cond Q (past k X Y) (current k (l-k) X Y) s) ≤
      mi (push (past l X Y) Q) - mi (push (past k X Y) Q) :=
  mi_step hQ (fun _ _ => Iff.rfl) (low_decompose X hk)
    (low_decompose Y hk) (fun _ _ => Iff.rfl)

theorem sum_step (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {k l : ℕ}
    (hk : k ≤ l) (hl : l ≤ m) :
    ∑ s, push (past k X Y) Q s *
        mi (shear (cond Q (past k X Y) (current k (l-k) X Y) s)) ≤
      mi (push (past l (fun v => X v + Y v) Y) Q) -
      mi (push (past k (fun v => X v + Y v) Y) Q) := by
  let Z := fun v => X v + Y v
  let Xb := block k (l-k) ∘ X
  let Yb := block k (l-k) ∘ Y
  have he : block k (l-k) ∘ Z =
      fun v => Xb v + Yb v + carry (l-k) (past k X Y v) := by
    funext v
    exact block_add (by omega) _ _
  have hu : SameInfo (pair (past k X Y) (block k (l-k) ∘ Z))
      (pair (past k X Y) (fun v => Xb v + Yb v)) := by
    rw [he]
    exact SameInfo.translate (past k X Y) _ (carry _)
  simp only [current, cond_shear]
  exact mi_step hQ (low_joint X Y (hk.trans hl)) (low_decompose Z hk)
    (low_decompose Y hk) hu


 
theorem two_chains (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {r : ℕ → ℕ} {n : ℕ}
    (hr : ∀ i < n, r i ≤ r (i+1) ∧ r (i+1) ≤ m) (hend : r n = m) :
    let P := fun i => past (r i) X Y
    let J := fun i => cond Q (P i) (current (r i) (r (i+1)-r i) X Y)
    (∑ i ∈ range n, ∑ s, push (P i) Q s * mi (J i s)) ≤ mi (push (pair X Y) Q) ∧
    (∑ i ∈ range n, ∑ s, push (P i) Q s * mi (shear (J i s))) ≤
      mi (push (pair (fun v => X v + Y v) Y) Q) := by
  have he (A : Ω → ZMod (p^m)) : mi (push (past (r n) A Y) Q) =
      mi (push (pair A Y) Q) := by
    rw [hend]
    have hh : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
    simp only [past, hh, Function.id_comp]
  constructor
  · rw [← he]
    exact sum_steps (g := fun i => mi (push (past (r i) X Y) Q))
      (mi_nonneg (hQ.push _)) (fun i hi => first_step hQ X Y (hr i hi).1)
  · rw [← he]
    exact sum_steps (g := fun i => mi (push (past (r i) (fun v => X v + Y v) Y) Q))
      (mi_nonneg (hQ.push _))
      (fun i hi => sum_step hQ X Y (hr i hi).1 (hr i hi).2)

end Ternary.ModBlock
end
end

section
 


noncomputable section

namespace Ternary

open Finset Real

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {Q : Ω → ℝ}

omit [Fintype α] in
theorem push_pos_iff (hQ : Law Q) (A : Ω → α) (x : α) :
    0 < push A Q x ↔ ∃ v, A v = x ∧ 0 < Q v := by
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases he : A v = x
    · simp only [he, ite_true] at hv
      exact ⟨v, he, lt_of_le_of_ne (hQ.nonneg _) hv.symm⟩
    · simp [he] at hv
  · rintro ⟨v,rfl,hv⟩
    exact push_pos hQ A hv

omit [Fintype β] in
theorem cond_pos_iff (hQ : Law Q) (P : Ω → α) (X : Ω → β) (s : α) (x : β) :
    0 < cond Q P X s x ↔ ∃ v, P v = s ∧ X v = x ∧ 0 < Q v := by
  constructor
  · intro h
    have hx : 0 < push (pair P X) Q (s,x) := by
      by_contra! hn
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn ((hQ.push _).nonneg _)) h
    obtain ⟨v,hv,hv'⟩ := (push_pos_iff hQ _ _).mp hx
    exact ⟨v,congrArg Prod.fst hv,congrArg Prod.snd hv,hv'⟩
  · rintro ⟨v,rfl,rfl,hv⟩
    exact cond_pos hQ P X hv

theorem condH_le_card (hQ : Law Q) (P : Ω → α) (X : Ω → β) :
    condH Q P X ≤ log (Fintype.card β) := by
  have he : condH Q P X ≤ ∑ s, push P Q s * log (Fintype.card β) := by
    apply sum_le_sum
    intro s _
    rcases ((hQ.push P).nonneg s).eq_or_lt with hs | hs
    · simp [← hs]
    exact mul_le_mul_of_nonneg_left (ent_le_card (hQ.cond P X hs)) hs.le
  rwa [← sum_mul, (hQ.push P).total, one_mul] at he


variable {γ : Type*} [Fintype γ] [DecidableEq γ]

omit [Fintype α] [Fintype γ] in
theorem push_cond (P : Ω → α) (X : Ω → β) (f : β → γ) (s : α) (Q : Ω → ℝ) :
    push f (cond Q P X s) = cond Q P (f ∘ X) s := by
  funext y
  have hi (P : Prop) [Decidable P] (x z : ℝ) :
      (if P then x * z else 0) = (if P then x else 0) * z := by split <;> simp
  simp only [push, cond, div_eq_mul_inv, hi, ← sum_mul]
  congr 1
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (X v)]
  · by_cases h : P v = s <;> simp [pair, h]
  · intro x _ hx
    simp [pair, Ne.symm hx]
  · simp

theorem push_id [DecidableEq Ω] (Q : Ω → ℝ) : push id Q = Q := by
  funext v
  simp [push]

omit [Fintype α] in
theorem push_subsingleton [Subsingleton α] (hQ : Law Q) (P : Ω → α) (x : α) :
    push P Q x = 1 := by
  simp [push, Subsingleton.elim (P _) x, hQ.total]

theorem H_subsingleton [Subsingleton α] (hQ : Law Q) (P : Ω → α) :
    H Q P = 0 := by
  simp [H_eq, push_subsingleton hQ]

namespace ModBlock

variable {p m : ℕ} [NeZero p] {a : ZMod (p^m) → ℝ}
  (X Y : Ω → ZMod (p^m))

 
def prefixH (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  H Q (past k X Y) - H Q (low k ∘ Y)


 
theorem prefixH_step (hQ : Law Q) (k D : ℕ) :
    prefixH X Y Q (k+D) - prefixH X Y Q k ≤
      condH Q (past k X Y) (block k D ∘ X) := by
  let P := past k X Y
  let A := block k D ∘ X
  let B := block k D ∘ Y
  have h1 : SameInfo (past (k+D) X Y) (pair P (pair A B)) := by
    intro u v
    simp only [P, A, B, past, pair, Prod.mk.injEq, Function.comp_apply, low_split]
    exact and_and_and_comm
  have h2 : SameInfo (low (k+D) ∘ Y) (pair (low k ∘ Y) B) :=
    fun u v => by simp only [pair, Function.comp_apply, Prod.mk.injEq, low_split, B]
  have he := cond_mono hQ B (P := P) (A := low k ∘ Y)
    (fun u v h => congrArg Prod.snd h)
  rw [condH_eq hQ (low k ∘ Y) B, ← h2.H_eq] at he
  have ht := cond_subadditive hQ P A B
  rw [condH_eq hQ P (pair A B), ← h1.H_eq] at ht
  unfold prefixH
  change _ ≤ condH Q P A
  change H Q (past (k+D) X Y) - H Q (low (k+D) ∘ Y) -
    (H Q P - H Q (low k ∘ Y)) ≤ _
  linarith only [he, ht]

theorem prefixH_step_rev (hQ : Law Q) (k D : ℕ) :
    prefixH Y X Q (k+D) - prefixH Y X Q k ≤
      condH Q (past k X Y) (block k D ∘ Y) := by
  refine (prefixH_step Y X hQ k D).trans (cond_mono hQ _ ?_)
  intro u v h
  simp only [past, pair, Prod.mk.injEq] at h ⊢
  exact h.symm

 
def logMass (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (k : ℕ) : ℝ :=
  ∑ v, Q v * log (push (low k) a (low k (X v)))

theorem logMass_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a) (k D : ℕ) :
    (∑ s, push (past k X Y) Q s * ∑ x, cond Q (past k X Y) (block k D ∘ X) s x *
        log (cond a (low k) (block k D) s.1 x)) =
      logMass X Q a (k+D) - logMass X Q a k := by
  rw [cond_sum hQ (past k X Y) (block k D ∘ X) (fun s x => log (cond a (low k) (block k D) s.1 x)),
      logMass, logMass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  have hx := hs _ (push_pos hQ X hv)
  have he : SameInfo (low (k+D) : ZMod (p^m) → _) (pair (low k) (block k D)) :=
    fun u w => by simp only [pair, Prod.mk.injEq, low_split]
  change Q v * log (push (pair (low k) (block k D)) a (pair (low k) (block k D) (X v))
      / push (low k) a (low k (X v))) = _
  rw [Real.log_div (push_pos ha _ hx).ne' (push_pos ha _ hx).ne', mul_sub, he.mass]

theorem reference_support (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (k D : ℕ) {s : ZMod (p^k) × ZMod (p^k)} (h : 0 < push (past k X Y) Q s) :
    0 < push (low k) a s.1 ∧ Dominated (cond Q (past k X Y) (block k D ∘ X) s)
      (cond a (low k) (block k D) s.1) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := (push_pos_iff hQ _ _).mp h
    exact push_pos ha _ (hs _ (push_pos hQ X hv))
  · intro x hx
    obtain ⟨v,rfl,rfl,hv⟩ := (cond_pos_iff hQ _ _ _ _).mp hx
    exact cond_pos ha _ _ (hs _ (push_pos hQ X hv))

 
def potential (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (q : ℝ) (k : ℕ) : ℝ :=
  prefixH X Y Q k + q * logMass X Q a k

 
def score (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (q : ℝ) (k D : ℕ)
    (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  let b := cond Q (past k X Y) (block k D ∘ X) s
  ent b + q * ∑ x, b x * log (cond a (low k) (block k D) s.1 x)

theorem potential_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (q : ℝ) (k D : ℕ) :
    potential X Y Q a q (k+D) - potential X Y Q a q k ≤
      ∑ s, push (past k X Y) Q s * score X Y Q a q k D s := by
  have h1 := prefixH_step X Y hQ k D
  have h2 := logMass_step X Y hQ ha hs k D
  unfold condH at h1
  simp only [potential, score, mul_add, sum_add_distrib]
  have hr (u v : ℝ) : u * (q * v) = q * (u * v) := mul_left_comm _ _ _
  simp only [hr, ← mul_sum]
  linarith only [h1, congrArg (fun r : ℝ => q * r) h2]

theorem potential_antitone (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    {q : ℝ} (hq : 1 < q) : Antitone (potential X Y Q a q) := by
  intro k l hkl
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [← sub_nonpos]
  refine (potential_step X Y hQ ha hs q k D).trans (sum_nonpos ?_)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  obtain ⟨hp',hs'⟩ := reference_support X Y hQ ha hs k D hp
  have hb := hQ.cond (past k X Y) (block k D ∘ X) hp
  exact mul_nonpos_of_nonneg_of_nonpos hp.le
    ((score_le_ent (ha.cond _ _ hp') hb hs' (by linarith : 0 ≤ q)).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ent_nonneg hb)))

 
def info (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  mi (push (past k X Y) Q) + mi (push (past k (fun v => X v + Y v) Y) Q)

 
def blockInfo (Q : Ω → ℝ) (k D : ℕ) (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  let J := cond Q (past k X Y) (current k D X Y) s
  mi J + mi (shear J)

theorem info_step (hQ : Law Q) {k D : ℕ} (h : k+D ≤ m) :
    (∑ s, push (past k X Y) Q s * blockInfo X Y Q k D s) ≤
      info X Y Q (k+D) - info X Y Q k := by
  have h1 := first_step hQ X Y (Nat.le_add_right k D)
  have h2 := sum_step hQ X Y (Nat.le_add_right k D) h
  rw [Nat.add_sub_cancel_left] at h1 h2
  simp only [blockInfo, mul_add, sum_add_distrib, info]
  linarith only [h1, h2]

theorem info_nonneg (hQ : Law Q) (k : ℕ) : 0 ≤ info X Y Q k := by
  exact add_nonneg (mi_nonneg (hQ.push _)) (mi_nonneg (hQ.push _))

theorem info_le (hQ : Law Q) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ m) :
    info X Y Q k ≤ info X Y Q l := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← sub_nonneg]
  refine le_trans (sum_nonneg ?_) (info_step X Y hQ hl)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  have hj := hQ.cond _ (current k D X Y) hp
  exact mul_nonneg hp.le (add_nonneg (mi_nonneg hj) (mi_nonneg hj.shear))

 
def firstH {D : ℕ} (hD : 0 < D) (Q : Ω → ℝ) (k : ℕ)
    (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  ent (push (lowDigit hD) (cond Q (past k X Y) (block k D ∘ Y) s))

theorem firstH_step {D : ℕ} (hD : 0 < D) (hQ : Law Q) (k : ℕ) :
    prefixH Y X Q (k+1) - prefixH Y X Q k ≤
      ∑ s, push (past k X Y) Q s * firstH X Y hD Q k s := by
  refine (prefixH_step_rev X Y hQ k 1).trans_eq ?_
  let P := past k X Y
  have hd : SameInfo (pair P (block k 1 ∘ Y))
      (pair P (lowDigit hD ∘ block k D ∘ Y)) := by
    intro u v
    simp only [pair, Prod.mk.injEq, Function.comp_apply, block, lowDigit,
      map_natCast, ZMod.natCast_eq_natCast_iff, pow_one]
  simp only [firstH, push_cond]
  change condH Q P _ = condH Q P (lowDigit hD ∘ block k D ∘ Y)
  rw [condH_eq hQ, condH_eq hQ, hd.H_eq]

theorem prefixH_zero (hQ : Law Q) : prefixH X Y Q 0 = 0 := by
  have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  rw [prefixH, H_subsingleton hQ, H_subsingleton hQ, sub_zero]

theorem potential_zero (hQ : Law Q) (ha : Law a) (q : ℝ) : potential X Y Q a q 0 = 0 := by
  have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  have he : logMass X Q a 0 = 0 := by
    apply sum_eq_zero
    intro v _
    rw [push_subsingleton ha, log_one, mul_zero]
  rw [potential, prefixH_zero X Y hQ, he, mul_zero, zero_add]

theorem prefixH_end (Q : Ω → ℝ) :
    prefixH X Y Q m = H Q (pair X Y) - H Q Y := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  simp only [prefixH, past, he, Function.id_comp]

theorem info_end (Q : Ω → ℝ) :
    info X Y Q m = mi (push (pair X Y) Q) + mi (push (pair (fun v => X v + Y v) Y) Q) := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  simp only [info, past, he, Function.id_comp]

theorem potential_end (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a) (q : ℝ) :
    potential X Y Q a q m = log (moment q a) - kl (push X Q) (tilt q a) -
      mi (push (pair X Y) Q) := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  rw [potential, prefixH_end, mi_push hQ, ← score_identity ha (hQ.push X) hs,
      logMass, he, push_id, push_sum X Q (fun x => log (a x))]
  simp only [id_eq, H]
  ring

end ModBlock

end Ternary
end
end

section
 


noncomputable section

namespace Ternary.ModBlock
open Finset Real

variable {p D m : ℕ} [Fact p.Prime] {q β δ d t : ℝ}


 
structure Control (p D : ℕ) [Fact p.Prime] (q β δ d t : ℝ) : Prop where
  length : 0 < D
  order : 1 < q
  threshold : 0 < δ
  gain : 0 < d
  penalty : 0 < t
  rigidity : ∀ J : ZMod (p^D) × ZMod (p^D) → ℝ, Law J →
    δ * log p ≤ ent (push (lowDigit length) (right J)) →
    t * (mi J + mi (shear J)) ≤ log p →
    (β+d) * D * log p ≤ (q-1) * ent (left J)

 
theorem exists_control (hD : 0 < D) (hq : 1 < q) (hδ : 0 < δ) (hd : 0 < d)
    (hgap : β + d < q-1) : ∃ t : ℝ, Control p D q β δ d t := by
  let ξ := 1 - (β+d)/(q-1)
  have hξ : 0 < ξ := sub_pos.mpr ((div_lt_one (sub_pos.mpr hq)).mpr hgap)
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD hδ hξ
  have hp := log_prime_pos p
  refine ⟨log p / k, hD, hq, hδ, hd, div_pos hp hk, ?_⟩
  intro J hJ he hi
  have hi' : mi J + mi (shear J) ≤ k := by
    apply le_of_mul_le_mul_left _ (div_pos hp hk)
    rw [div_mul_cancel₀ _ hk.ne']
    exact hi
  have h := mul_le_mul_of_nonneg_left (hr J hJ he hi') (sub_nonneg.mpr hq.le)
  have hx : (q-1)*(1-ξ) = β+d := by
    unfold ξ
    rw [sub_sub_cancel, mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  rwa [← mul_assoc, ← mul_assoc, hx] at h


 
def Regular (a : ZMod (p^m) → ℝ) (D : ℕ) (q β : ℝ) : Prop :=
  ∀ k : ℕ, k+D ≤ m → ∀ s : ZMod (p^k), 0 < push (low k) a s →
    log (moment q (cond a (low k) (block k D) s)) ≤ -β * D * log p

theorem Control.point (C : Control p D q β δ d t)
    {J : ZMod (p^D) × ZMod (p^D) → ℝ} {A : ZMod (p^D) → ℝ}
    (hJ : Law J) (hA : Law A) (hs : Dominated (left J) A)
    (hcost : log (moment q A) ≤ -β * D * log p) :
    ent (left J) + q * (∑ x, left J x * log (A x)) ≤
      -(β-δ*d) * D * log p - d * D * ent (push (lowDigit C.length) (right J))
        + d * D * t * (mi J + mi (shear J)) := by
  let e := ent (push (lowDigit C.length) (right J))
  let I := mi J + mi (shear J)
  let S := ent (left J) + q * (∑ x, left J x * log (A x))
  have hp := log_prime_pos p
  have h1 : S ≤ -β * D * log p := (score_le hA hJ.left hs q).trans hcost
  have h2 : S ≤ -(q-1) * ent (left J) :=
    score_le_ent hA hJ.left hs (zero_lt_one.trans C.order).le
  have hu : e ≤ log p := by
    simpa only [ZMod.card] using ent_le_card (hJ.right.push (lowDigit C.length))
  have hv : 0 ≤ t * I :=
    mul_nonneg C.penalty.le (add_nonneg (mi_nonneg hJ) (mi_nonneg hJ.shear))
  have he := mul_pos C.threshold hp
  have h0 := mul_pos C.gain (Nat.cast_pos.mpr C.length : 0 < (D : ℝ))
  change S ≤ -(β-δ*d) * D * log p - d*D*e + d*D*t*I
  by_cases h : e ≤ δ * log p + t * I
  · linarith only [h1, mul_le_mul_of_nonneg_left h h0.le]
  · have h3 := C.rigidity J hJ (by change _ ≤ e; linarith only [h,hv])
      (by change t * I ≤ _; linarith only [h, hu, he])
    linarith only [h2, h3, mul_le_mul_of_nonneg_left hu h0.le,
      mul_nonneg h0.le hv, mul_pos h0 he]

section
variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} {a : ZMod (p^m) → ℝ}
    (X Y : Ω → ZMod (p^m))

 
theorem Control.step (C : Control p D q β δ d t) (hQ : Law Q) (ha : Law a)
    (hs : Dominated (push X Q) a) (hc : Regular a D q β) {k : ℕ} (hk : k+D ≤ m) :
    potential X Y Q a q (k+D) - potential X Y Q a q k ≤
      -(β-δ*d)*D*log p - d*D*(prefixH Y X Q (k+1) - prefixH Y X Q k) +
      d*D*t*(info X Y Q (k+D) - info X Y Q k) := by
  let w := push (past k X Y) Q
  let S := score X Y Q a q k D
  let e := firstH X Y C.length Q k
  let I := blockInfo X Y Q k D
  let b := -(β-δ*d)*D*log p
  have hw : Law w := hQ.push _
  have hpt (s : ZMod (p^k) × ZMod (p^k)) (hp : 0 < w s) :
      S s ≤ b - d*D*e s + d*D*t*I s := by
    obtain ⟨hz, hs'⟩ := reference_support X Y hQ ha hs k D hp
    have hJ := hQ.cond (past k X Y) (current k D X Y) hp
    have hA := ha.cond (low k) (block k D) hz
    have hs'' : Dominated (left (cond Q (past k X Y) (current k D X Y) s))
        (cond a (low k) (block k D) s.1) := by
      rw [current, left_cond]
      exact hs'
    have he := C.point hJ hA hs'' (hc k hk _ hz)
    simp only [current, left_cond, right_cond] at he
    exact he
  have hsum : (∑ s, w s * S s) ≤
      (∑ s, w s) * b - d*D*(∑ s, w s * e s) + d*D*t*(∑ s, w s * I s) := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rcases (hw.nonneg s).eq_or_lt with hp | hp
    · simp [← hp]
    linarith only [mul_le_mul_of_nonneg_left (hpt s hp) hp.le]
  rw [hw.total, one_mul] at hsum
  have hd : 0 ≤ d*D := mul_nonneg C.gain.le (Nat.cast_nonneg _)
  apply (potential_step X Y hQ ha hs q k D).trans
  refine hsum.trans (add_le_add (sub_le_sub_left ?_ _) ?_)
  · exact mul_le_mul_of_nonneg_left (firstH_step X Y C.length hQ k) hd
  · exact mul_le_mul_of_nonneg_left (info_step X Y hQ hk) (mul_nonneg hd C.penalty.le)

end

 
theorem sliding_sum (f : ℕ → ℝ) (n D : ℕ) :
    ∑ i ∈ range n, (f (i+D) - f i) =
      ∑ i ∈ range D, (f (n+i) - f i) := by
  have ha := sum_range_add f n D
  have hb := sum_range_add f D n
  rw [Nat.add_comm D n] at hb
  rw [sum_sub_distrib, sum_sub_distrib]
  have he : ∑ i ∈ range n, f (i+D) = ∑ i ∈ range n, f (D+i) :=
    sum_congr rfl (by intro i _; rw [Nat.add_comm])
  linarith only [ha, hb, he]

 
theorem sliding_upper (f : ℕ → ℝ) (n D : ℕ) (h : ∀ k ≤ n+D, 0 ≤ f k ∧ f k ≤ f (n+D)) :
    ∑ i ∈ range n, (f (i+D)-f i) ≤ D * f (n+D) := by
  rw [sliding_sum]
  have hh : (∑ i ∈ range D, (f (n+i)-f i)) ≤ ∑ _i ∈ range D, f (n+D) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact (sub_le_self _ (h i (by omega)).1).trans (h (n+i) (by omega)).2
  simpa only [sum_const, card_range, nsmul_eq_mul] using hh

section
variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} {a : ZMod (p^m) → ℝ}
    (X Y : Ω → ZMod (p^m))


 
theorem Control.total (C : Control p D q β δ d t) (hQ : Law Q) (ha : Law a)
    (hs : Dominated (push X Q) a) (hc : Regular a D q β) (hm : D ≤ m) :
    potential X Y Q a q m ≤
      -(β-δ*d)*((m : ℝ) - D)*log p -
      d * (prefixH Y X Q m - D*log p) + d*t*D*info X Y Q m := by
  let n := m-D
  have hn : n+D = m := Nat.sub_add_cancel hm
  let F := potential X Y Q a q
  let H := prefixH Y X Q
  let I := info X Y Q
  let b := -(β-δ*d)*D*log p
  have hh : ∑ i ∈ range n, (F (i+D) - F i) ≤
      ∑ i ∈ range n, (b - d*D*(H (i+1) - H i) + d*D*t*(I (i+D) - I i)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact C.step X Y hQ ha hs hc (by omega)
  have h0 : F 0 = 0 := potential_zero X Y hQ ha q
  have h1 : H 0 = 0 := prefixH_zero Y X hQ
  have hf : Antitone F := potential_antitone X Y hQ ha hs C.order
  have hf' := sliding_upper (fun i => -F i) n D (by
    intro i hi
    constructor
    · exact neg_nonneg.mpr ((hf (Nat.zero_le i)).trans_eq h0)
    · exact neg_le_neg (hf hi))
  have hi := sliding_upper I n D (by
    intro i hi
    exact ⟨info_nonneg X Y hQ _, info_le X Y hQ hi hn.le⟩)
  have he : H m - H n ≤ D*log p := by
    have h := (prefixH_step_rev X Y hQ n D).trans
      (condH_le_card hQ (past n X Y) (block n D ∘ Y))
    rw [hn, ZMod.card, Nat.cast_pow, log_pow] at h
    exact h
  rw [sum_add_distrib, sum_sub_distrib (fun _ => b), sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, sum_range_sub, h1, sub_zero] at hh
  rw [hn] at hi hf'
  have hf'' : D * F m ≤ ∑ i ∈ range n, (F (i+D)-F i) := by
    simp only [neg_sub_neg, mul_neg] at hf'
    simp only [sum_sub_distrib] at hf' ⊢
    linarith only [hf']
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr C.length
  have hd := mul_pos C.gain hD
  have ht := mul_le_mul_of_nonneg_left hi (mul_pos hd C.penalty).le
  have hu := mul_le_mul_of_nonneg_left he hd.le
  change F m ≤ -(β-δ*d)*((m : ℝ) - D)*log p - d*(H m - D*log p) + d*t*D*I m
  have hc' : (n : ℝ) = m - (D : ℝ) := Nat.cast_sub hm
  rw [← hc']
  apply le_of_mul_le_mul_left _ hD
  unfold b at hh
  linarith only [hh, hf'', ht, hu]

end

end Ternary.ModBlock
end
end
