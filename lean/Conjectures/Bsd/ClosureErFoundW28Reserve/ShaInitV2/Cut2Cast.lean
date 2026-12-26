import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Diagonal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.{Algebra,Cast},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit

section
variable {α β : Type}

@[simp] theorem std_inj {x y : α} : std x = std y ↔ x = y :=
  (germEquiv α).injective.eq_iff.symm.trans (gc_inj α).eq_iff

theorem std_injective : Function.Injective (@std α) := fun _ _ => std_inj.mp

@[simp] theorem std_le [LE α] {x y : α} : std x ≤ std y ↔ x ≤ y := by
  rw [← germ_const Stage.first x, ← germ_const Stage.first y]
  exact (hyPred₂_iff (· ≤ ·)).trans eventually_const

@[simp] theorem std_lt [LT α] {x y : α} : std x < std y ↔ x < y := by
  rw [← germ_const Stage.first x, ← germ_const Stage.first y]
  exact (hyPred₂_iff (· < ·)).trans eventually_const

theorem std_mono [LinearOrder α] : StrictMono (@std α) := fun _ _ => std_lt.mpr

@[simp] theorem std_zero [Zero α] : std (0:α) = 0 := rfl
@[simp] theorem std_one [One α] : std (1:α) = 1 := rfl
@[simp] theorem std_natCast [CommSemiring α] (n : ℕ) : std (n:α) = n := rfl
@[simp] theorem std_intCast [CommRing α] (n : ℤ) : std (n:α) = n := rfl
@[simp] theorem std_ofNat [CommSemiring α] (n : ℕ) [n.AtLeastTwo] :
    std (ofNat(n):α) = ofNat(n) := rfl

theorem std_add' [Add α] (x y : α) : std (x+y) = std x + std y := (hyMap₂_std (· + ·) x y).symm
theorem std_mul' [Mul α] (x y : α) : std (x*y) = std x * std y := (hyMap₂_std (· * ·) x y).symm
theorem std_sub [Sub α] (x y : α) : std (x-y) = std x - std y := (hyMap₂_std (· - ·) x y).symm
theorem std_div [Div α] (x y : α) : std (x/y) = std x / std y := (hyMap₂_std (· / ·) x y).symm
theorem std_neg [Neg α] (x : α) : std (-x) = -std x := (hyMap_std Neg.neg x).symm
theorem std_inv [Inv α] (x : α) : std x⁻¹ = (std x)⁻¹ := (hyMap_std Inv.inv x).symm

abbrev stdRingHom (α : Type) [CommSemiring α] : α →+* Hy α where
  toFun := std
  map_zero' := rfl
  map_one' := rfl
  map_add' := std_add'
  map_mul' := std_mul'

@[simp] theorem stdRingHom_apply [CommSemiring α] (x : α) : stdRingHom α x = std x := rfl
theorem std_pow [CommSemiring α] (x : α) (n : ℕ) : std (x^n) = std x^n := map_pow (stdRingHom α) x n
theorem std_zpow [Field α] (x : α) (n : ℤ) : std (x^n) = std x^n := map_zpow₀ (stdRingHom α) x n
theorem std_abs [LinearOrder α] [AddCommGroup α] (x : α) : std |x| = |std x| := by
  rw [abs_eq_max_neg, abs_eq_max_neg, std_mono.monotone.map_max, std_neg]

instance instHyperPow [Pow α ℕ] : Pow (Hy α) (Hy ℕ) := ⟨hyMap₂ (· ^ ·)⟩

def hnatCast [NatCast α] (x : Hy ℕ) : Hy α := hyMap (fun k : ℕ => (k : α)) x
def hintCast [IntCast α] (x : Hy ℤ) : Hy α := hyMap (fun k : ℤ => (k : α)) x
def hratCast [RatCast α] (x : Hy ℚ) : Hy α := hyMap (fun k : ℚ => (k : α)) x

/-- Functoriality of the hyperextension of a ring map. -/
def hyRingHom [CommSemiring α] [CommSemiring β] (f : α →+* β) : Hy α →+* Hy β where
  toFun := hyMap f
  map_zero' := (hyMap_std f 0).trans (congrArg std (map_zero f))
  map_one' := (hyMap_std f 1).trans (congrArg std (map_one f))
  map_add' a b := by
    obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
    change hyMap f (hyMap₂ (· + ·) (germ j x) (germ j y)) =
      hyMap₂ (· + ·) (hyMap f (germ j x)) (hyMap f (germ j y))
    simp only [hyMap₂_germ, hyMap_germ, map_add]
  map_mul' a b := by
    obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
    change hyMap f (hyMap₂ (· * ·) (germ j x) (germ j y)) =
      hyMap₂ (· * ·) (hyMap f (germ j x)) (hyMap f (germ j y))
    simp only [hyMap₂_germ, hyMap_germ, map_mul]

theorem hyMap_injective {f : α → β} (h : Function.Injective f) : Function.Injective (hyMap f) := by
  intro a b
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  rw [hyMap_germ, hyMap_germ, germ_eq, germ_eq]
  exact fun e => e.mono fun _ hi => h hi

theorem hyMap_strictMono [LinearOrder α] [LinearOrder β] {f : α → β} (h : StrictMono f) :
    StrictMono (hyMap f) := by
  intro a b
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  rw [hyMap_germ, hyMap_germ]
  exact fun e => (hyPred₂_iff (· < ·)).mpr (((hyPred₂_iff (· < ·)).mp e).mono fun _ hi => h hi)

theorem hyMap_hpow [CommSemiring α] [CommSemiring β] (f : α →+* β) (x : Hy α) (n : Hy ℕ) :
    hyMap f (x ^ n) = (hyMap f x) ^ n := by
  obtain ⟨j,x,n,rfl,rfl⟩ := hy_pair_germ x n
  change hyMap f (hyMap₂ (· ^ ·) (germ j x) (germ j n)) =
    hyMap₂ (· ^ ·) (hyMap f (germ j x)) (germ j n)
  simp only [hyMap₂_germ,hyMap_germ,map_pow]

end

section
variable {α : Type}
@[simp] theorem hnatCast_id (x : Hy ℕ) : (hnatCast x : Hy ℕ) = x := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ x
  rw [hnatCast, hyMap_germ]
  simp

variable [CommSemiring α]
abbrev hnatCastHom (α : Type) [CommSemiring α] : Hy ℕ →+* Hy α :=
  hyRingHom (Nat.castRingHom α)

@[simp] theorem hnatCastHom_apply (x : Hy ℕ) : hnatCastHom α x = hnatCast x := rfl
@[simp] theorem hnatCast_std (x : ℕ) : (hnatCast (std x) : Hy α) = ↑x :=
  hyMap_std (fun k : ℕ => (k : α)) x
@[simp] theorem hnatCast_zero : (hnatCast 0 : Hy α) = 0 := map_zero (hnatCastHom α)
@[simp] theorem hnatCast_one : (hnatCast 1 : Hy α) = 1 := map_one (hnatCastHom α)
@[simp] theorem hnatCast_natCast (n : ℕ) : (hnatCast ↑n : Hy α) = ↑n := map_natCast (hnatCastHom α) _
@[simp] theorem hnatCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n)) : Hy α) = ofNat(n) := map_ofNat (hnatCastHom α) _
theorem hnatCast_add (x y : Hy ℕ) :
    (hnatCast (x + y) : Hy α) = hnatCast x + hnatCast y := map_add (hnatCastHom α) _ _
theorem hnatCast_mul (x y : Hy ℕ) :
    (hnatCast (x * y) : Hy α) = hnatCast x * hnatCast y := map_mul (hnatCastHom α) _ _
theorem hnatCast_pow (x : Hy ℕ) (n : ℕ) :
    (hnatCast (x^n) : Hy α) = (hnatCast x)^n := map_pow (hnatCastHom α) _ _
theorem hnatCast_hpow (x : Hy ℕ) (n : Hy ℕ) :
    (hnatCast (x^n) : Hy α) = (hnatCast x)^n := hyMap_hpow (Nat.castRingHom α) _ _
@[simp] theorem hnatCast_inj [CharZero α] {x y : Hy ℕ} :
    (hnatCast x : Hy α) = hnatCast y ↔ x = y :=
  (hyMap_injective (Nat.cast_injective (R:=α))).eq_iff

variable [LinearOrder α] [IsStrictOrderedRing α]
theorem hnatCast_strictMono : StrictMono (hnatCast : Hy ℕ → Hy α) :=
  hyMap_strictMono (fun _ _ h => Nat.cast_lt.mpr h)

@[simp] theorem hnatCast_le {x y : Hy ℕ} :
    (hnatCast x : Hy α) ≤ hnatCast y ↔ x ≤ y := hnatCast_strictMono.le_iff_le
@[simp] theorem hnatCast_lt {x y : Hy ℕ} :
    (hnatCast x : Hy α) < hnatCast y ↔ x < y := hnatCast_strictMono.lt_iff_lt
end

section
variable {α : Type}
@[simp] theorem hintCast_id (x : Hy ℤ) : (hintCast x : Hy ℤ) = x := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ x
  rw [hintCast, hyMap_germ]
  simp

variable [CommRing α]
abbrev hintCastHom (α : Type) [CommRing α] : Hy ℤ →+* Hy α :=
  hyRingHom (Int.castRingHom α)

@[simp] theorem hintCastHom_apply (x : Hy ℤ) : hintCastHom α x = hintCast x := rfl
@[simp] theorem hintCast_std (x : ℤ) : (hintCast (std x) : Hy α) = ↑x :=
  hyMap_std (fun k : ℤ => (k : α)) x
@[simp] theorem hintCast_zero : (hintCast 0 : Hy α) = 0 := map_zero (hintCastHom α)
@[simp] theorem hintCast_one : (hintCast 1 : Hy α) = 1 := map_one (hintCastHom α)
@[simp] theorem hintCast_natCast (n : ℕ) : (hintCast ↑n : Hy α) = ↑n := map_natCast (hintCastHom α) _
@[simp] theorem hintCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n)) : Hy α) = ofNat(n) := map_ofNat (hintCastHom α) _
@[simp] theorem hintCast_intCast (n : ℤ) : (hintCast ↑n : Hy α) = ↑n := map_intCast (hintCastHom α) _
@[simp] theorem hintCast_neg (x : Hy ℤ) : (hintCast (-x) : Hy α) = -hintCast x := map_neg (hintCastHom α) _
@[simp] theorem hintCast_hnatCast (x : Hy ℕ) :
    (hintCast (hnatCast x) : Hy α) = hnatCast x := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ x
  simp [hintCast, hnatCast, hyMap_germ]
theorem hintCast_add (x y : Hy ℤ) :
    (hintCast (x + y) : Hy α) = hintCast x + hintCast y := map_add (hintCastHom α) _ _
theorem hintCast_mul (x y : Hy ℤ) :
    (hintCast (x * y) : Hy α) = hintCast x * hintCast y := map_mul (hintCastHom α) _ _
theorem hintCast_sub (x y : Hy ℤ) :
    (hintCast (x - y) : Hy α) = hintCast x - hintCast y := map_sub (hintCastHom α) _ _
theorem hintCast_pow (x : Hy ℤ) (n : ℕ) :
    (hintCast (x^n) : Hy α) = (hintCast x)^n := map_pow (hintCastHom α) _ _
theorem hintCast_hpow (x : Hy ℤ) (n : Hy ℕ) :
    (hintCast (x^n) : Hy α) = (hintCast x)^n := hyMap_hpow (Int.castRingHom α) _ _
@[simp] theorem hintCast_inj [CharZero α] {x y : Hy ℤ} :
    (hintCast x : Hy α) = hintCast y ↔ x = y :=
  (hyMap_injective (Int.cast_injective (α:=α))).eq_iff

variable [LinearOrder α] [IsStrictOrderedRing α]
theorem hintCast_strictMono : StrictMono (hintCast : Hy ℤ → Hy α) :=
  hyMap_strictMono (fun _ _ h => Int.cast_lt.mpr h)

@[simp] theorem hintCast_le {x y : Hy ℤ} :
    (hintCast x : Hy α) ≤ hintCast y ↔ x ≤ y := hintCast_strictMono.le_iff_le
@[simp] theorem hintCast_lt {x y : Hy ℤ} :
    (hintCast x : Hy α) < hintCast y ↔ x < y := hintCast_strictMono.lt_iff_lt
end

section
variable {α : Type}
@[simp] theorem hratCast_id (x : Hy ℚ) : (hratCast x : Hy ℚ) = x := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ x
  rw [hratCast, hyMap_germ]
  simp

variable [Field α] [CharZero α]
abbrev hratCastHom (α : Type) [Field α] [CharZero α] : Hy ℚ →+* Hy α :=
  hyRingHom (Rat.castHom α)

@[simp] theorem hratCastHom_apply (x : Hy ℚ) : hratCastHom α x = hratCast x := rfl
omit [CharZero α] in
@[simp] theorem hratCast_std (x : ℚ) : (hratCast (std x) : Hy α) = ↑x :=
  hyMap_std (fun k : ℚ => (k : α)) x
@[simp] theorem hratCast_zero : (hratCast 0 : Hy α) = 0 := map_zero (hratCastHom α)
@[simp] theorem hratCast_one : (hratCast 1 : Hy α) = 1 := map_one (hratCastHom α)
@[simp] theorem hratCast_natCast (n : ℕ) : (hratCast ↑n : Hy α) = ↑n := map_natCast (hratCastHom α) _
@[simp] theorem hratCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hratCast (ofNat(n)) : Hy α) = ofNat(n) := map_ofNat (hratCastHom α) _
@[simp] theorem hratCast_intCast (n : ℤ) : (hratCast ↑n : Hy α) = ↑n := map_intCast (hratCastHom α) _
@[simp] theorem hratCast_neg (x : Hy ℚ) : (hratCast (-x) : Hy α) = -hratCast x := map_neg (hratCastHom α) _
omit [CharZero α] in
@[simp] theorem hratCast_hnatCast (x : Hy ℕ) :
    (hratCast (hnatCast x) : Hy α) = hnatCast x := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ x
  simp [hratCast, hnatCast, hyMap_germ]
omit [CharZero α] in
@[simp] theorem hratCast_hintCast (x : Hy ℤ) :
    (hratCast (hintCast x) : Hy α) = hintCast x := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ x
  simp [hratCast, hintCast, hyMap_germ]
theorem hratCast_add (x y : Hy ℚ) :
    (hratCast (x + y) : Hy α) = hratCast x + hratCast y := map_add (hratCastHom α) _ _
theorem hratCast_mul (x y : Hy ℚ) :
    (hratCast (x * y) : Hy α) = hratCast x * hratCast y := map_mul (hratCastHom α) _ _
theorem hratCast_sub (x y : Hy ℚ) :
    (hratCast (x - y) : Hy α) = hratCast x - hratCast y := map_sub (hratCastHom α) _ _
theorem hratCast_div (x y : Hy ℚ) :
    (hratCast (x / y) : Hy α) = hratCast x / hratCast y := map_div₀ (hratCastHom α) _ _
theorem hratCast_pow (x : Hy ℚ) (n : ℕ) :
    (hratCast (x^n) : Hy α) = (hratCast x)^n := map_pow (hratCastHom α) _ _
theorem hratCast_hpow (x : Hy ℚ) (n : Hy ℕ) :
    (hratCast (x^n) : Hy α) = (hratCast x)^n := hyMap_hpow (Rat.castHom α) _ _
@[simp] theorem hratCast_inj {x y : Hy ℚ} :
    (hratCast x : Hy α) = hratCast y ↔ x = y :=
  (hyMap_injective (Rat.cast_injective (α:=α))).eq_iff

variable [LinearOrder α] [IsStrictOrderedRing α]
omit [CharZero α] in
theorem hratCast_strictMono : StrictMono (hratCast : Hy ℚ → Hy α) :=
  hyMap_strictMono (fun _ _ h => Rat.cast_lt.mpr h)

omit [CharZero α] in
@[simp] theorem hratCast_le {x y : Hy ℚ} :
    (hratCast x : Hy α) ≤ hratCast y ↔ x ≤ y := hratCast_strictMono.le_iff_le
omit [CharZero α] in
@[simp] theorem hratCast_lt {x y : Hy ℚ} :
    (hratCast x : Hy α) < hratCast y ↔ x < y := hratCast_strictMono.lt_iff_lt
end

theorem hnat_lt {x y : Hy ℕ} : x < y ↔ x + 1 ≤ y := by
  obtain ⟨j,a,b,rfl,rfl⟩ := hy_pair_germ x y
  change germ j a < germ j b ↔ hyMap₂ (· + ·) (germ j a) (std (1:ℕ)) ≤ germ j b
  rw [← germ_const j (1:ℕ), hyMap₂_germ]
  refine (hyPred₂_iff (· < ·)).trans (Iff.trans ?_
    (hyPred₂_iff (· ≤ ·) (j:=j) (x:=fun i => a i + 1) (y:=b)).symm)
  exact ⟨fun h => h.mono fun _ hi => by omega,fun h => h.mono fun _ hi => by omega⟩

theorem hint_lt {x y : Hy ℤ} : x < y ↔ x + 1 ≤ y := by
  obtain ⟨j,a,b,rfl,rfl⟩ := hy_pair_germ x y
  change germ j a < germ j b ↔ hyMap₂ (· + ·) (germ j a) (std (1:ℤ)) ≤ germ j b
  rw [← germ_const j (1:ℤ), hyMap₂_germ]
  refine (hyPred₂_iff (· < ·)).trans (Iff.trans ?_
    (hyPred₂_iff (· ≤ ·) (j:=j) (x:=fun i => a i + 1) (y:=b)).symm)
  exact ⟨fun h => h.mono fun _ hi => by omega,fun h => h.mono fun _ hi => by omega⟩

theorem hnat_std {m : Hy ℕ} {n : ℕ} (h : m ≤ n) : ∃ k : ℕ, m = ↑k := by
  obtain ⟨k,_,hk⟩ := initial_std (n:=n) h
  exact ⟨k,hk⟩

theorem std_lt_idx (n : ℕ) : std n < Conjectures.Bsd.ShaInitialV2.W1.idx := by
  rw [← germ_const Stage.first n]
  exact (hyPred₂_iff (· < ·) (y := Sample.idx)).mpr (idx_large_at .first (n+1))

theorem trop_hnatCast (n : Hy ℕ) : 0 ≤ hnatToReal n := by
  obtain ⟨j,a,rfl⟩ := hy_single_germ n
  change std (0:ℝ) ≤ hyMap (fun k : ℕ => (k : ℝ)) (germ j a)
  rw [← germ_const j (0:ℝ),hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
end Conjectures.Bsd.ShaAvArenaV2.NSA
