import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

-- === StanleyM3.HFT.AffineLocal ===
section
namespace StanleyM3.HFT

/-- A group acting through affine maps. The parametrization need not be faithful. -/
structure Affine (G : Type) [Group G] (m : ℕ) where
  a : G →* (ZMod m)ˣ
  b : G → ZMod m
  mul : ∀ g h, b (g*h) = (a g : ZMod m)*b h + b g

namespace Affine
variable {G : Type} [Group G] {m n p e : ℕ}

def act (A : Affine G m) (g : G) (x : ZMod m) := (A.a g : ZMod m)*x + A.b g

theorem act_mul (A : Affine G m) (g h : G) (x : ZMod m) :
    A.act (g*h) x = A.act g (A.act h x) := by
  simp only [act,map_mul,Units.val_mul,A.mul]; ring

theorem act_one (A : Affine G m) (x : ZMod m) : A.act 1 x = x := by
  have h := A.mul 1 1
  simp only [one_mul,map_one,Units.val_one] at h
  have h0 : A.b 1 = 0 := by simpa using (add_left_cancel (h.symm.trans (add_zero _).symm))
  simp [act,h0]

theorem act_injective (A : Affine G m) (g : G) : Function.Injective (A.act g) := by
  intro x y h
  have e := congrArg (A.act g⁻¹) h
  rwa [← act_mul,← act_mul,inv_mul_cancel,act_one,act_one] at e

def reduce (A : Affine G m) (h : n ∣ m) : Affine G n where
  a := (Units.map (ZMod.castHom h (ZMod n)).toMonoidHom).comp A.a
  b g := ZMod.castHom h (ZMod n) (A.b g)
  mul g k := by rw [A.mul,map_add,map_mul]; rfl

theorem reduce_act (A : Affine G m) (h : n ∣ m) (g : G) (x : ZMod m) :
    ZMod.castHom h (ZMod n) (A.act g x) = (A.reduce h).act g (ZMod.castHom h (ZMod n) x) := by
  rw [act,map_add,map_mul]; rfl

theorem reduce_a (A : Affine G m) (h : n ∣ m) (g : G) :
    ((A.reduce h).a g : ZMod n) = ZMod.castHom h (ZMod n) (A.a g : ZMod m) := rfl

theorem fixes_pow (A : Affine G n) (g : G) (hg : A.a g = 1) (x : ZMod n) :
    A.act (g^n) x = x := by
  have e : ∀ k : ℕ, A.act (g^k) x = x + (k : ZMod n)*A.b g := by
    intro k
    induction k with
    | zero => simp [act_one]
    | succ k ih =>
      rw [pow_succ',act_mul,ih,act,hg,Nat.cast_succ,Units.val_one]
      ring
  rw [e,ZMod.natCast_self,zero_mul,add_zero]

/-- An elementary chain-ring argument via the integer Bézout identity. -/
theorem dvd_of_gcd [NeZero m] (x y : ZMod m) (h : Nat.gcd x.val m ∣ y.val) : x ∣ y := by
  have hx : x ∣ ((Nat.gcd x.val m : ℕ) : ZMod m) := by
    have e := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab x.val m)
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_mul,add_zero] at e
    exact ⟨_,e⟩
  exact hx.trans (by simpa using (Nat.cast_dvd_cast (α := ZMod m) h))

theorem comparable (hp : p.Prime) (x y : ZMod (p^e)) : x ∣ y ∨ y ∣ x := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x.val (p^e))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right y.val (p^e))
  rcases le_total i j with h|h
  · left; apply dvd_of_gcd
    apply dvd_trans _ (Nat.gcd_dvd_left y.val (p^e))
    rw [hi,hj]; exact pow_dvd_pow _ h
  · right; apply dvd_of_gcd
    apply dvd_trans _ (Nat.gcd_dvd_left x.val (p^e))
    rw [hi,hj]; exact pow_dvd_pow _ h

/-- Choose either 0 or 1. The displacement there divides the linear
coefficient minus one. Hence agreement of two powers forces agreement
of their multipliers, even if the action contains translations. -/
theorem local_orbit (hp : p.Prime) (A : Affine G (p^e)) (g : G) :
    ∃ x, Function.Injective (fun i : Fin (orderOf (A.a g)) => A.act (g^i.val) x) := by
  have hex : ∃ x, A.act g x - x ∣ (A.a g : ZMod (p^e)) - 1 := by
    rcases comparable hp (A.act g 0 - 0) (A.act g 1 - 1) with h|h
    · exact ⟨0,by convert dvd_sub h (dvd_refl _) using 1; unfold act; ring⟩
    · exact ⟨1,by convert dvd_sub (dvd_refl _) h using 1; unfold act; ring⟩
  obtain ⟨x,c,hc⟩ := hex
  have h : ∀ n : ℕ, ((A.a g : ZMod (p^e))^n) - 1 = (A.act (g^n) x - x)*c := by
    intro n
    induction n with
    | zero => simp [act_one]
    | succ n ih =>
      rw [pow_succ',pow_succ',act_mul,act]
      unfold act at hc
      linear_combination (A.a g : ZMod (p^e))*ih + hc
  refine ⟨x,?_⟩
  intro i j he
  dsimp only at he
  have h1 := h i.val
  rw [he, ← h j.val] at h1
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := A.a g) i.isLt j.isLt
  exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using sub_left_inj.mp h1)

end Affine
end StanleyM3.HFT
end

-- === StanleyM3.HFT.AffineUnits ===
section
namespace StanleyM3.HFT.Affine
variable {G : Type} [Group G] {m n p e : ℕ}

def loss (m : ℕ) := if 8 ∣ m then 2 else 1

theorem cyclic_order {H : Type} [Group H] [IsCyclic H] (f : G →* H) :
    ∃ g, orderOf (f g) = Nat.card f.range := by
  obtain ⟨u,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := f.range)
  obtain ⟨g,hg⟩ := u.property
  exact ⟨g,by rw [hg,Subgroup.orderOf_coe,h]⟩

/-- Quotienting by the sign instead of counting involutions loses at
most a factor two, including for 2^3. -/
theorem sign_bound (f : G →* (ZMod (2^e))ˣ) :
    ∃ g, Nat.card f.range ≤ 2 * orderOf (f g) := by
  let N := Subgroup.zpowers (-1 : (ZMod (2^e))ˣ)
  let π := QuotientGroup.mk' N
  let ψ := π.comp f.range.subtype
  obtain ⟨u,hu⟩ := cyclic_order ψ
  obtain ⟨g,hg⟩ := u.property
  refine ⟨g,?_⟩
  rw [hg,← Subgroup.card_ker_mul_card_range ψ]
  apply Nat.mul_le_mul
  · have h : Nat.card ψ.ker ≤ Nat.card N := by
      let i : ψ.ker → N := fun x => ⟨x.val.val,by
        have hh : x.val.val ∈ (QuotientGroup.mk' N).ker := x.property
        rwa [QuotientGroup.ker_mk'] at hh⟩
      exact Nat.card_le_card_of_injective i fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) he))
    refine h.trans ?_
    unfold N
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (by simp))
  · rw [← hu]
    exact Nat.le_of_dvd (orderOf_pos _) (orderOf_map_dvd π u.val)

theorem large_order (hp : p.Prime) (f : G →* (ZMod (p^e))ˣ) :
    ∃ g, Nat.card f.range ≤ loss (p^e) * orderOf (f g) := by
  by_cases hc : IsCyclic (ZMod (p^e))ˣ
  · obtain ⟨g,hg⟩ := cyclic_order f
    refine ⟨g,?_⟩
    rw [hg]
    have : 1 ≤ loss (p^e) := by unfold loss; split <;> decide
    simpa using Nat.mul_le_mul_right (Nat.card f.range) this
  have h2 : p = 2 := by
    by_contra h
    exact hc (ZMod.isCyclic_units_of_prime_pow p hp h e)
  subst p
  have he : 3 ≤ e := by rw [ZMod.isCyclic_units_two_pow_iff] at hc; omega
  have h8 : 8 ∣ 2^e := pow_dvd_pow 2 he
  rw [loss,ite_eq_left h8]
  exact sign_bound f

/-- Split off the entire primary component at the least prime. In
particular, the remaining modulus is coprime to the local unit order. -/
theorem least_prime_split (hm : 1 < m) :
    ∃ p e n : ℕ, p.Prime ∧ m = p^e*n ∧ 0 < n ∧ n < m ∧
      (p^e).Coprime n ∧ (p^e).totient.Coprime n ∧ ¬ 2 ∣ n := by
  let p := m.minFac
  have hp := Nat.minFac_prime (ne_of_gt hm)
  obtain ⟨e,n,hnd,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.ne_one
  have he : 0 < e := by
    by_contra! he
    have h0 : e = 0 := by omega
    rw [h0,pow_zero,one_mul] at h
    exact hnd (h ▸ Nat.minFac_dvd m : p ∣ n)
  have hn : n ∣ m := ⟨p^e,h.trans (mul_comm _ _)⟩
  have hn0 : 0 < n := by by_contra! hn0; have := Nat.eq_zero_of_le_zero hn0; rw [this,mul_zero] at h; omega
  have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr hnd
  have hmin : ∀ q, Nat.Prime q → q ∣ n → p < q := by
    intro q hq hd
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le (hd.trans hn))
      (by intro eq; exact hnd (eq.symm ▸ hd))
  refine ⟨p,e,n,hp,h,hn0,?_,hc.pow_left _,?_,?_⟩
  · have hl := Nat.one_lt_pow he.ne' hp.one_lt
    have := Nat.mul_lt_mul_of_pos_right hl hn0
    rw [one_mul] at this
    exact this.trans_eq h.symm
  · rw [Nat.totient_prime_pow hp he]
    apply Nat.Coprime.mul_left (hc.pow_left _)
    apply Nat.coprime_of_dvd
    intro q hq hd he'
    have h1 := hmin q hq he'
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hd
    omega
  · intro heven
    have := hmin 2 Nat.prime_two heven
    have : 2 ≤ p := hp.two_le
    omega

end StanleyM3.HFT.Affine
end

-- === StanleyM3.HFT.AffineOrbits ===
section
namespace StanleyM3.HFT.Affine
variable {G : Type} [Group G] {m n p e : ℕ}

def orbit (A : Affine G m) (x : ZMod m) := Set.range (fun g => A.act g x)

theorem crt_pair (h : m.Coprime n) (x : ZMod (m*n)) :
    ZMod.chineseRemainder h x =
      (ZMod.castHom (dvd_mul_right m n) (ZMod m) x,
       ZMod.castHom (dvd_mul_left n m) (ZMod n) x) := by
  exact DFunLike.congr_fun (RingHom.ext_zmod (ZMod.chineseRemainder h).toRingHom
    ((ZMod.castHom (dvd_mul_right m n) (ZMod m)).prod
    (ZMod.castHom (dvd_mul_left n m) (ZMod n)))) x

/-- Bound the number of multiplier pairs by the size of the second
projection times the first image of its kernel. -/
theorem card_pair {H L J : Type} [Group H] [Group L] [Group J] [Finite L] [Finite J]
    (f : G →* H) (b : G →* L) (c : G →* J)
    (hs : ∀ x y, b x = b y → c x = c y → f x = f y) :
    Nat.card f.range ≤ Nat.card (b.comp c.ker.subtype).range * Nat.card c.range := by
  let s : f.range → G := fun x => x.property.choose
  have es : ∀ x, f (s x) = x.val := fun x => x.property.choose_spec
  let t : c.range → G := fun x => x.property.choose
  let v : f.range → c.range := fun x => c.rangeRestrict (s x)
  have et : ∀ x, c (t (v x)) = c (s x) := fun x => (v x).property.choose_spec
  let w : f.range → c.ker := fun x => ⟨s x * (t (v x))⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,et,mul_inv_cancel]⟩
  let u := (b.comp c.ker.subtype).rangeRestrict
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun x : f.range => (u (w x), v x))
  intro x y h
  have h2 : v x = v y := (Prod.mk.inj h).2
  have h1 : b (s x * (t (v x))⁻¹) = b (s y * (t (v y))⁻¹) :=
    congrArg (fun z : (b.comp c.ker.subtype).range => z.val) (Prod.mk.inj h).1
  rw [h2,map_mul,map_mul] at h1
  apply Subtype.ext
  rw [← es x,← es y]
  exact hs _ _ (mul_right_cancel h1) (congrArg (fun z : c.range => z.val) h2)

theorem orbit_product [NeZero m] [NeZero n] (A : Affine G (m*n)) (hc : m.Coprime n)
    (x : ZMod m) (y : ZMod n) {d : ℕ} (w : Fin d → G)
    (hx : Function.Injective (fun i => (A.reduce (dvd_mul_right m n)).act (w i) x))
    (hy : ∀ i, (A.reduce (dvd_mul_left n m)).act (w i) y = y) :
    ∃ z, d * Nat.card ((A.reduce (dvd_mul_left n m)).orbit y) ≤ Nat.card (A.orbit z) := by
  let B := A.reduce (dvd_mul_right m n)
  let C := A.reduce (dvd_mul_left n m)
  obtain ⟨z,hz⟩ := (ZMod.chineseRemainder hc).surjective (x,y)
  rw [crt_pair,Prod.mk.injEq] at hz
  let s : C.orbit y → G := fun u => u.property.choose
  have es : ∀ u, C.act (s u) y = u.val := fun u => u.property.choose_spec
  let F : Fin d × C.orbit y → A.orbit z :=
    fun t => ⟨A.act (s t.2 * w t.1) z,⟨_,rfl⟩⟩
  refine ⟨z,?_⟩
  have hi : Function.Injective F := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have h0 : A.act (s u * w i) z = A.act (s v * w j) z :=
      congrArg (fun a : A.orbit z => a.val) h
    have h1 := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) h0
    rw [reduce_act,reduce_act,hz.2,act_mul,act_mul,hy,hy] at h1
    have hu : u = v := Subtype.ext ((es u).symm.trans (h1.trans (es v)))
    subst v
    have h2 := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) h0
    rw [reduce_act,reduce_act,hz.1,act_mul,act_mul] at h2
    exact Prod.ext (hx (B.act_injective (s u) h2)) rfl
  have hn := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_fin] at hn
  exact hn


/-- Take the n-th power to kill every residual translation. Since
the local unit group has order coprime to n, its multiplier retains
its full order. This bypasses a translation-kernel quotient. -/
theorem primary_step {c : ℕ} (hp : p.Prime) (hn : 0 < n) (hc : (p^e).Coprime n)
    (ht : (p^e).totient.Coprime n) (A : Affine G (p^e*n)) (y : ZMod n)
    (hy : Nat.card (A.reduce (dvd_mul_left n (p^e))).a.range ≤
      Nat.card ((A.reduce (dvd_mul_left n (p^e))).orbit y)) :
    (let f := (A.reduce (dvd_mul_right (p^e) n)).a.comp
       (A.reduce (dvd_mul_left n (p^e))).a.ker.subtype
     ∃ g, Nat.card f.range ≤ c * orderOf (f g)) →
    ∃ z, Nat.card A.a.range ≤ c * Nat.card (A.orbit z) := by
  intro hg0
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let B := A.reduce (dvd_mul_right (p^e) n)
  let C := A.reduce (dvd_mul_left n (p^e))
  let f := B.a.comp C.a.ker.subtype
  have hcard : Nat.card A.a.range ≤ Nat.card f.range * Nat.card C.a.range := by
    apply card_pair
    intro x y h1 h2
    apply Units.ext
    apply (ZMod.chineseRemainder hc).injective
    rw [crt_pair,crt_pair]
    exact Prod.ext (congrArg (fun u : (ZMod (p^e))ˣ => u.val) h1)
      (congrArg (fun u : (ZMod n)ˣ => u.val) h2)
  obtain ⟨g,hg⟩ := hg0
  have hcop : (orderOf (B.a g.val)).Coprime n := by
    apply Nat.Coprime.of_dvd_left _ ht
    rw [← ZMod.card_units_eq_totient,← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard _
  have ho : orderOf (B.a (g.val^n)) = orderOf (f g) := by
    rw [map_pow,orderOf_pow' _ hn.ne',hcop.gcd_eq_one,Nat.div_one]
    rfl
  rw [← ho] at hg
  obtain ⟨x,hx⟩ := local_orbit hp B (g.val^n)
  obtain ⟨z,hz⟩ := A.orbit_product hc x y
    (fun i : Fin (orderOf (B.a (g.val^n))) => (g.val^n)^i.val) hx (by
      intro i
      rw [← pow_mul,Nat.mul_comm n i.val,pow_mul]
      apply fixes_pow
      rw [map_pow,show C.a g.val = 1 from g.property,one_pow])
  refine ⟨z,hcard.trans ?_⟩
  exact (Nat.mul_le_mul hg hy).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hz)

/-- Affine orbit bound for arbitrary groups acting on Z/mZ through
affine maps. No faithfulness or splitting hypothesis is needed. -/
theorem orbits (hm : 0 < m) (A : Affine G m) :
    ∃ x, Nat.card A.a.range ≤ loss m * Nat.card (A.orbit x) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 1
    · subst m
      have h1 : Subsingleton A.a.range := inferInstance
      have h2 : Nonempty (A.orbit 0) := ⟨⟨_,1,rfl⟩⟩
      refine ⟨0,?_⟩
      rw [Nat.card_unique,show loss 1 = 1 by decide,one_mul]
      exact Nat.card_pos
    obtain ⟨p,e,n,hp,rfl,hn,hlt,hc,ht,ho⟩ := least_prime_split (by omega : 1 < m)
    obtain ⟨y,hy⟩ := ih n hlt hn (A.reduce (dvd_mul_left n (p^e)))
    have hn8 : ¬ 8 ∣ n := fun hd => ho (dvd_trans (by decide : 2 ∣ 8) hd)
    rw [loss,ite_eq_right hn8,one_mul] at hy
    obtain ⟨z,hz⟩ := primary_step hp hn hc ht A y hy (large_order hp _)
    refine ⟨z,hz.trans (Nat.mul_le_mul_right _ ?_)⟩
    unfold loss
    split
    · next h8 => rw [ite_eq_left (dvd_mul_of_dvd_left h8 _)]
    · split <;> decide

end StanleyM3.HFT.Affine
end

-- === StanleyM3.HFT.ModEight ===
section
namespace StanleyM3.HFT.Affine
variable {G : Type} [Group G] {m n p e : ℕ}

/-- The cyclic quotient by ±1 is faithful on any multiplier subgroup
congruent to 1 modulo four. -/
theorem four_order (h4 : 4 ∣ 2^e) (f : G →* (ZMod (2^e))ˣ)
    (hf : ∀ g, ZMod.castHom h4 (ZMod 4) (f g : ZMod (2^e)) = 1) :
    ∃ g, Nat.card f.range ≤ 1 * orderOf (f g) := by
  let N := Subgroup.zpowers (-1 : (ZMod (2^e))ˣ)
  let π := QuotientGroup.mk' N
  let ψ := π.comp f.range.subtype
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro x hx
    have h : x.val ∈ (QuotientGroup.mk' N).ker := hx
    rw [QuotientGroup.ker_mk'] at h
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [neg_one_zpow_eq_ite] at hi
    split at hi
    · exact Subgroup.mem_bot.mpr (Subtype.ext hi.symm)
    · obtain ⟨g,hg⟩ := x.property
      have h1 := hf g
      rw [hg,← hi,Units.val_neg,Units.val_one,map_neg,map_one] at h1
      exact ((by decide : (-1 : ZMod 4) ≠ 1) h1).elim
  let _ := isCyclic_of_injective ψ hinj
  obtain ⟨g,hg⟩ := cyclic_order (MonoidHom.id f.range)
  obtain ⟨w,hw⟩ := g.property
  refine ⟨w,?_⟩
  rw [one_mul,hw,Subgroup.orderOf_coe]
  have h : orderOf g = Nat.card ((MonoidHom.id f.range).range) := hg
  rw [h]
  exact Nat.card_le_card_of_injective (MonoidHom.id f.range).rangeRestrict
    (fun _ _ he => congrArg (fun u : (MonoidHom.id f.range).range => u.val) he)

theorem reduce_reduce (A : Affine G m) {d : ℕ} (hd : d ∣ n) (hn : n ∣ m) (g : G) :
    ZMod.castHom hd (ZMod d) ((A.reduce hn).a g : ZMod n) =
    ((A.reduce (hd.trans hn)).a g : ZMod d) := by
  rw [reduce_a,reduce_a,← RingHom.comp_apply,ZMod.castHom_comp]

theorem four_orbit (hm : 0 < m) (h4 : 4 ∣ m) (A : Affine G m)
    (ha : ∀ g, (A.reduce h4).a g = 1) :
    ∃ z, Nat.card A.a.range ≤ Nat.card (A.orbit z) := by
  obtain ⟨p,e,n,hp,rfl,hn,hlt,hc,ht,ho⟩ := least_prime_split
    (show 1 < m from lt_of_lt_of_le (by decide) (Nat.le_of_dvd hm h4))
  have hpn : 4 ∣ p^e := Nat.Coprime.dvd_of_dvd_mul_right
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 2) h4
  have he : 2 ∣ p^e := dvd_trans (by decide : 2 ∣ 4) hpn
  have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow he)
  subst p
  obtain ⟨y,hy⟩ := orbits hn (A.reduce (dvd_mul_left n (2^e)))
  have hn8 : ¬ 8 ∣ n := fun h => ho (dvd_trans (by decide : 2 ∣ 8) h)
  rw [loss,ite_eq_right hn8,one_mul] at hy
  have hh := primary_step (c := 1) hp hn hc ht A y hy
  suffices hs : ∃ z, Nat.card A.a.range ≤ 1 * Nat.card (A.orbit z) by simpa using hs
  apply hh
  apply four_order hpn
  intro g
  change ZMod.castHom hpn _ ((A.reduce (dvd_mul_right (2^e) n)).a g.val : ZMod (2^e)) = 1
  rw [reduce_reduce,ha,Units.val_one]


def restrict (A : Affine G m) (S : Subgroup G) : Affine S m where
  a := A.a.comp S.subtype
  b g := A.b g
  mul g h := A.mul g h

def stabilizer (A : Affine G m) (x : ZMod m) : Set G := {g | A.act g x = x}

theorem four_card : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  exact Nat.totient_prime_pow_succ Nat.prime_two 1

/-- After removing translations, even projection modulo four suffices.
The same point realizes the orbit estimate and injectivity modulo eight. -/
theorem mod8_injective (hm : 0 < m) (h8 : 8 ∣ m) (A : Affine G m)
    (hinj : Function.Injective A.a) :
    ∃ x, Set.InjOn (A.reduce h8).a (A.stabilizer x) ∧ Nat.card (A.stabilizer x) ≤ 2 ∧
      Nat.card A.a.range ≤ 2 * Nat.card (A.orbit x) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Finite G := Finite.of_injective _ hinj
  have hd : 4 ∣ 8 := by decide
  let h4 := hd.trans h8
  let C := (A.reduce h4).a
  let B := A.restrict C.ker
  obtain ⟨x,hx⟩ := four_orbit hm h4 B (fun g => g.property)
  have hB : Function.Injective B.a := hinj.comp (Subgroup.subtype_injective _)
  have hcard : Nat.card C.ker ≤ Nat.card (B.orbit x) :=
    (Nat.card_le_card_of_injective B.a.rangeRestrict (fun _ _ e =>
      hB (congrArg (fun w : B.a.range => w.val) e))).trans hx
  let v : C.ker → B.orbit x := fun g => ⟨B.act g x, g,rfl⟩
  have hv : Function.Surjective v := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have hi := ((Nat.bijective_iff_surjective_and_card v).mpr
    ⟨hv,le_antisymm hcard (Nat.card_le_card_of_surjective v hv)⟩).1
  have hi4 : Set.InjOn C (A.stabilizer x) := by
    intro g hg k hk he
    change A.act g x = x at hg
    change A.act k x = x at hk
    let u : C.ker := ⟨k⁻¹*g,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]⟩
    have hu : v u = v 1 := by
      apply Subtype.ext
      change A.act (k⁻¹*g) x = A.act 1 x
      rw [act_mul,hg,← hk,← act_mul,inv_mul_cancel,hk]
    have hue : k⁻¹*g = 1 := congrArg (fun t : C.ker => t.val) (hi hu)
    exact inv_mul_eq_one.mp hue |>.symm
  refine ⟨x,?_,?_,?_⟩
  · intro g hg k hk h
    apply hi4 hg hk
    apply Units.ext
    change ((A.reduce (hd.trans h8)).a g : ZMod 4) = ((A.reduce (hd.trans h8)).a k : ZMod 4)
    rw [← reduce_reduce A hd h8 g,← reduce_reduce A hd h8 k,h]
  · rw [← four_card]
    exact Nat.card_le_card_of_injective (fun g : A.stabilizer x => C g)
      fun g k h => Subtype.ext (hi4 g.property k.property h)
  · have h1 : Nat.card C.range ≤ 2 := by
      rw [← four_card]
      exact Nat.card_le_card_of_injective C.range.subtype (Subgroup.subtype_injective _)
    have h2 : Nat.card (B.orbit x) ≤ Nat.card (A.orbit x) := by
      have hs : B.orbit x ⊆ A.orbit x := by
        rintro _ ⟨g,rfl⟩; exact ⟨g.val,rfl⟩
      exact Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
    have h3 := card_pair A.a A.a C (fun _ _ e _ => e)
    exact h3.trans ((Nat.mul_le_mul (hx.trans h2) h1).trans_eq (mul_comm _ _))

end StanleyM3.HFT.Affine
end

-- === StanleyM3.HFT.GaloisOrbits ===
section
namespace StanleyM3.HFT.Galois
open Polynomial
variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} [NeZero m] {ζ a : L}

def fixPower (a : L) (m : ℕ) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | σ (a^m) = a^m}
  one_mem' := rfl
  mul_mem' {σ τ} hs ht := by
    change σ (τ (a^m)) = a^m
    rw [show τ (a^m) = _ from ht]; exact hs
  inv_mem' {σ} hs := by
    change σ.symm (a^m) = a^m
    exact σ.symm_apply_eq.mpr (Eq.symm hs)

def val (a ζ : L) (i : ZMod m) := a * ζ ^ i.val

theorem val_inj (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) :
    Function.Injective (val (m := m) a ζ) := by
  intro i j h
  exact ZMod.val_injective m (hζ.pow_inj i.val_lt j.val_lt (mul_left_cancel₀ ha h))

omit [NeZero m] in
theorem val_pow (hζ : IsPrimitiveRoot ζ m) (i : ZMod m) :
    val a ζ i ^ m = a^m := by
  rw [val,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,mul_one]

theorem shift_exists (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0)
    (g : fixPower K a m) : ∃ i : ZMod m, val a ζ i = g.val a := by
  have he : (g.val a / a)^m = 1 := by
    rw [div_pow,← map_pow,show g.val (a^m) = a^m from g.property,div_self (pow_ne_zero _ ha)]
  obtain ⟨i,hi,h⟩ := hζ.eq_pow_of_pow_eq_one he
  exact ⟨i,by rw [val,ZMod.val_natCast_of_lt hi,h,mul_div_cancel₀ _ ha]⟩

def shift (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0)
    (g : fixPower K a m) := (shift_exists K hζ ha g).choose

theorem transform (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) (g : fixPower K a m)
    (i : ZMod m) :
    val a ζ ((hζ.autToPow K g.val : ZMod m)*i + shift K hζ ha g) = g.val (val a ζ i) := by
  have hm : ∀ n, ζ ^ (n % m) = ζ ^ n := by
    intro n
    exact (congrArg (fun d => ζ ^ (n % d)) hζ.eq_orderOf).trans (pow_mod_orderOf _ _)
  have hs : a * ζ ^ (shift K hζ ha g).val = g.val a := (shift_exists K hζ ha g).choose_spec
  rw [val,ZMod.val_add,hm,pow_add,ZMod.val_mul,hm,pow_mul,hζ.autToPow_spec K g.val,
    mul_comm _ (ζ^_),← mul_assoc,hs,val,map_mul,map_pow]

def action (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) : Affine (fixPower K a m) m where
  a := (hζ.autToPow K).comp (fixPower K a m).subtype
  b := shift K hζ ha
  mul g h := by
    apply val_inj hζ ha
    have e (s : fixPower K a m) : val a ζ (shift K hζ ha s) = s.val a :=
      (shift_exists K hζ ha s).choose_spec
    rw [e]
    exact ((transform K hζ ha g _).trans (congrArg g.val (e h))).symm

variable [CharZero K] [IsAlgClosure K L]

def images (a : L) := Set.range (fun σ : L ≃ₐ[K] L => σ a)

theorem images_eq (a : L) : images K a = (minpoly K a).rootSet L := by
  ext b
  rw [mem_rootSet]
  constructor
  · rintro ⟨σ,rfl⟩
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_⟩
    rw [← minpoly.algEquiv_eq σ a,minpoly.aeval]
  · exact fun h => minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) h.2

instance images_finite (a : L) : Finite (images K a) := by rw [images_eq]; infer_instance

theorem images_card (a : L) : Nat.card (images K a) = (minpoly K a).natDegree := by
  rw [images_eq,Nat.card_eq_fintype_card]
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  exact card_rootSet_eq_natDegree (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral _)).separable (IsAlgClosed.splits _)


def rep (a : L) (x : images K a) : L ≃ₐ[K] L := x.property.choose
omit [CharZero K] [IsAlgClosure K L] in
theorem rep_val (a : L) (x : images K a) : rep K a x a = x.val := x.property.choose_spec

theorem multiplier_bound (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) :
    Nat.card (images K ζ) ≤ Nat.card (images K (a^m)) * Nat.card (action K hζ ha).a.range := by
  let A := action K hζ ha
  let w : A.a.range → fixPower K a m := fun y => y.property.choose
  let F : images K (a^m) × A.a.range → images K ζ := fun t =>
    ⟨_,rep K _ t.1 * (w t.2).val,rfl⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective F
  rintro ⟨_,σ,rfl⟩
  let x : images K (a^m) := ⟨_,σ,rfl⟩
  let τ := rep K _ x
  have he : τ (a^m) = σ (a^m) := rep_val K _ x
  let g : fixPower K a m := ⟨τ.symm * σ,by
    change τ.symm (σ (a^m)) = a^m
    rw [← he,τ.symm_apply_apply]⟩
  let y := A.a.rangeRestrict g
  have hw : hζ.autToPow K (w y).val = hζ.autToPow K g.val := y.property.choose_spec
  refine ⟨(x,y),Subtype.ext ?_⟩
  change τ ((w y).val ζ) = σ ζ
  rw [← hζ.autToPow_spec K,hw,hζ.autToPow_spec K]
  exact τ.apply_symm_apply _

theorem orbit_bound (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) (i : ZMod m) :
    Nat.card (images K (a^m)) * Nat.card ((action K hζ ha).orbit i) ≤
      Nat.card (images K (val a ζ i)) := by
  let A := action K hζ ha
  let F : images K (a^m) × A.orbit i → images K (val a ζ i) := fun t =>
    ⟨rep K _ t.1 (val a ζ t.2.val),by
      obtain ⟨g,hg⟩ := t.2.property
      refine ⟨rep K _ t.1 * g.val,?_⟩
      change rep K _ t.1 (g.val (val a ζ i)) = _
      rw [← hg]
      exact congrArg (rep K _ t.1) (transform K hζ ha g i).symm⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective F
  rintro ⟨x,s⟩ ⟨y,t⟩ he
  have h : rep K _ x (val a ζ s.val) = rep K _ y (val a ζ t.val) :=
    congrArg (fun z : images K (val a ζ i) => z.val) he
  have hp := congrArg (fun z => z ^ m) h
  rw [← map_pow,← map_pow,val_pow hζ,val_pow hζ,rep_val,rep_val] at hp
  have : x = y := Subtype.ext hp
  subst y
  exact Prod.ext rfl (Subtype.ext (val_inj hζ ha ((rep K _ x).injective h)))

/-- Field-theoretic form of the affine lemma for any characteristic-zero
base over which the cyclotomic polynomial is irreducible. -/
theorem degree_orbit (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0)
    (hc : Irreducible (cyclotomic m K)) :
    ∃ i : ZMod m, m.totient ≤ Affine.loss m * (minpoly K (a * ζ^i.val)).natDegree := by
  obtain ⟨i,h⟩ := Affine.orbits (NeZero.pos m) (action K hζ ha)
  refine ⟨i,?_⟩
  have hz := multiplier_bound K hζ ha
  rw [images_card,← hζ.minpoly_eq_cyclotomic_of_irreducible hc,natDegree_cyclotomic] at hz
  have hi := orbit_bound K hζ ha i
  rw [images_card K (val a ζ i)] at hi
  exact hz.trans ((Nat.mul_le_mul_left _ h).trans (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hi))

end StanleyM3.HFT.Galois
end

-- === StanleyM3.HFT.Totient ===
section
namespace StanleyM3.HFT
open Nat

theorem phi3 : totient 3 = 2 := totient_prime prime_three
theorem phi6 : totient 6 = 2 := (totient_two_mul_of_odd (show Odd 3 by decide)).trans phi3
theorem phi8 : totient 8 = 4 := totient_prime_pow_succ prime_two 2
theorem phi24 : totient 24 = 8 := by
  rw [show 24 = 8*3 by rfl,totient_mul (by decide),phi8,phi3]

/-- On odd integers the only exceptions to φ² ≥ 2n are 1 and 3. -/
theorem odd_phi (n : ℕ) (ho : Odd n) :
    n ≤ n.totient ^ 2 ∧ (n = 1 ∨ n = 3 ∨ 2*n ≤ n.totient ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 1
    · subst n; simp
    obtain ⟨p,hp,m,rfl⟩ := exists_prime_and_dvd hn
    obtain ⟨op,om⟩ := Nat.odd_mul.mp ho
    have pm : 0 < m := by rw [odd_iff] at om; omega
    have mp : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pm
    obtain ⟨hm,hmm⟩ := ih m mp om
    have hz : p.totient^2 * m.totient^2 ≤ (p*m).totient^2 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (totient_super_multiplicative p m) _
    rw [totient_prime hp] at hz
    have hp3 := hp.odd_iff.mp op
    by_cases h3 : p = 3
    · subst p
      rcases hmm with h|h|h
      · subst m; norm_num [phi3]
      · subst m
        have h9 : totient 9 = 6 := totient_prime_pow_succ prime_three 1
        norm_num [h9]
      · norm_num at hz
        exact ⟨by omega,Or.inr (Or.inr (by omega))⟩
    have hp5 : 5 ≤ p := by rw [odd_iff] at op; omega
    have hl : 2*p ≤ (p-1)^2 := by
      have hx : p = p-1+1 := by omega
      have hy : 4 ≤ p-1 := by omega
      nlinarith
    have hi := (Nat.mul_le_mul hl hm).trans hz
    rw [mul_assoc] at hi
    exact ⟨by omega,Or.inr (Or.inr hi)⟩

theorem half_phi (n : ℕ) : n ≤ 2*n.totient^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      by_cases hm : Even m
      · rw [totient_two_mul_of_even hm,mul_pow]
        by_cases hz : m = 0
        · subst m; simp
        have := ih m (by omega)
        norm_num
        omega
      · have h := Nat.not_even_iff_odd.mp hm
        rw [totient_two_mul_of_odd h]
        exact Nat.mul_le_mul_left _ (odd_phi m h).1
    · have := (odd_phi n (Nat.not_even_iff_odd.mp he)).1
      omega

theorem phi_screen {M : ℕ} (h : 1 < M)
    (hs : M.totient ^ 2 < M ∨ 8 ∣ M ∧ M.totient ^ 2 < 4*M) :
    M = 2 ∨ M = 6 ∨ M = 8 ∨ M = 24 := by
  rcases hs with h1|⟨⟨m,rfl⟩,h1⟩
  · by_cases he : Even M
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      by_cases hm : Even m
      · rw [totient_two_mul_of_even hm,mul_pow] at h1
        norm_num at h1
        have := half_phi m
        omega
      · have ho := Nat.not_even_iff_odd.mp hm
        rw [totient_two_mul_of_odd ho] at h1
        have := (odd_phi m ho).2
        omega
    · exact (h1.not_ge (odd_phi M (Nat.not_even_iff_odd.mp he)).1).elim
  · by_cases hm : Even m
    · have hm2 : Even (2*m) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
      have hm4 : Even (2*(2*m)) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
      rw [show 8*m = 2*(2*(2*m)) by omega,totient_two_mul_of_even hm4,
        totient_two_mul_of_even hm2,totient_two_mul_of_even hm] at h1
      nlinarith [half_phi m]
    · have ho := Nat.not_even_iff_odd.mp hm
      have hz := Nat.pow_le_pow_left (totient_super_multiplicative 8 m) 2
      rw [phi8,mul_pow] at hz
      norm_num at hz
      have := (odd_phi m ho).2
      omega

end StanleyM3.HFT
end

-- === StanleyM3.HFT.DirectionBounds ===
section
namespace StanleyM3.HFT
open Nat

/-- All five triples, with the open j ranges written without division. -/
def Direction (M D k p j : ℕ) : Prop :=
  (M = 6 ∧ D = 2 ∧ k = 2 ∧ 2*p < j ∧ j < 3*p) ∨
  (M = 8 ∧ D = 2 ∧ (k = 2 ∨ k = 3) ∧ 2*p < j ∧ k*j < 8*p) ∨
  (M = 24 ∧ D = 4 ∧ (k = 4 ∨ k = 5) ∧ 4*p < j ∧ k*j < 24*p)

theorem phi_cases {M D q : ℕ} (hM : 1 < M) (hq : 0 < q) (hd : q*D^2 < M)
    (horbit : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D) :
    M = 2 ∨ q = 1 ∧ ((M = 6 ∧ D = 2) ∨ (M = 8 ∧ D = 2) ∨ (M = 24 ∧ D = 4)) := by
  have h : D^2 < M := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (D^2) hq) hd
  have hs : M.totient ^ 2 < M ∨ 8 ∣ M ∧ M.totient ^ 2 < 4*M := by
    rcases horbit with ho|⟨he,ho⟩
    · exact .inl (lt_of_le_of_lt (Nat.pow_le_pow_left ho 2) h)
    · have := Nat.pow_le_pow_left ho 2
      exact .inr ⟨he,by nlinarith⟩
  rcases phi_screen hM hs with h2|rfl|rfl|rfl
  · exact .inl h2
  · rw [phi6] at horbit
    have hl : 2 ≤ D := by omega
    have he : D = 2 := by nlinarith
    subst D; norm_num at hd; omega
  · rw [phi8] at horbit
    have hl : 2 ≤ D := by omega
    have he : D = 2 := by nlinarith
    subst D; norm_num at hd; omega
  · rw [phi24] at horbit
    have hl : 4 ≤ D := by omega
    have he : D = 4 := by nlinarith
    subst D; norm_num at hd; omega

/-- Arithmetic part of the direction lemma. The input on φ is the orbit
lower bound combined with the degree upper bound for each direction. -/
theorem directions {r j k p q M D : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hj : 2*j < r) (hk : k*j < r)
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p))
    (horbit : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j := by
  let g := Nat.gcd r p
  have eg : M*g = r := by rw [hM]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left r p)
  have gp : g ∣ p := Nat.gcd_dvd_right _ _
  have gle := Nat.le_of_dvd hp gp
  have hpos : 0 < M := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eg; omega)
  have hφ := totient_pos.mpr hpos
  have pos : 0 < D := by omega
  have h1 : D*q ≤ k := (Nat.le_div_iff_mul_le hq).mp (hD.le.trans (min_le_left _ _))
  have h2 : D*p ≤ j-1 := (Nat.le_div_iff_mul_le hp).mp (hD.le.trans (min_le_right _ _))
  have dp : D*p < j := by have := Nat.mul_pos pos hp; omega
  have dq : D ≤ k := le_trans (by simpa using Nat.mul_le_mul_left D hq) h1
  have hd : q*D^2*p < r := calc
    _ = (D*q)*(D*p) := by ring
    _ ≤ k*j := Nat.mul_le_mul h1 dp.le
    _ < _ := hk
  have hlt : q*D^2 < M :=
    Nat.lt_of_mul_lt_mul_right (hd.trans_le (eg.ge.trans (Nat.mul_le_mul_left M gle)))
  have hM1 : 1 < M := lt_of_le_of_lt (Nat.mul_pos hq (pow_pos pos _)) hlt
  rcases phi_cases hM1 hq hlt horbit with h|⟨rfl,cases⟩
  · rw [h] at eg
    have := Nat.mul_le_mul_right p pos
    omega
  have hbound : M ≤ 2*D^2 := by
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have ep : g = p := by
    by_contra hn
    have h2g : 2*g ≤ p := by
      obtain ⟨a,e⟩ := gp
      have ha : 2 ≤ a := by
        by_contra! h
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl|rfl <;> simp at e <;> omega
      rw [e, mul_comm]
      exact Nat.mul_le_mul_left g ha
    rw [one_mul] at hd
    have : r ≤ D^2*p := calc
      r = M*g := eg.symm
      _ ≤ 2*D^2*g := Nat.mul_le_mul_right _ hbound
      _ = D^2*(2*g) := by ring
      _ ≤ D^2*p := Nat.mul_le_mul_left _ h2g
    omega
  rw [ep] at eg
  have hkd : k*D < M := by
    suffices hh : k*D*p < M*p from Nat.lt_of_mul_lt_mul_right hh
    rw [mul_assoc,eg]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k dp.le) hk
  refine ⟨rfl,eg.symm,?_⟩
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,by omega,dp,by omega⟩
  · exact .inr (.inl ⟨rfl,rfl,by omega,dp,by omega⟩)
  · exact .inr (.inr ⟨rfl,rfl,by omega,dp,by omega⟩)


/-- The improved size bound for six directions is essential. -/
def Bstar (M k p j : ℕ) : ℕ :=
  if M = 6 then max (max (2*p + (6*p - 2*j) - 1) (p+j)) (3*p) else k*p+j

def reverseCap (k : ℕ) : ℕ := if k = 3 then 2 else k

theorem Direction.degree_lt_twice {M D k p j : ℕ} (h : Direction M D k p j) :
    reverseCap k < 2*D := by
  rcases h with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩ <;> decide

/-- Strict negativity for every positive scale. B may be any sharper bound. -/
theorem resultant_exponent_neg {M D k p j r B dX dY : ℕ}
    (h : Direction M D k p j) (hp : 0 < p) (hr : r = M*p)
    (hx : dX ≤ reverseCap k) (hy : dY ≤ reverseCap k) (hb : B ≤ Bstar M k p j) :
    (p : ℤ)*dX*dY + (D : ℤ)*((B : ℤ)-r) < 0 := by
  suffices hw : p*(dX*dY)+D*B < D*r by
    rw [mul_assoc,mul_sub]
    rw [← add_sub_assoc,sub_neg]
    exact_mod_cast hw
  have hm := Nat.mul_le_mul_left p (Nat.mul_le_mul hx hy)
  subst r
  rcases h with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩ <;>
    norm_num [reverseCap,Bstar] at hm hb ⊢ <;> omega


/-- A set and its inverse translate have at most twice its cardinality. -/
theorem adjacent_outside {α : Type} [Fintype α] (σ : Equiv.Perm α)
    (s : Finset α) (h : 2*s.card < Fintype.card α) :
    ∃ a, a ∉ s ∧ σ a ∉ s := by
  classical
  have hn := Finset.card_union_le s (s.map σ.symm.toEmbedding)
  rw [Finset.card_map] at hn
  by_contra! bad
  have he : s ∪ s.map σ.symm.toEmbedding = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    by_cases ha : a ∈ s
    · exact Finset.mem_union.mpr (.inl ha)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_map.mpr ⟨σ a,bad a ha,σ.symm_apply_apply _⟩))
  rw [he,Finset.card_univ] at hn
  omega

/-- Tower-law arithmetic for the compositum of two adjacent directions. -/
theorem Direction.no_small_pair {M D k p j a b e : ℕ} (h : Direction M D k p j)
    (ha : a < D) (hb : b < D) (he : 0 < e) (hab : e ≤ a*b)
    (hφ : M.totient ∣ e) (h1 : a ∣ e) (h2 : b ∣ e) : False := by
  have ht := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · rw [phi6] at hφ; norm_num at ht; omega
  · rw [phi8] at hφ; norm_num at ht; omega
  · rw [phi24] at hφ; norm_num at ht
    have he8 : e = 8 := by omega
    subst e
    have hal : a ≤ 2 := by by_contra! hl; have : a = 3 := (by omega); subst a; omega
    have hbl : b ≤ 2 := by by_contra! hl; have : b = 3 := (by omega); subst b; omega
    have := Nat.mul_le_mul hal hbl
    omega

end StanleyM3.HFT
end

-- === StanleyM3.Moments.Newton ===
section
/-! Newton identities with a multiplier, for use in nilpotent quotients.
The multiplier is kept on both sides, so no cancellation in the quotient
is required except by nonzero rational constants. -/
namespace StanleyM3.Moments
open Finset MvPolynomial
open scoped Classical
variable {ι A : Type*} [Fintype ι] [CommRing A] {x y : ι → A} {k : ℕ}

def power (x : ι → A) (k : ℕ) : A := ∑ i, x i ^ k
def elem (x : ι → A) (k : ℕ) : A := (univ.val.map x).esymm k

@[simp] theorem power_zero (x : ι → A) : power x 0 = Fintype.card ι := by simp [power]
@[simp] theorem elem_zero (x : ι → A) : elem x 0 = 1 := Multiset.esymm_zero _

theorem elem_vanish (x : ι → A) (h : Fintype.card ι < k) : elem x k = 0 :=
  Multiset.esymm_of_card_lt (by simpa using h)

theorem eval_power (x : ι → A) (k : ℕ) : eval x (psum ι A k) = power x k := by
  simp only [psum,power,map_sum,map_pow,eval_X]

theorem eval_elem (x : ι → A) (k : ℕ) : eval x (esymm ι A k) = elem x k := by
  simp only [esymm,elem,esymm_map_val,map_sum,map_prod,eval_X]

theorem newton_elem (x : ι → A) (k : ℕ) :
    (k : A) * elem x k = (-1) ^ (k+1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * elem x a.1 * power x a.2 := by
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,eval_elem,eval_power]
    using congrArg (eval x) (mul_esymm_eq_sum ι A k)

theorem newton_power (x : ι → A) (hk : 0 < k) :
    power x k = (-1) ^ (k+1) * k * elem x k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k, (-1) ^ a.1 * elem x a.1 * power x a.2 := by
  simpa only [map_sub,map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,eval_elem,eval_power]
    using congrArg (eval x) (psum_eq_mul_esymm_sub_sum ι A k hk)

theorem power_mem {I : Ideal A} (h : ∀ i, x i ∈ I) (hk : 0 < k) :
    power x k ∈ I := by
  exact Submodule.sum_mem I (fun i _ => I.pow_mem_of_mem (h i) _ hk)

theorem elem_mem {I : Ideal A} (h : ∀ i, x i ∈ I) (hk : 0 < k) :
    elem x k ∈ I := by
  rw [elem,esymm_map_val]
  refine Submodule.sum_mem I fun s hs => ?_
  obtain ⟨i,hi⟩ := card_pos.mp (hk.trans_eq (mem_powersetCard.mp hs).2.symm)
  exact I.prod_mem hi (h i)

theorem symmetric_of_elem (h : ∀ k ≤ Fintype.card ι, elem x k = elem y k)
    {f : MvPolynomial ι A} (hf : f.IsSymmetric) : eval x f = eval y f := by
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective A (le_refl (Fintype.card ι)) ⟨f,hf⟩
  have he : (⇑(eval x) ∘ fun i : Fin (Fintype.card ι) => esymm ι A (i.val+1)) =
      (⇑(eval y) ∘ fun i : Fin (Fintype.card ι) => esymm ι A (i.val+1)) := by
    funext i
    exact (eval_elem x _).trans ((h _ i.isLt).trans (eval_elem y _).symm)
  have hf' : ↑(esymmAlgHom ι A _ q) = f := congrArg Subtype.val hq
  rw [← hf',esymmAlgHom_apply,aeval_def,algebraMap_eq,← eval_assoc,← eval_assoc,he]

variable [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem scaled_product {u u' v v' q : A} (hu : q * u = q * u')
    (hv : q * v = q * v') : q * (u * v) = q * (u' * v') := by
  rw [← mul_assoc,hu,mul_assoc,mul_left_comm,hv,mul_left_comm]

theorem nat_unit (A : Type*) [CommRing A] [Algebra ℚ A] {k : ℕ} (hk : 0 < k) :
    IsUnit (k : A) := by
  have h : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr h).map (algebraMap ℚ A)

theorem scaled_elem {q : A} (h : ∀ j ≤ k, q * power x j = q * power y j) :
    q * elem x k = q * elem y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · simp
    apply (nat_unit A hk).mul_right_inj.mp
    rw [mul_left_comm,newton_elem,mul_left_comm (k : A),newton_elem,
      mul_left_comm q,mul_left_comm q]
    apply congrArg (fun z => (-1 : A) ^ (k+1) * z)
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,hlt⟩ := mem_filter.mp ha
    have he := mem_antidiagonal.mp ha
    refine scaled_product ?_ (h a.2 (by omega))
    rw [mul_left_comm,mul_left_comm q,ih a.1 hlt (fun j hj => h j (hj.trans hlt.le))]

theorem elem_of_power (h : ∀ j ≤ k, power x j = power y j) :
    elem x k = elem y k := by
  simpa using scaled_elem (q := 1) (x := x) (y := y) (k := k)
    (fun j hj => by rw [h j hj])

theorem symmetric_of_power (h : ∀ j ≤ Fintype.card ι, power x j = power y j)
    {f : MvPolynomial ι A} (hf : f.IsSymmetric) : eval x f = eval y f :=
  symmetric_of_elem (fun _ hk => elem_of_power fun j hj => h j (hj.trans hk)) hf

end StanleyM3.Moments
end

-- === StanleyM3.Moments.Nodal ===
section
/-! Conversion between power sums and monic polynomials whose roots are
the entries of a labelled list, with their multiplicities. -/
namespace StanleyM3.Moments
open Finset Polynomial Lagrange
open scoped Classical
variable {A : Type*} [CommRing A] {m k : ℕ} {x y : Fin m → A}

def rootsPoly (x : Fin m → A) : A[X] := nodal univ x

theorem eval_rootsPoly (x : Fin m → A) (z : A) :
    (rootsPoly x).eval z = ∏ i, (z - x i) := by rw [rootsPoly,eval_nodal]

theorem rootsPoly_at (x : Fin m → A) (i : Fin m) : (rootsPoly x).eval (x i) = 0 :=
  eval_nodal_at_node (mem_univ i)

theorem rootsPoly_coeff (x : Fin m → A) (hk : k ≤ m) :
    (rootsPoly x).coeff k = (-1)^(m-k) * elem x (m-k) := by
  have h := Multiset.prod_X_sub_C_coeff (univ.val.map x) (k := k) (by simpa using hk)
  rw [Multiset.map_map,Multiset.card_map,Finset.card_val,card_univ,Fintype.card_fin] at h
  exact h

theorem rootsPoly_degree [Nontrivial A] (x : Fin m → A) : (rootsPoly x).natDegree = m := by
  rw [rootsPoly,natDegree_nodal,card_univ,Fintype.card_fin]

theorem rootsPoly_sub_degree [Nontrivial A] (hm : 0 < m) (x y : Fin m → A) :
    (rootsPoly x - rootsPoly y).natDegree < m := by
  by_cases he : rootsPoly x - rootsPoly y = 0
  · simpa [he] using hm
  rw [natDegree_lt_iff_degree_lt he,degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sub]
  rcases hk.eq_or_lt with rfl|hlt
  · rw [rootsPoly_coeff x le_rfl,rootsPoly_coeff y le_rfl,Nat.sub_self,
      elem_zero,elem_zero,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hlt),
    coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hlt),sub_zero]

theorem power_of_elem (h : ∀ j ≤ k, elem x j = elem y j) : power x k = power y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with rfl|hk
    · simp
    rw [newton_power x hk,newton_power y hk,h _ le_rfl]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    have hp := mem_antidiagonal.mp ha
    obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp ha'
    have h₃ : a.2 < k := by omega
    rw [h _ h₂.le,ih a.2 h₃ (fun j hj => h j (hj.trans h₃.le))]

theorem powers_of_constant {a : A} (he : rootsPoly x - rootsPoly y = C a)
    (hk : k < m) : power x k = power y k := by
  apply power_of_elem
  intro j hj
  have hh := congrArg (fun P : A[X] => P.coeff (m-j)) he
  change (_ - _ : A[X]).coeff (m-j) = (C a).coeff (m-j) at hh
  rw [coeff_sub,rootsPoly_coeff x (by omega),rootsPoly_coeff y (by omega),
    Nat.sub_sub_self (by omega),coeff_C,ite_eq_right (by omega),sub_eq_zero] at hh
  exact (isUnit_one.neg.pow j).mul_right_inj.mp hh

variable [Algebra ℚ A] [Nontrivial A]

theorem constant_of_powers (h : ∀ j < m, power x j = power y j) :
    ∃ a : A, rootsPoly x - rootsPoly y = C a := by
  refine ⟨(rootsPoly x - rootsPoly y).coeff 0,?_⟩
  ext k
  rw [coeff_C]
  by_cases hk : k = 0
  · rw [hk,ite_eq_left rfl]
  rw [ite_eq_right hk,coeff_sub]
  rcases le_or_gt k m with hkm|hkm
  · have he : elem x (m-k) = elem y (m-k) :=
      elem_of_power (fun j hj => h j (by omega))
    rw [rootsPoly_coeff x hkm,rootsPoly_coeff y hkm,he,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hkm),
    coeff_eq_zero_of_natDegree_lt (by rw [rootsPoly_degree]; exact hkm),sub_zero]

/-- One common root supplies the otherwise missing last moment. -/
theorem last_power_of_common (h : ∀ j < m, power x j = power y j)
    {i k : Fin m} (he : x i = y k) : power x m = power y m := by
  obtain ⟨a,ha⟩ := constant_of_powers h
  have h₀ := congrArg (eval (x i)) ha
  simp only [eval_sub,rootsPoly_at,eval_C] at h₀
  rw [he,rootsPoly_at,sub_zero] at h₀
  rw [← h₀,map_zero,sub_eq_zero] at ha
  refine power_of_elem fun j hj => ?_
  have hh := congrArg (fun P : A[X] => P.coeff (m-j)) ha
  change (rootsPoly x).coeff (m-j) = (rootsPoly y).coeff (m-j) at hh
  rw [rootsPoly_coeff x (by omega),rootsPoly_coeff y (by omega),Nat.sub_sub_self hj] at hh
  exact (isUnit_one.neg.pow j).mul_right_inj.mp hh

end StanleyM3.Moments
end

-- === StanleyM3.Disjoint.Plot ===
section
/-! Plane geometry of the residue rows. A finite rational specialization
is enough, so direction comparisons can be made over ℚ. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
abbrev V := ℚ × ℚ
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}

def det (u v : V) : ℚ := u.1*v.2-u.2*v.1
def dot (u v : V) : ℚ := u.1*v.1+u.2*v.2

theorem det_swap (u v : V) : det u v = -det v u := by unfold det; ring
@[simp] theorem det_self (u : V) : det u u = 0 := by unfold det; ring
@[simp] theorem det_zero (u : V) : det u 0 = 0 := by simp [det]
@[simp] theorem zero_det (u : V) : det 0 u = 0 := by simp [det]
@[simp] theorem det_add (u v w : V) : det u (v+w) = det u v + det u w := by simp [det]; ring
@[simp] theorem det_sub (u v w : V) : det u (v-w) = det u v - det u w := by simp [det]; ring
@[simp] theorem det_neg (u v : V) : det u (-v) = -det u v := by simp [det]; ring
@[simp] theorem det_scale (c : ℚ) (u v : V) : det u (c • v) = c * det u v := by simp [det]; ring
@[simp] theorem add_det (u v w : V) : det (u+v) w = det u w + det v w := by simp [det]; ring
@[simp] theorem sub_det (u v w : V) : det (u-v) w = det u w - det v w := by simp [det]; ring
@[simp] theorem neg_det (u v : V) : det (-u) v = -det u v := by simp [det]; ring
@[simp] theorem scale_det (c : ℚ) (u v : V) : det (c • u) v = c * det u v := by simp [det]; ring

@[simp] theorem dot_zero (u : V) : dot u 0 = 0 := by simp [dot]
@[simp] theorem dot_add (u v w : V) : dot u (v+w) = dot u v + dot u w := by simp [dot]; ring
@[simp] theorem dot_sub (u v w : V) : dot u (v-w) = dot u v - dot u w := by simp [dot]; ring
@[simp] theorem dot_scale (c : ℚ) (u v : V) : dot u (c • v) = c * dot u v := by simp [dot]; ring

theorem dot_pos (hu : u ≠ 0) : 0 < dot u u := by
  unfold dot
  by_cases h : u.1=0
  · have hh : u.2 ≠ 0 := fun he => hu (Prod.ext h he)
    rw [h,zero_mul,zero_add]; exact mul_self_pos.mpr hh
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem parallel (hd : d ≠ 0) (hv : det d v = 0) : ∃ c : ℚ, v = c • d := by
  by_cases h : d.1 = 0
  · have hh : d.2 ≠ 0 := fun he => hd (Prod.ext h he)
    refine ⟨v.2/d.2,Prod.ext ?_ ?_⟩ <;>
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
    unfold det at hv
    linear_combination -hv
  refine ⟨v.1/d.1,Prod.ext ?_ ?_⟩ <;>
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  unfold det at hv
  linear_combination hv

theorem parallel_nonzero (hd : d ≠ 0) (hv : v ≠ 0) (he : det d v = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ v = c • d := by
  obtain ⟨c,rfl⟩ := parallel hd he
  exact ⟨c,fun h => hv (by rw [h,zero_smul]),rfl⟩

theorem dot_nonzero (hd : d ≠ 0) (hv : v ≠ 0) (he : det d v = 0) :
    dot d v ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := parallel_nonzero hd hv he
  rw [dot_scale]; exact mul_ne_zero hc (dot_pos hd).ne'

theorem axes (hd : d ≠ 0) (hx : det d u = det d v) (hy : dot d u = dot d v) :
    u=v := by
  by_contra hn
  exact dot_nonzero hd (sub_ne_zero.mpr hn) (by rw [det_sub,hx,sub_self])
    (by rw [dot_sub,hy,sub_self])

theorem trans (hd : d ≠ 0) (hu : det d u=0) (hv : det d v=0) : det u v=0 := by
  obtain ⟨c,rfl⟩ := parallel hd hu
  simp [hv]

theorem det_eq (hd : d ≠ 0) (hv : v ≠ 0) (he : det d v=0) (u : V) :
    det d u = 0 ↔ det v u = 0 := by
  obtain ⟨c,hc,rfl⟩ := parallel_nonzero hd hv he
  simp [hc]

theorem det_flip : det u v = 0 ↔ det v u = 0 := by rw [det_swap,neg_eq_zero]

theorem basis_zero (h : det x y ≠ 0) (hx : det x z = 0) (hy : det y z = 0) :
    z=0 := by
  by_contra hz
  exact h (trans hz (det_flip.mp hx) (det_flip.mp hy))

theorem det_coords (u x y : V) :
    det u x * dot u y - dot u x * det u y = -dot u u * det x y := by
  unfold det dot; ring


def count (d : V) (F : Fin m → V) : ℕ := #{i | det d (F i) = 0}

def Wide (A B : Fin m → V) := ∀ d : V, d ≠ 0 → ∀ c : ℚ,
  (∀ i, det d (A i) = c) → (∀ i, det d (B i) = c) → False

def Separate (A B : Fin m → V) := ∀ i j, A i ≠ B j

def Clean (D : Fin m → Fin m → V) :=
  ∀ i j k, j ≠ k → det (D i j) (D i k) ≠ 0

def rev (D : Fin m → Fin m → V) (j i : Fin m) := -D i j

theorem count_pos {F : Fin m → V} (he : det d (F i) = 0) : 0 < count d F :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,he⟩⟩

theorem count_exists {F : Fin m → V} (he : 0 < count d F) :
    ∃ i, det d (F i) = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp he
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem count_repeat {F : Fin m → V} (hij : i ≠ j)
    (hi : det d (F i)=0) (hj : det d (F j)=0) : 1 < count d F := by
  refine one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩,j,mem_filter.mpr ⟨mem_univ j,hj⟩,hij⟩

theorem count_neg (d : V) (F : Fin m → V) : count d (fun i => -F i) = count d F := by
  simp [count]

structure Deck (A B : Fin m → V) (D : Fin m → Fin m → V) : Prop where
  size : 4 ≤ m
  wide : Wide A B
  nz : ∀ i j, D i j ≠ 0
  node : ∀ i j, A i ≠ B j → D i j = B j - A i
  rows : ∀ d, d ≠ 0 → ∀ i j, count d (D i) = count d (D j)
  cols : ∀ d, d ≠ 0 → ∀ i j, count d (D i) = count d (fun k => D k j)

namespace Deck
variable (g : Deck A B D)
include g

theorem swap : Deck B A (rev D) := by
  refine ⟨g.size,fun d hd c hb ha => g.wide d hd c ha hb,fun i j => neg_ne_zero.mpr (g.nz j i),
    ?_,?_,?_⟩
  · intro i j h
    rw [rev,g.node j i h.symm,neg_sub]
  · intro d hd i j
    simp only [count,rev,det_neg,neg_eq_zero]
    exact (g.cols d hd i i).symm.trans (g.cols d hd i j)
  intro d hd i j
  simp only [count,rev,det_neg,neg_eq_zero]
  exact (g.cols d hd j i).symm

theorem direction (i j k : Fin m) : ∃ t, det (D i j) (D k t) = 0 := by
  apply count_exists
  rw [g.rows _ (g.nz i j) k i]
  exact count_pos (i := j) (det_self _)

theorem movement (_hd : d ≠ 0) (he : det d (D i j) = 0) :
    det d (A i) = det d (B j) := by
  by_cases hh : A i = B j
  · rw [hh]
  rw [g.node i j hh,det_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem wide_side (hd : d ≠ 0) {c : ℚ} (he : ∀ i, det d (A i) = c) :
    ∀ i j, det d (D i j) ≠ 0 := by
  intro i j hh
  apply g.wide d hd c he
  intro k
  have hp : 0 < count d (fun z => D z k) := by
    rw [← g.cols d hd i k]
    exact count_pos hh
  obtain ⟨z,hz⟩ := count_exists hp
  exact (g.movement hd hz).symm.trans (he z)

theorem clean_swap (hc : Clean D) : Clean (rev D) := by
  intro i j k hjk
  simp only [rev,det_neg,neg_det,neg_neg]
  intro h
  have he : 1 < count (D j i) (fun z => D z i) := count_repeat hjk (det_self _) h
  rw [← g.cols _ (g.nz j i) j i] at he
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp he
  exact hc j u v huv (trans (g.nz j i) (mem_filter.mp hu).2 (mem_filter.mp hv).2)

end Deck

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Extremes ===
section
/-! No convex-hull library is needed to rule out a point strictly
between two others on a line. Both extreme slopes in transverse
directions would be missed by that row. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}

def ratio (d u : V) := dot d u / det d u

theorem ratio_eq (hu : u ≠ 0) (hv : v ≠ 0) (he : det u v = 0) (d : V) :
    ratio d u = ratio d v := by
  obtain ⟨c,hc,rfl⟩ := parallel_nonzero hu hv he
  rw [ratio,ratio,det_scale,dot_scale,mul_div_mul_left _ _ hc]

theorem level_ratio (hx : det d x = det d y) (hz : det d x < det d z) :
    ratio d (z-x) ≤ ratio d (z-y) ↔ dot d y ≤ dot d x := by
  rw [ratio,ratio,det_sub,det_sub,dot_sub,dot_sub,← hx,div_le_div_iff_of_pos_right
    (sub_pos.mpr hz),sub_le_sub_iff_left]

theorem upper_ratio (hx : det d x = det d y) (hz : det d z < det d x) :
    ratio d (z-x) ≤ ratio d (z-y) ↔ dot d x ≤ dot d y := by
  rw [ratio,ratio,det_sub,det_sub,dot_sub,dot_sub,← hx,← neg_div_neg_eq,← neg_div_neg_eq (dot d z-dot d y),
    div_le_div_iff_of_pos_right (neg_pos.mpr (sub_neg.mpr hz)),neg_le_neg_iff,sub_le_sub_iff_left]

def incidence (d : V) (D : Fin m → Fin m → V) := ∃ i j, det d (D i j)=0

structure Extreme (d : V) (D : Fin m → Fin m → V) (i j k : Fin m) : Prop where
  bot : det d (D i j) ≠ 0
  top : det d (D i k) ≠ 0
  low : ∀ u v, det d (D u v) ≠ 0 → ratio d (D i j) ≤ ratio d (D u v)
  high : ∀ u v, det d (D u v) ≠ 0 → ratio d (D u v) ≤ ratio d (D i k)

namespace Deck
variable (g : Deck A B D)
include g

theorem transverse (hd : d ≠ 0) (hc : incidence d D) :
    ∃ i j, det d (D i j) ≠ 0 := by
  obtain ⟨i,j,hij⟩ := hc
  by_contra! hh
  exact g.wide_side hd (fun k => g.movement hd (hh k j)) i j hij

theorem extremes (hd : d ≠ 0) (hc : incidence d D) (i : Fin m) :
    ∃ j k, Extreme d D i j k := by
  let t := (univ : Finset (Fin m × Fin m)).filter (fun p => det d (D p.1 p.2) ≠ 0)
  obtain ⟨u,v,huv⟩ := g.transverse hd hc
  have ht : t.Nonempty := ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩⟩
  let f (p : Fin m × Fin m) := ratio d (D p.1 p.2)
  obtain ⟨p,hp,hmin⟩ := exists_min_image t f ht
  obtain ⟨q,hq,hmax⟩ := exists_max_image t f ht
  obtain ⟨j,hj⟩ := g.direction p.1 p.2 i
  obtain ⟨k,hk⟩ := g.direction q.1 q.2 i
  refine ⟨j,k,?_,?_,?_,?_⟩
  · exact fun h => (mem_filter.mp hp).2 (det_flip.mp
      ((det_eq (g.nz _ _) (g.nz _ _) hj d).mpr (det_flip.mp h)))
  · exact fun h => (mem_filter.mp hq).2 (det_flip.mp
      ((det_eq (g.nz _ _) (g.nz _ _) hk d).mpr (det_flip.mp h)))
  · intro x y hxy
    rw [← ratio_eq (g.nz _ _) (g.nz _ _) hj]
    exact hmin (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)
  intro x y hxy
  rw [← ratio_eq (g.nz _ _) (g.nz _ _) hk]
  exact hmax (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)

/-- If the extreme directions are ordinary chords throughout, all
points of a color on the lowest level coincide. -/
theorem lowest (hd : d ≠ 0) (hc : incidence d D)
    (hn : ∀ i j, det d (D i j) ≠ 0 → D i j = B j-A i)
    (hl : ∀ k, det d (A i) ≤ det d (B k)) (he : det d (A i) = det d (A j)) :
    A i=A j := by
  obtain ⟨u,v,hx⟩ := g.extremes hd hc i
  have hu := hn i u hx.bot
  have hv := hn i v hx.top
  have hh (k) (hk : det d (D i k) ≠ 0) :
      det d (A i) < det d (B k) ∧ D j k = B k-A j ∧ det d (D j k) ≠ 0 := by
    have ht := (hl k).lt_of_ne (fun e => hk (by rw [hn i k hk,det_sub,e,sub_self]))
    have hm : A j ≠ B k := fun hh => ht.ne (he.trans (congrArg (det d) hh))
    refine ⟨ht,g.node j k hm,?_⟩
    rw [g.node j k hm,det_sub,← he]
    exact (sub_pos.mpr ht).ne'
  obtain ⟨hu',hu'',hu₀⟩ := hh _ hx.bot
  obtain ⟨hv',hv'',hv₀⟩ := hh _ hx.top
  have hm := hx.low j u hu₀
  have hM := hx.high j v hv₀
  rw [hu,hu'',level_ratio he hu'] at hm
  rw [hv,hv'',level_ratio he.symm (he.symm.trans_lt hv')] at hM
  exact axes hd he (le_antisymm hM hm)

end Deck

theorem in_line (hd : d ≠ 0) (he : det d x = det d y) (hn : x ≠ y) :
    dot d x ≠ dot d y := fun h => hn (axes hd he h)

/-- An interior point misses both directions of extreme slope. -/
theorem interior (g : Deck A A D) (huniq : Function.Injective A) (hd : d ≠ 0)
    (hij : det d (A i) = det d (A j)) (hik : det d (A i) = det d (A k))
    (hl : dot d (A j) < dot d (A i)) (hh : dot d (A i) < dot d (A k)) : False := by
  have he : A i ≠ A j := fun h => hl.ne (congrArg (dot d) h.symm)
  obtain ⟨u,v,h⟩ := g.extremes hd ⟨i,j,by rw [g.node i j he,det_sub,hij,sub_self]⟩ i
  have bound (t) (ht : det d (D i t) ≠ 0) (hne : A i ≠ A t) :
      ∃ r s, det d (D r t) ≠ 0 ∧ det d (D s t) ≠ 0 ∧
        ratio d (D r t) < ratio d (D i t) ∧ ratio d (D i t) < ratio d (D s t) := by
    have hi := g.node i t hne
    have hm : det d (A i) ≠ det d (A t) := fun e => ht (by rw [hi,det_sub,e,sub_self])
    have aux (w) (hw : det d (A i) = det d (A w)) :
        D w t = A t - A w ∧ det d (D w t) ≠ 0 := by
      have hn : A w ≠ A t := fun h => hm (hw.trans (congrArg _ h))
      exact ⟨g.node w t hn,by rw [g.node w t hn,det_sub,← hw]; exact sub_ne_zero.mpr hm.symm⟩
    obtain ⟨hj,hj'⟩ := aux j hij
    obtain ⟨hk,hk'⟩ := aux k hik
    rcases lt_or_gt_of_ne hm with hlt|hlt
    · refine ⟨k,j,hk',hj',?_,?_⟩
      · rw [hi,hk,← not_le,level_ratio hik hlt]; exact hh.not_ge
      rw [hi,hj,← not_le,level_ratio hij.symm (hij.symm.trans_lt hlt)]; exact hl.not_ge
    refine ⟨j,k,hj',hk',?_,?_⟩
    · rw [hi,hj,← not_le,upper_ratio hij hlt]; exact hl.not_ge
    rw [hi,hk,← not_le,upper_ratio hik.symm (hlt.trans_eq hik)]; exact hh.not_ge
  have hu : A i = A u := by
    by_contra hn
    obtain ⟨r,_,hr,_,ht,_⟩ := bound u h.bot hn
    exact ht.not_ge (h.low r u hr)
  have hv : A i = A v := by
    by_contra hn
    obtain ⟨_,s,_,hs,_,ht⟩ := bound v h.top hn
    exact ht.not_ge (h.high s v hs)
  have hx : ∃ t, A i ≠ A t ∧ det d (A i) ≠ det d (A t) := by
    by_contra! hn
    have hx (t) : det d (A t) = det d (A i) := by
      by_cases ht : A i=A t
      · rw [ht]
      exact (hn t ht).symm
    exact g.wide d hd _ hx hx
  obtain ⟨t,hit,ht⟩ := hx
  have hit' : det d (D i t) ≠ 0 := by rw [g.node i t hit,det_sub]; exact sub_ne_zero.mpr ht.symm
  obtain ⟨r,_,hr,_,hlt,_⟩ := bound t hit' hit
  exact hlt.not_ge ((h.high i t hit').trans (by
    have hsame : D i v = D i u := by
      rw [← huniq hv,← huniq hu]
    rw [hsame]; exact h.low r t hr))


def NoThree (A : Fin m → V) := ∀ d : V, d ≠ 0 → ∀ i j k,
  i ≠ j → i ≠ k → det d (A i) = det d (A j) → det d (A i) = det d (A k) → j=k

theorem matched_no_three (g : Deck A A D) (ha : Function.Injective A) : NoThree A := by
  intro d hd i j k hij hik h₁ h₂
  by_contra hjk
  have h₃ := h₁.symm.trans h₂
  have hxy := in_line hd h₁ (ha.ne hij)
  have hxz := in_line hd h₂ (ha.ne hik)
  have hyz := in_line hd h₃ (ha.ne hjk)
  rcases lt_or_gt_of_ne hxy with h|h
  · rcases lt_or_gt_of_ne hyz with h'|h'
    · exact interior g ha hd h₁.symm h₃ h h'
    rcases lt_or_gt_of_ne hxz with hh|hh
    · exact interior g ha hd h₂.symm h₃.symm hh h'
    exact interior g ha hd h₂ h₁ hh h
  rcases lt_or_gt_of_ne hxz with h'|h'
  · exact interior g ha hd h₁ h₂ h h'
  rcases lt_or_gt_of_ne hyz with hh|hh
  · exact interior g ha hd h₃.symm h₂.symm hh h'
  exact interior g ha hd h₃ h₁.symm hh h

theorem matched_clean (g : Deck A A D) (ha : Function.Injective A) : Clean D := by
  intro i j k hjk hh
  let d := D i j
  have hd : d ≠ 0 := g.nz i j
  have hc : incidence d D := ⟨i,j,det_self _⟩
  have ht (u : Fin m) : 1 < count d (D u) := by
    rw [g.rows d hd u i]
    exact count_repeat hjk (det_self _) hh
  have he (u : Fin m) : det d (D u u) = 0 ∧ ∃ v, u ≠ v ∧ det d (A u) = det d (A v) := by
    obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp (ht u)
    have h₁ := g.movement hd (mem_filter.mp hv).2
    have h₂ := g.movement hd (mem_filter.mp hw).2
    by_cases huv : u=v
    · subst v; exact ⟨(mem_filter.mp hv).2,w,hvw,h₂⟩
    have huw : u=w := by_contra fun hn =>
      hvw (matched_no_three g ha d hd u v w huv hn h₁ h₂)
    subst w
    exact ⟨(mem_filter.mp hw).2,v,huv,h₁⟩
  have hn (x y) (hxy : det d (D x y) ≠ 0) : D x y = A y-A x :=
    g.node _ _ (ha.ne (by rintro rfl; exact hxy (he x).1))
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun i => det d (A i)) ⟨i,mem_univ _⟩
  obtain ⟨v,huv,hv⟩ := (he u).2
  exact ha.ne huv (g.lowest hd hc hn (fun k => hu k (mem_univ _)) hv)

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Jet ===
section
/-! Unified first differences on paired slots. In a matched residue
configuration these are tangent derivatives. In a disjoint configuration
they are finite differences between the two points in each slot. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}

structure Form where
  dir : V
  offset : ℚ

def val (F : Form) (x : V) := det F.dir x + F.offset
def line (x d : V) : Form := ⟨d,-det d x⟩
def scalar (b : ℚ) : Form := ⟨0,b⟩
def along (d : V) : Form := ⟨(d.2,-d.1),0⟩

theorem val_line (x d y : V) : val (line x d) y = det d (y-x) := by
  simp [val,line,sub_eq_add_neg]
theorem val_along (d x : V) : val (along d) x = dot d x := by
  simp [val,along,det,dot]; ring
theorem val_scalar (b : ℚ) (x : V) : val (scalar b) x = b := by simp [val,scalar]
theorem val_add (F : Form) (x y : V) (t : ℚ) :
    val F (x+t • y) = val F x + t * det F.dir y := by simp [val]; ring

def out (t : List Form) (x : V) := (t.map fun F => val F x).prod

def shift (x y u : V) : List Form → ℚ
  | [] => 0
  | F::t => det F.dir u * out t y + val F x * shift x y u t

variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

@[simp] theorem out_nil (x : V) : out [] x = 1 := by simp [out]
@[simp] theorem out_cons (F : Form) (t : List Form) (x : V) :
    out (F::t) x = val F x * out t x := by simp [out]

theorem out_append (s t : List Form) (x : V) :
    out (s++t) x = out s x * out t x := by simp [out]

theorem shift_append (s t : List Form) (x y u : V) :
    shift x y u (s++t) = shift x y u s * out t y + out s x * shift x y u t := by
  induction s with
  | nil => simp [shift]
  | cons F s ih =>
    rw [List.cons_append,shift,shift,ih,out_append,out_cons]
    ring

theorem shift_gap (he : y = x + a • u) (s : List Form) :
    out s y = out s x + a * shift x y u s := by
  induction s with
  | nil => simp [shift]
  | cons F s ih =>
    have hv : val F y = val F x + a * det F.dir u := by rw [he,val_add]
    rw [out_cons,out_cons,hv,shift,ih]
    ring

def Vanish (x y u : V) (t : List Form) :=
  out t x=0 ∧ out t y=0 ∧ shift x y u t=0

theorem Vanish.insert (h : Vanish x y u t) (F : Form) :
    Vanish x y u (F::t) := by
  simp [Vanish,shift,h.1,h.2.1,h.2.2]

theorem Vanish.append (h : Vanish x y u s) (t : List Form) :
    Vanish x y u (s++t) := by
  simp [Vanish,out_append,shift_append,h.1,h.2.1,h.2.2]

theorem vanishes (hF : val F x=0) (hF' : val F y=0) (hd : det F.dir u=0) (hf : F ∈ s) :
    Vanish x y u s := by
  induction s with
  | nil => simp at hf
  | cons G s ih =>
    rcases List.mem_cons.mp hf with rfl|hf
    · simp [Vanish,shift,hF,hF',hd]
    exact (ih hf).insert G

theorem out_ne (h : ∀ F ∈ s, val F x ≠ 0) : out s x ≠ 0 := by
  induction s with
  | nil => simp
  | cons F s ih =>
    rw [out_cons]
    exact mul_ne_zero (h _ (by simp)) (ih fun G hg => h _ (by simp [hg]))

def Jet (A B U : Fin m → V) :=
  ∀ s : List Form, s.length < m → ∑ i, shift (A i) (B i) (U i) s = 0

theorem Jet.values (h : Jet A B U) (gap : ∀ i, B i=A i+a • U i)
    (ht : t.length < m) : ∑ i, out t (A i) = ∑ i, out t (B i) := by
  have he (i) := shift_gap (gap i) t
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,h t ht,mul_zero,add_zero]

theorem Jet.linear (h : Jet A B U) (hm : 1 < m) (d : V) :
    ∑ i, det d (U i) = 0 := by
  simpa [shift,line] using h [line 0 d] (by simpa using hm)

theorem det_sum {ι : Type} (s : Finset ι) (f : ι → V) (d : V) :
    det d (∑ i ∈ s, f i) = ∑ i ∈ s, det d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,det_add,ih]

theorem Jet.sum_eq (h : Jet A B U) (hm : 1 < m) (gap : ∀ i, B i=A i+a • U i) :
    ∑ i, A i = ∑ i, B i := by
  have hz : ∑ i, U i = 0 := by
    apply basis_zero (x := (1,0)) (y := (0,1)) (by simp [det])
    · rw [det_sum,h.linear hm]
    rw [det_sum,h.linear hm]
  simp_rw [gap,Finset.sum_add_distrib,← Finset.smul_sum,hz,smul_zero,add_zero]

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Separated ===
section
/-! In the disjoint case a repeated direction gives fewer than m
levels in the perpendicular projection. The first moment restricted
to an extreme level then determines the unique point on that level. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

def levels (A : Fin m → V) (d : V) := univ.image (fun i => det d (A i))

def window (d : V) (H : Finset ℚ) : List Form := H.toList.map (fun k => ⟨d,-k⟩)

theorem window_eval (d : V) (H : Finset ℚ) (x : V) :
    out (window d H) x = ∏ k ∈ H, (det d x-k) := by
  rw [out,window,List.map_map,Finset.prod_map_toList]
  simp [val,Function.comp_def,sub_eq_add_neg]

theorem window_one (hA : ∀ i, det d (A i) = c → A i=x) :
    ∀ i, out (along d::window d ((levels A d).erase c)) (A i) =
      dot d x * out (window d ((levels A d).erase c)) (A i) := by
  intro i
  rw [out_cons,val_along]
  by_cases hc : det d (A i) = c
  · rw [hA i hc]
  rw [window_eval,prod_eq_zero (mem_erase.mpr ⟨hc,show det d (A i) ∈ levels A d from mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    (sub_self _),mul_zero,mul_zero]

theorem window_ne (hc : c ∈ levels A d) :
    ∑ i, out (window d ((levels A d).erase c)) (A i) ≠ 0 := by
  let t := univ.filter (fun i => det d (A i)=c)
  let W := window d ((levels A d).erase c)
  obtain ⟨i,_,hi⟩ := mem_image.mp hc
  have he : ∑ j, out W (A j) = ∑ j ∈ t, out W (A j) := by
    symm
    refine sum_subset (filter_subset _ _) fun j hj hn => ?_
    have he : det d (A j) ≠ c := fun e => hn (mem_filter.mpr ⟨hj,e⟩)
    rw [show W = _ from rfl,window_eval,
      prod_eq_zero (mem_erase.mpr ⟨he,show det d (A j) ∈ levels A d from mem_image.mpr ⟨j,hj,rfl⟩⟩) (sub_self _)]
  have hh : 0 < t.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [he,sum_congr rfl (g := fun _ => ∏ k ∈ (levels A d).erase c, (c-k))
    (fun j hj => by rw [show W = _ from rfl,window_eval,(mem_filter.mp hj).2]),sum_const,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') (prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (mem_erase.mp hk).1.symm)

namespace Deck
variable (g : Deck A B D)
include g

theorem fibers (hd : d ≠ 0) (hc : incidence d D) :
    levels A d = levels B d := by
  obtain ⟨i,j,hij⟩ := hc
  have he := count_pos hij
  ext b
  constructor
  · intro hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    rw [g.rows d hd i k] at he
    obtain ⟨z,hz⟩ := count_exists he
    exact mem_image.mpr ⟨z,mem_univ _,(g.movement hd hz).symm⟩
  intro hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  rw [g.cols d hd i k] at he
  obtain ⟨z,hz⟩ := count_exists he
  exact mem_image.mpr ⟨z,mem_univ _,g.movement hd hz⟩

theorem separated_clean (hs : Separate A B) (hj : Jet A B U)
    (gap : ∀ i, B i=A i+a • U i) : Clean D := by
  intro i j k hjk hh
  let d := D i j
  have hd : d ≠ 0 := g.nz i j
  have hc : incidence d D := ⟨i,j,det_self _⟩
  have hd' := g.fibers hd hc
  have hn : (levels B d).card < m := by
    have hi : ¬Set.InjOn (fun z => det d (B z)) (↑(univ : Finset (Fin m)) : Set (Fin m)) := by
      intro hi
      exact hjk (hi (mem_univ _) (mem_univ _)
        ((g.movement hd (i:=i) (j:=j) (det_self _)).symm.trans (g.movement hd hh)))
    have hh := card_image_le (s := (univ : Finset (Fin m))) (f := fun z => det d (B z))
    exact (hh.lt_of_ne (fun he => hi (card_image_iff.mp he))).trans_eq (by simp)
  obtain ⟨r,_,hr⟩ := exists_min_image univ (fun i => det d (A i)) ⟨i,mem_univ _⟩
  let c := det d (A r)
  have hA : c ∈ levels A d := mem_image.mpr ⟨r,mem_univ _,rfl⟩
  have hB : c ∈ levels B d := hd' ▸ hA
  obtain ⟨s,_,hs'⟩ := mem_image.mp hB
  have hlow (z) : c ≤ det d (B z) := by
    have hz : det d (B z) ∈ levels A d := hd'.symm ▸ mem_image.mpr ⟨z,mem_univ _,rfl⟩
    obtain ⟨l,_,hl⟩ := mem_image.mp hz
    rw [← hl]; exact hr _ (mem_univ _)
  have h₁ (t) (ht : det d (A t) = c) : A t = A r :=
    (g.lowest hd hc (fun u v _ => g.node _ _ (hs u v)) hlow ht.symm).symm
  have h₂ (t) (ht : det d (B t) = c) : B t = B s :=
    (g.swap.lowest hd ⟨j,i,by simp [rev,d]⟩
      (fun u v _ => g.swap.node _ _ (hs v u).symm)
      (fun z => hs'.trans_le (hr z (mem_univ _))) (hs'.trans ht.symm)).symm
  let H := window d ((levels A d).erase c)
  have hlen : H.length+1 < m := by
    unfold H window
    rw [List.length_map,length_toList,card_erase_add_one hA,hd']
    exact hn
  have h₁' := window_one h₁
  have h₂' := window_one h₂
  rw [← hd'] at h₂'
  have ht := hj.values gap (t := along d::H) (by rwa [List.length_cons])
  have hu := hj.values gap (t := H) (by omega)
  have hne := window_ne hA
  unfold H at ht hu
  simp_rw [h₁',h₂',← mul_sum] at ht
  rw [hu] at ht hne
  exact hs _ _ (axes hd hs'.symm (mul_right_cancel₀ hne ht))

end Deck
end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Config ===
section
/-! Secant or tangent lines in general position. A slot consists of
a plus point, a minus point and their first nonzero difference. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

structure Config (A B : Fin m → V) (D : Fin m → Fin m → V) (a : ℚ) : Prop
    extends Deck A B D where
  clean : Clean D
  gap : ∀ i, B i = A i + a • D i i
  off : ∀ i j, i ≠ j → A i ≠ B j
  moments : Jet A B (fun i => D i i)

def axis (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) := line (A i) (D i j)

def pairLines (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) :=
  [axis A D i i,axis A D j j]

def crossLines (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) :=
  [axis A D i j,axis A D j i]

def faceLines (A : Fin m → V) (D : Fin m → Fin m → V) (s : Finset (Fin m)) :=
  s.toList.map fun i => axis A D i i

namespace Config
variable (g : Config A B D a)
include g

theorem col (i j k : Fin m) (hjk : j ≠ k) : det (D j i) (D k i) ≠ 0 := by
  simpa [rev] using g.clean_swap g.clean i j k hjk

theorem left_injective : Function.Injective A := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk,hk'⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    have hm := g.size
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ \ ({i,j} : Finset (Fin m))).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have := card_insert_le i ({j} : Finset (Fin m))
      rw [card_singleton] at this
      omega)
    exact ⟨k,fun e => (mem_sdiff.mp hk).2 (by simp [e]),fun e => (mem_sdiff.mp hk).2 (by simp [e])⟩
  apply g.col k i j hn
  rw [g.node i k (g.off i k hk),g.node j k (g.off j k hk'),he,det_self]

theorem edge (i j : Fin m) : det (D i j) (B j-A i) = 0 := by
  by_cases h : A i=B j
  · rw [h,sub_self,det_zero]
  rw [g.node i j h,det_self]

theorem collinear_iff (i j : Fin m) (h : i ≠ j) (d : V) :
    det d (D i j) = 0 ↔ det d (B j-A i)=0 := by rw [g.node i j (g.off i j h)]

theorem axis_left (i j k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
    val (axis A D i j) (A k) ≠ 0 := by
  rw [axis,val_line]
  intro hv
  apply g.col j i k hki.symm
  have he := g.edge i j
  rw [g.node k j (g.off _ _ hkj),det_sub]
  rw [det_sub] at hv he
  exact sub_eq_zero.mpr ((sub_eq_zero.mp he).trans (sub_eq_zero.mp hv).symm)

theorem axis_right (i j k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
    val (axis A D i j) (B k) ≠ 0 := by
  rw [axis,val_line]
  exact (g.collinear_iff i k hki.symm (D i j)).not.mp (g.clean _ _ _ hkj.symm)

theorem axis_vanish (i : Fin m) : Vanish (A i) (B i) (D i i) [axis A D i i] := by
  exact vanishes (F := axis A D i i) (by simp [axis,val_line]) (by rw [axis,val_line,g.edge])
    (by simp [axis,line]) (by simp)

theorem face_ne (s : Finset (Fin m)) (hi : i ∉ s) :
    out (faceLines A D s) (A i) ≠ 0 ∧ out (faceLines A D s) (B i) ≠ 0 := by
  constructor
  · apply out_ne
    intro F hF
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hF
    exact g.axis_left j j i (by rintro rfl; exact hi (mem_toList.mp hj)) (by rintro rfl; exact hi (mem_toList.mp hj))
  apply out_ne
  intro F hF
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hF
  exact g.axis_right j j i (by rintro rfl; exact hi (mem_toList.mp hj)) (by rintro rfl; exact hi (mem_toList.mp hj))

theorem face_vanish (s : Finset (Fin m)) (hi : i ∈ s) :
    Vanish (A i) (B i) (D i i) (faceLines A D s) := by
  apply vanishes (F := axis A D i i)
  · simp [axis,val_line]
  · rw [axis,val_line,g.edge]
  · simp [axis,line]
  exact List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩

end Config

theorem vanish_pair (F G : Form) (gap : y=x+a • u)
    (hx : val F x=0) (hy : val G y=0) :
    Vanish x y u [F,G] ∧ Vanish x y u [G,F] := by
  have hf : val F y = a * det F.dir u := by rw [gap,val_add,hx,zero_add]
  have hg : val G x = -(a * det G.dir u) := by rw [gap,val_add] at hy; exact eq_neg_of_add_eq_zero_left hy
  constructor <;> simp [Vanish,shift,hx,hy,hf,hg]
  ring

namespace Config
variable (g : Config A B D a)
include g

theorem bases (i j : Fin m) :
    Vanish (A i) (B i) (D i i) (pairLines A D i j) ∧
    Vanish (A j) (B j) (D j j) (pairLines A D i j) ∧
    Vanish (A i) (B i) (D i i) (crossLines A D i j) ∧
    Vanish (A j) (B j) (D j j) (crossLines A D i j) :=
  ⟨(g.axis_vanish i).append [axis A D j j],(g.axis_vanish j).insert _,
    (vanish_pair (axis A D i j) (axis A D j i) (g.gap i)
      (by simp [axis,val_line]) (by rw [axis,val_line,g.edge])).1,
    (vanish_pair (axis A D j i) (axis A D i j) (g.gap j)
      (by simp [axis,val_line]) (by rw [axis,val_line,g.edge])).2⟩

theorem bases_nonzero (i j k : Fin m) (hi : k ≠ i) (hj : k ≠ j) :
    out (pairLines A D i j) (A k) ≠ 0 ∧ out (crossLines A D i j) (A k) ≠ 0 := by
  simp only [pairLines,crossLines,out_cons,out_nil,mul_one]
  exact ⟨mul_ne_zero (g.axis_left i i k hi hi) (g.axis_left j j k hj hj),
    mul_ne_zero (g.axis_left i j k hi hj) (g.axis_left j i k hj hi)⟩

end Config

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Conic ===
section
/-! A conic through the paired slots. Two slots supply four incidence
conditions. One more point fixes the pencil. Products of the other
slot lines isolate its derivative, and then both conditions at every
remaining slot by affine tests. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}

structure Pencil where
  F : Form
  G : Form
  H : Form
  J : Form
  q : ℚ

namespace Pencil
variable (P : Pencil)

def eval (x : V) := out [P.F,P.G] x - P.q * out [P.H,P.J] x
def dif (x y u : V) := shift x y u [P.F,P.G] - P.q * shift x y u [P.H,P.J]
def on (x y u : V) := P.eval x = 0 ∧ P.dif x y u = 0

theorem via (hf : Vanish x y u [P.F,P.G]) (hg : Vanish x y u [P.H,P.J]) :
    P.on x y u := by simp [on,eval,dif,hf.1,hg.1,hf.2.2,hg.2.2]

theorem trial (h : Jet A B U) (ht : 2+t.length < m)
    (ho : ∀ j, j ≠ i → P.on (A j) (B j) (U j) ∨ Vanish (A j) (B j) (U j) t) :
    P.dif (A i) (B i) (U i)*out t (B i) + P.eval (A i)*shift (A i) (B i) (U i) t = 0 := by
  have he (s : List Form) (hs : s.length=2) :
      ∑ j, (shift (A j) (B j) (U j) s * out t (B j) +
        out s (A j)*shift (A j) (B j) (U j) t) = 0 := by
    simpa only [shift_append] using h (s++t) (by rw [List.length_append,hs];exact ht)
  have hh : ∑ j, (P.dif (A j) (B j) (U j)*out t (B j) +
      P.eval (A j)*shift (A j) (B j) (U j) t) = 0 := by
    have he' := congrArg (fun a => a - P.q * ∑ j, (shift (A j) (B j) (U j) [P.H,P.J] *
      out t (B j) + out [P.H,P.J] (A j)*shift (A j) (B j) (U j) t)) (he [P.F,P.G] rfl)
    change _ = 0 - P.q * _ at he'
    conv_rhs at he' => rw [he _ rfl,mul_zero,sub_zero]
    rw [mul_sum,← sum_sub_distrib] at he'
    rw [← he']
    exact sum_congr rfl fun j _ => by unfold dif eval;ring
  rw [sum_eq_single_of_mem i (mem_univ i)] at hh
  · exact hh
  intro j _ hji
  rcases ho j hji with h'|h'
  · rw [h'.1,h'.2,zero_mul,zero_mul,zero_add]
  rw [h'.2.2,h'.2.1,mul_zero,mul_zero,zero_add]

theorem derive (h : Jet A B U) (ht : 2+t.length < m)
    (ho : ∀ j, j ≠ i → P.on (A j) (B j) (U j) ∨ Vanish (A j) (B j) (U j) t)
    (hn : out t (B i) ≠ 0) (he : P.eval (A i) = 0) :
    P.on (A i) (B i) (U i) := by
  have hh := P.trial h ht ho
  rw [he,zero_mul,add_zero] at hh
  exact ⟨he,(mul_eq_zero.mp hh).resolve_right hn⟩

theorem determine (h : Jet A B U) (ht : 3+t.length < m)
    (ho : ∀ j, j ≠ i → P.on (A j) (B j) (U j) ∨ Vanish (A j) (B j) (U j) t)
    (hn : out t (B i) ≠ 0) (hn' : out t (A i) ≠ 0) (hu : U i ≠ 0) :
    P.on (A i) (B i) (U i) := by
  let L := line (B i) ((U i).2,-(U i).1)
  have he : val L (B i) = 0 := by simp [L,val_line]
  have hd : det L.dir (U i) ≠ 0 := by
    have hv : det L.dir (U i) = dot (U i) (U i) := by simp [det,dot,L,line];ring
    rw [hv];exact (dot_pos hu).ne'
  have hh := P.trial h (t := t++[L]) (by simp;omega) (i := i) (fun j hj =>
    (ho j hj).imp_right (fun hv => hv.append _))
  simp only [out_append,shift_append,out_cons,he,shift,out_nil,mul_zero, add_zero,mul_one,zero_add] at hh
  exact P.derive h (by omega) ho hn ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero hn' hd))

end Pencil

def design (A : Fin m → V) (D : Fin m → Fin m → V) (i j : Fin m) (q : ℚ) : Pencil :=
  ⟨axis A D i i,axis A D j j,axis A D i j,axis A D j i,q⟩


theorem third (hm : 4 ≤ m) (i j : Fin m) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ \ ({i,j} : Finset (Fin m))).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_insert_le i ({j} : Finset (Fin m))
    rw [card_singleton] at this
    omega)
  refine ⟨k,?_⟩
  simpa using hk

namespace Config
variable (g : Config A B D a)
include g

theorem conic (hij : i ≠ j) : ∃ q : ℚ, q ≠ 0 ∧
    ∀ k, (design A D i j q).on (A k) (B k) (D k k) := by
  obtain ⟨k,hki,hkj⟩ := third g.size i j
  let q := out (pairLines A D i j) (A k) / out (crossLines A D i j) (A k)
  let P := design A D i j q
  obtain ⟨hn,hv⟩ := g.bases_nonzero _ _ _ hki hkj
  obtain ⟨hi,hj,hi',hj'⟩ := g.bases i j
  have ha := P.via hi hi'
  have hb := P.via hj hj'
  let t := ({k,i,j} : Finset (Fin m))
  have ht : t.card = 3 := by simp [t,hki,hkj,hij]
  have hk : P.on (A k) (B k) (D k k) := by
    apply P.derive g.moments (t := faceLines A D (univ \ t))
    · rw [faceLines,List.length_map,length_toList,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin,ht]; have := g.size;omega
    · intro b h₁
      by_cases h₂ : b=i
      · subst b;exact .inl ha
      by_cases h₃ : b=j
      · subst b;exact .inl hb
      exact .inr (g.face_vanish _ (by simp [t,h₁,h₂,h₃]))
    · exact (g.face_ne _ (by simp [t])).2
    change out _ _ - q * out _ _ = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
  refine ⟨q,div_ne_zero hn hv,fun b => ?_⟩
  have he (u : Fin m) (hu : u ∈ t) : P.on (A u) (B u) (D u u) := by
    simp only [t,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact hk
    · exact ha
    exact hb
  by_cases hu : b ∈ t
  · exact he _ hu
  let s := univ \ insert b t
  have he' := g.face_ne s (i:=b) (by simp [s])
  apply P.determine g.moments _ _ he'.2 he'.1 (g.nz b b)
  · rw [faceLines,List.length_map,length_toList,show s = _ from rfl,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem hu,ht]
    have := g.size;omega
  intro u hn
  by_cases hc : u ∈ t
  · exact .inl (he _ hc)
  exact .inr (g.face_vanish _ (by simp [s,hc,hn]))
end Config

end StanleyM3.Disjoint.Plot
end

end
