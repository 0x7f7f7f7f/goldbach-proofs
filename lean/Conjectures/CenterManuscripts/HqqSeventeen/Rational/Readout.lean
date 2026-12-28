import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Lucas
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Layout1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Layout2

-- Rational.Integer.Scale
section

/-!
A version of the second progression in Sun--Xie 2612.00568v1,
Proposition 5.1 with a single common period and no valuation variables.

Each affine parent Rᵢ(s) = 1+aᵢ(s-1) has prescribed positive content Bᵢ.
Lock Rᵢ(s) ≡ Bᵢ modulo Bᵢ², so the quotient is a unit at the primes of
Bᵢ. A nonzero Z with ∏ Bᵢ dividing D(Z) exists by a finite pigeonhole.
Lock the primes of Z outside the contents at residue 1. Every quotient
is then coprime to Z, and Bezout reduces all tests at content primes to
the supplied cross tests on Bᵢ. The moving quotient primes are handled
by the simultaneous affine sieve.
-/

namespace Hqq17.Scale

open Finset Lucas

theorem prime_test {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  have hk := Int.natCast_dvd_natCast.mpr hd
  exact h p hp (hk.trans (Int.gcd_dvd_left _ _)) (hk.trans (Int.gcd_dvd_right _ _))

theorem no_prime {x y : ℤ} (h : IsCoprime x y) {p : ℕ} (hp : p.Prime)
    (hx : (p:ℤ) ∣ x) (hy : (p:ℤ) ∣ y) : False := by
  obtain ⟨u,v,huv⟩ := h
  have h₁ : (p:ℤ) ∣ 1 :=
    huv ▸ dvd_add (dvd_mul_of_dvd_right hx u) (dvd_mul_of_dvd_right hy v)
  exact hp.not_dvd_one (by exact_mod_cast h₁)

theorem remove_primes (M Z : ℤ) (hz : Z ≠ 0) :
    ∃ W : ℤ, 0 < W ∧ IsCoprime M W ∧
      ∀ x : ℤ, IsCoprime x M → IsCoprime x W → IsCoprime x Z := by
  let S := Z.natAbs.primeFactors.filter (fun p : ℕ => ¬(p:ℤ) ∣ M)
  refine ⟨∏ p ∈ S, (p:ℤ),?_,?_,?_⟩
  · apply prod_pos
    intro p h
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos
  · apply IsCoprime.prod_right
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    apply prime_test
    intro q hq hm hqp
    have he := (Nat.prime_dvd_prime_iff_eq hq
      (Nat.prime_of_mem_primeFactors h₁)).mp (Int.natCast_dvd_natCast.mp hqp)
    exact h₂ (he ▸ hm)
  · intro x h₁ h₂
    apply prime_test
    intro p hp hx hpz
    obtain ⟨u,hu⟩ := hpz
    have hmem : p ∈ S := mem_filter.mpr ⟨hp.mem_primeFactors
      ⟨u.natAbs,by rw [hu,Int.natAbs_mul,Int.natAbs_natCast]⟩ (by omega),
      no_prime h₁ hp hx⟩
    exact no_prime h₂ hp hx (dvd_prod_of_mem _ hmem)

theorem period (A M : ℤ) (hm : M ≠ 0) : ∃ z : ℤ, z ≠ 0 ∧ M ∣ D A z := by
  let _ : NeZero M.natAbs := ⟨by omega⟩
  let f (i : ℕ) := ((T A i : ZMod M.natAbs),(D A i : ZMod M.natAbs))
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ht : T A i ≡ T A j [ZMOD M.natAbs] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h)
  have hd : D A i ≡ D A j [ZMOD M.natAbs] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h)
  refine ⟨(i:ℤ) + -(j:ℤ),by omega,?_⟩
  apply dvd_trans Int.dvd_natAbs_self
  rw [D_add,T_neg,D_neg]
  have he := (ht.mul_right (-D A j)).add (hd.mul_right (T A j))
  rw [show T A j * -D A j + D A j*T A j = 0 by ring] at he
  exact Int.modEq_zero_iff_dvd.mp he

theorem strip_period {A Z B x y : ℤ}
    (hb : B ∣ D A Z) (hc : IsCoprime B (D A x)) (hy : IsCoprime y Z) :
    IsCoprime B (D A (x*y)) := by
  apply prime_test
  intro p hp h₁ h₂
  apply no_prime hc hp h₁
  obtain ⟨u,v,huv⟩ := hy
  have hn : (p:ℤ) ∣ D A (x*y*u+Z*(x*v)) := by
    rw [D_add]
    exact dvd_add (dvd_mul_of_dvd_right ((h₁.trans hb).trans (D_multiple _ _ _)) _)
      (dvd_mul_of_dvd_left (h₂.trans (D_multiple _ _ _)) _)
  rwa [show x*y*u+Z*(x*v) = x by linear_combination x*huv] at hn

def parent (a s : ℤ) := 1+a*(s-1)

theorem unit_of_lock {x L : ℤ} (h : x ≡ 1 [ZMOD L]) : IsCoprime x L := by
  obtain ⟨k,hk⟩ := h.dvd
  exact ⟨1,k,by linear_combination -hk⟩

theorem parent_lock {s L : ℤ} (h : s ≡ 1 [ZMOD L]) (a : ℤ) :
    parent a s ≡ 1 [ZMOD L] := by
  rw [parent,Int.modEq_comm,Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right h.symm.dvd _

theorem parent_pair {s L a b : ℤ} (h : s ≡ 1 [ZMOD L]) (hd : a-b ∣ L) :
    IsCoprime (parent a s) (parent b s) := by
  apply prime_test
  intro p hp ha hb
  have he : a-b = a*parent b s-b*parent a s := by unfold parent; ring
  have hd' : (p:ℤ) ∣ a-b := he ▸ dvd_sub (dvd_mul_of_dvd_right hb a) (dvd_mul_of_dvd_right ha b)
  exact no_prime (unit_of_lock (parent_lock h a)) hp ha (hd'.trans hd)

theorem quotient_unit {r B q : ℤ} (hb : B ≠ 0) (hq : r = B*q)
    (hl : r ≡ B [ZMOD B^2]) : IsCoprime q B := by
  apply unit_of_lock
  rw [Int.modEq_iff_dvd]
  have hh := hl.dvd
  rw [hq,show B-B*q=B*(1-q) by ring,sq,mul_dvd_mul_iff_left hb] at hh
  exact hh

variable {ι : Type} [Fintype ι]

theorem seed (a B : ι → ℤ) {Q : ℤ} (hc : Pairwise (fun i j => IsCoprime (B i) (B j)))
    (hu : ∀ i, IsCoprime (B i) Q) (ha : ∀ i, a i ∣ Q) :
    ∃ s : ℤ, s ≡ 1 [ZMOD Q] ∧ ∀ i, parent (a i) s ≡ B i [ZMOD B i^2] := by
  have he (i) : IsCoprime (B i^2) (a i*Q) :=
    (((hu i).of_isCoprime_of_dvd_right (ha i)).mul_right (hu i)).pow_left
  choose u h using fun i => Lifting.linear_class (he i) (B i-1)
  obtain ⟨k,hk⟩ := simultaneous_mod (fun i => B i^2) u
    (fun _ _ h' => (hc h').pow_left.pow_right)
  refine ⟨1+Q*k,Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩,fun i => ?_⟩
  rw [Int.modEq_comm,Int.modEq_iff_dvd,
    show parent (a i) (1+Q*k)-B i = a i*Q*k-(B i-1) by unfold parent;ring]
  exact (h i k).mpr (hk i)

abbrev Pairs (ι : Type) := {p : ι × ι // p.1 ≠ p.2}

theorem progression (a B : ι → ℤ) {Q : ℤ} (hq : 0 < Q)
    (ha : ∀ i, a i ∣ Q) (hd : ∀ i j, i ≠ j → a i-a j ∣ Q)
    (hb : ∀ i, 0 < B i) (hu : ∀ i, IsCoprime (B i) Q)
    (hc : Pairwise (fun i j => IsCoprime (B i) (B j))) :
    ∃ (s P : ℤ) (u v : ι → ℤ), 0 < P ∧ (∀ i, u i ≠ 0) ∧
    ∀ t : ℕ,
      let x := s+P*t
      x ≡ 1 [ZMOD Q] ∧
      ∀ i,
        let y := u i*t+v i
        parent (a i) x = B i*y ∧ IsCoprime y Q ∧
        IsCoprime y (∏ j, B j) ∧ IsCoprime y (u i) := by
  obtain ⟨s,hs,hs'⟩ := seed a B hc hu ha
  let P := Q*∏ j, B j^2
  have hp : 0 < P := mul_pos hq (prod_pos fun j _ => pow_pos (hb j) _)
  have hp' (i : ι) : B i^2 ∣ P :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => B j^2) (mem_univ i)) _
  have h₁ (i) : B i ∣ a i*P :=
    dvd_mul_of_dvd_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hp' i)) _
  have h₂ (i) : B i ∣ parent (a i) s := by
    have hv := (dvd_pow_self (B i) (by decide : 2 ≠ 0)).trans (hs' i).dvd
    exact (dvd_sub_right (dvd_refl (B i))).mp hv
  choose u hu' using h₁
  choose v hv' using h₂
  have hn (i : ι) : u i ≠ 0 := by
    have hn' : a i ≠ 0 := by
      intro h
      have h' := ha i
      rw [h,zero_dvd_iff] at h'
      exact hq.ne' h'
    exact right_ne_zero_of_mul ((hu' i) ▸ mul_ne_zero hn' hp.ne')
  refine ⟨s,P,u,v,hp,hn,fun t => ?_⟩
  let x := s+P*t
  have hq' : x ≡ 1 [ZMOD Q] := by
    have hz : Q ∣ P*t := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simpa only [add_zero] using hs.add hz.modEq_zero_int
  let y (i : ι) := u i*t + v i
  have he (i : ι) : parent (a i) x = B i*y i := by
    have h := hv' i
    unfold parent at h ⊢
    unfold x y
    linear_combination (t:ℤ)*hu' i + h
  have hdiv (i : ι) : y i ∣ parent (a i) x := ⟨B i,(he i).trans (mul_comm _ _)⟩
  refine ⟨hq',fun i => ?_⟩
  have hq'' : IsCoprime (y i) Q :=
    (unit_of_lock (parent_lock hq' (a i))).of_isCoprime_of_dvd_left (hdiv i)
  have hc' (j : ι) : IsCoprime (y i) (B j) := by
    by_cases hij : i = j
    · subst j
      apply quotient_unit (hb i).ne' (he i)
      refine Int.ModEq.trans ?_ (hs' i)
      rw [Int.modEq_comm,Int.modEq_iff_dvd,
        show parent (a i) x-parent (a i) s = a i*P*t by unfold x parent;ring]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp' i) _) _
    · exact ((parent_pair hq' (hd i j hij)).of_isCoprime_of_dvd_left
        (hdiv i)).of_isCoprime_of_dvd_right ⟨y j,he j⟩
  have hp'' : IsCoprime (y i) P :=
    hq''.mul_right (IsCoprime.prod_right fun j _ => (hc' j).pow_right)
  have hu'' := (hq''.of_isCoprime_of_dvd_right (ha i)).mul_right hp''
  rw [hu' i] at hu''
  exact ⟨he i,hq'',IsCoprime.prod_right fun j _ => hc' j,hu''.of_mul_right_right⟩

/-- All cross congruence conditions at once. Taking m to be a large
power of two covers both the ordinary and pure winding periods. -/
theorem cofinal [DecidableEq ι] {A : ℕ} (hA : 1 < A)
    (a B : ι → ℤ) {L m : ℤ} (hl : 0 < L) (hm : m ∣ L) (hm' : m ≠ 0)
    (ha : ∀ i, a i ∣ L) (hd : ∀ i j, i ≠ j → a i-a j ∣ L)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ Fintype.card (Pairs ι) → (p:ℤ) ∣ L)
    (hb : ∀ i, 0 < B i) (hu : ∀ i, IsCoprime (B i) L)
    (hc : Pairwise (fun i j => IsCoprime (B i) (B j)))
    (hcross : ∀ i j, i ≠ j → IsCoprime (B i) (D A (m*B j)))
    (C : ℤ) :
    ∃ s : ℤ, C ≤ s ∧ s ≡ 1 [ZMOD L] ∧
      (∀ i, B i ∣ parent (a i) s) ∧
      (∀ i, IsCoprime (parent (a i) s) L) ∧
      (∀ i j, i ≠ j → IsCoprime (parent (a i) s) (parent (a j) s)) ∧
      ∀ i j, i ≠ j → IsCoprime (parent (a i) s) (D A (m*parent (a j) s)) := by
  let M := ∏ i, B i
  have hp : 0 < M := prod_pos fun i _ => hb i
  obtain ⟨Z,hz,hZ⟩ := period A M hp.ne'
  obtain ⟨W,hw,hW,hsafe⟩ := remove_primes M Z hz
  let Q := L*W
  have hq : L ∣ Q := dvd_mul_right _ _
  have hB (i) : B i ∣ M := dvd_prod_of_mem B (mem_univ i)
  obtain ⟨s₀,P,u,v,hP,hn,hs⟩ := progression a B (mul_pos hl hw)
    (fun i => (ha i).trans hq) (fun i j h => (hd i j h).trans hq)
    hb (fun i => (hu i).mul_right (hW.of_isCoprime_of_dvd_left (hB i))) hc
  let x (t : ℕ) := s₀+P*t
  let y (i : ι) (t : ℕ) := u i*t+v i
  let d (i : ι) := m*B i*u i
  let e (i : ι) := m*B i*v i
  have he (i : ι) (t : ℕ) : d i*t+e i = m*parent (a i) (x t) := by
    rw [show parent (a i) (x t) = B i*(u i*t+v i) from ((hs t).2 i).1]
    unfold d e
    ring
  have hsmall' (p : ℕ) (hp' : p.Prime) (hpc : p ≤ Fintype.card (Pairs ι)) :
      ∃ r < p, ∀ i : Pairs ι, ¬((p:ℤ) ∣ u i.val.1*r+v i.val.1) := by
    refine ⟨0,hp'.pos,fun i h => ?_⟩
    exact no_prime ((hs 0).2 i.val.1).2.1 hp' h ((hsmall p hp' hpc).trans hq)
  have hg (t : ℕ) (i j : ι) (h : i ≠ j) :
      IsCoprime (y i t) (u i) ∧ IsCoprime (y i t) (d j*t+e j) := by
    obtain ⟨hi,hiQ,_,hiu⟩ := (hs t).2 i
    have hh := parent_pair ((hs t).1.of_dvd hq) (hd i j h)
    rw [hi] at hh
    rw [he]
    exact ⟨hiu,(hiQ.of_isCoprime_of_dvd_right (hm.trans hq)).mul_right hh.of_mul_left_right⟩
  obtain ⟨t,ht,hy⟩ := Sieve.linear (ι := Pairs ι) hA
    (fun i => u i.val.1) (fun i => v i.val.1) (fun i => d i.val.2) (fun i => e i.val.2)
    (fun i => hn _) (fun i => mul_ne_zero (mul_ne_zero hm' (hb _).ne') (hn _)) hsmall'
    (C-s₀).toNat (fun t _ i => hg t _ _ i.property)
  have hxl := (hs t).1.of_dvd hq
  have hxc : C ≤ x t := by
    unfold x
    have h₁ : C-s₀ ≤ (t:ℤ) := by omega
    have h₂ : 1 ≤ P := hP
    nlinarith [Int.natCast_nonneg t]
  refine ⟨x t,hxc,hxl,fun i => ⟨y i t,((hs t).2 i).1⟩,
    fun i => unit_of_lock (parent_lock hxl (a i)),fun i j h => parent_pair hxl (hd i j h),
    fun i j h => ?_⟩
  have hy' : IsCoprime (y i t) (D A (d j*t+e j)) := hy ⟨(i,j),h⟩
  rw [he] at hy'
  have hz' := hsafe (y j t) ((hs t).2 j).2.2.1 ((hs t).2 j).2.1.of_mul_right_right
  have h₁ := strip_period ((hB i).trans hZ) (hcross i j h) hz'
  rw [mul_assoc m,show B j*y j t = parent (a j) (x t) from ((hs t).2 j).1.symm] at h₁
  rw [show parent (a i) (x t) = B i*y i t from ((hs t).2 i).1]
  exact h₁.mul_left hy'

end Hqq17.Scale

end

-- Rational.Integer.Gauge
section

/-!
First progression of Sun--Xie, Hexagon 2612.00568v1, Proposition 5.1.
Use primitive, pairwise non-proportional affine forms aᵢ g+bᵢ. The
contents Vᵢ are fixed and independent of g. In the direct input
construction one form is g with content V and all other forms are
1+cᵢg with content one. All required ranks are handled uniformly
by period and strip_period from Scale.
-/

namespace Hqq17.Scale

open Finset Lucas

theorem prime_unit {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : ¬(p:ℤ) ∣ z) :
    IsCoprime (p:ℤ) z := by
  apply prime_test
  intro q hq hqp hqz
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hqp)
  exact hz (he ▸ hqz)

theorem prime_of_int {p : ℕ} (hp : p.Prime) {x y : ℤ} (h : (p:ℤ) ∣ x*y) :
    (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y := by
  by_cases hx : (p:ℤ) ∣ x
  · exact .inl hx
  · exact .inr ((prime_unit hp hx).dvd_of_dvd_mul_left h)

variable {ι : Type} [Fintype ι]

theorem local_residue (a b : ι → ℤ) {p : ℕ} (hp : p.Prime)
    (hc : Fintype.card ι < p) {Q : ℤ} (hq : ¬(p:ℤ) ∣ Q)
    (hu : ∀ i, IsCoprime (a i) (b i)) :
    ∃ k : ℕ, ∀ i, ¬(p:ℤ) ∣ a i*(1+Q*k)+b i := by
  classical
  let bad := fun i => (range p).filter fun k : ℕ => (p:ℤ) ∣ a i*(1+Q*k)+b i
  have h (i) : (bad i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have ha : ¬(p:ℤ) ∣ a i := fun hd => no_prime (hu i) hp hd
      ((dvd_add_right (dvd_mul_of_dvd_left hd (1+Q*x))).mp h₁)
    have hh : (p:ℤ) ∣ (x:ℤ)-y := by
      apply ((prime_unit hp ha).mul_right (prime_unit hp hq)).dvd_of_dvd_mul_left
      rw [show a i*Q*((x:ℤ)-y)=(a i*(1+Q*x)+b i)-(a i*(1+Q*y)+b i) by ring]
      exact dvd_sub h₁ h₂
    have he : y ≡ x [MOD p] := Nat.modEq_iff_dvd.mpr hh
    change y % p=x % p at he
    rw [Nat.mod_eq_of_lt (mem_range.mp hy),Nat.mod_eq_of_lt (mem_range.mp hx)] at he
    exact he.symm
  have hbad : (univ.biUnion bad).card ≤ Fintype.card ι :=
    card_biUnion_le.trans (by simpa using sum_le_sum (s := univ) (fun i _ => h i))
  obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card
    ((hbad.trans_lt hc).trans_eq (card_range p).symm)
  exact ⟨k,fun i h' => hn (mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨hk,h'⟩⟩)⟩

/-- At primes of the fixed congruence modulus Q, as at small primes,
the class g = 1 must work. At every other prime choose a fresh residue. -/
theorem initial (a b : ι → ℤ) {Q W : ℤ} (hw : W ≠ 0)
    (hu : ∀ i, IsCoprime (a i) (b i))
    (hs : ∀ p : ℕ, p.Prime → p ≤ Fintype.card ι ∨ (p:ℤ) ∣ Q →
      ∀ i, ¬(p:ℤ) ∣ a i+b i) :
    ∃ g : ℤ, g ≡ 1 [ZMOD Q] ∧ ∀ i, IsCoprime (a i*g+b i) W := by
  classical
  let S := W.natAbs.primeFactors
  have hp (p : S) : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  have he (p : S) : ∃ k : ℕ, ∀ i, ¬(p.val:ℤ) ∣ a i*(1+Q*k)+b i := by
    by_cases h : p.val ≤ Fintype.card ι ∨ (p.val:ℤ) ∣ Q
    · exact ⟨0,fun i => by simpa using hs _ (hp p) h i⟩
    exact local_residue a b (hp p) (lt_of_not_ge (fun hh => h (.inl hh)))
      (fun hh => h (.inr hh)) hu
  choose k hk using he
  obtain ⟨z,hz⟩ := simultaneous_mod (fun p : S => (p.val:ℤ)) (fun p => (k p:ℤ))
    (fun {i j} hij => ((Nat.coprime_primes (hp i) (hp j)).mpr
      (fun h => hij (Subtype.ext h))).isCoprime)
  refine ⟨1+Q*z,Int.modEq_iff_dvd.mpr ⟨-z,by ring⟩,fun i => ?_⟩
  apply prime_test
  intro p hp' hd hW
  have hm : p ∈ S := by
    obtain ⟨t,ht⟩ := hW
    exact hp'.mem_primeFactors ⟨t.natAbs,by rw [ht,Int.natAbs_mul,Int.natAbs_natCast]⟩ (by omega)
  have hh := ((((hz ⟨p,hm⟩).mul_left Q).add_left 1).mul_left (a i)).add_right (b i)
  exact hk ⟨p,hm⟩ i (hh.dvd_iff.mp hd)

/-- A lock divisible by every fixed determinant, with sign chosen
afterward. No primes of the variable gauge are needed to build it. -/
theorem common_multiple {α : Type} [Fintype α] (v : α → ℤ) (h : ∀ i, v i ≠ 0) :
    ∃ L : ℤ, 0 < L ∧ ∀ i, v i ∣ L := by
  let L := ∏ i, |v i|
  exact ⟨L,prod_pos fun i _ => abs_pos.mpr (h i), fun i =>
    (self_dvd_abs (v i)).trans (dvd_prod_of_mem (fun j => |v j|) (mem_univ i))⟩

theorem affine_pair {a b c d W : ℤ} (g : ℤ) (hd : a*d-c*b ∣ W)
    (hx : IsCoprime (a*g+b) W) : IsCoprime (a*g+b) (c*g+d) := by
  apply prime_test
  intro p hp h₁ h₂
  apply no_prime hx hp h₁
  apply dvd_trans _ hd
  rw [show a*d-c*b = a*(c*g+d)-c*(a*g+b) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)

/-- Choose a gauge on a fixed progression. W is any common multiple of
the fixed contents, slopes, determinants, and small primes. For the
central gauge take Vᵢ = V; for the remaining centers take Vⱼ = 1. -/
theorem gauges [DecidableEq ι] {A : ℕ} (ha : 1 < A) (a b V : ι → ℤ)
    {W Q m : ℤ} (hw : 1 < W) (hq : Q ∣ W) (hm : m ∣ W) (hm' : m ≠ 0)
    (hv : ∀ i, V i ≠ 0) (hv' : ∀ i, V i ∣ W)
    (hV : Pairwise (fun i j => IsCoprime (V i) (V j)))
    (hD : ∀ i j, i ≠ j → IsCoprime (V i) (D A (m*V j)))
    (hu : ∀ i, IsCoprime (a i) (b i))
    (ha' : ∀ i, a i ∣ W) (hdet : ∀ i j, i ≠ j → a i*b j-a j*b i ∣ W)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ Fintype.card (Pairs ι) → (p:ℤ) ∣ W)
    (hs : ∀ p : ℕ, p.Prime → p ≤ Fintype.card ι ∨ (p:ℤ) ∣ Q →
      ∀ i, ¬(p:ℤ) ∣ a i+b i) (C : ℤ) :
    ∃ g : ℤ, C ≤ g ∧ g ≡ 1 [ZMOD Q] ∧
      (∀ i, IsCoprime (a i*g+b i) W) ∧
      (∀ i, a i*g+b i ≠ 0) ∧
      (∀ i j, i ≠ j → IsCoprime (V i*(a i*g+b i)) (V j*(a j*g+b j))) ∧
      ∀ i j, i ≠ j → IsCoprime (V i*(a i*g+b i)) (D A (m*(V j*(a j*g+b j)))) := by
  let M := ∏ i, V i
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hv i
  obtain ⟨Z,hz,hZ⟩ := period A M hM
  let U := W*|Z|
  have hw₀ : 0 < W := by omega
  have hU : 0 < U := mul_pos hw₀ (abs_pos.mpr hz)
  have hwu : W ∣ U := dvd_mul_right _ _
  have hzu : Z ∣ U := dvd_mul_of_dvd_right (self_dvd_abs Z) W
  obtain ⟨g₀,hg,hg'⟩ := initial a b hU.ne' hu hs
  let g (t : ℕ) := g₀+U*t
  let x (i : ι) := a i*U
  let y (i : ι) := a i*g₀+b i
  let d (i : ι) := m*V i*x i
  let e (i : ι) := m*V i*y i
  have he (t : ℕ) (i : ι) : x i*t+y i = a i*g t+b i := by unfold x y g;ring
  have he' (t : ℕ) (i : ι) : d i*t+e i = m*(V i*(a i*g t+b i)) := by
    unfold d e
    rw [← he t i]
    ring
  have hunit (t : ℕ) (i : ι) : IsCoprime (a i*g t+b i) U := by
    obtain ⟨u,v,h⟩ := hg' i
    exact ⟨u,v-u*a i*t,by unfold g;linear_combination h⟩
  have hw' (t : ℕ) (i : ι) := (hunit t i).of_isCoprime_of_dvd_right hwu
  have hpair (t : ℕ) (i j : ι) (h : i ≠ j) :=
    affine_pair (g t) (hdet i j h) (hw' t i)
  have hn (i : ι) : x i ≠ 0 := by
    apply mul_ne_zero _ hU.ne'
    intro h
    have hh := ha' i
    rw [h,zero_dvd_iff] at hh
    exact hw₀.ne' hh
  have hloc (p : ℕ) (hp : p.Prime) (hp' : p ≤ Fintype.card (Pairs ι)) :
      ∃ r < p, ∀ i : Pairs ι, ¬((p:ℤ) ∣ x i.val.1*r+y i.val.1) := by
    refine ⟨0,hp.pos,fun i h => ?_⟩
    rw [he] at h
    exact no_prime (hw' 0 i.val.1) hp h (hsmall p hp hp')
  have ht (t : ℕ) (i j : ι) (h : i ≠ j) :
      IsCoprime (x i*t+y i) (x i) ∧ IsCoprime (x i*t+y i) (d j*t+e j) := by
    rw [he,he']
    have h₁ := hw' t i
    exact ⟨(h₁.of_isCoprime_of_dvd_right (ha' i)).mul_right (hunit t i),
      (h₁.of_isCoprime_of_dvd_right hm).mul_right
        ((h₁.of_isCoprime_of_dvd_right (hv' j)).mul_right (hpair t i j h))⟩
  obtain ⟨t,ht₀,ht'⟩ := Sieve.linear (ι := Pairs ι) ha
    (fun i => x i.val.1) (fun i => y i.val.1) (fun i => d i.val.2) (fun i => e i.val.2)
    (fun i => hn _) (fun i => mul_ne_zero (mul_ne_zero hm' (hv _)) (hn _)) hloc
    (C-g₀).toNat (fun t _ i => ht t _ _ i.property)
  have hqt : g t ≡ 1 [ZMOD Q] := by
    have hd : Q ∣ U*t := dvd_mul_of_dvd_left (hq.trans hwu) _
    simpa only [add_zero] using hg.add hd.modEq_zero_int
  have hc : C ≤ g t := by
    unfold g
    have h₁ : C-g₀ ≤ (t:ℤ) := by omega
    have h₂ : 1 ≤ U := hU
    nlinarith [Int.natCast_nonneg t]
  refine ⟨g t,hc,hqt,hw' t,?_,?_,?_⟩
  · intro i h
    obtain ⟨u,v,hv₁⟩ := hw' t i
    rw [h,mul_zero,zero_add] at hv₁
    have h₁ : W ∣ 1 := ⟨v,hv₁.symm.trans (mul_comm _ _)⟩
    exact hw.not_ge (Int.le_of_dvd (by decide) h₁)
  · intro i j h
    exact ((hV h).mul_right ((hw' t j).of_isCoprime_of_dvd_right (hv' i)).symm).mul_left
      (((hw' t i).of_isCoprime_of_dvd_right (hv' j)).mul_right (hpair t i j h))
  · intro i j h
    have hvz : V i ∣ D A Z := (dvd_prod_of_mem V (mem_univ i)).trans hZ
    have h₁ := strip_period hvz (hD i j h) ((hunit t j).of_isCoprime_of_dvd_right hzu)
    rw [mul_assoc m] at h₁
    have h₂ : IsCoprime (x i*t+y i) (D A (d j*t+e j)) := ht' ⟨(i,j),h⟩
    rw [he,he'] at h₂
    exact h₁.mul_left h₂

end Hqq17.Scale

end

-- Rational.Integer.Coordinates
section

/-!
Combine the two cofinal progressions into the arithmetic used by the
window. The first parent is s itself. All other parents may be given
a center (including harmless dummy centers). Distinct 2-adic orders
on odd operands provide deterministic gains instead of a chart menu.
-/

namespace Hqq17.Scale

open Finset Lucas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def line (o : ι) (c : ι → ℤ) (g : ℤ) (i : ι) :=
  if i = o then g else 1+c i*g

def content (o : ι) (V : ℤ) (i : ι) := if i = o then V else 1

/-- Data that consist exclusively of the fixed slopes and lock; they
can be chosen before specializing the normalized wire values. -/
structure Lock (o : ι) (α : ι → ℤ) (L Q m : ℤ) : Prop where
  large : 1 < L
  dyadic : Q ∣ L
  depth : m ∣ L
  nonzero : m ≠ 0
  origin : α o = 1
  slopes : ∀ i, α i ∣ L
  differences : ∀ i j, i ≠ j → α i-α j ∣ L
  small : ∀ p : ℕ, p.Prime → p ≤ Fintype.card (Pairs ι) → (p:ℤ) ∣ L
  small' : ∀ p : ℕ, p.Prime → p ≤ Fintype.card ι → (p:ℤ) ∣ L

theorem choose_gauge {A : ℕ} (ha : 1 < A) {o : ι} {α : ι → ℤ}
    {L Q m V : ℤ} (hl : Lock o α L Q m)
    (hv : 0 < V) (hd : IsCoprime V (D A m))
    (c : ι → ℤ) (hc : ∀ i, i ≠ o → c i ≠ 0)
    (hs : ∀ i, i ≠ o → L ∣ c i)
    (hi : ∀ i j, i ≠ o → j ≠ o → i ≠ j → c i ≠ c j) (C : ℤ) :
    ∃ g : ℤ, C ≤ g ∧ g ≡ 1 [ZMOD Q] ∧
      (∀ i, IsCoprime (line o c g i) L) ∧ (∀ i, line o c g i ≠ 0) ∧
      Pairwise (fun i j =>
        IsCoprime (content o V i*line o c g i) (content o V j*line o c g j)) ∧
      ∀ i j, i ≠ j → IsCoprime (content o V i*line o c g i)
        (D A (m*(content o V j*line o c g j))) := by
  let a (i : ι) : ℤ := if i = o then 1 else c i
  let b (i : ι) : ℤ := if i = o then 0 else 1
  have he (g : ℤ) (i : ι) : a i*g+b i = line o c g i := by
    by_cases h : i = o <;> simp [h,line,a,b,add_comm]
  have ha' (i : ι) : a i ≠ 0 := by
    by_cases h : i = o
    · simp [a,h]
    simpa [a,h] using hc i h
  have hb (i : ι) : IsCoprime (a i) (b i) := by
    by_cases h : i = o
    · simp [a,b,h,isCoprime_one_left]
    simp [a,b,h,isCoprime_one_right]
  have hdet (i j : ι) (h : i ≠ j) : a i*b j-a j*b i ≠ 0 := by
    by_cases h₁ : i = o
    · subst i
      simp [a,b,h.symm]
    by_cases h₂ : j = o
    · subst j
      simp [a,b,h₁]
    simpa [a,b,h₁,h₂] using sub_ne_zero.mpr (hi i j h₁ h₂ h)
  obtain ⟨U,hU,hu⟩ := common_multiple a ha'
  obtain ⟨Z,hZ,hz⟩ := common_multiple (fun k : Pairs ι =>
    a k.val.1*b k.val.2-a k.val.2*b k.val.1) (fun k => hdet _ _ k.property)
  let W := L*(V*(U*Z))
  have hw₀ : 1 < W :=
    hl.large.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hl.large).le
      (by exact (show 0 < V*(U*Z) from mul_pos hv (mul_pos hU hZ))))
  have hlw : L ∣ W := dvd_mul_right _ _
  have hvw : V ∣ W := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have huw : U ∣ W := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have hzw : Z ∣ W := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  have h₁ (i : ι) : content o V i ≠ 0 := by
    unfold content
    split
    · exact hv.ne'
    · exact one_ne_zero
  have h₂ (i : ι) : content o V i ∣ W := by
    unfold content
    split
    · exact hvw
    · exact one_dvd _
  have h₃ : Pairwise (fun i j => IsCoprime (content o V i) (content o V j)) := by
    intro i j hij
    by_cases h : i = o
    · subst i
      simp [content,hij.symm,isCoprime_one_right]
    simp [content,h,isCoprime_one_left]
  have h₄ (i j : ι) (hij : i ≠ j) : IsCoprime (content o V i) (D A (m*content o V j)) := by
    by_cases h : i = o
    · subst i
      simpa [content,hij.symm] using hd
    simp [content,h,isCoprime_one_left]
  have h₅ (p : ℕ) (hp : p.Prime) (h : p ≤ Fintype.card ι ∨ (p:ℤ) ∣ Q)
      (i : ι) : ¬(p:ℤ) ∣ a i+b i := by
    by_cases h₆ : i = o
    · simp [a,b,h₆]
      exact_mod_cast hp.not_dvd_one
    have hpl := h.elim (hl.small' p hp) (fun h' => h'.trans hl.dyadic)
    have hpc := hpl.trans (hs i h₆)
    rw [show a i = c i by simp [a,h₆],show b i = 1 by simp [b,h₆],dvd_add_right hpc]
    exact_mod_cast hp.not_dvd_one
  obtain ⟨g,hg,hg',hu',hn,hpair,hcross⟩ := gauges ha a b (content o V)
    hw₀ (hl.dyadic.trans hlw) (hl.depth.trans hlw) hl.nonzero h₁ h₂ h₃ h₄ hb
    (fun i => (hu i).trans huw) (fun i j h => (hz ⟨(i,j),h⟩).trans hzw)
    (fun p hp h => (hl.small p hp h).trans hlw) h₅ C
  simp only [he] at hu' hn hpair hcross
  exact ⟨g,hg,hg',fun i => (hu' i).of_isCoprime_of_dvd_right hlw,
    hn,fun {_ _} h => hpair _ _ h,hcross⟩

/-- The arbitrary lower bound for the slow scale can depend on the
chosen gauge. In particular it can absorb all center magnitudes. -/
theorem scales {A : ℕ} (ha : 1 < A) {o : ι} {α : ι → ℤ}
    {L Q m V : ℤ} (hl : Lock o α L Q m)
    (hv : 0 < V) (hv' : IsCoprime V L) (hd : IsCoprime V (D A m))
    (c : ι → ℤ) (hc : ∀ i, i ≠ o → c i ≠ 0)
    (hs : ∀ i, i ≠ o → L ∣ c i)
    (hi : ∀ i j, i ≠ o → j ≠ o → i ≠ j → c i ≠ c j) (C : ℤ) :
    ∃ g : ℤ, C ≤ g ∧ g ≡ 1 [ZMOD Q] ∧
    ∀ R : ℤ, ∃ s : ℤ, R ≤ s ∧ s ≡ 1 [ZMOD L] ∧ V*g ∣ s ∧
      (∀ i, i ≠ o → 1+c i*g ∣ parent (α i) s) ∧
      (∀ i, IsCoprime (parent (α i) s) L) ∧
      (∀ i j, i ≠ j → IsCoprime (parent (α i) s) (parent (α j) s)) ∧
      ∀ i j, i ≠ j → IsCoprime (parent (α i) s) (D A (m*parent (α j) s)) := by
  obtain ⟨g,hg,hq,h₀,h₁,h₂,h₃⟩ := choose_gauge ha hl hv hd c hc hs hi C
  let B (i : ι) := content o V i*line o c g i
  have hb (i) : 0 < |B i| := by
    have hh : content o V i ≠ 0 := by
      unfold content
      split
      · exact hv.ne'
      · exact one_ne_zero
    exact abs_pos.mpr (mul_ne_zero hh (h₁ i))
  have hu (i) : IsCoprime |B i| L := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ (abs_dvd_self _)
    have hh : IsCoprime (content o V i) L := by
      unfold content
      split
      · exact hv'
      · exact isCoprime_one_left
    exact hh.mul_left (h₀ i)
  have hp : Pairwise (fun i j => IsCoprime |B i| |B j|) := fun i j h =>
    ((h₂ h).of_isCoprime_of_dvd_left (abs_dvd_self _)).of_isCoprime_of_dvd_right
      (abs_dvd_self _)
  have hx (i j) (h : i ≠ j) : IsCoprime |B i| (D A (m* |B j|)) := by
    refine ((h₃ i j h).of_isCoprime_of_dvd_left (abs_dvd_self _)).of_isCoprime_of_dvd_right ?_
    exact (D_dvd ha _ _).mpr (mul_dvd_mul_left m (abs_dvd_self _))
  refine ⟨g,hg,hq,fun R => ?_⟩
  obtain ⟨s,hr,hsl,hb',hu',hp',hx'⟩ :=
    cofinal ha α (fun i => |B i|) (zero_lt_one.trans hl.large) hl.depth hl.nonzero hl.slopes
      hl.differences hl.small hb hu hp hx R
  have he (i : ι) : B i ∣ parent (α i) s := (self_dvd_abs _).trans (hb' i)
  refine ⟨s,hr,hsl,?_,?_,hu',hp',hx'⟩
  · simpa [B,content,line,parent,hl.origin] using he o
  · intro i h
    simpa [B,content,line,h] using he i

end Hqq17.Scale

end

-- Rational.Integer.Readout
section

/-!
Affine phase readings and numerator synthesis. See Sun--Xie
2612.00568v1, Theorem 4.1 and Lemma 6.2. For an affine binding the
oriented copy carries the entire fast pair; for an ordinary or pure
port two auxiliary ordinates give a linear measurement times D₂.
-/

namespace Hqq17.Lucas

/-- The second copy is 2-v, so both auxiliary phases inherit the
low-bit class 1 from the source. -/
theorem two_rows (A v c : ℤ) :
    D A 2*T A (v+c) = T A c*D A (2-v) +
        (T A c*T A 2+delta A*D A c*D A 2)*D A v ∧
    D A 2*D A (v+c) = D A c*D A (2-v) +
        (T A c*D A 2+D A c*T A 2)*D A v := by
  rw [sub_eq_add_neg,D_add,T_neg,D_neg,T_add,D_add]
  constructor <;> ring

def aux (k x : ℤ) := 1+k*(x-1)

theorem aux_class {x m : ℤ} (h : x ≡ 1 [ZMOD m]) (k : ℤ) :
    aux k x ≡ 1 [ZMOD m] ∧ 2-aux k x ≡ 1 [ZMOD m] := by
  have ht : aux k x ≡ 1 [ZMOD m] := by
    rw [aux,Int.modEq_comm,Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right h.symm.dvd k
  exact ⟨ht,by simpa only [show (2:ℤ)-1=1 by decide] using ht.sub_left 2⟩

theorem affine_rows (A k b x : ℤ) :
    let c := k+b-1
    let v := aux k x
    D A 2*T A (k*x+b) = T A c*D A (2-v) +
        (T A c*T A 2+delta A*D A c*D A 2)*D A v ∧
    D A 2*D A (k*x+b) = D A c*D A (2-v) +
        (T A c*D A 2+D A c*T A 2)*D A v := by
  have h := two_rows A (aux k x) (k+b-1)
  rw [show aux k x+(k+b-1)=k*x+b by unfold aux;ring] at h
  exact h

theorem D2_right {A e : ℤ} (he : Odd e) : IsCoprime (D A e) (D A 2) := by
  have ht : D A 2 = 2*T A 1 := by simpa using D_double A 1
  rw [ht]
  exact (D_odd_two A he).mul_right (D_odd_T A 1 he)

theorem T_even_right {A j : ℤ} (hj : 2 ∣ j) : IsCoprime (T A j) (D A 2) := by
  obtain ⟨k,hk⟩ := hj
  have h : D A 2 ∣ D A j := by rw [hk]; exact D_multiple _ _ _
  exact (T_D_coprime A j).of_isCoprime_of_dvd_right h

/-- The polynomials evaluated at W have fixed exponents even when the
fast and slow indices are signed. -/
def translatedD (A k b X W : ℤ) := T W k*D A b+X*D W k*T A b

theorem translatedD_spec {A F m r j : ℤ} (hf : F ≡ A [ZMOD T A j])
    (hm : m ≡ r [ZMOD 4*j]) (k b : ℤ) :
    translatedD A k b (D F m) (T F m) ≡ D A (k*r+b) [ZMOD T A j] := by
  obtain ⟨ht,hd⟩ := base_congr hf m
  obtain ⟨ht',hd'⟩ := at_period A j hm
  obtain ⟨hu,hv⟩ := base_congr (ht.trans ht') k
  rw [mul_comm k r,D_add,(composition A r k).1,(composition A r k).2]
  exact (hu.mul_right _).add (((hd.trans hd').mul hv).mul_right _)

theorem affine_measurement {A F m r j G E y : ℤ} (hf : F ≡ A [ZMOD T A j])
    (hm : m ≡ r [ZMOD 4*j]) (hu : IsCoprime (T A j) G)
    (he : E ≡ G*D A y [ZMOD T A j]) (k b : ℤ) :
    T A j ∣ G*translatedD A k b (D F m) (T F m)-E ↔
    D A (k*r+b) ≡ D A y [ZMOD T A j] := by
  rw [(((translatedD_spec hf hm k b).mul_left G).sub he).dvd_iff,
    ← mul_sub,hu.dvd_mul_left_iff,Int.modEq_comm,Int.modEq_iff_dvd]

theorem replace_measurement {K E G A d : ℤ} (hu : IsCoprime K G)
    (hc : IsCoprime K (D A 2)) (he : E ≡ G*(D A 2*d) [ZMOD K]) (t : ℤ) :
    K ∣ G*D A 2*t-E ↔ K ∣ t-d := by
  rw [(he.sub_left (G*D A 2*t)).dvd_iff,← mul_assoc G (D A 2) d,
    ← mul_sub,(hu.mul_right hc).dvd_mul_left_iff]

theorem affine_exact {A : ℕ} (ha : 1 < A) {F m r y E : ℤ} (j τ G : Fin 2 → ℤ)
    (k b : ℤ) (hj : ∀ i, j i ≠ 0) (h₂ : ∀ i, 2 ∣ j i)
    (hd : ∀ i, τ i ∣ j i) (hc : IsCoprime (τ 0) (τ 1))
    (hx : k*r+b ≡ 1 [ZMOD 4]) (hy : y ≡ 1 [ZMOD 4])
    (hf : ∀ i, F ≡ A [ZMOD T A (j i)]) (hm : ∀ i, m ≡ r [ZMOD 4*j i])
    (hu : ∀ i, IsCoprime (T A (j i)) (G i))
    (he : ∀ i, E ≡ G i*D A y [ZMOD T A (j i)])
    (hs : |k*r+b|+|y| < |τ 0*τ 1|) :
    (∀ i, T A (j i) ∣ G i*translatedD A k b (D F m) (T F m)-E) ↔ k*r+b = y := by
  have h (i : Fin 2) := affine_measurement (hf i) (hm i) (hu i) (he i) k b
  constructor
  · intro hh
    have ht (i) := affine_dvd ha (hj i) (h₂ i) hx hy ((h i).mp (hh i))
    exact Binding.two_parents hc (hd 0) (hd 1) (ht 0) (ht 1) hs
  · intro h' i
    rw [h,h']

end Hqq17.Lucas

namespace Hqq17.Terminal

open MvPolynomial

abbrev Poly (σ : Type) := MvPolynomial σ ℤ
abbrev Root (σ : Type) := σ ⊕ Unit
def atRoot {σ : Type} (v : σ → ℤ) (y : ℤ) : Root σ → ℤ :=
  Sum.elim v (fun _ => y)

variable {σ : Type}

/-- Projection in one monic square extension. This applies to arbitrary
polynomials in both roots by two successive reductions. -/
theorem reduce_exists (f : Poly σ) (p : Poly (Root σ)) :
    ∃ q : Poly σ × Poly σ, ∀ (v : σ → ℤ) (y : ℤ), y^2 = eval v f →
      lin (pairMap (eval v) q) y = eval (atRoot v y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨(C a,0),by intros; simp [lin,pairMap]⟩
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    refine ⟨a+b,fun v y h => ?_⟩
    have hm : pairMap (eval v) (a+b) = pairMap (eval v) a + pairMap (eval v) b := by
      simp [pairMap]
    rw [hm,lin_add,ha v y h,hb v y h,map_add]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    rcases i with i | i
    · refine ⟨prod f a (X i,0),fun v y h => ?_⟩
      rw [map_prod,lin_prod h,ha v y h,map_mul,eval_X]
      simp [lin,pairMap,atRoot]
    · refine ⟨prod f a (0,1),fun v y h => ?_⟩
      rw [map_prod,lin_prod h,ha v y h,map_mul,eval_X]
      simp [lin,pairMap,atRoot]

noncomputable def reducePair (f : Poly σ) (p : Poly (Root σ)) :=
  (reduce_exists f p).choose

theorem reduce_spec {v : σ → ℤ} {y : ℤ} {f : Poly σ} (hy : y^2 = eval v f)
    (p : Poly (Root σ)) :
    lin (pairMap (eval v) (reducePair f p)) y = eval (atRoot v y) p :=
  (reduce_exists f p).choose_spec v y hy

abbrev Condition (σ : Type) := (Poly σ × Poly σ) × Poly (Root (Root σ))

noncomputable def compileTest (f : Poly σ) (g : Poly (Root σ)) (u : Condition σ) :
    Test (Poly σ) :=
  let r := reducePair g u.2
  (u.1,reducePair f r.1,reducePair f r.2)

theorem test_spec {v : σ → ℤ} {y w : ℤ} {f : Poly σ} {g : Poly (Root σ)}
    (hy : y^2 = eval v f) (hw : w^2 = eval (atRoot v y) g)
    (u : Condition σ) :
    valid y w (testMap (eval v) (compileTest f g u)) ↔
    lin (pairMap (eval v) u.1) y ∣ eval (atRoot (atRoot v y) w) u.2 := by
  simp only [valid,project,testMap,compileTest,reduce_spec hy]
  rw [← reduce_spec hw]
  rfl

def normPair (f : ℤ) (d : ℤ × ℤ) := d.1^2-f*d.2^2

theorem normPair_prod (f : ℤ) (d e : ℤ × ℤ) :
    normPair f (prod f d e) = normPair f d*normPair f e := by
  unfold normPair prod
  dsimp
  ring

theorem norm_list (f : ℤ) (l : List (Test ℤ))
    (h : ∀ u ∈ l, normPair f u.1 ≠ 0) : normPair f (tripleSum f l).1 ≠ 0 := by
  induction l with
  | nil => simp [normPair,tripleSum]
  | cons u l ih =>
    rw [tripleSum]
    exact (normPair_prod f u.1 (tripleSum f l).1).symm ▸
      mul_ne_zero (h u (.head _)) (ih fun v hv => h v (.tail _ hv))

/-- Parity can certify the denominator also away from Pell branches. -/
theorem norm_odd {f : ℤ} (hf : f ≡ 1 [ZMOD 2]) (d : ℤ × ℤ)
    (h : Odd (lin d 1)) : normPair f d ≠ 0 := by
  obtain ⟨a,b⟩ := d
  obtain ⟨k,hk⟩ := h
  change a+b*1 = 2*k+1 at hk
  obtain ⟨m,hm⟩ := hf.symm.dvd
  have he : normPair f (a,b) = 2*(k*(a-b)-b-m*b^2)+1 + 2*k := by
    unfold normPair
    dsimp
    linear_combination (a-b+1)*hk - b^2*hm
  rw [he]
  omega

/-- The unprojected data use the ordinary polynomial operations on
H,X,l,Y,W. Each modulus is reduced in the first root only. -/
structure Chart (ι : Type) where
  f : Poly (ι ⊕ Fin 3)
  sign : Poly (Root (ι ⊕ Fin 3))
  g : Poly (Root (ι ⊕ Fin 3))
  tests : List (Condition (ι ⊕ Fin 3))

namespace Chart

variable {ι : Type}

noncomputable def presentation (c : Chart ι) : Hqq17.Presentation ι :=
  ⟨c.f,reducePair c.f c.sign,reducePair c.f c.g,
    guarded c.f (c.tests.map (compileTest c.f c.g))⟩

noncomputable def den (v : σ → ℤ) (y : ℤ) (u : Condition σ) : ℤ :=
  lin (pairMap (eval v) u.1) y

def Regular (c : Chart ι) (θ : ι → ℤ) : Prop :=
  ∀ h x l : ℤ,
    let v := Sum.elim θ ![h,x,l]
    1 ≤ eval v c.f ∧
    (∀ u ∈ c.tests, normPair (eval v c.f) (pairMap (eval v) u.1) ≠ 0) ∧
    ∀ y : ℤ, y^2 = eval v c.f →
      (∀ u ∈ c.tests, IsCoprime 12 (den v y u)) ∧
      (y ≡ 1 [ZMOD 4] → c.tests.Pairwise (fun u t => IsCoprime (den v y u) (den v y t)))

def Accepts (c : Chart ι) (θ : ι → ℤ) : Prop :=
  ∃ h x l y w : ℤ,
    let v := Sum.elim θ ![h,x,l]
    y^2 = eval v c.f ∧ w^2 = eval (atRoot v y) c.g ∧
    0 ≤ eval (atRoot v y) c.sign ∧ y ≡ 1 [ZMOD 4] ∧ w ≡ 1 [ZMOD 3] ∧
    ∀ u ∈ c.tests, den v y u ∣ eval (atRoot (atRoot v y) w) u.2

theorem regular {c : Chart ι} {θ : ι → ℤ} (hc : c.Regular θ) :
    c.presentation.Regular θ := by
  intro h x l
  let v := Sum.elim θ ![h,x,l]
  obtain ⟨hf,hn,hu⟩ := hc h x l
  refine ⟨hf,?_,?_⟩
  · change (c.presentation.data.map (eval v)).d ≠ 0
    rw [Hqq17.Presentation.data,map_pack]
    simp only [presentation,map_guarded]
    apply guarded_nonzero
    apply norm_list
    simp only [List.forall_mem_map]
    exact hn
  · intro y hy
    change separated y ((guarded c.f (c.tests.map (compileTest c.f c.g))).map
      (testMap (eval v)))
    rw [map_guarded]
    apply small_separation hy
    simp only [List.forall_mem_map]
    exact (hu y hy).1

theorem spec {c : Chart ι} {θ : ι → ℤ} (hc : c.Regular θ) :
    c.presentation.Accepts θ ↔ c.Accepts θ := by
  refine exists_congr fun h => exists_congr fun x => exists_congr fun l =>
    exists_congr fun y => exists_congr fun w => ?_
  change (y^2 = eval (Sum.elim θ ![h,x,l]) c.f ∧ _ ∧ _ ∧ _) ↔
    (y^2 = eval (Sum.elim θ ![h,x,l]) c.f ∧ _ ∧ _ ∧ _)
  refine and_congr_right fun hy => ?_
  simp only [presentation,reduce_spec hy]
  refine and_congr_right fun hw => and_congr_right fun _ => ?_
  have hu := ((hc h x l).2.2 y hy).2
  rw [← List.forall_mem_map (f := testMap (eval (Sum.elim θ ![h,x,l]))) (P := valid y w),
    map_guarded,
    guards_iff hy w]
  · simp only [List.forall_mem_map,test_spec hy hw,den]
  · intro hr _
    rw [separated,List.pairwise_map,List.pairwise_map]
    exact hu hr

end Chart
end Hqq17.Terminal

end

-- Rational.Integer.Supports
section

/-!
Support arithmetic used by the uniform chart. Every half-trace is
at dyadic depth at least 2. Ordinary supports use odd ordinates.
-/

namespace Hqq17.Window

open Lucas

inductive Depth where
  | ordinary
  | trace (n : ℕ)

namespace Depth

def power : Depth → ℤ
  | .ordinary => 1
  | .trace n => 2^(n+2)

def value (A t : ℤ) : Depth → ℤ
  | .ordinary => D A t
  | .trace n => T A ((2:ℤ)^(n+2)*t)

def Apart (t u : ℤ) : Depth → Depth → Prop
  | .ordinary, .ordinary => IsCoprime t u
  | .trace i, .trace j => i ≠ j
  | _, _ => True

theorem even_trace (n : ℕ) (t : ℤ) : 2 ∣ (2:ℤ)^(n+2)*t :=
  dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

theorem disjoint {A t u : ℤ} {i j : Depth} (ht : Odd t) (hu : Odd u)
    (h : Apart t u i j) : IsCoprime (value A t i) (value A u j) := by
  cases i with
  | ordinary =>
    cases j with
    | ordinary => exact D_coprime A h
    | trace n => exact D_odd_T A _ ht
  | trace n =>
    cases j with
    | ordinary => exact (D_odd_T A _ hu).symm
    | trace k =>
      change n ≠ k at h
      rcases lt_or_gt_of_ne h with h | h
      · exact distinct_depth A t u ht (show n+2 < k+2 by omega)
      · exact (distinct_depth A u t hu (show k+2 < n+2 by omega)).symm

theorem divides (A t : ℤ) (i : Depth) {m : ℤ} (h : 2*i.power ∣ m) :
    value A t i ∣ D A (m*t) := by
  obtain ⟨r,hr⟩ := h
  cases i with
  | ordinary =>
    rw [mul_comm]
    exact D_multiple _ _ _
  | trace n =>
    have he : m*t = (2*(2^(n+2)*t))*r := by rw [hr,power];ring
    rw [he]
    apply dvd_trans _ (D_multiple _ _ _)
    rw [D_double]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem winding_unit (A t x : ℤ) (i : Depth) {m : ℤ} (h : 2*i.power ∣ m)
    (hc : IsCoprime x (D A (m*t))) : IsCoprime x (value A t i) :=
  hc.of_isCoprime_of_dvd_right (divides A t i h)

theorem small_unit {A t : ℤ} (ha : 3 ∣ A) (ht : Odd t) (i : Depth) :
    IsCoprime 12 (value A t i) := by
  have h₂ : IsCoprime 2 (value A t i) := by
    cases i with
    | ordinary => exact (D_odd_two A ht).symm
    | trace n => exact (even_T_two A _ (even_trace n t)).symm
  have h₃ : IsCoprime 3 (value A t i) := by
    cases i with
    | ordinary =>
      have h := D_odd_T A 1 ht
      rw [T_one] at h
      exact h.symm.of_isCoprime_of_dvd_left ha
    | trace n =>
      have hd : A ∣ D A 2 := by
        have h : D A 2 = 2*A := by simpa using D_double A 1
        rw [h]
        exact dvd_mul_left _ _
      exact (T_even_right (A := A) (even_trace n t)).symm.of_isCoprime_of_dvd_left
        (ha.trans hd)
  rw [show (12:ℤ) = 2*2*3 by decide]
  exact (h₂.mul_left h₂).mul_left h₃

theorem nonzero {A : ℕ} (ha : 1 < A) {t : ℤ} (ht : Odd t) (i : Depth) :
    value A t i ≠ 0 := by
  cases i with
  | ordinary => exact D_ne_zero ha (by obtain ⟨k,hk⟩ := ht;omega)
  | trace n => exact (T_pos ha _).ne'

theorem trace_three {A : ℤ} (ha : 3 ∣ A) (n : ℕ) (t : ℤ) :
    value A t (.trace n) ≡ 1 [ZMOD 3] := by
  let z := (2:ℤ)^n*t
  have hu : T A 4 ≡ 1 [ZMOD 3] := by
    obtain ⟨k,hk⟩ := ha
    have ht : T A 4 = 2*(2*A^2-1)^2-1 := by
      simpa only [show (2:ℤ)*1=2 by decide,show (2:ℤ)*2=4 by decide,T_one] using
        (show T A (2*(2*1)) = 2*(2*T A 1^2-1)^2-1 by rw [T_double,T_double])
    rw [ht,hk]
    exact Int.modEq_iff_dvd.mpr ⟨24*k^2-216*k^4,by ring⟩
  rw [value,show (2:ℤ)^(n+2)*t = 4*z by unfold z;ring,(composition A 4 z).1]
  exact (index_mod hu z).1

theorem square_three {A t : ℤ} (ha : 3 ∣ A) (ht : Odd t) (i : Depth) :
    (value A t i)^2 ≡ 1 [ZMOD 3] := by
  let K := value A t i
  have hh := (small_unit ha ht i).of_isCoprime_of_dvd_left (by decide : (3:ℤ) ∣ 12)
  have hn : ¬(3:ℤ) ∣ K := by
    intro h
    obtain ⟨u,v,hv⟩ := hh
    have hd : (3:ℤ) ∣ 1 := hv ▸ dvd_add (dvd_mul_left _ u) (dvd_mul_of_dvd_right h _)
    exact (by decide : ¬ (3:ℤ) ∣ 1) hd
  have hk : K % 3 = 1 ∨ K % 3 = 2 := by omega
  have ht' := Int.mod_modEq K 3
  change K^2 ≡ 1 [ZMOD 3]
  refine (ht'.symm.pow 2).trans ?_
  rcases hk with h | h <;> rw [h] <;> decide

/-- Each ordinary or half-trace support is reduced in the slow root. -/
theorem reduced (A a b : ℤ) (i : Depth) :
    Reduced A (fun s => value A (a*s+b) i) := by
  cases i with
  | ordinary => exact (Reduced.affine A a b).2
  | trace n =>
    simp only [value,mul_add,← mul_assoc]
    exact (Reduced.affine _ _ _).1

end Depth

theorem eval_mod {a b m : ℤ} (h : a ≡ b [ZMOD m]) (p : Polynomial ℤ) :
    p.eval a ≡ p.eval b [ZMOD m] := by
  obtain ⟨q,hq⟩ : Polynomial.X-Polynomial.C b ∣ p-Polynomial.C (p.eval b) :=
    Polynomial.X_sub_C_dvd_sub_C_eval
  have he := congrArg (fun r : Polynomial ℤ => r.eval a) hq
  simp only [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_X] at he
  rw [Int.modEq_comm,Int.modEq_iff_dvd,he]
  exact dvd_mul_of_dvd_left h.symm.dvd _

/-- It suffices to check the parity of a denominator at s=1, even on
the polynomial inputs where the first radicand is not a square. -/
theorem support_norm {A H : ℤ} (ha : A ≡ 1 [ZMOD 2]) (hh : H ≡ 1 [ZMOD 2])
    (p q : Polynomial ℤ) (hu : IsCoprime 12 (p.eval 1+q.eval 1*A)) :
    Terminal.normPair (1+delta A*H^2) (p.eval H,q.eval H) ≠ 0 := by
  have hf : 1+delta A*H^2 ≡ 1 [ZMOD 2] := by
    have h₁ : delta A ≡ 0 [ZMOD 2] := by simpa [delta] using (ha.pow 2).sub_right 1
    simpa using (h₁.mul_right (H^2)).add_left 1
  apply Terminal.norm_odd hf
  have hu' := hu.of_isCoprime_of_dvd_left (by decide : (2:ℤ) ∣ 12)
  have h : ¬(2:ℤ) ∣ p.eval H+q.eval H*1 := by
    intro hd
    have he := ((eval_mod hh p).add ((eval_mod hh q).mul ha.symm)).dvd_iff.mp hd
    obtain ⟨u,v,hv⟩ := hu'
    have h₁ : (2:ℤ) ∣ 1 := hv ▸ dvd_add (dvd_mul_left _ u) (dvd_mul_of_dvd_right he _)
    exact (by decide : ¬ (2:ℤ) ∣ 1) h₁
  rw [← Int.not_even_iff_odd]
  exact fun he => h (even_iff_two_dvd.mp he)

/-- The two signs give the same residue mod 6 on the locked input.
This supplies the small guard units before the sign is known. -/
theorem small_residue {A H Y : ℤ} (ha : A ≡ 3 [ZMOD 6]) (hh : H ≡ 1 [ZMOD 6])
    (hy : Y^2 = 1+delta A*H^2) : Y ≡ A [ZMOD 6] := by
  have hs : Y^2 ≡ 3 [ZMOD 6] := by
    rw [hy]
    have h : delta A ≡ 3^2-1 [ZMOD 6] := (ha.pow 2).sub_right 1
    exact (((h.mul (hh.pow 2)).add_left 1).trans (by decide))
  have hv := ((Int.mod_modEq Y 6).pow 2).trans hs
  have hb : 0 ≤ Y % 6 := Int.emod_nonneg _ (by decide)
  have ht : Y % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  generalize hm : Y % 6 = r at hv hb ht
  have h₃ : r = 3 := by
    have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases h with h|h|h|h|h|h <;> rw [h] at hv ⊢
    all_goals first | rfl | (exfalso; revert hv; decide)
  exact (show Y ≡ 3 [ZMOD 6] from hm.trans h₃).trans ha.symm

theorem support_unit {A H Y : ℤ} (hh : H ≡ 1 [ZMOD 6]) (hy : Y ≡ A [ZMOD 6])
    (p q : Polynomial ℤ) (hu : IsCoprime 12 (p.eval 1+q.eval 1*A)) :
    IsCoprime 12 (p.eval H+q.eval H*Y) := by
  obtain ⟨k,hk⟩ := ((eval_mod hh p).add ((eval_mod hh q).mul hy)).dvd
  have hu' : IsCoprime 6 (p.eval 1+q.eval 1*A) := hu.of_isCoprime_of_dvd_left (by decide)
  obtain ⟨u,v,h⟩ := hu'
  have h₆ : IsCoprime 6 (p.eval H+q.eval H*Y) :=
    ⟨u+v*k,v,by linear_combination h - v*hk⟩
  exact (h₆.mul_left h₆).of_isCoprime_of_dvd_left (by decide)

end Hqq17.Window

namespace Hqq17.Terminal

open MvPolynomial Lucas

variable {σ : Type}

noncomputable def insertPoly (H : Poly σ) (p : Polynomial ℤ) : Poly σ :=
  p.eval₂ (C : ℤ →+* Poly σ) H

theorem eval_insert (v : σ → ℤ) (H : Poly σ) (p : Polynomial ℤ) :
    eval v (insertPoly H p) = p.eval (eval v H) := by
  have h : (eval v).comp (C : ℤ →+* Poly σ) = RingHom.id ℤ := by
    ext i
    simp
  rw [insertPoly,Polynomial.hom_eval₂,h]
  rfl

/-- A numerical criterion for arbitrary condition polynomials. The only
modulus checks needed concern actual signed Pell indices and the value
at s=1. In particular there are no quantifiers over unbounded roots in
the hypotheses governing off-trajectory denominator regularity. -/
theorem chart_of_supports {ι β : Type} [Fintype β]
    {A : ℕ} (ha : 1 < A) (ha₄ : (A:ℤ) ≡ 1 [ZMOD 4]) (ha₆ : (A:ℤ) ≡ 3 [ZMOD 6])
    (H : Poly (ι ⊕ Fin 3)) (hH : ∀ v, eval v H ≡ 1 [ZMOD 6])
    (sign g : Poly (Root (ι ⊕ Fin 3))) (d : β → ℤ → ℤ) (hd : ∀ i, Window.Reduced A (d i))
    (hu : ∀ i, IsCoprime 12 (d i 1))
    (hp : ∀ (v : ι ⊕ Fin 3 → ℤ) (s : ℤ), D A s = eval v H →
      Pairwise (fun i j => IsCoprime (d i s) (d j s)))
    (test : β → Poly (Root (Root (ι ⊕ Fin 3)))) :
    ∃ p : Presentation ι, ∀ θ : ι → ℤ, p.Regular θ ∧
      (p.Accepts θ ↔ ∃ h x l s w : ℤ,
        let v := Sum.elim θ ![h,x,l]
        let v' := atRoot v (T A s)
        D A s = eval v H ∧ w^2 = eval v' g ∧ 0 ≤ eval v' sign ∧ w ≡ 1 [ZMOD 3] ∧
          ∀ i, d i s ∣ eval (atRoot v' w) (test i)) := by
  classical
  unfold Window.Reduced at hd
  choose u v he using hd
  let f := 1+C (delta A)*H^2
  let q (i : β) : Condition (ι ⊕ Fin 3) :=
    ((insertPoly H (u i),insertPoly H (v i)),test i)
  let r : Chart ι := ⟨f,sign,g,Finset.univ.toList.map q⟩
  have hf (z : ι ⊕ Fin 3 → ℤ) : eval z f = 1+delta A*(eval z H)^2 := by
    simp [f]
  have h₁ (i) : IsCoprime 12 ((u i).eval 1+(v i).eval 1*(A:ℤ)) := by
    simpa only [he i 1,T_one,D_one] using hu i
  have h₂ (i : β) (z : ι ⊕ Fin 3 → ℤ) (s : ℤ) (hs : D A s = eval z H) :
      Chart.den z (T A s) (q i) = d i s := by
    simp only [Chart.den,lin,pairMap,q,eval_insert,he i s,hs]
  have reg (θ : ι → ℤ) : r.Regular θ := by
    intro h x l
    let z := Sum.elim θ ![h,x,l]
    have hh := hH z
    have ha₂ := ha₄.of_dvd (by decide : (2:ℤ) ∣ 4)
    have hh₂ := hh.of_dvd (by decide : (2:ℤ) ∣ 6)
    have hδ : 0 ≤ delta A := by unfold delta; nlinarith [show 1 < (A:ℤ) by omega]
    refine ⟨?_,?_,?_⟩
    · change 1 ≤ eval z f
      rw [hf]
      exact le_add_of_nonneg_right (mul_nonneg hδ (sq_nonneg _))
    · change ∀ a ∈ Finset.univ.toList.map q, normPair (eval z f) (pairMap (eval z) a.1) ≠ 0
      rw [List.forall_mem_map,hf]
      intro i _
      simp only [q,pairMap,eval_insert]
      exact Window.support_norm ha₂ hh₂ _ _ (h₁ i)
    · intro y hy
      change y^2 = eval z f at hy
      rw [hf] at hy
      constructor
      · have hy' := Window.small_residue ha₆ hh hy
        change ∀ a ∈ Finset.univ.toList.map q, IsCoprime 12 (Chart.den z y a)
        rw [List.forall_mem_map]
        intro i _
        simp only [Chart.den,lin,q,pairMap,eval_insert]
        exact Window.support_unit hh hy' _ _ (h₁ i)
      · intro hy₄
        obtain ⟨s,rfl,hs⟩ := characterize_mod ha ha₄ (by decide) hy₄ hy
        change (Finset.univ.toList.map q).Pairwise
          (fun a b => IsCoprime (Chart.den z (T A s) a) (Chart.den z (T A s) b))
        rw [List.pairwise_map]
        refine List.Pairwise.imp ?_ (Finset.nodup_toList (Finset.univ : Finset β))
        intro i j hij
        rw [h₂ _ z s hs,h₂ _ z s hs]
        exact hp z s hs hij
  refine ⟨r.presentation,fun θ => ⟨Chart.regular (reg θ),?_⟩⟩
  rw [Chart.spec (reg θ)]
  refine exists_congr fun h => exists_congr fun x => exists_congr fun l => ?_
  let z := Sum.elim θ ![h,x,l]
  have htest (s w : ℤ) (hs : D A s = eval z H) :
      (∀ a ∈ r.tests, Chart.den z (T A s) a ∣ eval (atRoot (atRoot z (T A s)) w) a.2) ↔
      ∀ i, d i s ∣ eval (atRoot (atRoot z (T A s)) w) (test i) := by
    simp only [r,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,true_implies]
    simp only [h₂ _ z s hs]
    rfl
  constructor
  · rintro ⟨y,w,hy,hw,hp',hy₄,hw₃,h⟩
    change y^2 = eval z f at hy
    rw [hf] at hy
    obtain ⟨s,rfl,hs⟩ := characterize_mod ha ha₄ (by decide) hy₄ hy
    exact ⟨s,w,hs,hw,hp',hw₃,(htest s w hs).mp h⟩
  · rintro ⟨s,w,hs,hw,hp',hw₃,h⟩
    refine ⟨T A s,w,?_,hw,hp',(index_mod ha₄ s).1,hw₃,(htest s w hs).mpr h⟩
    change T A s^2 = eval z f
    change D A s = eval z H at hs
    rw [hf,← hs]
    linarith [pell A s]

end Hqq17.Terminal

end

-- Rational.Integer.Inverses
section

/-!
Global mixed-support inverses using equal total slopes.

Write J(s)=2a*s+b. Every factor entering the inverse multiplier
either has slope divisible by the fourfold mixed slope, or has the
same slope as J and is a different half-trace. The first case reduces
to a constant. In the second, multiplication by -D(J) reduces to a
constant. Coprimality at s=1,-1 suffices for the remaining polynomial
divided difference. No simultaneous choice of a primitive divisor is
required. Compare Sun--Xie 2612.00568v1, Lemma 4.1 and (4.10).
-/

namespace Hqq17.Window

open Lucas Finset

/-- A slow multiplier converting a value to a fixed integer modulo K.
Only the constant needs to be inverted in the progression. -/
def FixedResidue (A : ℤ) (K z : ℤ → ℤ) : Prop :=
  ∃ (c : ℤ) (v : ℤ → ℤ), Reduced A v ∧
    (∀ s, v s*z s ≡ c [ZMOD K s]) ∧
    IsCoprime c (K 1) ∧ IsCoprime c (K (-1))

namespace FixedResidue

variable {A : ℤ} {K z w : ℤ → ℤ}

theorem of_congr {c : ℤ} {v : ℤ → ℤ} (hv : Reduced A v)
    (h : ∀ s, v s*z s ≡ c [ZMOD K s])
    (hu : ∀ s, Odd s → IsCoprime (K s) (v s) ∧ IsCoprime (K s) (z s)) :
    FixedResidue A K z := by
  have hh (s : ℤ) (hs : Odd s) : IsCoprime c (K s) := by
    obtain ⟨x,y,he⟩ := ((hu s hs).1.mul_right (hu s hs).2).symm
    obtain ⟨q,hq⟩ := (h s).dvd
    exact ⟨x,y-x*q,by linear_combination he+x*hq⟩
  exact ⟨c,v,hv,h,hh 1 ⟨0,by decide⟩,hh (-1) ⟨-1,by decide⟩⟩

theorem of_constant {c : ℤ} (h : ∀ s, z s ≡ c [ZMOD K s])
    (hu : ∀ s, Odd s → IsCoprime (K s) (z s)) :
    FixedResidue A K z :=
  of_congr (Reduced.const 1) (fun s => by simpa using h s)
    (fun s hs => ⟨isCoprime_one_right,hu s hs⟩)

theorem higherT {J L : ℤ → ℤ} (u v : ℤ) (h : ∀ s, L s = u+4*J s*v)
    (hc : ∀ s, Odd s → IsCoprime (T A (J s)) (T A (L s))) :
    FixedResidue A (fun s => T A (J s)) (fun s => T A (L s)) :=
  of_constant (c := T A u) (fun s => by
    rw [h]
    exact (higher_slope A (J s) v u).1) hc

theorem higherD {J L : ℤ → ℤ} (u v : ℤ) (h : ∀ s, L s = u+4*J s*v)
    (hc : ∀ s, Odd s → Odd (L s)) :
    FixedResidue A (fun s => T A (J s)) (fun s => D A (L s)) :=
  of_constant (c := D A u) (fun s => by
    rw [h]
    exact (higher_slope A (J s) v u).2)
    (fun s hs => (D_odd_T _ _ (hc s hs)).symm)

theorem equalT {J L : ℤ → ℤ} (a b u : ℤ) (hj : ∀ s, J s = a*s+b)
    (h : ∀ s, L s = J s+u)
    (hc : ∀ s, Odd s → IsCoprime (T A (J s)) (T A (L s))) :
    FixedResidue A (fun s => T A (J s)) (fun s => T A (L s)) := by
  have hv : Reduced A (fun s => -D A (J s)) := by
    simp only [hj]
    exact (Reduced.affine _ _ _).2.neg
  refine of_congr (c := D A u) hv (fun s => ?_) (fun s hs =>
    ⟨(T_D_coprime _ _).neg_right,hc s hs⟩)
  rw [h]
  exact equal_slope _ _ _

theorem mul (hz : FixedResidue A K z) (hw : FixedResidue A K w) :
    FixedResidue A K (fun s => z s*w s) := by
  obtain ⟨c,u,hu,h₁,hc,hc'⟩ := hz
  obtain ⟨d,v,hv,h₂,hd,hd'⟩ := hw
  refine ⟨c*d,_,hu.mul hv,fun s => ?_,hc.mul_left hd,hc'.mul_left hd'⟩
  change u s*v s*(z s*w s) ≡ c*d [ZMOD K s]
  rw [show u s*v s*(z s*w s) = u s*z s*(v s*w s) by ring]
  exact (h₁ s).mul (h₂ s)

theorem product {ι : Type} (l : Finset ι) (f : ι → ℤ → ℤ)
    (h : ∀ i ∈ l, FixedResidue A K (f i)) :
    FixedResidue A K (fun s => ∏ i ∈ l, f i s) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact of_constant (c := 1) (fun _ => .refl _) (fun _ _ => isCoprime_one_right)
  | @insert i l hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem invert {a b : ℤ} (hK : ∀ s, K s = T A (2*a*s+b)) (hk : 1 < K 1)
    (hz : FixedResidue A K z) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ M : ℤ, c ∣ M →
      ∃ (p : Polynomial ℤ) (v : ℤ → ℤ), Reduced A v ∧
        ∀ h s : ℤ, D A s = 1+M*h → (p.eval h*v s)*z s ≡ 1 [ZMOD K s] := by
  obtain ⟨c,v,hv,he,hc,hc'⟩ := hz
  have hn : c ≠ 0 := by
    intro h
    obtain ⟨x,y,hxy⟩ := hc
    rw [h,mul_zero,zero_add] at hxy
    have hd : K 1 ∣ 1 := ⟨y,hxy.symm.trans (mul_comm _ _)⟩
    exact hk.not_ge (Int.le_of_dvd (by decide) hd)
  refine ⟨c,hn,fun M hm => ?_⟩
  rw [hK 1,mul_one] at hc
  rw [hK (-1),show 2*a*(-1)+b = -(2*a-b) by ring,T_neg] at hc'
  obtain ⟨p,hp⟩ := mixed_inverse A a b hm hc hc'
  refine ⟨p,v,hv,fun h s hs => ?_⟩
  rw [mul_assoc]
  refine ((he s).mul_left _).trans ?_
  rw [hK]
  exact hp h s hs

/-- One common multiple fixes all progression denominators after
choosing the finite family. -/
theorem simultaneous {ι : Type} [Fintype ι]
    (K z : ι → ℤ → ℤ) (a b : ι → ℤ)
    (hK : ∀ i s, K i s = T A (2*a i*s+b i)) (hk : ∀ i, 1 < K i 1)
    (hz : ∀ i, FixedResidue A (K i) (z i)) :
    ∃ C : ℤ, 0 < C ∧ ∀ M : ℤ, C ∣ M →
      ∃ (p : ι → Polynomial ℤ) (v : ι → ℤ → ℤ), (∀ i, Reduced A (v i)) ∧
      ∀ h s : ℤ, D A s = 1+M*h → ∀ i, ((p i).eval h*v i s)*z i s ≡ 1 [ZMOD K i s] := by
  choose c hn he using fun i => invert (hK i) (hk i) (hz i)
  obtain ⟨C,hC,hc⟩ := Scale.common_multiple c hn
  refine ⟨C,hC,fun M hM => ?_⟩
  choose p v hv hp using fun i => he i M ((hc i).trans hM)
  exact ⟨p,v,hv,fun h s hs i => hp i h s hs⟩

end FixedResidue
/-- An index 2^depth (1+2^row (s-1)). The total slope determines
the cost of the residue representative, while the depth controls
coprimality. -/
structure Label where
  row : ℕ
  depth : ℕ

namespace Label

def level (i : Label) := i.depth+i.row

def index (i : Label) (s : ℤ) : ℤ := 2^i.depth*Scale.parent (2^i.row) s

theorem index_eq (i : Label) (s : ℤ) :
    i.index s = 2^i.level*s + (2^i.depth-2^i.level) := by
  rw [index,Scale.parent,level,pow_add]
  ring

theorem reduced (A : ℤ) (i : Label) :
    Reduced A (fun s => T A (i.index s)) ∧ Reduced A (fun s => D A (i.index s)) := by
  simp only [index_eq]
  exact Reduced.affine _ _ _

theorem growth {A : ℕ} (ha : 1 < A) (i : Label) :
    Growth A (2^i.level) (fun s => T A (i.index s)) ∧
    Growth A (2^i.level) (fun s => D A (i.index s)) := by
  simpa only [index_eq,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide] using
    Growth.affine ha (2^i.level) (2^i.depth-2^i.level)

theorem parent_odd {s : ℤ} (hs : Odd s) (i : Label) :
    Odd (Scale.parent (2^i.row) s) := by
  obtain ⟨q,hq⟩ := hs
  exact ⟨2^i.row*q,by unfold Scale.parent;rw [hq];ring⟩

theorem different (A : ℤ) {i j : Label} (hd : i.depth ≠ j.depth)
    (s : ℤ) (hs : Odd s) : IsCoprime (T A (i.index s)) (T A (j.index s)) := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact distinct_depth A _ _ (parent_odd hs i) h
  · exact (distinct_depth A _ _ (parent_odd hs j) h).symm

theorem shift {i j : Label} (h : i.level+2 ≤ j.level) :
    ∃ u z : ℤ, ∀ s, j.index s = u+4*i.index s*z := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
  refine ⟨2^j.depth-4*2^i.depth*2^n,2^n,fun s => ?_⟩
  rw [index_eq,index_eq,hn,pow_add,pow_add]
  ring

/-- Exact inverse certificates for every other half-trace. -/
theorem inverseT (A : ℤ) {i j : Label} (hd : i.depth ≠ j.depth)
    (h : i.level = j.level ∨ i.level+2 ≤ j.level) :
    FixedResidue A (fun s => T A (i.index s)) (fun s => T A (j.index s)) := by
  rcases h with h | h
  · refine FixedResidue.equalT (2^i.level) (2^i.depth-2^i.level)
      (2^j.depth-2^i.depth) (index_eq i) ?_ (different A hd)
    intro s
    rw [index_eq,index_eq,h]
    ring
  · obtain ⟨u,z,hu⟩ := shift h
    exact FixedResidue.higherT u z hu (different A hd)

theorem inverseD (A : ℤ) {i j : Label} (hd : j.depth = 0)
    (h : i.level+2 ≤ j.level) :
    FixedResidue A (fun s => T A (i.index s)) (fun s => D A (j.index s)) := by
  obtain ⟨u,z,hu⟩ := shift h
  refine FixedResidue.higherD u z hu (fun s hs => ?_)
  rw [index,hd,pow_zero,one_mul]
  exact parent_odd hs j

theorem mask_bounds {A : ℕ} (ha : 1 < A) (i : Label) (u z : ℤ) :
    let n := 2^i.level+2^i.level
    let t := fun s => maskT A (i.index s) u z
    let d := fun s => maskD A (i.index s) u z
    Reduced A t ∧ Reduced A d ∧ Growth A n (fun s => t s) ∧ Growth A n (fun s => d s) := by
  obtain ⟨ht,hd⟩ := reduced A i
  have hr := (Reduced.const (A := (A:ℤ)) (4*z*delta A*D A u)).mul ht
  have hg := Growth.mask_representatives ha (2^i.level) (2^i.depth-2^i.level) u z
  refine ⟨(Reduced.const _).sub (hr.mul hd),(Reduced.const _).add (hr.mul hd),?_⟩
  simpa only [index_eq,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide] using hg

theorem representatives {A : ℕ} (ha : 1 < A) {i j : Label} (h : i.level+2 ≤ j.level) :
    ∃ t d : ℤ → ℤ,
      Reduced A t ∧ Reduced A d ∧
      Growth A (2^i.level+2^i.level) (fun s => t s) ∧
      Growth A (2^i.level+2^i.level) (fun s => d s) ∧
      ∀ s, T A (j.index s) ≡ t s [ZMOD T A (i.index s)^2] ∧
        T A (j.index s) ≡ d s [ZMOD D A (i.index s)^2] := by
  obtain ⟨u,z,hu⟩ := shift h
  obtain ⟨ht,hd,h₁,h₂⟩ := mask_bounds ha i u z
  refine ⟨_,_,ht,hd,h₁,h₂,fun s => ?_⟩
  rw [hu]
  exact ⟨maskT_spec _ _ _ _,maskD_spec _ _ _ _⟩

end Label

/-! The interpolation coefficients are 3Q times the measurement
multipliers. Inactive supports use Y=0; they are ordinary reading,
copying, orientation or normalization supports. -/
namespace Program

variable {β : Type} [Fintype β] [DecidableEq β]

def G (B C : ℤ) (m : β → ℤ) (i : β) := C*B*other m i

def value (A Q B C : ℤ) (m Y : β → ℤ) :=
  trace A (Q*B) (3*Q) m (G B C m) Y

theorem positive {A Q B C : ℤ} (ha : 1 < A) (hq : 0 < Q) (hb : 0 < B) (hc : 0 < C)
    {m : β → ℤ} (hm : ∀ i, 0 < m i) (Y : β → ℤ) : 1 < value A Q B C m Y := by
  have hp : 0 < Q*B*(∏ i, m i) := mul_pos (mul_pos hq hb) (prod_pos fun i _ => hm i)
  have hs : 0 ≤ ∑ i, 3*Q*G B C m i*boosted (m i) (Y i) := by
    apply sum_nonneg
    intro i _
    have hg : 0 < G B C m i :=
      mul_pos (mul_pos hc hb) (prod_pos fun i _ => hm i)
    exact (mul_pos (mul_pos (mul_pos (by decide) hq) hg)
      (boosted_pos (hm i) _)).le
  unfold value trace
  linarith

theorem main {A Q B C : ℤ} (m Y : β → ℤ) :
    value A Q B C m Y ≡ A [ZMOD Q*B] := by
  rw [Int.modEq_comm,Int.modEq_iff_dvd,value,trace,add_sub_right_comm,add_sub_cancel_left]
  apply dvd_add (dvd_mul_right _ _)
  apply dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  exact ⟨3*C*other m i,by unfold G;ring⟩

theorem local_read {A Q B C : ℤ} (m Y : β → ℤ) (i : β) :
    value A Q B C m Y ≡ A+3*Q*G B C m i*Y i [ZMOD m i] := by
  let f (i : β) := 3*Q*G B C m i*boosted (m i) (Y i)
  have h₀ : m i ∣ Q*B*(∏ j, m j) :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem m (mem_univ i)) _
  have h₁ : m i ∣ ∑ j ∈ univ.erase i, f j := by
    apply dvd_sum
    intro j hj
    have hg : m i ∣ G B C m j :=
      dvd_mul_of_dvd_right (other_dvd m (mem_erase.mp hj).1.symm) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg _) _
  have h₂ : f i ≡ 3*Q*G B C m i*Y i [ZMOD m i] :=
    (show boosted (m i) (Y i) ≡ Y i [ZMOD m i] from
      Int.modEq_iff_dvd.mpr ⟨-(Y i^2+1),by unfold boosted;ring⟩).mul_left _
  change A+Q*B*(∏ j,m j)+(∑ j,f j) ≡ _ [ZMOD m i]
  rw [← add_sum_erase _ _ (mem_univ i)]
  simpa only [add_zero] using
    (h₀.modEq_zero_int.add_left A).add (h₂.add h₁.modEq_zero_int)

theorem inactive {A Q B C : ℤ} {m Y : β → ℤ} {i : β} (h : Y i = 0) :
    value A Q B C m Y ≡ A [ZMOD m i] := by
  simpa only [h,mul_zero,add_zero] using local_read (A := A) (Q := Q) (B := B) (C := C) m Y i

theorem active {A Q B C I t : ℤ} {m Y : β → ℤ} {i : β}
    (hu : I*(3*Q*G B C m i) ≡ 1 [ZMOD m i])
    (h : Y i = I*(t-A)) : value A Q B C m Y ≡ t [ZMOD m i] := by
  refine (local_read m Y i).trans ?_
  rw [h,show 3*Q*G B C m i*(I*(t-A))=I*(3*Q*G B C m i)*(t-A) by ring]
  refine ((hu.mul_right (t-A)).add_left A).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

theorem prod_one {α : Type} [Fintype α] {m : α → ℤ}
    (h : ∀ i, m i ≡ 1 [ZMOD 3]) : (∏ i, m i) ≡ 1 [ZMOD 3] := by
  classical
  have ht (s : Finset α) : (∏ i ∈ s, m i) ≡ 1 [ZMOD 3] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi]
      simpa using (h i).mul ih
  exact ht _

theorem mod_three {A Q B C : ℤ} (ha : 3 ∣ A) (hq : Q ≡ 1 [ZMOD 3])
    (hb : B ≡ 1 [ZMOD 3]) {m : β → ℤ} (hm : ∀ i, m i ≡ 1 [ZMOD 3])
    (Y : β → ℤ) : value A Q B C m Y ≡ 1 [ZMOD 3] := by
  have hs : 3 ∣ ∑ i, 3*Q*G B C m i*boosted (m i) (Y i) := by
    apply dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  simpa only [value,trace,one_mul,zero_add,add_zero] using
    (ha.modEq_zero_int.add ((hq.mul hb).mul (prod_one hm))).add hs.modEq_zero_int

end Program

end Hqq17.Window

end

-- Rational.Integer.Grid
section

/-!
The uniform measurement grid. Ordinary sites have depth 0, all other
sites have distinct dyadic depths ≥ 2. Only programmed sites use
unsquared moduli. The slope bound for the masks is independent of the
main level and the weights.
-/

namespace Hqq17.Window

open Finset Lucas

namespace Reduced

variable {ι : Type} {A : ℤ}

theorem sum (I : Finset ι) (f : ι → ℤ → ℤ)
    (h : ∀ i ∈ I, Reduced A (f i)) : Reduced A (fun s => ∑ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem product (I : Finset ι) (f : ι → ℤ → ℤ)
    (h : ∀ i ∈ I, Reduced A (f i)) : Reduced A (fun s => ∏ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i I hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Reduced

namespace Depth

def exponent : Depth → ℕ
  | ordinary => 0
  | trace n => n+2

theorem power_eq (d : Depth) : d.power = (2:ℤ)^d.exponent := by
  cases d <;> rfl

end Depth

structure Grid (n : ℕ) (β : Type) where
  order : Fin n → ℕ
  owner : β → Fin n
  kind : β → Depth
  mixed : β → Bool
  cap : ℕ
  injective : Function.Injective order
  shallow : ∀ i, order i ≤ cap
  bounded : ∀ j, (kind j).exponent + order (owner j) ≤ cap
  different : ∀ j k, j ≠ k → (kind j).exponent = (kind k).exponent →
    kind j = .ordinary ∧ kind k = .ordinary ∧ owner j ≠ owner k
  positive : ∀ j, mixed j → 2 ≤ (kind j).exponent
  levels : ∀ j k, mixed j →
    (kind j).exponent + order (owner j) = (kind k).exponent + order (owner k) ∨
    (kind j).exponent + order (owner j) + 2 ≤ (kind k).exponent + order (owner k)
  ordinary : ∀ j k, mixed j → kind k = .ordinary →
    (kind j).exponent + order (owner j) + 2 ≤ order (owner k)

namespace Grid

variable {n : ℕ} {β : Type} (g : Grid n β)

def parent (s : ℤ) (i : Fin n) := Scale.parent (2^(g.order i)) s
def site (j : β) : Label := ⟨g.order (g.owner j),(g.kind j).exponent⟩
def row (l : ℕ) (i : Fin n) : Label := ⟨g.order i,l-g.order i⟩
def N (A : ℤ) (l : ℕ) (s : ℤ) (i : Fin n) := T A ((g.row l i).index s)
def raw (A s : ℤ) (j : β) := Depth.value A (g.parent s (g.owner j)) (g.kind j)
def modulus (A s : ℤ) (j : β) :=
  if g.mixed j then g.raw A s j else g.raw A s j^2

theorem parent_odd {s : ℤ} (h : Odd s) (i : Fin n) : Odd (g.parent s i) :=
  Label.parent_odd h (g.row 0 i)

theorem active {j : β} (h : g.mixed j) (A s : ℤ) :
    g.modulus A s j = T A ((g.site j).index s) := by
  have hp := g.positive j h
  rw [modulus,ite_eq_left h,raw,site]
  cases he : g.kind j with
  | ordinary => rw [he,Depth.exponent] at hp;omega
  | trace d => rfl

theorem raw_unit {A s : ℤ} (ha : 3 ∣ A) (hs : Odd s) (j : β) :
    IsCoprime 12 (g.modulus A s j) := by
  have h : IsCoprime 12 (g.raw A s j) := Depth.small_unit ha (g.parent_odd hs _) _
  unfold modulus
  split
  · exact h
  · exact h.pow_right

theorem mod_three {A s : ℤ} (ha : 3 ∣ A) (hs : Odd s) (j : β) :
    g.modulus A s j ≡ 1 [ZMOD 3] := by
  by_cases h : g.mixed j
  · have hp := g.positive j h
    rw [modulus,ite_eq_left h,raw]
    cases he : g.kind j with
    | ordinary => rw [he,Depth.exponent] at hp;omega
    | trace d => exact Depth.trace_three ha _ _
  rw [modulus,ite_eq_right h,raw]
  exact Depth.square_three ha (g.parent_odd hs _) _

theorem modulus_pos {A : ℕ} (ha : 1 < A) {s : ℤ} (hs : Odd s) (j : β) :
    0 < g.modulus A s j := by
  by_cases h : g.mixed j
  · rw [g.active h]
    exact T_pos ha _
  rw [modulus,ite_eq_right h,raw]
  exact sq_pos_of_ne_zero (Depth.nonzero ha (g.parent_odd hs _) _)

theorem separated {s : ℤ} (hs : Odd s) (A : ℤ)
    (hc : Pairwise (fun i k => IsCoprime (g.parent s i) (g.parent s k))) :
    Pairwise (fun j k => IsCoprime (g.modulus A s j) (g.modulus A s k)) := by
  intro j k hjk
  have h : Depth.Apart (g.parent s (g.owner j)) (g.parent s (g.owner k))
      (g.kind j) (g.kind k) := by
    have hd := g.different j k hjk
    cases h₁ : g.kind j <;> cases h₂ : g.kind k <;>
      simp only [h₁,h₂,Depth.exponent,Depth.Apart] at hd ⊢
    · exact hc (hd trivial).2.2
    · exact fun eq => by cases (hd (by rw [eq])).1
  have hu : IsCoprime (g.raw A s j) (g.raw A s k) :=
    Depth.disjoint (g.parent_odd hs _) (g.parent_odd hs _) h
  unfold modulus
  split <;> split
  · exact hu
  · exact hu.pow_right
  · exact hu.pow_left
  · exact hu.pow_left.pow_right

theorem reduced (A : ℤ) (j : β) : Reduced A (fun s => g.modulus A s j) := by
  have h : Reduced A (fun s => g.raw A s j) := by
    let a : ℤ := 2^(g.order (g.owner j))
    have he (s) : g.parent s (g.owner j) = a*s+(1-a) := by
      unfold parent Scale.parent a
      ring
    simp only [raw,he]
    exact Depth.reduced _ _ _ _
  by_cases hc : g.mixed j
  · simpa only [modulus,ite_eq_left hc] using h
  · simpa only [modulus,ite_eq_right hc] using h.pow 2

def bound : ℕ := 2^g.cap+2^g.cap

theorem growth {A : ℕ} (ha : 1 < A) (j : β) :
    Growth A g.bound (fun s => g.modulus A s j) := by
  have h : Growth A (2^g.cap) (fun s => g.raw A s j) := by
    have hb : (2:ℕ)^(g.site j).level ≤ 2^g.cap :=
      Nat.pow_le_pow_right (by decide) (g.bounded j)
    obtain ⟨ht,hd⟩ := (g.site j).growth ha
    apply Growth.weaken _ ha hb
    simp only [raw,site,parent]
    simp only [site] at ht hd
    cases he : g.kind j with
    | ordinary =>
      rw [he] at hd
      simpa only [Depth.exponent,Depth.value,Label.index,pow_zero,one_mul] using hd
    | trace d => rw [he] at ht;exact ht
  by_cases hc : g.mixed j
  · simpa only [modulus,bound,ite_eq_left hc] using h.weaken ha (Nat.le_add_right _ (2^g.cap))
  · simpa only [modulus,bound,ite_eq_right hc,sq] using h.mul h ha

theorem high {l : ℕ} (hl : 2*g.cap+2 ≤ l) (i : Fin n) (j : β) :
    (g.site j).level+2 ≤ (g.row l i).level ∧ (g.site j).depth < (g.row l i).depth := by
  have h₁ := g.shallow i
  have h₂ := g.bounded j
  simp only [site,row,Label.level]
  omega

theorem representatives {A : ℕ} (ha : 1 < A) {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    (i : Fin n) (j : β) : ∃ r : ℤ → ℤ, Reduced A r ∧
      Growth A g.bound (fun s => r s) ∧
      ∀ s, g.N A l s i ≡ r s [ZMOD g.modulus A s j] := by
  obtain ⟨t,d,ht,hd,h₁,h₂,h⟩ := Label.representatives ha (g.high hl i j).1
  have hb : (2:ℕ)^(g.site j).level ≤ 2^g.cap := Nat.pow_le_pow_right (by decide) (g.bounded j)
  have hg := Nat.add_le_add hb hb
  have hp (s : ℤ) : g.modulus A s j ∣ g.raw A s j^2 := by
    unfold modulus
    split
    · exact dvd_pow_self _ (by decide)
    · exact dvd_refl _
  cases he : g.kind j with
  | ordinary =>
    refine ⟨d,hd,h₂.weaken ha hg,fun s => (h s).2.of_dvd ?_⟩
    have hh := hp s
    rw [raw,he] at hh
    rw [site,he]
    simpa only [Depth.exponent,Depth.value,Label.index,pow_zero,one_mul,parent] using hh
  | trace k =>
    refine ⟨t,ht,h₁.weaken ha hg,fun s => (h s).1.of_dvd ?_⟩
    have hh := hp s
    rw [raw,he] at hh
    rw [site,he]
    exact hh

/-- Every main index has an inverse with a fixed residue at each
mixed site, independent of the variable index s. -/
theorem main_residue (A : ℤ) {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    {j : β} (hj : g.mixed j) (i : Fin n) :
    FixedResidue A (fun s => g.modulus A s j) (fun s => g.N A l s i) := by
  simp only [g.active hj,N]
  exact Label.inverseT A (g.high hl i j).2.ne (.inr (g.high hl i j).1)

theorem site_residue (A : ℤ) {j : β} (hj : g.mixed j) {k : β} (hjk : j ≠ k) :
    FixedResidue A (fun s => g.modulus A s j) (fun s => g.modulus A s k) := by
  have hne : (g.site j).depth ≠ (g.site k).depth := by
    intro he
    have h := (g.different j k hjk he).1
    have hp := g.positive j hj
    rw [h,Depth.exponent] at hp
    omega
  have h : FixedResidue A (fun s => T A ((g.site j).index s)) (fun s => g.raw A s k) := by
    cases he : g.kind k with
    | ordinary =>
      have h₁ : (g.site k).depth = 0 := by simp [site,he,Depth.exponent]
      have h₂ : (g.site j).level+2 ≤ (g.site k).level := by
        simpa only [site,Label.level,he,Depth.exponent,zero_add] using g.ordinary j k hj he
      have hd := Label.inverseD A h₁ h₂
      simp only [raw,he]
      simp only [site,he] at hd
      simpa only [site,Depth.exponent,Depth.value,Label.index,pow_zero,one_mul,parent] using hd
    | trace k' =>
      have ht := Label.inverseT A hne (g.levels j k hj)
      simp only [raw,he]
      simp only [site,he] at ht
      exact ht
  simp only [g.active hj]
  by_cases hk : g.mixed k
  · simpa only [modulus,ite_eq_left hk] using h
  · simpa only [modulus,ite_eq_right hk,sq] using h.mul h

variable [Fintype β] [DecidableEq β]

def B (A : ℤ) (l : ℕ) (s : ℤ) := ∏ i, g.N A l s i

def multiplier (A Q : ℤ) (l : ℕ) (s : ℤ) (j : β) :=
  3*Q*Program.G (g.B A l s) (2^n) (g.modulus A s) j

theorem multiplier_residue {A Q : ℤ} (ha : 3 ∣ A) (hq : ∃ k : ℕ, Q = 2^k)
    {l : ℕ} (hl : 2*g.cap+2 ≤ l) {j : β} (hj : g.mixed j) :
    FixedResidue A (fun s => g.modulus A s j) (fun s => g.multiplier A Q l s j) := by
  have hc (s) (hs : Odd s) := (g.raw_unit ha hs j).symm
  have h₂ (s) (hs : Odd s) : IsCoprime (g.modulus A s j) 2 :=
    (hc s hs).of_isCoprime_of_dvd_right (by decide)
  have h₁ : FixedResidue A (fun s => g.modulus A s j) (fun _ => 3*Q) := by
    obtain ⟨k,rfl⟩ := hq
    exact FixedResidue.of_constant (c := 3*2^k) (fun _ => .refl _)
      (fun s hs => ((hc s hs).of_isCoprime_of_dvd_right (by decide : (3:ℤ) ∣ 12)).mul_right
        (h₂ s hs).pow_right)
  have h₃ : FixedResidue A (fun s => g.modulus A s j) (fun _ => 2^n) :=
    FixedResidue.of_constant (c := 2^n) (fun _ => .refl _) fun s hs => (h₂ s hs).pow_right
  have h₄ := FixedResidue.product univ (fun i s => g.N A l s i)
    (fun i _ => g.main_residue A hl hj i)
  have h₅ := FixedResidue.product (univ.erase j) (fun k s => g.modulus A s k)
    (fun _ h => g.site_residue A hj (mem_erase.mp h).1.symm)
  exact h₁.mul ((h₃.mul h₄).mul h₅)

def cost := Fintype.card β*g.bound+g.bound+g.bound

/-- A read may itself carry a shallow trace or ordinate. Reserve one
extra shallow slope for it, independently of all integer coefficients. -/
theorem mask_family {A : ℕ} (ha : 1 < A) (ha₃ : 3 ∣ (A:ℤ)) {l : ℕ} (hl : 2*g.cap+2 ≤ l)
    (w : ℤ → Fin n → β → ℤ)
    (hw : ∀ i j, Reduced A (fun s => w s i j))
    (hw' : ∀ i j, Growth A g.bound (fun s => w s i j)) :
    ∃ V : ℤ → Fin n → ℤ,
      (∀ i, Reduced A (fun s => V s i)) ∧
      (∀ i, Growth A g.cost (fun s => V s i)) ∧
      (∀ s, Odd s → ∀ i, ∃ a : ℤ, V s i = 2^i.val*(2*a+1)) ∧
      ∀ (s : ℤ) (d : Fin n → ℤ) (j : β),
        readSum (g.N A l s) (V s) d ≡
          Program.G (g.B A l s) (2^n) (g.modulus A s) j * ∑ i, w s i j*d i
            [ZMOD g.modulus A s j] := by
  choose r hr hg he using g.representatives ha hl
  let R (s : ℤ) (i : Fin n) (j : β) := r i j s
  let v (i : Fin n) : ℤ := 2^i.val
  let V (s : ℤ) := mask (g.modulus A s) (R s) (w s) (2^n) v
  refine ⟨V,?_,?_,?_,?_⟩
  · intro i
    have hp (t : Finset β) := Reduced.product t (fun j s => g.modulus A s j)
      (fun j _ => g.reduced A j)
    have hh := Reduced.sum univ
      (fun j s => other (g.modulus A s) j * R s i j * w s i j)
      (fun j _ => ((hp (univ.erase j)).mul (hr i j)).mul (hw i j))
    exact ((Reduced.const (2^n)).mul hh).add ((Reduced.const (v i)).mul (hp univ))
  · intro i
    have hp (I : Finset β) : Growth A (Fintype.card β*g.bound)
        (fun s => ∏ j ∈ I, g.modulus A s j) :=
      (Growth.prod ha I (fun j s => g.modulus A s j) (fun j _ => g.growth ha j)).weaken ha
        (Nat.mul_le_mul_right _ (card_le_univ I))
    have hh := Growth.sum ha univ
      (fun j s => other (g.modulus A s) j * R s i j * w s i j)
      (fun j _ => ((hp (univ.erase j)).mul (hg i j) ha).mul (hw' i j) ha)
    exact (hh.left ha (2^n)).add (((hp univ).left ha (v i)).weaken ha
      ((Nat.le_add_right _ g.bound).trans (Nat.le_add_right _ g.bound))) ha
  · intro s hs i
    have ho : Odd (∏ j, g.modulus A s j) := by
      have ht (j : β) : Odd (g.modulus A s j) := by
        have hh := (g.raw_unit ha₃ hs j).of_isCoprime_of_dvd_left (by decide : (2:ℤ) ∣ 12)
        rw [← Int.not_even_iff_odd]
        intro h
        have hd := even_iff_two_dvd.mp h
        obtain ⟨a,b,hb⟩ := hh
        have hu : (2:ℤ) ∣ 1 := hb ▸ dvd_add (dvd_mul_left _ a) (dvd_mul_of_dvd_right hd _)
        exact (by decide : ¬(2:ℤ) ∣ 1) hu
      have hprod (t : Finset β) : Odd (∏ j ∈ t, g.modulus A s j) := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert i t hi ih => rw [prod_insert hi];exact (ht i).mul ih
      exact hprod univ
    exact mask_dyadic (g.modulus A s) (R s) (w s) ho i
  · intro s d j
    exact measurement (g.N A l s) (g.modulus A s) (R s) (w s) (2^n) v d j
      (fun i => he i j s)

end Grid
end Hqq17.Window

end
