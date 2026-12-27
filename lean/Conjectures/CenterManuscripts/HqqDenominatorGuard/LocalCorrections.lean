import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
namespace HqqTwin.Lift

/-- Allowed prime divisors of denominators. -/
def Splits (p q : ℕ) : Prop :=
  q ≠ 2 ∧ (p : ZMod q) ≠ 0 ∧ IsSquare (p : ZMod q)

def Safe (p : ℕ) (d : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → (d : ZMod q) = 0 → Splits p q

variable {p q : ℕ} {a b : ℤ}

lemma safe_one (p : ℕ) : Safe p 1 := by
  intro q hq h
  let _ : Fact q.Prime := ⟨hq⟩
  simp at h

lemma Safe.mul (ha : Safe p a) (hb : Safe p b) : Safe p (a*b) := by
  intro q hq h
  let _ : Fact q.Prime := ⟨hq⟩
  rw [Int.cast_mul, mul_eq_zero] at h
  exact h.elim (ha q hq) (hb q hq)

lemma Safe.of_dvd (hb : Safe p b) (hd : a ∣ b) : Safe p a := by
  intro q hq ha
  exact hb q hq ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mpr
    (((ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha).trans hd))

lemma Safe.ne_zero (ha : Safe p a) : a ≠ 0 := by
  intro he
  exact (ha 2 Nat.prime_two (by rw [he,Int.cast_zero])).1 rfl

lemma crt {m n : ℕ} (h : m.Coprime n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  obtain ⟨u,v,hu⟩ := h.isCoprime
  refine ⟨v*n*x+u*m*y,Int.modEq_iff_dvd.mpr ⟨u*(x-y),?_⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(y-x),?_⟩⟩
  · linear_combination -x * hu
  · linear_combination -y * hu

/-- One elementary lifting step for any quadratic, including the linear case. -/
private lemma next_root [Fact q.Prime] (A B C x : ℤ) {k : ℕ} (hk : 0 < k)
    (hv : (q : ℤ)^k ∣ A*x^2+B*x+C)
    (hd : 2*(A : ZMod q)*x+B ≠ 0) :
    ∃ y : ℤ, (y : ZMod q) = x ∧ (q : ℤ)^(k+1) ∣ A*y^2+B*y+C := by
  obtain ⟨c,hc⟩ := hv
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective
    (-(c : ZMod q) / (2*(A : ZMod q)*(x : ZMod q)+(B : ZMod q)))
  have hdiv : (q : ℤ) ∣ c+(2*A*x+B)*t+A*(q:ℤ)^k*t^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self, zero_pow hk.ne', ht, mul_div_cancel₀ _ hd]
    ring
  refine ⟨x+(q:ℤ)^k*t,?_,?_⟩
  · push_cast
    rw [ZMod.natCast_self,zero_pow hk.ne',zero_mul,add_zero]
  · rw [pow_succ]
    convert mul_dvd_mul_left ((q : ℤ)^k) hdiv using 1
    linear_combination hc

lemma lift_quad [Fact q.Prime] (A B C : ℤ) (a : ZMod q)
    (ha : (A : ZMod q)*a^2+B*a+C = 0) (hd : 2*(A : ZMod q)*a+B ≠ 0)
    (k : ℕ) (hk : 0 < k) :
    ∃ x : ℤ, (x : ZMod q) = a ∧ (q : ℤ)^k ∣ A*x^2+B*x+C := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨x,hx⟩ := ZMod.intCast_surjective a
    refine ⟨x,hx,?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [hx]
  | succ k hk ih =>
    obtain ⟨x,hx,hv⟩ := ih
    obtain ⟨y,hy,hv'⟩ := next_root A B C x hk hv (by rwa [hx])
    exact ⟨y,hy.trans hx,hv'⟩

lemma root_pow (hq : q.Prime) (hs : Splits p q) (k : ℕ) (hk : 0 < k) :
    ∃ x : ℤ, (↑(q^k : ℕ) : ℤ) ∣ x^2-p := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨h2,hp,a,ha⟩ := hs
  have hq2 : 2 < q := by have := hq.two_le; omega
  have h2' : (2 : ZMod q) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp (Nat.not_dvd_of_pos_of_lt (by decide) hq2)
  have ha' : a ≠ 0 := by intro h; apply hp; rw [ha,h,zero_mul]
  have hzero : (↑(1:ℤ) : ZMod q)*a^2+(0:ℤ)*a+(↑(-(p:ℤ)) : ZMod q) = 0 := by
    push_cast
    rw [ha]
    ring
  obtain ⟨x,_,hx⟩ := lift_quad 1 0 (-(p:ℤ)) a hzero
    (by simpa using mul_ne_zero h2' ha') k hk
  exact ⟨x,by simpa [sub_eq_add_neg] using hx⟩

lemma sqrt_mod (p n : ℕ) (hn : n ≠ 0) (hs : Safe p n) :
    ∃ x : ℤ, (n : ℤ) ∣ x^2-p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one => exact ⟨0,by simp⟩
  | prime_pow q k hq hk =>
    have hd : q ∣ q^k := dvd_pow_self _ hk.ne'
    exact root_pow hq (hs q hq (by rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]; exact hd)) k hk
  | coprime m n hm hn' hmn ih₁ ih₂ =>
    rw [Nat.cast_mul] at hs ⊢
    obtain ⟨x,hx⟩ := ih₁ (by omega) (hs.of_dvd (dvd_mul_right _ _))
    obtain ⟨y,hy⟩ := ih₂ (by omega) (hs.of_dvd (dvd_mul_left _ _))
    obtain ⟨z,hz,hz'⟩ := crt hmn x y
    refine ⟨z,hmn.isCoprime.mul_dvd ?_ ?_⟩
    · rw [← Int.modEq_zero_iff_dvd]
      exact ((hz.pow 2).sub_right _).trans (Int.modEq_zero_iff_dvd.mpr hx)
    · rw [← Int.modEq_zero_iff_dvd]
      exact ((hz'.pow 2).sub_right _).trans (Int.modEq_zero_iff_dvd.mpr hy)

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

open Finset

section Residues
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def frac (r x : F) : F := x / (1-r*x^2)

private def fiber (r a : F) := univ.filter (fun x => frac r x = a)

omit [Fintype F] [DecidableEq F] in
lemma denom_ne {r : F} (hr : ¬ IsSquare r) (x : F) : 1-r*x^2 ≠ 0 := by
  intro h
  have he : r*x^2 = 1 := (sub_eq_zero.mp h).symm
  have hx : x ≠ 0 := by intro he'; simp [he'] at he
  apply hr
  refine ⟨x⁻¹, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hx)
  rw [he, ← pow_two x⁻¹, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hx)]

private lemma fiber_pair {r a x y : F} (hr : ¬ IsSquare r)
    (hx : x ∈ fiber r a) (hy : y ∈ fiber r a) :
    x = y ∨ 1 + r * x * y = 0 := by
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [frac, frac, div_eq_div_iff (denom_ne hr x) (denom_ne hr y)] at he
  rw [← sub_eq_zero (a := x) (b := y), ← mul_eq_zero]
  linear_combination he

private lemma fiber_bound {r : F} (hr : ¬ IsSquare r) (a : F) :
    (fiber r a).card ≤ 2 := by
  rcases (fiber r a).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  apply le_trans _ (show ({x, -(r*x)⁻¹} : Finset F).card ≤ 2 from card_le_two)
  apply card_le_card
  intro y hy
  simp only [mem_insert, mem_singleton]
  rcases fiber_pair hr hx hy with h | h
  · exact Or.inl h.symm
  right
  have hne : r*x ≠ 0 := by intro e; simp [e] at h
  apply mul_left_cancel₀ hne
  rw [mul_neg, mul_inv_cancel₀ hne]
  linear_combination h

private lemma fiber_regular {r a : F} (hr : ¬ IsSquare r)
    (h : 1 < (fiber r a).card) : ∃ x, frac r x = a ∧ 1+r*x^2 ≠ 0 := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp h
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  have hxy := (fiber_pair hr hx hy).resolve_left hne
  intro he
  have hne' : r*x ≠ 0 := by intro e; simp [e] at hxy
  apply hne
  apply mul_left_cancel₀ hne'
  rw [pow_two, ← mul_assoc] at he
  exact add_left_cancel (he.trans hxy.symm)

/-- In the nonsplit residue field every target has a representation with
a noncritical first parameter. The extra point comes from the fiber at zero. -/
theorem frac_pair {r : F} (hr : ¬ IsSquare r) (b : F) :
    ∃ x y : F, frac r x + frac r y = b ∧ 1 + r*x^2 ≠ 0 := by
  by_contra h
  have small (a : F) (hy : (fiber r (b-a)).Nonempty) : (fiber r a).card ≤ 1 := by
    by_contra! hbig
    obtain ⟨x,hx,hrg⟩ := fiber_regular hr hbig
    obtain ⟨y,hy⟩ := hy
    exact h ⟨x,y,by rw [hx,(mem_filter.mp hy).2]; ring,hrg⟩
  have bound (a : F) : (fiber r a).card + (fiber r (b-a)).card ≤ 2 := by
    rcases (fiber r a).eq_empty_or_nonempty with he | ha
    · simpa [he] using fiber_bound hr (b-a)
    rcases (fiber r (b-a)).eq_empty_or_nonempty with he | hy
    · simpa [he] using fiber_bound hr a
    have h₁ := small a hy
    have h₂ := small (b-a) (by simpa only [sub_sub_cancel] using ha)
    omega
  have hempty : fiber r (b-0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact h ⟨0,y,by rw [(mem_filter.mp hy).2]; simp [frac],by simp⟩
  have hzero : (fiber r 0).card ≤ 1 := by
    refine card_le_one_iff.mpr ?_
    intro x y hx hy
    have zero (u : F) (hu : u ∈ fiber r 0) : u = 0 :=
      (div_eq_zero_iff.mp (mem_filter.mp hu).2).resolve_right (denom_ne hr u)
    rw [zero x hx, zero y hy]
  have hlt : (∑ a : F, ((fiber r a).card + (fiber r (b-a)).card)) < ∑ _a : F, 2 := by
    refine sum_lt_sum (fun i _ => bound i) ⟨0,mem_univ _,?_⟩
    rw [hempty, card_empty]
    omega
  have hs : (∑ a : F, (fiber r a).card) = Fintype.card F :=
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := frac r)
      (fun _ _ => mem_univ _)).symm.trans (card_univ)
  have hs' : (∑ a : F, (fiber r (b-a)).card) = Fintype.card F :=
    (Equiv.subLeft b).sum_comp (fun a => (fiber r a).card) |>.trans hs
  rw [sum_add_distrib, hs, hs', sum_const, card_univ, smul_eq_mul] at hlt
  omega

end Residues

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

def den {R : Type} [CommRing R] (r x : R) := 1-r*x^2

/-- Numerator after subtracting the two simple fractions from A/B. -/
def residual {R : Type} [CommRing R] (r A B x y : R) :=
  (A * den r y - B*y) * den r x - B * den r y * x

lemma cast_residual {q : ℕ} (r A B x y : ℤ) :
    (↑(residual r A B x y) : ZMod q) = residual (r : ZMod q) A B x y := by
  simp [residual, den]

variable {p q : ℕ} {A B : ℤ}

private lemma start_pair [Fact q.Prime] (hs : ¬ Splits p q)
    (hA : 2 ∣ A) (hB : Safe p B) :
    ∃ x y : ZMod q, residual (p : ZMod q) A B x y = 0 ∧
      den (p : ZMod q) x ≠ 0 ∧ den (p : ZMod q) y ≠ 0 ∧ 1+p*x^2 ≠ 0 ∧
      (q = 2 → x = 0 ∧ y = 0) := by
  have hb : (B : ZMod q) ≠ 0 := fun he => hs (hB q Fact.out he)
  by_cases hq : q = 2
  · subst q
    have ha : (A : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hA)
    exact ⟨0,0,by simp [residual,den,ha]⟩
  by_cases hp : (p : ZMod q) = 0
  · exact ⟨(A:ZMod q)/B,0,by simp [residual,den,hp,hq,mul_div_cancel₀ _ hb]⟩
  have hn : ¬ IsSquare (p : ZMod q) := fun he => hs ⟨hq,hp,he⟩
  obtain ⟨x,y,hxy,hreg⟩ := frac_pair hn ((A:ZMod q)/B)
  have hx := denom_ne hn x
  have hy := denom_ne hn y
  refine ⟨x,y,?_,hx,hy,hreg,fun he => (hq he).elim⟩
  rw [frac,frac,div_add_div _ _ hx hy, div_eq_div_iff (mul_ne_zero hx hy) hb] at hxy
  unfold residual den
  linear_combination -hxy

private lemma start_derivative [Fact q.Prime] {x y : ZMod q} (hs : ¬ Splits p q)
    (hB : Safe p B) (he : residual (p : ZMod q) A B x y = 0)
    (hy : den (p : ZMod q) y ≠ 0) (hr : 1+p*x^2 ≠ 0) :
    2 * (-(p:ZMod q)*(A * den (p:ZMod q) y - B*y)) * x +
      (-(B:ZMod q) * den (p:ZMod q) y) ≠ 0 := by
  have hb : (B : ZMod q) ≠ 0 := fun e => hs (hB q Fact.out e)
  intro h
  apply mul_ne_zero (mul_ne_zero hb hy) hr
  unfold residual den at he
  unfold den at h ⊢
  linear_combination -(1-(p:ZMod q)*x^2)*h - 2*p*x*he

private lemma local_adjust (hq : q.Prime) (hs : ¬ Splits p q)
    (hA : 2 ∣ A) (hB : Safe p B) (k : ℕ) (hk : 0 < k) :
    ∃ x y : ℤ, (q:ℤ)^k ∣ residual (p:ℤ) A B x y ∧
      (q = 2 → 2 ∣ x ∧ 2 ∣ y) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,y,he,_,hy,hr,h2⟩ := start_pair hs hA hB
  have hd := start_derivative hs hB he hy hr
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective y
  let C := A * den (p:ℤ) v - B*v
  let D := -B * den (p:ℤ) v
  have hc : (C : ZMod q) = (A:ZMod q) * den (p:ZMod q) (v:ZMod q) -
      (B:ZMod q)*(v:ZMod q) := by simp [C,den]
  have hd' : (D : ZMod q) = -(B:ZMod q) * den (p:ZMod q) (v:ZMod q) := by simp [D,den]
  have hzero : (↑(-(p:ℤ)*C) : ZMod q)*x^2+D*x+C = 0 := by
    rw [Int.cast_mul,Int.cast_neg,Int.cast_natCast,hc,hd']
    unfold residual den at he
    unfold den
    linear_combination he
  obtain ⟨u,hu,hval⟩ := lift_quad (-(p:ℤ)*C) D C x hzero
    (by rw [Int.cast_mul,Int.cast_neg,Int.cast_natCast,hc,hd']; exact hd) k hk
  refine ⟨u,v,?_,?_⟩
  · convert hval using 1
    unfold C D residual den
    ring
  · intro hq2
    obtain ⟨hx,hy'⟩ := h2 hq2
    have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp (hu.trans hx)
    have hv' := (ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp hy'
    simpa [hq2] using And.intro hu' hv'

lemma adjust (hA : 2 ∣ A) (hB : Safe p B) (n : ℕ) (hn : n ≠ 0) :
    ∃ x y s : ℤ, Safe p s ∧ (n:ℤ) ∣ s * residual (p:ℤ) A B x y ∧
      (2 ∣ (n:ℤ) → 2 ∣ x ∧ 2 ∣ y) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one => exact ⟨0,0,1,safe_one _,by simp⟩
  | prime_pow q k hq hk =>
    by_cases hs : Splits p q
    · refine ⟨0,0,(↑(q^k:ℕ):ℤ),?_,dvd_mul_right _ _,by simp⟩
      intro l hl he
      rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff] at he
      rwa [(Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow he)]
    obtain ⟨x,y,hxy,h2⟩ := local_adjust hq hs hA hB k hk
    refine ⟨x,y,1,safe_one _,by simpa using hxy,?_⟩
    intro h
    have hd : 2 ∣ q^k := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow hd)).symm
  | coprime m n hm hn' hmn ih₁ ih₂ =>
    obtain ⟨x,y,s,hs,hxy,h2⟩ := ih₁ (by omega)
    obtain ⟨u,v,t,ht,huv,h2'⟩ := ih₂ (by omega)
    obtain ⟨a,hax,hau⟩ := crt hmn x u
    obtain ⟨b,hby,hbv⟩ := crt hmn y v
    rw [Nat.cast_mul]
    refine ⟨a,b,s*t,hs.mul ht,hmn.isCoprime.mul_dvd ?_ ?_,?_⟩
    · have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hxy
      rw [Int.cast_mul,cast_residual] at he
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul,Int.cast_mul,cast_residual,
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hax,(ZMod.intCast_eq_intCast_iff _ _ _).mpr hby]
      rw [mul_right_comm,he,zero_mul]
    · have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr huv
      rw [Int.cast_mul,cast_residual] at he
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul,Int.cast_mul,cast_residual,
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hau,(ZMod.intCast_eq_intCast_iff _ _ _).mpr hbv]
      rw [mul_assoc,he,mul_zero]
    · intro hd
      have hp2 : Prime (2:ℤ) := by norm_num
      rcases hp2.dvd_or_dvd hd with h | h
      · obtain ⟨hx,hy⟩ := h2 h
        exact ⟨(hax.of_dvd h).dvd_iff.mpr hx,(hby.of_dvd h).dvd_iff.mpr hy⟩
      · obtain ⟨hu,hv⟩ := h2' h
        exact ⟨(hau.of_dvd h).dvd_iff.mpr hu,(hbv.of_dvd h).dvd_iff.mpr hv⟩

end HqqTwin.Lift
end

section
namespace HqqTwin.Lift

variable {p q : ℕ} {w : ℚ}

private lemma unit_numerator (hp : p.Prime) (hw : w ≠ 0) (hv : padicValRat p w = 0) :
    (w.num : ZMod p) ≠ 0 := by
  have h : padicValInt p w.num = 0 := by
    rcases w.num_or_den_zero_padicVal hp with he | he
    · exact he
    rw [padicValRat_def,he] at hv
    omega
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ((padicValInt.eq_zero_iff.mp h).resolve_left hp.ne_one).resolve_left
    (fun he => hw (Rat.zero_of_num_zero he))

private lemma coprime_coordinates (w : ℚ) (hq : q.Prime) (hx : (w.num : ZMod q) = 0)
    (hy : (w.den : ZMod q) = 0) : False := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨a,b,h⟩ := w.isCoprime_num_den
  have he := congrArg (fun x : ℤ => (x : ZMod q)) h
  simp [hx,hy] at he

private lemma four_cancel (x : ℤ) (h : 4*(x:ZMod 8) = 0) : (x:ZMod 2) = 0 := by
  have he : (8 : ℤ) ∣ 4*x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (4*x) 8).mp
    push_cast
    exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

private lemma no_eight (w : ℚ) (hm : p % 8 = 5) :
    ¬ (8 : ℤ) ∣ w.num^2 - p*(w.den:ℤ)^2 := by
  have h8 : (p:ZMod 8) = 5 := by
    have h : p ≡ 5 [MOD 8] := hm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have table : ∀ x y : ZMod 8, x^2 - 5*y^2 = 0 → 4*x = 0 ∧ 4*y = 0 := by decide
  intro he
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr he
  push_cast at hc
  rw [h8] at hc
  obtain ⟨hx,hy⟩ := table _ _ hc
  exact coprime_coordinates w Nat.prime_two (four_cancel _ hx)
    (by simpa using four_cancel (w.den:ℤ) (by simpa using hy))

private lemma remove_twos (c : ℤ) (h : ¬8 ∣ c) :
    ∃ t a b : ℤ, c = t*b ∧ 8 = t*a ∧ 2 ∣ a ∧ ¬2 ∣ b := by
  by_cases h4 : 4 ∣ c
  · obtain ⟨b,hb⟩ := h4
    exact ⟨4,2,b,hb,by norm_num,dvd_refl _,by omega⟩
  by_cases h2 : 2 ∣ c
  · obtain ⟨b,hb⟩ := h2
    exact ⟨2,4,b,hb,by norm_num,by norm_num,by omega⟩
  exact ⟨1,8,c,by simp,by norm_num,by norm_num,h2⟩

private lemma split_divisor (hp : p.Prime) (hw : w ≠ 0) (hv : padicValRat p w = 0)
    (hq : q.Prime) (hne : q ≠ 2) (hc : (q:ℤ) ∣ w.num^2-p*(w.den:ℤ)^2) :
    Splits p q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hc
  push_cast at he
  have heq := sub_eq_zero.mp he
  have hpq : (p:ZMod q) ≠ 0 := by
    intro hz
    have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    subst q
    rw [hz,zero_mul] at heq
    exact pow_ne_zero 2 (unit_numerator hp hw hv) heq
  have hden : (w.den:ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at heq
    exact coprime_coordinates w hq (sq_eq_zero_iff.mp heq) h
  refine ⟨hne,hpq,(w.num:ZMod q)/w.den,?_⟩
  rw [← pow_two,div_pow,heq,mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]

/-- Multiplying by eight absorbs the possible denominator at 2 and still
leaves an even numerator. -/
theorem test_input (hp : p.Prime) (hm : p % 8 = 5)
    (hw : w ≠ 0) (hv : padicValRat p w = 0) :
    w^2-(p:ℚ) ≠ 0 ∧ ∃ A B : ℤ, 2 ∣ A ∧ Safe p B ∧
      8*(1-1/(w^2-(p:ℚ))) = (A:ℚ)/B := by
  let c := w.num^2 - (p:ℤ)*(w.den:ℤ)^2
  have hc8 := no_eight w hm
  have hc : c ≠ 0 := by intro h; apply hc8; change (8:ℤ) ∣ c; rw [h]; exact dvd_zero _
  have hc' : (c:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hd : (w.den:ℚ) ≠ 0 := by positivity
  have hform : w^2-(p:ℚ) = (c:ℚ)/w.den^2 := by
    unfold c
    push_cast
    apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
    rw [sub_mul,← mul_pow,Rat.mul_den_eq_num]
  obtain ⟨t,a,b,hb,ha,ha2,hb2⟩ := remove_twos c hc8
  have hsafe : Safe p b := by
    intro q hq hz
    have hqb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
    exact split_divisor hp hw hv hq (by intro h; subst q; exact hb2 (by simpa using hqb))
      (show (q:ℤ) ∣ c by rw [hb]; exact dvd_mul_of_dvd_right hqb _)
  rw [hform]
  refine ⟨div_ne_zero hc' (pow_ne_zero 2 hd),8*b-a*(w.den:ℤ)^2,b,
    dvd_sub (dvd_mul_of_dvd_left (by norm_num : (2:ℤ) ∣ 8) b)
      (dvd_mul_of_dvd_left ha2 _),hsafe,?_⟩
  have hba : (8:ℚ)*b = a*(c:ℚ) := by
    have he : 8*b = a*c := by rw [hb,ha]; ring
    exact_mod_cast he
  have hbn : (b:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsafe.ne_zero
  push_cast
  rw [one_div, inv_div]
  field_simp
  linear_combination -(w.den:ℚ)^2*hba

end HqqTwin.Lift
end
