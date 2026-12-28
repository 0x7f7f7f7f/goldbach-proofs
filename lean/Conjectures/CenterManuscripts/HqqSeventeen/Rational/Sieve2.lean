import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Sieve1
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.MainProof

-- Rational.Align.Tail
section

/-!
Above the sieve cutoff Y, each nonzero integer of size at most Y^16384
has at most 16384 relevant prime factors. After fixing three coordinates,
the fourth belongs to at most four residues per relevant prime. This
also handles primes exceeding the side length of the coordinate box.
-/

namespace Hqq17.Align.Sift

open Finset HqqTwin.RowProof Probe Filter
open scoped Classical
noncomputable section

def divisors (Y n : ℕ) := n.primeFactors.filter fun q => Y < q

private theorem mem_divisors {Y n q : ℕ} (hp : q.Prime) (h : Y < q)
    (hn : 0 < n) (hd : q ∣ n) : q ∈ divisors Y n :=
  mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,h⟩

private theorem divisors_card {Y n : ℕ} (hy : 1 < Y) (hn : n ≤ Y^16384) :
    (divisors Y n).card ≤ 16384 := by
  by_cases h : n = 0
  · simp [divisors,h]
  have hd : (∏ q ∈ divisors Y n, q) ∣ n :=
    prod_primes_dvd n (fun q hq => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors
      (mem_filter.mp hq).1)) (fun q hq => Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
  have h₁ : Y^(divisors Y n).card ≤ n := by
    rw [← prod_const]
    exact (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun q hq => (mem_filter.mp hq).2.le)).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  exact (pow_le_pow_iff_right₀ hy).mp (h₁.trans hn)

private def plus (z : Coord) := norm z + 1 + 2*z.1
private def minus (z : Coord) := norm z + 1 - 2*z.1

private theorem margin (z : Coord) : 2*z.1 ≤ norm z + 1 := by
  unfold norm
  rcases Nat.eq_zero_or_pos z.1 with h | h
  · rw [h]
    omega
  nlinarith only [h,Nat.zero_le (z.2^2)]

private theorem margin_strict {z : Coord} (hz : 1 < norm z) : 2*z.1 < norm z + 1 := by
  have h := margin z
  by_contra! he
  have hh : norm z+1 = 2*z.1 := le_antisymm he h
  have hx : 2 ≤ z.1 := by omega
  unfold norm at hh
  nlinarith only [hx,hh,Nat.zero_le (z.2^2)]

private theorem divisibility {q : ℕ} {z : Coord} (h : strike q z) :
    q ∣ plus z ∨ q ∣ minus z := by
  rcases h with he | he
  · right
    have hd := Int.modEq_iff_dvd.mp he
    have hu : (q : ℤ) ∣ ((minus z : ℕ) : ℤ) := by
      unfold minus
      rw [Nat.cast_sub (margin z)]
      push_cast
      exact hd
    exact_mod_cast hu
  left
  have hd := Int.modEq_iff_dvd.mp he
  have hu : (q : ℤ) ∣ ((plus z : ℕ) : ℤ) := by
    apply dvd_neg.mp
    unfold plus
    push_cast
    rwa [neg_add,← sub_eq_add_neg]
  exact_mod_cast hu

private theorem double_divisor {q : ℕ} (hp : q.Prime) (hq : 2 < q)
    {z : Coord} (h : strikeBoth q z) : q ∣ z.2^2+1 := by
  obtain ⟨h,hp1⟩ := h
  have hx : q ∣ 2*z.1 := by
    rcases divisibility h with ha | hb
    · exact (Nat.dvd_add_right hp1).mp ha
    have he : q ∣ minus z + 2*z.1 := by
      rw [minus,Nat.sub_add_cancel (margin z)]
      exact hp1
    exact (Nat.dvd_add_right hb).mp he
  have hx' := (hp.dvd_mul.mp hx).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hq)
  unfold norm at hp1
  rw [add_assoc] at hp1
  exact (Nat.dvd_add_right (dvd_pow hx' (by decide : 2 ≠ 0))).mp hp1

private def roots (q : ℕ) (a : ZMod q) (R : ℕ) : Finset ℕ :=
  (range R).filter fun y : ℕ => (y : ZMod q)^2 = a

private theorem roots_card {Y R q : ℕ} (hy : 0 < Y) (hR : Y ≤ R)
    (hp : q.Prime) (h : Y < q) (hq : 2 < q) (a : ZMod q) :
    ((roots q a R).card : ℝ) ≤ 4*R/Y := by
  let _ : Fact q.Prime := ⟨hp⟩
  let S := univ.filter fun y : ZMod q => y^2 = a
  have h₂ : (2 : ZMod q) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod q) ≠ 0 from mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hq))
  have hc : S.card ≤ 2 := by
    have ht : (S.card : ℤ) = 1 + quadraticChar (ZMod q) a := square_fiber h₂ a
    by_cases ha : a = 0
    · subst a
      rw [quadraticChar_zero,add_zero] at ht
      omega
    rcases quadraticChar_dichotomy ha with hv | hv <;> omega
  have he : (roots q a R).card ≤ (S ×ˢ range (R/q+1)).card := by
    apply card_le_card_of_injOn (fun y : ℕ => ((y : ZMod q),y/q))
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hy).le))⟩
    intro x _ y _ hxy
    have hu : x % q = y % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.fst hxy)
    have hd : x/q = y/q := congrArg Prod.snd hxy
    have h₁ := Nat.mod_add_div x q
    rw [hu,hd,Nat.mod_add_div] at h₁
    exact h₁.symm
  rw [card_product,card_range] at he
  have ht : Y*(R/q) ≤ R :=
    (Nat.mul_le_mul_right _ h.le).trans (Nat.mul_div_le R q)
  have hv := Nat.mul_le_mul_right Y (he.trans (Nat.mul_le_mul_right _ hc))
  rw [le_div_iff₀ (Nat.cast_pos.mpr hy)]
  exact_mod_cast (by nlinarith only [ht,hv,hR] : (roots q a R).card*Y ≤ 4*R)

private def bothRoots (q R x : ℕ) : Finset ℕ :=
  roots q (2*(x : ZMod q)-1-(x : ZMod q)^2) R ∪
  roots q (-(2*(x : ZMod q))-1-(x : ZMod q)^2) R

private theorem in_roots {q R : ℕ} {z : Coord} (h : strike q z) (hz : z.2 < R) :
    z.2 ∈ bothRoots q R z.1 := by
  rcases divisibility h with ha | hb
  · have hh := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    simp only [plus,norm,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hh
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hz,?_⟩)
    linear_combination hh
  · have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    unfold minus at hh
    rw [Nat.cast_sub (margin z)] at hh
    simp only [norm,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hh
    refine mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hz,?_⟩)
    linear_combination hh

def far (Y : ℕ) (v : Vec) : Prop :=
  1 < norm (unpack v).1 ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ Twin q v

private def freeChoices (R q x : ℕ) (same : Bool) : Finset ℕ :=
  if same then roots q (-1-(x : ZMod q)^2) R else bothRoots q R x

private def sources (Y : ℕ) (u : Coord) (x : ℕ) (same : Bool) : Finset ℕ :=
  if same then divisors Y (x^2+1)
  else divisors Y (plus u) ∪ divisors Y (minus u)

private theorem double_root {q R : ℕ} {z : Coord} (hz : z.1 < R)
    (hd : q ∣ norm z + 1) :
    z.1 ∈ roots q (-1-(z.2 : ZMod q)^2) R := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [norm,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have he : (z.1 : ZMod q)^2 = -1-(z.2 : ZMod q)^2 := by linear_combination h
  exact mem_filter.mpr ⟨mem_range.mpr hz,he⟩

private theorem cross_source {Y q : ℕ} {z : Coord} (hp : q.Prime) (hq : Y < q)
    (hn : 1 < norm z) (hs : strike q z) :
    q ∈ divisors Y (plus z) ∪ divisors Y (minus z) := by
  rcases divisibility hs with ha | hb
  · exact mem_union_left _ (mem_divisors hp hq (by unfold plus; omega) ha)
  · exact mem_union_right _ (mem_divisors hp hq (Nat.sub_pos_of_lt (margin_strict hn)) hb)

private theorem source_cross {Y R q : ℕ} {u v : Coord} (hp : q.Prime) (hq : Y < q)
    (hn : 1 < norm u) (hu : strike q u) (hv : strike q v) (hb : v.2 < R) :
    q ∈ sources Y u v.1 false ∧ v.2 ∈ freeChoices R q v.1 false := by
  simp only [sources,freeChoices,Bool.false_eq_true,ite_false]
  exact ⟨cross_source hp hq hn hu,in_roots (z := v) hv hb⟩

private theorem source_mem {Y R q : ℕ} (hy : 2 ≤ Y) (v : Vec)
    (hv : v ∈ box R) (hn : 1 < norm (unpack v).1)
    (hp : q.Prime) (hq : Y < q) (he : Twin q v) :
    (q ∈ sources Y (unpack v).2 (v 1) true ∧ v 0 ∈ freeChoices R q (v 1) true) ∨
    (q ∈ sources Y (unpack v).1 (v 2) false ∧ v 3 ∈ freeChoices R q (v 2) false) := by
  have hbound := mem_box.mp hv
  rcases he with he | ⟨hh,hv'⟩
  · have hd : q ∣ (v 1)^2+1 := double_divisor hp (hy.trans_lt hq) he
    have hm : q ∈ divisors Y ((v 1)^2+1) :=
      mem_divisors hp hq (Nat.succ_pos _) hd
    exact Or.inl ⟨hm,double_root (z := (unpack v).1) (hbound 0) he.2⟩
  · exact Or.inr (source_cross (u := (unpack v).1) (v := (unpack v).2) hp hq hn hh hv'
      (hbound 3))

private theorem choice_count {q Y R : ℕ} (hy : 2 ≤ Y) (hR : Y ≤ R)
    (hp : q.Prime) (hq : Y < q) (x : ℕ) (same : Bool) :
    ((freeChoices R q x same).card : ℝ) ≤ 8*R/Y := by
  have h := roots_card (by omega : 0 < Y) hR hp hq (by omega)
  cases same
  · unfold freeChoices bothRoots
    simp only [Bool.false_eq_true,ite_false]
    have hu (u v : Finset ℕ) : ((u ∪ v).card : ℝ) ≤ (u.card : ℝ) + v.card := by
      exact_mod_cast card_union_le u v
    exact (hu _ _).trans ((add_le_add (h (2*(x : ZMod q)-1-(x : ZMod q)^2))
      (h (-(2*(x : ZMod q))-1-(x : ZMod q)^2))).trans_eq (by ring))
  · simp only [freeChoices,ite_true]
    exact (h (-1-(x : ZMod q)^2)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg R)) (Nat.cast_nonneg Y))

private def choices (Y R : ℕ) (u : Coord) (x : ℕ) (same : Bool) :=
  (sources Y u x same).biUnion (fun q => freeChoices R q x same)

private theorem choices_bound {Y R : ℕ} (hy : 2 ≤ Y) (hR : Y ≤ R)
    (hbig : 4*R^2 ≤ Y^16384) {u : Coord} (hu : u ∈ range R ×ˢ range R)
    {x : ℕ} (hx : x ∈ range R) (same : Bool) :
    ((choices Y R u x same).card : ℝ) ≤ 32768*(8*R/Y : ℝ) := by
  have hx' := mem_range.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hu
  have ha := mem_range.mp h₁
  have hb := mem_range.mp h₂
  have hc : (sources Y u x same).card ≤ 32768 := by
    have hd (n) (hn : n ≤ 4*R^2) := divisors_card (by omega : 1 < Y) (hn.trans hbig)
    unfold sources
    split
    · have hxx := Nat.pow_lt_pow_left hx' (by decide : 2 ≠ 0)
      exact le_trans (hd _ (by omega)) (by decide)
    · apply (card_union_le _ _).trans
      change _ ≤ 16384 + 16384
      apply Nat.add_le_add
      · apply hd
        unfold plus norm
        nlinarith only [ha,hb,Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0),
          Nat.pow_le_pow_left (show u.1+1 ≤ R by omega) 2,Nat.zero_le (R^2)]
      · apply hd
        apply le_trans (Nat.sub_le _ _)
        unfold norm
        nlinarith only [Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0),
          Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0),Nat.zero_le (R^2)]
  refine le_trans (union_bound (S := sources Y u x same) (fun q => freeChoices R q x same)
    (a := 8*R/Y) ?_) (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  intro q hq
  have hs : q.Prime ∧ Y < q := by
    have aux {n} (hh : q ∈ divisors Y n) : q.Prime ∧ Y < q :=
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
    unfold sources at hq
    split at hq
    · exact aux hq
    · exact (mem_union.mp hq).elim aux aux
  exact choice_count hy hR hs.1 hs.2 x same

private def vector (same : Bool) (u : Coord) (x y : ℕ) : Vec :=
  if same then pack ((y,x),u) else pack (u,(x,y))

private def cover (Y R : ℕ) (same : Bool) : Finset Vec :=
  (range R ×ˢ range R).biUnion fun u => (range R).biUnion fun x =>
    (choices Y R u x same).image (vector same u x)

private theorem cover_card {Y R : ℕ} (hy : 2 ≤ Y) (hR : Y ≤ R)
    (hbig : 4*R^2 ≤ Y^16384) (same : Bool) :
    ((cover Y R same).card : ℝ) ≤ 262144*(R : ℝ)^4/Y := by
  let f := fun u x => (choices Y R u x same).image (vector same u x)
  have hs (u) (hu : u ∈ range R ×ˢ range R) :
      (((range R).biUnion (f u)).card : ℝ) ≤ (range R).card * (32768*(8*R/Y : ℝ)) :=
    union_bound _ (fun x hx => le_trans (Nat.cast_le.mpr card_image_le)
      (choices_bound hy hR hbig hu hx same))
  apply le_trans (union_bound _ hs)
  rw [card_product,card_range,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem tail_count {s : Layout} {w N Y R : ℕ} (h : Scale s w N Y R)
    {A : Finset Vec} (ha : ∀ v ∈ A, v ∈ box R ∧ far Y v) :
    (A.card : ℝ) ≤ 524288*(R : ℝ)^4/Y := by
  have hy := (by decide : 2 ≤ 256).trans (h.large.trans h.sieve)
  have hs : A ⊆ cover Y R true ∪ cover Y R false := by
    intro v hv
    obtain ⟨hb,hn,q,hp,hq,he⟩ := ha v hv
    have hx (i) := mem_range.mpr (mem_box.mp hb i)
    rcases source_mem hy v hb hn hp hq he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · refine mem_union_left _ (mem_biUnion.mpr ⟨(unpack v).2,mem_product.mpr ⟨hx 2,hx 3⟩,
        mem_biUnion.mpr ⟨v 1,hx 1,mem_image.mpr ⟨v 0,mem_biUnion.mpr ⟨q,h₁,h₂⟩,?_⟩⟩⟩)
      exact pack_unpack v
    · refine mem_union_right _ (mem_biUnion.mpr ⟨(unpack v).1,mem_product.mpr ⟨hx 0,hx 1⟩,
        mem_biUnion.mpr ⟨v 2,hx 2,mem_image.mpr ⟨v 3,mem_biUnion.mpr ⟨q,h₁,h₂⟩,?_⟩⟩⟩)
      exact pack_unpack v
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hh : (A.card : ℝ) ≤ (cover Y R true).card + ((cover Y R false).card : ℝ) :=
    by exact_mod_cast hc
  exact hh.trans ((add_le_add (cover_card hy h.tail h.ceiling true)
    (cover_card hy h.tail h.ceiling false)).trans_eq (by ring))

private theorem log_power {y : ℝ} (hy : 1 < y) :
    Real.log y ^ 25 ≤ 25^25*y := by
  have hy' : 0 < y := by linarith
  let a := (1:ℝ)/25
  have ha : 0 < a := by unfold a; norm_num
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy' a)
  rw [Real.log_rpow hy'] at h
  have he : Real.log y ≤ 25*y^a := by unfold a at *; linarith
  have hb : (y^a)^25 = y := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy'.le,show a*(↑(25 : ℕ) : ℝ) = 1 by
      unfold a; norm_num,Real.rpow_one]
  exact (pow_le_pow_left₀ (Real.log_pos hy).le he 25).trans_eq (by rw [mul_pow,hb])

private theorem small_log {b ε : ℝ} (hb : 0 ≤ b) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, b * Real.log Y ^ 24 ≤ ε * Y := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (b*25^25/ε),eventually_gt_atTop 1] with Y hY hy
  have hy' : 1 < (Y : ℝ) := by exact_mod_cast hy
  have hh : b*25^25 ≤ Real.log Y * ε := (div_le_iff₀ he).mp hY
  apply le_of_mul_le_mul_right _ (Real.log_pos hy')
  calc
    _ = b*Real.log Y^25 := by ring
    _ ≤ b*(25^25*Y) := mul_le_mul_of_nonneg_left (log_power hy') hb
    _ = b*25^25*Y := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem absorb {M W V N Y R L H ε : ℝ}
    (hm : 0 < M) (hw : 0 < W) (hv : 0 < V) (hvw : V ≤ W)
    (hy : 0 < Y) (hl : 0 < L) (he : 0 < ε)
    (hr : R^2 ≤ 4*W*N) (hlog : L ≤ 8192*H)
    (hs : 524288*16*W^2*M*8192^24 * H^24 ≤ ε*Y) :
    524288*R^4/Y ≤ ε*(N^2/M*(W/V/L)^24) := by
  have h₁ : R^4 ≤ 16*W^2*N^2 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hr 2]
  have h₂ : 524288*16*W^2*M*L^24 ≤ ε*Y := by
    apply le_trans _ hs
    rw [mul_assoc _ (8192^24 : ℝ),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlog 24) (by positivity)
  have hu : 1/L ≤ W/V/L :=
    div_le_div_of_nonneg_right ((one_le_div hv).mpr hvw) hl.le
  calc
    _ ≤ 524288*(16*W^2*N^2)/Y := by gcongr
    _ ≤ ε*(N^2/M*(1/L)^24) := by
      rw [div_pow,one_pow]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg N),h₂]
    _ ≤ _ := by gcongr

theorem tail_small (s : Layout) (w : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ N R, Scale s w N Y R →
      524288*(R : ℝ)^4/Y ≤ ε*normal s w N := by
  let b : ℝ := 524288*16*(wheel w : ℝ)^2*s.span*8192^24
  filter_upwards [small_log (b := b) (by unfold b; positivity) he] with Y hs
  intro N R h
  have hM : 0 < s.span := by unfold Layout.span; have := s.pos; omega
  have hy : 1 < Y := by have := h.large.trans h.sieve; omega
  have hW := wheel_pos w
  exact absorb (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hW)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_le.mpr (Nat.totient_le _))
    (Nat.cast_pos.mpr (by omega : 0 < Y)) (Real.log_pos (by exact_mod_cast h.size))
    he (by exact_mod_cast h.high) h.logs hs

end
end Hqq17.Align.Sift

end

-- Rational.Align.Dense
section

/-!
A uniform dense counting lemma for homothetic copies of an arbitrary
finite pattern. The verified density Hales--Jewett theorem in Erdos.P792
is applied with the sites as letters. The dimension and the loss depend
only on the alphabet and the density, even when the sites are far apart.
-/

namespace Hqq17.Align

open Finset GreenTao Combinatorics
noncomputable section

variable {ι : Type} [Fintype ι] {N m : ℕ} [NeZero N]

def score (T : ι → ℕ) (f : ZMod N → ℝ) (x r : ZMod N) : ℝ :=
  ∏ i, f (x + (T i : ZMod N)*r)

def total (T : ι → ℕ) (f : ZMod N → ℝ) (r : ZMod N) : ℝ :=
  ∑ x, score T f x r

omit [NeZero N] in
theorem score_nonneg (T : ι → ℕ) {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x r : ZMod N) : 0 ≤ score T f x r :=
  prod_nonneg (fun _ _ => hf _)

theorem total_nonneg (T : ι → ℕ) {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x)
    (r : ZMod N) : 0 ≤ total T f r :=
  sum_nonneg (fun _ _ => score_nonneg T hf _ _)

private def shift (T : ι → ℕ) (s : ZMod N) (w : Fin m → ι) : ZMod N :=
  (∑ j, (T (w j) : ZMod N))*s

omit [Fintype ι] [NeZero N] in
private theorem line_shift (T : ι → ℕ) (s : ZMod N) (l : Line ι (Fin m)) (i₀ : ι) :
    ∃ k ∈ Icc 1 m, ∀ i,
      shift T s (l i) = shift T s (l i₀) - T i₀ * (k*s) + T i * (k*s) := by
  classical
  let K := univ.filter (fun j => l.idxFun j = none)
  obtain ⟨j,hj⟩ := l.proper
  have hk : 0 < K.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine ⟨K.card,mem_Icc.mpr ⟨hk,(card_le_univ K).trans_eq (Fintype.card_fin m)⟩,?_⟩
  intro i
  have h : (∑ j, (T (l i j) : ZMod N)) - ∑ j, (T (l i₀ j) : ZMod N) =
      (K.card : ZMod N) * ((T i : ZMod N) - T i₀) := by
    rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
    unfold K
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    cases hu : l.idxFun u <;> simp [Line.coe_apply,hu]
  unfold shift
  rw [sub_eq_iff_eq_add.mp h]
  ring

/-- Either there is a dense fibre of words, or their total weight is
at most twice the threshold times the number of words. -/
private theorem weighted_line {δ : ℝ} (hδ : 0 < δ)
    (hm : ack (4 * Fintype.card ι) (Fintype.card ι + ⌈1 / δ⌉₊) ≤ m)
    (F : (Fin m → ι) → ℝ) (hf : ∀ w, F w ≤ 1)
    (h : 2*δ*(Fintype.card (Fin m → ι) : ℝ) < ∑ w, F w) :
    ∃ l : Line ι (Fin m), ∀ i, δ ≤ F (l i) := by
  classical
  let A := univ.filter fun w => δ ≤ F w
  have hu : (∑ w, F w) ≤ Fintype.card (Fin m → ι) * δ + (A.card : ℝ) := by
    calc
      _ ≤ ∑ w, (δ + if δ ≤ F w then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro w _
        split
        · linarith only [hf w,hδ]
        · linarith
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [A]
  have hd : δ * (Fintype.card ι : ℝ)^m ≤ A.card := by
    have hc : (Fintype.card (Fin m → ι) : ℝ) = (Fintype.card ι : ℝ)^m := by
      simp
    rw [← hc]
    linarith only [hu,h]
  obtain ⟨l,hl⟩ := Line.exists_of_density hδ hm A hd
  exact ⟨l,fun i => (mem_filter.mp (hl i)).2⟩

private theorem point_bound {δ : ℝ} (hδ : 0 < δ)
    (hm : ack (4 * Fintype.card ι) (Fintype.card ι + ⌈1 / δ⌉₊) ≤ m)
    (T : ι → ℕ) (f : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (s x : ZMod N) (i₀ : ι) :
    let W : ℝ := Fintype.card (Fin m → ι)
    let D := δ ^ Fintype.card ι
    D * (∑ w : Fin m → ι, f (x + shift T s w)) ≤
      D * (2*δ*W) + W * ∑ w : Fin m → ι, ∑ k ∈ Icc 1 m,
        score T f (x + shift T s w - T i₀*(k*s)) (k*s) := by
  classical
  intro W D
  let F (w : Fin m → ι) := f (x + shift T s w)
  let V (w : Fin m → ι) (k : ℕ) := score T f (x + shift T s w - T i₀*(k*s)) (k*s)
  have hV (w k) : 0 ≤ V w k := score_nonneg T (fun z => (hf z).1) _ _
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hD : 0 ≤ D := (pow_pos hδ _).le
  by_cases ha : 2*δ*W < ∑ w, F w
  · obtain ⟨l,hl⟩ := weighted_line hδ hm F (fun w => (hf _).2) ha
    obtain ⟨k,hk,he⟩ := line_shift T s l i₀
    have hs : D ≤ V (l i₀) k := by
      change δ ^ Fintype.card ι ≤ ∏ i, f (x + shift T s (l i₀) - T i₀*(k*s) + T i*(k*s))
      rw [← card_univ,← prod_const]
      apply prod_le_prod₀ (fun _ _ => hδ.le)
      intro i _
      have hi := hl i
      unfold F at hi
      rwa [he i,← add_assoc,← add_sub_assoc] at hi
    have hb : D ≤ ∑ w, ∑ k ∈ Icc 1 m, V w k :=
      hs.trans ((single_le_sum (f := V (l i₀)) (fun _ _ => hV _ _) hk).trans
        (single_le_sum (f := fun w => ∑ k ∈ Icc 1 m, V w k)
          (fun w _ => sum_nonneg (fun k _ => hV w k)) (mem_univ (l i₀))))
    have hu : ∑ w, F w ≤ W := by
      simpa [W] using sum_le_sum (s := univ) (fun w _ => show F w ≤ 1 from (hf _).2)
    apply le_add_of_nonneg_of_le (mul_nonneg hD (by positivity))
    exact (mul_le_mul_of_nonneg_left hu hD).trans
      ((mul_comm D W).le.trans (mul_le_mul_of_nonneg_left hb hW))
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_of_not_gt ha) hD)
      (mul_nonneg hW (sum_nonneg (fun w _ => sum_nonneg (fun k _ => hV w k))))

private theorem translated (f : ZMod N → ℝ) (a : ZMod N) :
    (∑ x, f (x+a)) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private theorem sum_copies {α : Type} [Fintype α] (A : α → ZMod N) (f : ZMod N → ℝ) :
    (∑ x, ∑ w, f (x+A w)) = (Fintype.card α : ℝ) * ∑ x, f x := by
  rw [sum_comm]
  simp_rw [translated]
  rw [sum_const,card_univ,nsmul_eq_mul]

/-- The multiplier of a prescribed step may vary from 1 to m. The
result is uniform in the group size, the starting step, and all sites. -/
theorem dense_steps (ι : Type) [Fintype ι] [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : ℝ), 0 < m ∧ 0 < c ∧
      ∀ {N : ℕ} [NeZero N] (T : ι → ℕ) (f : ZMod N → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 3*δ ≤ avg N f → ∀ s : ZMod N,
      c*N ≤ ∑ k ∈ Icc 1 m, total T f (k*s) := by
  classical
  let m := ack (4 * Fintype.card ι) (Fintype.card ι + ⌈1 / δ⌉₊)
  let W : ℝ := Fintype.card (Fin m → ι)
  let D := δ ^ Fintype.card ι
  have hw : 0 < W := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < D := pow_pos hδ _
  refine ⟨m,D*δ/W,ack_pos _ _,by positivity,?_⟩
  intro N _ T f hf ha s
  let i₀ := Classical.arbitrary ι
  have h := sum_le_sum (s := univ) fun x _ => point_bound (m := m) hδ le_rfl T f hf s x i₀
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    ← mul_sum,sum_copies] at h
  have he : (∑ x, ∑ w : Fin m → ι, ∑ k ∈ Icc 1 m,
      score T f (x + shift T s w - T i₀*(k*s)) (k*s)) =
      W * ∑ k ∈ Icc 1 m, total T f (k*s) := by
    rw [sum_comm]
    have hw' (w : Fin m → ι) : (∑ x, ∑ k ∈ Icc 1 m,
        score T f (x + shift T s w - T i₀*(k*s)) (k*s)) =
        ∑ k ∈ Icc 1 m, total T f (k*s) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp_rw [add_sub_assoc]
      exact translated (fun z => score T f z (k*s)) _
    simp_rw [hw']
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [he] at h
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hl := (le_div_iff₀ hn).mp ha
  rw [div_mul_eq_mul_div,div_le_iff₀ hw]
  apply le_of_mul_le_mul_left _ hw
  change D * (W * ∑ x, f x) ≤ N * (D * (2*δ*W)) +
    W * (W * ∑ k ∈ Icc 1 m, total T f (k*s)) at h
  linarith only [h,mul_le_mul_of_nonneg_left hl (mul_pos hd hw).le]

/-- Summing over starting steps in a short interval keeps a fixed
proportion of all pairs of starting point and step. For a given multiplier
the resulting steps are distinct as ordinary natural numbers. -/
theorem dense_interval (ι : Type) [Fintype ι] [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : ℝ), 0 < m ∧ 0 < c ∧
      ∀ {N : ℕ} [NeZero N] (T : ι → ℕ) (f : ZMod N → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → 3*δ ≤ avg N f → ∀ R : ℕ,
      c*N*R ≤ ∑ r ∈ Ico R (2*m*R), total T f (r : ZMod N) := by
  obtain ⟨m,c,hm,hc,h⟩ := dense_steps ι hδ
  refine ⟨m,c/m,hm,by positivity,?_⟩
  intro N _ T f hf ha R
  let F (r : ℕ) := total T f (r : ZMod N)
  have hf' (r : ℕ) : 0 ≤ F r := total_nonneg T (fun x => (hf x).1) _
  have hk (k : ℕ) (hkm : k ∈ Icc 1 m) :
      (∑ s ∈ Ico R (2*R), F (k*s)) ≤ ∑ r ∈ Ico R (2*m*R), F r := by
    obtain ⟨hk,hkm⟩ := mem_Icc.mp hkm
    have hi : Set.InjOn (fun i : ℕ => k*i) ↑(Ico R (2*R)) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hk he
    rw [← sum_image hi]
    apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hf' r)
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    obtain ⟨hs,hs'⟩ := mem_Ico.mp hs
    refine mem_Ico.mpr ⟨hs.trans (Nat.le_mul_of_pos_left _ hk),?_⟩
    calc
      _ < k*(2*R) := Nat.mul_lt_mul_of_pos_left hs' hk
      _ ≤ m*(2*R) := Nat.mul_le_mul_right _ hkm
      _ = _ := by ring
  have hs : (∑ _s ∈ Ico R (2*R), c*N) ≤
      ∑ s ∈ Ico R (2*R), ∑ k ∈ Icc 1 m, F (k*s) := by
    apply sum_le_sum
    intro s _
    simpa only [F,Nat.cast_mul] using h T f hf ha s
  rw [sum_comm] at hs
  have he := hs.trans (sum_le_sum hk)
  rw [sum_const,sum_const,Nat.card_Ico,Nat.card_Icc,show 2*R-R = R by omega,
    Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul] at he
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hm']
  change c*N*R ≤ (∑ r ∈ Ico R (2*m*R), F r)*m
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

namespace Window

/-- Two extra adjacent positions test membership in disjoint intervals.
Their common translate will be averaged out. -/
def first (R : ℕ) (u : ZMod N) : ℝ := if u.val < R then 1 else 0

def second (R U : ℕ) (u : ZMod N) : ℝ := if R ≤ u.val ∧ u.val < U then 1 else 0

def weight (R U : ℕ) (d : ZMod N) : ℝ :=
  ∑ u : ZMod N, first R u * second R U (u+d)

def test (T : ι → ℕ) (M R U : ℕ) (f : ZMod N → ℝ) (y : ZMod N) : ℝ :=
  (∑ x : ZMod N, ∑ d : ZMod N, first R (x + ((M+1 : ℕ) : ZMod N)*d + y) *
    (second R U (x + ((M+2 : ℕ) : ZMod N)*d + y) * score T f x d)) / (N : ℝ)^2

omit [NeZero N] in
theorem first_bounds (R : ℕ) (u : ZMod N) : 0 ≤ first R u ∧ first R u ≤ 1 := by
  unfold first
  split <;> simp

omit [NeZero N] in
theorem second_bounds (R U : ℕ) (u : ZMod N) : 0 ≤ second R U u ∧ second R U u ≤ 1 := by
  unfold second
  split <;> simp

theorem weight_nonneg (R U : ℕ) (d : ZMod N) : 0 ≤ weight R U d :=
  sum_nonneg (fun u _ => mul_nonneg (first_bounds R u).1 (second_bounds R U _).1)

private theorem first_sum {R : ℕ} (hR : R ≤ N) : (∑ u : ZMod N, first R u) = R := by
  unfold first
  rw [sum_zmod_val_eq N (fun n => if n < R then 1 else 0),← sum_filter]
  have he : (range N).filter (fun n => n < R) = range R := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem weight_le {R U : ℕ} (hR : R ≤ N) (d : ZMod N) : weight R U d ≤ R := by
  exact le_trans (sum_le_sum (s := univ) fun u _ =>
    mul_le_of_le_one_right (first_bounds R u).1 (second_bounds R U (u+d)).2)
    (first_sum hR).le

theorem weight_full {R U : ℕ} (hU : U ≤ N) {d : ℕ} (hd : R ≤ d)
    (hd' : d+R ≤ U) : weight R U (d : ZMod N) = R := by
  have hdN : R ≤ N := by omega
  suffices ∀ u : ZMod N, first R u * second R U (u+(d : ZMod N)) = first R u by
    unfold weight
    simp_rw [this]
    exact first_sum hdN
  intro u
  by_cases hu : u.val < R
  · have hv : (u+(d : ZMod N)).val = u.val + d := by
      rw [← ZMod.val_cast_of_lt (show u.val + d < N by omega),
        Nat.cast_add,ZMod.natCast_zmod_val]
    have hh : R ≤ (u+(d : ZMod N)).val ∧ (u+(d : ZMod N)).val < U := by omega
    rw [second,if_pos hh,mul_one]
  simp [first,hu]

theorem weight_range {R U : ℕ} {d : ZMod N} (hd : weight R U d ≠ 0) :
    0 < d.val ∧ d.val < U := by
  by_contra hn
  apply hd
  apply sum_eq_zero
  intro u _
  by_cases hu : u.val < R
  · have hno : ¬ (R ≤ (u+d).val ∧ (u+d).val < U) := by
      intro he
      have he' : (((u+d).val - u.val : ℕ) : ZMod N) = d := by
        rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val, add_sub_cancel_left]
      have hle := ZMod.val_lt (u+d)
      have hv := congrArg ZMod.val he'
      rw [ZMod.val_cast_of_lt (by omega : (u+d).val - u.val < N)] at hv
      omega
    simp [second,hno]
  simp [first,hu]

private theorem shift_sum (M R U : ℕ) (x d : ZMod N) (c : ℝ) :
    (∑ y : ZMod N, first R (x + ((M+1 : ℕ) : ZMod N)*d + y) *
      (second R U (x + ((M+2 : ℕ) : ZMod N)*d + y) * c)) = weight R U d * c := by
  unfold weight
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addLeft (x + ((M+1 : ℕ) : ZMod N)*d)) _ _ ?_
  intro y
  change first R _ * _ = first R (x + ((M+1 : ℕ) : ZMod N)*d + y) *
    second R U (x + ((M+1 : ℕ) : ZMod N)*d + y + d) * c
  rw [show x + ((M+2 : ℕ) : ZMod N)*d + y = x + ((M+1 : ℕ) : ZMod N)*d + y + d by push_cast; ring,mul_assoc]

theorem sum_test (T : ι → ℕ) (M R U : ℕ) (f : ZMod N → ℝ) :
    (∑ y, test T M R U f y) =
      (∑ d, weight R U d * total T f d) / (N : ℝ)^2 := by
  unfold test total
  rw [← sum_div,sum_comm]
  apply congrArg (fun z : ℝ => z / (N : ℝ)^2)
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl (fun d _ => shift_sum M R U x d _)

theorem lower (T : ι → ℕ) {m R : ℕ} (h : (2*m+1)*R ≤ N)
    {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (R : ℝ) * (∑ r ∈ Ico R (2*m*R), total T f (r : ZMod N)) ≤
      ∑ d, weight R ((2*m+1)*R) d * total T f d := by
  have h' : 2*m*R + R ≤ N := by simpa [add_mul] using h
  let F (r : ℕ) := weight R ((2*m+1)*R) (r : ZMod N) * total T f (r : ZMod N)
  have he : (∑ d, weight R ((2*m+1)*R) d * total T f d) = ∑ n ∈ range N, F n := by
    rw [← sum_zmod_val_eq N F]
    simp only [F,ZMod.natCast_zmod_val]
  rw [he,mul_sum]
  calc
    _ = ∑ n ∈ Ico R (2*m*R), F n := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
      unfold F
      rw [weight_full h h₁ (by rw [add_mul,one_mul]; omega)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _
        (fun n _ _ => mul_nonneg (weight_nonneg _ _ _) (total_nonneg T hf _))
      intro n hn
      obtain ⟨_,hn⟩ := mem_Ico.mp hn
      exact mem_range.mpr (by omega)

end Window

namespace Window

theorem upper (T : ι → ℕ) {R U : ℕ} (h : R ≤ N)
    {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ d, weight R U d * total T f d) ≤
      (R : ℝ) * ∑ r ∈ Ico 1 U, total T f (r : ZMod N) := by
  let F (r : ℕ) := weight R U (r : ZMod N) * total T f (r : ZMod N)
  have he : (∑ d, weight R U d * total T f d) = ∑ n ∈ range N, F n := by
    rw [← sum_zmod_val_eq N F]
    simp only [F,ZMod.natCast_zmod_val]
  rw [he,mul_sum]
  let B := (range N).filter fun n : ℕ => weight R U (n : ZMod N) ≠ 0
  have hb : B ⊆ Ico 1 U := by
    intro n hn
    obtain ⟨hn,hw⟩ := mem_filter.mp hn
    have hv := weight_range hw
    rw [ZMod.val_cast_of_lt (mem_range.mp hn)] at hv
    exact mem_Ico.mpr hv
  have hz : (∑ n ∈ range N, F n) = ∑ n ∈ B, F n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hn'
    have hzero : weight R U (n : ZMod N) = 0 := by
      by_contra hw
      exact hn' (mem_filter.mpr ⟨hn,hw⟩)
    simp [F,hzero]
  rw [hz]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb (fun n _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (total_nonneg T hf _)))
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (weight_le h _) (total_nonneg T hf _)

private theorem losses {M L N R c S : ℝ} (hm : 0 < M) (hl : 0 < L) (hn : 0 < N)
    (hr : 0 < R) (hc : 0 < c) (h : N ≤ 4*L*M*R)
    (he : R*(c*N*R) ≤ R*S + N*(c/(2*(4*L*M)^2))*N^2) :
    c/(8*L) * (N^2/M) ≤ S := by
  have h₁ : N*(c/(2*(4*L*M)^2))*N^2 ≤ c*N*R^2/2 := by
    have hp := pow_le_pow_left₀ hn.le h 2
    field_simp
    nlinarith only [hp]
  have h₂ : c*N*R/2 ≤ S := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [he,h₁]
  apply le_trans _ h₂
  field_simp
  nlinarith only [h]

/-- A single dense model transfers all the translates of the two interval
tests. Their sum forces a positive step, with no loss from a diagonal. -/
theorem transfer (ι : Type) [Fintype ι] [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ M : ℕ, 0 < M → ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N → ∀ (T : ι → ℕ) (f g : ZMod N → ℝ),
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → 3*δ ≤ avg N g →
      (∀ R U y, |test T M R U f y - test T M R U g y| ≤ γ) →
      ∃ U : ℕ, 2*M*U ≤ N ∧
        a*((N : ℝ)^2/M) ≤ ∑ d ∈ Ico 1 U, total T f (d : ZMod N) := by
  obtain ⟨m,c,hm,hc,hg⟩ := dense_interval ι hδ
  let L := 2*m+1
  have hL : 0 < L := Nat.succ_pos _
  refine ⟨c/(8*L),by positivity,?_⟩
  intro M hM
  let γ := c/(2*(4*(L : ℝ)*M)^2)
  let D := 2*L*M
  have hD : 0 < D := by unfold D; positivity
  refine ⟨γ,D,by unfold γ; positivity,?_⟩
  intro N _ hN T f g hf hb ha ht
  let R := N/D
  have hr : 0 < R := Nat.div_pos hN hD
  have hh : D*R ≤ N := Nat.mul_div_le _ _
  have hu : N ≤ 4*L*M*R := by
    have hn : N % D + D*R = N := Nat.mod_add_div N D
    have hlo := Nat.mod_lt N hD
    have hle : D ≤ D*R := Nat.le_mul_of_pos_right _ hr
    rw [show 4*L*M*R = 2*(D*R) by unfold D; ring]
    omega
  have hs : 2*M*(L*R) ≤ N := by
    rw [show 2*M*(L*R) = D*R by unfold D; ring]
    exact hh
  have hus : L*R ≤ N := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*M)).trans hs
  have hrs := (Nat.le_mul_of_pos_left R hL).trans hus
  refine ⟨L*R,hs,?_⟩
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (hD.trans_le hN)
  have ht' : (∑ y, test T M R (L*R) g y) ≤
      ∑ y, (test T M R (L*R) f y + γ) := by
    apply sum_le_sum
    intro y _
    linarith only [(abs_le.mp (ht R (L*R) y)).1]
  have combine (z : ℝ) : z/(N : ℝ)^2 + N*γ = (z+N*γ*N^2)/N^2 := by
    rw [add_div,mul_div_cancel_right₀ _ (pow_pos hn 2).ne']
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_test,sum_test,
    combine,div_le_div_iff_of_pos_right (pow_pos hn 2)] at ht'
  have hlo := (mul_le_mul_of_nonneg_left (hg T g hb ha R) (Nat.cast_nonneg R)).trans
    (lower T (m := m) (R := R) hus (fun x => (hb x).1))
  have hhi := upper T (U := L*R) hrs hf
  exact losses (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hL) hn (Nat.cast_pos.mpr hr)
    hc (by exact_mod_cast hu) (hlo.trans (ht'.trans (add_le_add hhi (le_refl _))))

end Window

end
end Hqq17.Align

end

-- Rational.Align.Projection
section

/-!
Restrict the verified Green--Tao linear forms condition to irregularly
spaced sites. In the two copies of the variables we use the first copy
at every omitted site. This contributes one common affine function to
all the chosen forms. Two distinct sites suffice to absorb it by a
translation. Averaging over translations avoids any choice of bases for
the kernels of the projections.
-/

namespace Hqq17.Align.Transfer

open Finset GreenTao
noncomputable section

/-- Uniform expectations agree if translating an argument on one side
produces a translate of the function on the other side. -/
theorem transport {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β]
    (F : α → ℝ) (G : β → ℝ) (L : β → α)
    (h : ∀ x, ∃ z, ∀ y, F (x + L y) = G (z + y)) :
    (∑ x, F x) / (Fintype.card α : ℝ) = (∑ y, G y) / (Fintype.card β : ℝ) := by
  have hl (y : β) : (∑ x, F (x + L y)) = ∑ x, F x :=
    Fintype.sum_equiv (Equiv.addRight (L y)) _ _ (fun x => rfl)
  have hr (x : α) : (∑ y, F (x + L y)) = ∑ y, G y := by
    obtain ⟨z,hz⟩ := h x
    exact Fintype.sum_equiv (Equiv.addLeft z) _ _ hz
  have ha : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff ha.ne' hb.ne']
  have he : (∑ y, ∑ x, F (x + L y)) = ∑ x, ∑ y, F (x + L y) := sum_comm
  simp_rw [hl,hr] at he
  simpa [mul_comm] using he

variable {k K N : ℕ}

def form (T : Fin k → ZMod N) (j : Fin k) (x : Fin k → ZMod N) : ZMod N :=
  ∑ i, (T j - T i) * x i

theorem form_congr (T : Fin k → ZMod N) (j : Fin k) {x y : Fin k → ZMod N}
    (h : ∀ i, i ≠ j → x i = y i) : form T j x = form T j y := by
  apply sum_congr rfl
  intro i _
  by_cases he : i = j
  · simp [he]
  rw [h i he]

theorem form_add (T : Fin k → ZMod N) (j : Fin k) (x y : Fin k → ZMod N) :
    form T j (x+y) = form T j x + form T j y := by
  simp only [form,Pi.add_apply,mul_add,sum_add_distrib]

def params (T : Fin k → ZMod N) (x : Fin k → ZMod N) : ZMod N × ZMod N :=
  (-(∑ i, T i * x i),∑ i, x i)

theorem form_params (T : Fin k → ZMod N) (j : Fin k) (x : Fin k → ZMod N) :
    form T j x = (params T x).1 + T j * (params T x).2 := by
  simp only [form,params,sub_mul,sum_sub_distrib,mul_sum]
  ring

theorem params_add (T : Fin k → ZMod N) (x y : Fin k → ZMod N) :
    params T (x+y) = params T x + params T y := by
  ext <;> simp [params,mul_add,sum_add_distrib,add_comm]

theorem params_onto [Fact N.Prime] (T : Fin k → ZMod N) (hi : Function.Injective T)
    (hk : 2 ≤ k) : Function.Surjective (params T) := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have hne : T b - T a ≠ 0 := sub_ne_zero.mpr (hi.ne (by simp [a,b]))
  rintro ⟨u,r⟩
  let v := (u+T b*r)/(T b-T a)
  have he : v*(T b - T a) = u + T b*r := div_mul_cancel₀ _ hne
  refine ⟨Pi.single a v + Pi.single b (r-v),?_⟩
  rw [params_add]
  apply Prod.ext
  · simp [params,Pi.single_apply,mul_ite]
    linear_combination he
  · simp [params,Pi.single_apply]

theorem average_forms [Fact N.Prime] (T : Fin k → ZMod N) (hi : Function.Injective T)
    (hk : 2 ≤ k) (f : Fin k → ZMod N → ℝ) :
    (∑ x, ∏ j, f j (form T j x)) / (N : ℝ)^k =
      (∑ a, ∑ r, ∏ j, f j (a + T j*r)) / (N : ℝ)^2 := by
  choose L hL using params_onto T hi hk
  have he := transport (fun x => ∏ j, f j (form T j x))
    (fun y : ZMod N × ZMod N => ∏ j, f j (y.1 + T j * y.2)) L (by
      intro x
      refine ⟨params T x,fun y => ?_⟩
      simp only [form_params,params_add,hL])
  simpa only [Fintype.sum_prod_type,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,Nat.cast_mul,sq] using he

private def fill {α : Type} (e : Fin k ↪ Fin K) (v : Fin k → α) (z : α) (j : Fin K) : α :=
  if h : ∃ i, e i = j then v h.choose else z

private theorem fill_here {α : Type} (e : Fin k ↪ Fin K) (v : Fin k → α) (z : α) (i : Fin k) :
    fill e v z (e i) = v i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [fill,dite_eq_left h,e.injective h.choose_spec]

private theorem fill_away {α : Type} (e : Fin k ↪ Fin K) (v : Fin k → α) (z : α) (j : Fin K)
    (hj : ¬ ∃ i, e i = j) : fill e v z j = z := by
  rw [fill,dite_eq_right hj]

private def liftEdge (e : Fin k ↪ Fin K) (s : Fin k × (Fin k → Bool)) :
    Fin K × (Fin K → Bool) := (e s.1,fill e s.2 false)

private theorem lift_inj (e : Fin k ↪ Fin K) : Function.Injective (liftEdge e) := by
  intro x y h
  refine Prod.ext (e.injective (congrArg Prod.fst h)) ?_
  funext i
  have he := congrFun (congrArg Prod.snd h) (e i)
  simpa only [liftEdge,fill_here] using he

def sites (N : ℕ) (e : Fin k ↪ Fin K) (i : Fin k) : ZMod N := (e i).val

theorem sites_injective [NeZero N] (e : Fin k ↪ Fin K) (hKN : K ≤ N) :
    Function.Injective (sites N e) := by
  intro i j he
  have hv := congrArg ZMod.val he
  unfold sites at hv
  rw [ZMod.val_cast_of_lt ((e i).isLt.trans_le hKN),
    ZMod.val_cast_of_lt ((e j).isLt.trans_le hKN)] at hv
  exact e.injective (Fin.ext hv)

private theorem restrict_sum (e : Fin k ↪ Fin K) (j : Fin k) (v : Fin k → ZMod N) :
    gtForm K (e j) (fill e v 0) = form (sites N e) j v := by
  let f (i : Fin K) := ((↑(e j).val : ZMod N) - i.val) * fill e v 0 i
  change (∑ i, f i) = _
  rw [← sum_subset (subset_univ (univ.image e)) (f := f) (by
    intro i _ hi
    have hn : ¬ ∃ a, e a = i := by simpa using hi
    simp [f,fill_away e v 0 i hn]),sum_image e.injective.injOn]
  simp only [f,fill_here,form,sites]

private def liftPair (e : Fin k ↪ Fin K)
    (v : (Fin k → ZMod N) × (Fin k → ZMod N)) :
    (Fin K → ZMod N) × (Fin K → ZMod N) := (fill e v.1 0,fill e v.2 0)

private theorem expand (e : Fin k ↪ Fin K) (s : Fin k × (Fin k → Bool))
    (x : (Fin K → ZMod N) × (Fin K → ZMod N))
    (y : (Fin k → ZMod N) × (Fin k → ZMod N)) :
    let z : Fin k → ZMod N := fun i => x.2 (e i) - x.1 (e i)
    selPt (liftEdge e s).2 (x + liftPair e y).1 (x + liftPair e y).2 =
      x.1 + fill e (selPt s.2 y.1 (z+y.2)) 0 := by
  intro z
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    simp only [liftEdge,liftPair,selPt,Prod.fst_add,Prod.snd_add,Pi.add_apply,fill_here,z]
    cases s.2 j <;> simp
    abel
  simp only [liftEdge,liftPair,selPt,Prod.fst_add,Prod.snd_add,Pi.add_apply,
    fill_away e _ _ i hi,Bool.cond_false,add_zero]

private theorem translated_forms [Fact N.Prime] (e : Fin k ↪ Fin K) (hk : 2 ≤ k)
    (hKN : K ≤ N) (x : (Fin K → ZMod N) × (Fin K → ZMod N)) :
    ∃ z : (Fin k → ZMod N) × (Fin k → ZMod N), ∀ y s,
      gtForm K (liftEdge e s).1
        (selPt (liftEdge e s).2 (x+liftPair e y).1 (x+liftPair e y).2) =
      form (sites N e) s.1 (selPt s.2 (z+y).1 (z+y).2) := by
  let T : Fin K → ZMod N := fun i => i.val
  obtain ⟨v,hv⟩ := params_onto (sites N e) (sites_injective e hKN) hk (params T x.1)
  let d : Fin k → ZMod N := fun i => x.2 (e i) - x.1 (e i)
  have hbase (j : Fin k) : gtForm K (e j) x.1 = form (sites N e) j v := by
    change form T (e j) x.1 = _
    rw [form_params,form_params,hv]
    rfl
  refine ⟨(v,v+d),?_⟩
  intro y s
  have he : selPt s.2 (v+y.1) (v+d+y.2) = v + selPt s.2 y.1 (d+y.2) := by
    funext i
    cases hi : s.2 i <;> simp [selPt,hi,add_assoc]
  rw [expand]
  change form T (e s.1) (x.1 + fill e (selPt s.2 y.1 (d+y.2)) 0) =
    form (sites N e) s.1 (selPt s.2 (v+y.1) (v+d+y.2))
  rw [form_add,he,form_add]
  exact congrArg₂ (· + ·) (hbase s.1) (restrict_sum e s.1 _)

/-- The two unselected positions for the interval tests have majorant
one. More generally any subset of the edges may be retained. -/
theorem restrict_forms [Fact N.Prime] (e : Fin k ↪ Fin K) (hk : 2 ≤ k) (hKN : K ≤ N)
    (A : Finset (Fin k)) {ν : ZMod N → ℝ} {η : ℝ} (h : LinearForms K N ν η) :
    HLinearForms k N (fun j x => if j ∈ A then ν (form (sites N e) j x) else 1) η := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro j x
    dsimp only
    split
    · exact h.1 _
    · exact zero_le_one
  · intro j x y hxy
    dsimp only
    rw [form_congr _ _ hxy]
  intro S hS
  let B := S.filter fun s => s.1 ∈ A
  have hb : ∀ s ∈ B.image (liftEdge e), s.2 s.1 = false := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact (fill_here e s.2 false s.1).trans (hS s (mem_filter.mp hs).1)
  let F := fun x : (Fin K → ZMod N) × (Fin K → ZMod N) =>
    ∏ s ∈ B.image (liftEdge e), ν (gtForm K s.1 (selPt s.2 x.1 x.2))
  let G := fun y : (Fin k → ZMod N) × (Fin k → ZMod N) =>
    ∏ s ∈ S, if s.1 ∈ A then ν (form (sites N e) s.1 (selPt s.2 y.1 y.2)) else 1
  have he := transport F G (liftPair e) (by
    intro x
    obtain ⟨z,hz⟩ := translated_forms e hk hKN x
    refine ⟨z,fun y => ?_⟩
    unfold F G
    rw [prod_image (lift_inj e).injOn,← prod_filter]
    exact prod_congr rfl (fun s _ => congrArg ν (hz y s)))
  simp only [F,G,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,
    ZMod.card,Fintype.card_fin,Nat.cast_pow,← pow_add,← two_mul] at he
  rw [← he]
  exact h.2 _ hb

/- The change of variables on a cut and the averaging identity below
are adapted from the private lemmas of the verified GreenTao module
RelativeSzemeredi. Here the sites are arbitrary distinct field elements. -/

private def coeff {r N : ℕ} (T : Fin (r+1) → ZMod N) (j : Fin (r+1)) (i : Fin r) :=
  T j - T (j.succAbove i)

private theorem coeff_ne_zero {r N : ℕ} {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T) (j : Fin (r+1)) (i : Fin r) : coeff T j i ≠ 0 :=
  sub_ne_zero.mpr (hT.ne (Ne.symm (Fin.succAbove_ne j i)))

private def coordEquiv {r N : ℕ} [NeZero N] [Fact N.Prime] {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T)
    (j : Fin (r + 1)) :
    ZMod N × (Fin r → ZMod N) ≃ (Fin (r + 1) → ZMod N) where
  toFun p := j.insertNth p.1 (fun i => (coeff T j i)⁻¹ * p.2 i)
  invFun x := (x j, fun i => coeff T j i * x (j.succAbove i))
  left_inv p := by
    rcases p with ⟨a, y⟩
    refine Prod.ext ?_ ?_
    · simp [Fin.insertNth_apply_same]
    · funext i
      dsimp only
      rw [Fin.insertNth_apply_succAbove]
      exact mul_inv_cancel_left₀ (coeff_ne_zero hT j i) (y i)
  right_inv x := by
    funext m
    dsimp only
    by_cases hmj : m = j
    · rw [hmj]
      simp [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      rw [Fin.insertNth_apply_succAbove]
      exact inv_mul_cancel_left₀ (coeff_ne_zero hT j i) (x (j.succAbove i))

private theorem coordEquiv_apply_same {r N : ℕ} [NeZero N] [Fact N.Prime] {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T)
    (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) :
    coordEquiv hT j (a, y) j = a := by
  simp [coordEquiv]

private theorem coordEquiv_apply_succAbove {r N : ℕ} [NeZero N] [Fact N.Prime]
    {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T) (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) (i : Fin r) :
    coordEquiv hT j (a, y) (j.succAbove i) = (coeff T j i)⁻¹ * y i := by
  simp [coordEquiv]

private theorem form_coordEquiv {r N : ℕ} [NeZero N] [Fact N.Prime] {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T)
    (j : Fin (r + 1)) (a : ZMod N) (y : Fin r → ZMod N) :
    form T j (coordEquiv hT j (a, y)) = ∑ i : Fin r, y i := by
  unfold form
  rw [Fin.sum_univ_succAbove _ j]
  simp only [sub_self, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordEquiv_apply_succAbove]
  exact mul_inv_cancel_left₀ (coeff_ne_zero hT j i) (y i)

private theorem prod_erase_succAbove {r : ℕ} (j : Fin (r + 1)) (f : Fin (r + 1) → ℝ) :
    ∏ m ∈ Finset.univ.erase j, f m = ∏ i : Fin r, f (j.succAbove i) := by
  symm
  refine Finset.prod_nbij (fun i => j.succAbove i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h
    exact Fin.succAbove_right_injective h
  · intro m hm
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _
    rfl

private theorem hcut_eq_cutCorr {r N : ℕ} [NeZero N] [Fact N.Prime] {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T)
    (j : Fin (r + 1)) (F : ZMod N → ℝ)
    (v : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ)
    (u : Fin r → (Fin r → ZMod N) → ℝ)
    (hvu : ∀ a y i, v (j.succAbove i) (coordEquiv hT j (a, y)) = u i y) :
    (∑ x : Fin (r + 1) → ZMod N,
        F (form T j x) * ∏ m ∈ Finset.univ.erase j, v m x) / (N : ℝ) ^ (r + 1) =
      cutCorr r N F u := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      ∑ x : Fin (r + 1) → ZMod N,
          F (form T j x) * ∏ m ∈ Finset.univ.erase j, v m x =
        (N : ℝ) * ∑ y : Fin r → ZMod N, F (∑ i : Fin r, y i) * ∏ i : Fin r, u i y := by
    rw [← Equiv.sum_comp (coordEquiv hT j), Fintype.sum_prod_type]
    have hinner : ∀ a : ZMod N,
        ∑ y : Fin r → ZMod N,
            F (form T j (coordEquiv hT j (a, y))) *
              ∏ m ∈ Finset.univ.erase j, v m (coordEquiv hT j (a, y)) =
          ∑ y : Fin r → ZMod N, F (∑ i : Fin r, y i) * ∏ i : Fin r, u i y := by
      intro a
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [form_coordEquiv hT j a y, prod_erase_succAbove]
      congr 1
      exact Finset.prod_congr rfl fun i _ => hvu a y i
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum, cutCorr, pow_succ', mul_div_mul_left _ _ hNne]

theorem cutSmall_of_hCutSmall {r N : ℕ} [NeZero N] [Fact N.Prime] {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T)
    (j : Fin (r + 1)) (F : ZMod N → ℝ) (ε : ℝ)
    (hH : HCutSmall (r + 1) N j (fun x => F (form T j x)) ε) :
    CutSmall r N F ε := by
  intro u hu
  let v : Fin (r + 1) → (Fin (r + 1) → ZMod N) → ℝ :=
    j.insertNth (fun _ => 1) (fun i x => u i ((coordEquiv hT j).symm x).2)
  have hv1 : ∀ m x, 0 ≤ v m x ∧ v m x ≤ 1 := by
    intro m x
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
      exact ⟨zero_le_one, le_refl 1⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      exact hu.1 i _
  have hv2 : ∀ m, IndepOf m (v m) := by
    intro m x x' hxx'
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      refine hu.2 i _ _ fun l hli => ?_
      change coeff T j l * x (j.succAbove l) =
        coeff T j l * x' (j.succAbove l)
      rw [hxx' (j.succAbove l) (fun h => hli (Fin.succAbove_right_injective h))]
  have hv3 : ∀ m, IndepOf j (v m) := by
    intro m x x' hxx'
    by_cases hmj : m = j
    · rw [hmj]
      dsimp only [v]
      rw [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hmj
      dsimp only [v]
      rw [Fin.insertNth_apply_succAbove]
      congr 1
      funext l
      change coeff T j l * x (j.succAbove l) =
        coeff T j l * x' (j.succAbove l)
      rw [hxx' (j.succAbove l) (Fin.succAbove_ne j l)]
  have hvu : ∀ a y i, v (j.succAbove i) (coordEquiv hT j (a, y)) = u i y := by
    intro a y i
    dsimp only [v]
    rw [Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]
  rw [← hcut_eq_cutCorr hT j F v u hvu]
  exact hH v hv1 hv2 hv3

theorem hCutSmall_of_cutSmall {r N : ℕ} [NeZero N] [Fact N.Prime] {T : Fin (r+1) → ZMod N}
    (hT : Function.Injective T)
    (j : Fin (r + 1)) (F : ZMod N → ℝ) (ε : ℝ) (hC : CutSmall r N F ε) :
    HCutSmall (r + 1) N j (fun x => F (form T j x)) ε := by
  intro v hv1 hv2 hv3
  let u : Fin r → (Fin r → ZMod N) → ℝ :=
    fun i y => v (j.succAbove i) (coordEquiv hT j (0, y))
  have hu : CutTest r u := by
    refine ⟨fun i y => hv1 (j.succAbove i) (coordEquiv hT j (0, y)), ?_⟩
    intro i y y' hyy'
    refine hv2 (j.succAbove i) _ _ fun m hm => ?_
    by_cases hmj : m = j
    · rw [hmj, coordEquiv_apply_same, coordEquiv_apply_same]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
      have hli : l ≠ i := fun h => hm (by rw [h])
      rw [coordEquiv_apply_succAbove, coordEquiv_apply_succAbove, hyy' l hli]
  have hvu : ∀ a y i, v (j.succAbove i) (coordEquiv hT j (a, y)) = u i y := by
    intro a y i
    refine hv3 (j.succAbove i) _ _ fun m hmj => ?_
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
    rw [coordEquiv_apply_succAbove, coordEquiv_apply_succAbove]
  rw [hcut_eq_cutCorr hT j F v u hvu]
  exact hC u hu

private def sumEquiv (m N : ℕ) :
    ZMod N × (Fin m → ZMod N) ≃ (Fin (m + 1) → ZMod N) where
  toFun p := Fin.cons (p.1 - ∑ i : Fin m, p.2 i) p.2
  invFun x := (∑ i : Fin (m + 1), x i, Fin.tail x)
  left_inv p := by
    rcases p with ⟨s, y⟩
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · dsimp only
      exact Fin.tail_cons _ _
  right_inv x := by
    dsimp only
    have h0 : (∑ i : Fin (m + 1), x i) - ∑ i : Fin m, Fin.tail x i = x 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.tail]
      ring
    rw [h0]
    exact Fin.cons_self_tail x

theorem abs_avg_le_of_cutSmall {r N : ℕ} [NeZero N] (hr : 1 ≤ r)
    {F : ZMod N → ℝ} {ε : ℝ} (hC : CutSmall r N F ε) :
    |avg N F| ≤ ε := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let u : Fin (m + 1) → (Fin (m + 1) → ZMod N) → ℝ := fun _ _ => 1
  have hu : CutTest (m + 1) u :=
    ⟨fun _ _ => ⟨zero_le_one, le_refl 1⟩, fun _ _ _ _ => rfl⟩
  have hcorr : cutCorr (m + 1) N F u = avg N F := by
    unfold cutCorr avg
    dsimp only [u]
    simp only [Finset.prod_const_one, mul_one]
    have hsum :
        ∑ x : Fin (m + 1) → ZMod N, F (∑ i : Fin (m + 1), x i) =
          (N : ℝ) ^ m * ∑ s : ZMod N, F s := by
      rw [← Equiv.sum_comp (sumEquiv m N), Fintype.sum_prod_type]
      have harg : ∀ s : ZMod N, ∀ y : Fin m → ZMod N,
          ∑ i : Fin (m + 1), sumEquiv m N (s, y) i = s := by
        intro s y
        exact congrArg Prod.fst ((sumEquiv m N).left_inv (s, y))
      simp_rw [harg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow]
    rw [hsum, pow_succ, mul_div_mul_left _ _ (pow_ne_zero m hNne)]
  rw [← hcorr]
  exact hC u hu

theorem avg_sub {N : ℕ} [NeZero N] (f f' : ZMod N → ℝ) :
    avg N (fun x => f x - f' x) = avg N f - avg N f' := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

/-- Two marked edges will constrain the common difference. The other
edges may all use the same function on the cyclic group. -/
def weighted {r : ℕ} [NeZero N] (e : Fin r ↪ Fin K) (A : Finset (Fin r))
    (f : ZMod N → ℝ) (u : Fin r → ZMod N → ℝ) : ℝ :=
  (∑ a : ZMod N, ∑ d : ZMod N, ∏ j : Fin r,
    if j ∈ A then f (a + sites N e j*d) else u j (a + sites N e j*d)) / (N : ℝ)^2

private def edge (e : Fin k ↪ Fin K) (A : Finset (Fin k)) (f : ZMod N → ℝ)
    (u : Fin k → ZMod N → ℝ) (l : ℝ) (j : Fin k) (x : Fin k → ZMod N) :=
  if j ∈ A then l * f (form (sites N e) j x) else u j (form (sites N e) j x)

private theorem edge_indep (e : Fin k ↪ Fin K) (A : Finset (Fin k)) (f : ZMod N → ℝ)
    (u : Fin k → ZMod N → ℝ) (l : ℝ) (j : Fin k) :
    IndepOf j (edge e A f u l j) := by
  intro x y h
  unfold edge
  rw [form_congr _ _ h]

private theorem edge_average [Fact N.Prime] (e : Fin k ↪ Fin K) (hKN : K ≤ N) (hk : 2 ≤ k)
    (A : Finset (Fin k)) (f : ZMod N → ℝ) (u : Fin k → ZMod N → ℝ) (l : ℝ) :
    (∑ x, ∏ j, edge e A f u l j x) / (N : ℝ)^k =
      l^A.card * weighted e A f u := by
  let v := fun j z => if j ∈ A then l*f z else u j z
  change (∑ x, ∏ j, v j (form (sites N e) j x)) / (N : ℝ)^k = _
  rw [average_forms _ (sites_injective e hKN) hk v,weighted,← mul_div_assoc,mul_sum]
  apply congrArg (fun z : ℝ => z / (N : ℝ)^2)
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  have he : l^A.card = ∏ j : Fin k, if j ∈ A then l else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [he,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ A <;> simp [v,hj]

private theorem cut_scale {r : ℕ} [NeZero N] {f g : ZMod N → ℝ} {ε l : ℝ}
    (hc : CutSmall r N (fun x => f x - g x) ε) (hl : 0 ≤ l) (hu : l ≤ 1) :
    CutSmall r N (fun x => l*f x - l*g x) ε := by
  intro u h
  have he : cutCorr r N (fun x => l*f x - l*g x) u =
      l * cutCorr r N (fun x => f x - g x) u := by
    unfold cutCorr
    simp only [← mul_sub,← mul_assoc,← mul_div_assoc,mul_sum]
  rw [he,abs_mul,abs_of_nonneg hl]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hc u h)

/-- The first majorant gives a uniform lower density at fixed complexity.
The second permits the larger span. Its scale l is chosen before the two
linear forms tolerances and need not be uniform in the span. -/
theorem two_scales {r : ℕ} (hr : 2 ≤ r) {δ l γ : ℝ}
    (hδ : 0 < δ) (hl : 0 < l) (hl' : l ≤ 1) (hγ : 0 < γ) :
    ∃ (η₁ η₂ : ℝ) (N₀ : ℕ), 0 < η₁ ∧ 0 < η₂ ∧
      ∀ {K N : ℕ} [Fact N.Prime], r+1 ≤ K → K ≤ N → N₀ ≤ N →
      ∀ ν μ f : ZMod N → ℝ, LinearForms (r+1) N ν η₁ → LinearForms K N μ η₂ →
      (∀ x, 0 ≤ f x ∧ f x ≤ ν x) → (∀ x, l*f x ≤ μ x) → 4*δ ≤ avg N f →
      ∃ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ 3*δ ≤ avg N g ∧
        ∀ (e : Fin (r+1) ↪ Fin K) (A : Finset (Fin (r+1))) (u : Fin (r+1) → ZMod N → ℝ),
          (∀ i z, 0 ≤ u i z ∧ u i z ≤ 1) →
          |weighted e A f u - weighted e A g u| ≤ γ := by
  have hk : 3 ≤ r+1 := by omega
  obtain ⟨ε,η₂,N₀,hε,hη₂,hcount⟩ := relative_counting (r+1) hk (l^(r+1)*γ) (by positivity)
  obtain ⟨θ,hθ,hmodel⟩ := dense_model r hr (min ε δ) (lt_min hε hδ)
  obtain ⟨η₁,hη₁,hcut⟩ := hlf_cut_small (r+1) (by omega) θ hθ
  refine ⟨η₁,η₂,N₀,hη₁,hη₂,?_⟩
  intro K N _ hrK hKN hN ν μ f hν hμ hf hfμ hd
  let idE := Function.Embedding.refl (Fin (r+1))
  have ht := sites_injective idE (hrK.trans hKN)
  have hc : CutSmall r N (fun z => ν z - 1) θ := by
    apply cutSmall_of_hCutSmall ht 0
    have ha := restrict_forms idE (by omega) (hrK.trans hKN) univ hν
    simpa only [mem_univ,ite_true] using hcut N _ ha 0
  obtain ⟨g,hg,hfg⟩ := hmodel N ν f hc hf
  have hmean := (abs_le.mp (abs_avg_le_of_cutSmall (by omega) hfg)).2
  rw [avg_sub] at hmean
  refine ⟨g,hg,by linarith only [hd,hmean,min_le_right ε δ],?_⟩
  intro e A u hu
  have hscale : CutSmall r N (fun z => l*f z - l*g z) ε := by
    intro v hv
    exact (cut_scale hfg hl.le hl' v hv).trans (min_le_left _ _)
  have he := sites_injective e hKN
  have hfg' (j : Fin (r+1)) :
      HCutSmall (r+1) N j (fun x => edge e A f u l j x - edge e A g u l j x) ε := by
    by_cases hj : j ∈ A
    · simpa only [edge,hj,ite_true] using
        hCutSmall_of_cutSmall he j (fun z => l*f z - l*g z) ε hscale
    intro v _ _ _
    simp [edge,hj,hε.le]
  have H := hcount N hN _ (edge e A f u l) (edge e A g u l)
    (restrict_forms e (by omega) hKN A hμ) (edge_indep e A f u l) (edge_indep e A g u l)
    (by
      intro j x
      unfold edge
      split
      · exact ⟨mul_nonneg hl.le (hf _).1,hfμ _⟩
      · exact hu _ _)
    (by
      intro j x
      unfold edge
      split
      · exact ⟨mul_nonneg hl.le (hg _).1,
          (mul_le_of_le_one_left (hg _).1 hl').trans (hg _).2⟩
      · exact hu _ _) hfg'
  rw [edge_average e hKN (by omega),edge_average e hKN (by omega),← mul_sub,abs_mul,
    abs_of_pos (pow_pos hl _)] at H
  apply le_of_mul_le_mul_left _ (pow_pos hl A.card)
  exact H.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hl.le hl' ((card_le_univ A).trans_eq (Fintype.card_fin _))) hγ.le)

end
end Hqq17.Align.Transfer

end
