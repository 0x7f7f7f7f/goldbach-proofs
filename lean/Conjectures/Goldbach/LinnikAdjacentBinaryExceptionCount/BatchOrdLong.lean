import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdGram
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdShift
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.LongInput
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdCollision
import Mathlib

section FileOrdLong

/-! Passage from the physical estimate of a long column to the energy on
any set outside the wheel resonances. No frequency restriction is required
of the translation estimate itself. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory Filter
noncomputable section

theorem poly_interval_gap {P : ℤ → ℂ} {B : ℝ} {d : ℕ} (hp : Function.Periodic P (d : ℤ))
    (hb : ∀ n, ‖P n‖ ≤ B) (lo hi : ℤ) (x : Torus) :
    ‖(1 - fourier (d : ℤ) x) * poly (Icc lo hi) P x‖ ≤ 2 * d * B := by
  let a := lo - 1
  let m := (hi - a).toNat
  have he : poly (Icc lo hi) P x =
      fourier a x * ∑ n ∈ Icc 1 m, P (a + n) * fourier (n : ℤ) x := by
    rw [mul_sum]
    symm
    refine sum_bij (fun n _ => a + n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Icc,m,a] at hn ⊢
      omega
    · intro i _ j _ he
      exact_mod_cast add_left_cancel he
    · intro n hn
      rw [mem_Icc] at hn
      refine ⟨(n-a).toNat, ?_, ?_⟩
      · rw [mem_Icc]
        unfold m a
        omega
      · unfold a
        omega
    · intro n _
      rw [fourier_add]
      ring
  rw [he, mul_left_comm, norm_mul, fourier_norm, one_mul, mul_sum]
  exact periodic_prefix (hp.const_add a) (fun _ => hb _) m x

theorem interval_dvd_far {M W U q : ℕ} {E : Set Torus} (hM : 0 < M) (hW : 0 < W)
    (hq : 0 < q) (hU : q ≤ U) (he : E ⊆ (wheelNear M W U)ᶜ)
    (lo hi : ℤ) (C : ℝ) :
    mass (poly (Icc lo hi) (fun n => ((if (q : ℤ) ∣ n then C else 0 : ℝ) : ℂ))) E ≤
      4 * (2 * q * |C|)^2 * ((M : ℝ) * W) := by
  let P (n : ℤ) := ((if (q : ℤ) ∣ n then C else 0 : ℝ) : ℂ)
  have hp : Function.Periodic P (q : ℤ) := by
    intro z
    simp [P]
  have hb (z : ℤ) : ‖P z‖ ≤ |C| := by
    unfold P
    split <;> simp
  have hs : E ⊆ (near (M*W) q)ᶜ := by
    intro x hx
    exact not_lt.mpr (outside_wheelNear (he hx) q (mem_Icc.mpr ⟨hq,hU⟩))
  refine (mass_mono (poly_cont _ _) hs).trans ?_
  rw [← Nat.cast_mul]
  exact single_tail (Nat.mul_pos hM hW) hq (poly_cont _ _) (poly_interval_gap hp hb lo hi)

theorem box_weight_bound {X : ℕ} {u : ℝ} {R : Finset ℕ} {b : ℕ → ℝ}
    (hX : 0 < X) (hR : Long.box X u R) (hb : ∀ r ∈ R, |b r| ≤ 625) :
    |∑ r ∈ R, b r / (r : ℝ)| ≤ 1250 := by
  have hx : 0 < (X : ℝ)^u := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _
  have hs : R ⊆ Icc 1 ⌊2 * (X : ℝ)^u⌋₊ := by
    intro r hr
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (hx.trans_le (hR r hr).1), Nat.le_floor (hR r hr).2⟩
  have hc : (R.card : ℝ) ≤ 2 * (X : ℝ)^u := by
    have h := card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have ht (r : ℕ) (hr : r ∈ R) : |b r / (r : ℝ)| ≤ 625 / (X : ℝ)^u := by
    rw [abs_div,abs_of_nonneg (show 0 ≤ (r : ℝ) from Nat.cast_nonneg _)]
    exact div_le_div₀ (by norm_num) (hb r hr) hx (hR r hr).1
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp; ring)

theorem mainValue_bound {X : ℕ} {u v : ℝ} {R V : Finset ℕ} {b c : ℕ → ℝ}
    (hX : 0 < X) (hR : Long.box X u R) (hV : Long.box X v V)
    (hb : ∀ r ∈ R, |b r| ≤ 625) (hc : ∀ l ∈ V, |c l| ≤ 625) :
    |Long.mainValue R V b c| ≤ 1250*1250 := by
  have he : Long.mainValue R V b c =
      (∑ r ∈ R, b r / (r : ℝ)) * (∑ l ∈ V, c l / (l : ℝ)) := by
    simp only [Long.mainValue,sum_mul,mul_sum,div_mul_div_comm]
    rw [sum_comm]
  rw [he,abs_mul]
  exact mul_le_mul (box_weight_bound hX hR hb) (box_weight_bound hX hV hc)
    (abs_nonneg _) (by norm_num)

def expenseSeries (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ) (lo hi : ℤ) :=
  poly (Icc lo hi) (fun n => (Long.expense q R V b c n : ℂ))

theorem long_shifted {X M W U q : ℕ} {R V : Finset ℕ} {b c : ℕ → ℝ}
    {lo hi : ℤ} {A : Finset ℤ} {E : Set Torus} {B : ℝ}
    (hM : 0 < M) (hW : 0 < W) (hq : 0 < q) (hU : q ≤ U)
    (he : MeasurableSet E) (hE : E ⊆ (wheelNear M W U)ᶜ)
    (hl : (X : ℤ) ≤ 16 * lo) (hr : hi ≤ 4 * (X : ℤ)) (hA : ∀ d ∈ A, |d| ≤ (X : ℤ))
    (hB : (∑ x ∈ Icc (-(6 * (X : ℤ))) (6 * (X : ℤ)),
      ((∑ d ∈ A, Long.error q R V b c lo hi (x-d)) / (A.card : ℝ))^2) ≤ B) :
    mass (shifted A (expenseSeries q R V b c lo hi)) E ≤
      2 * (B + 4 * (2 * q * |Long.mainValue R V b c|)^2 * ((M : ℝ) * W)) := by
  let P (n : ℤ) : ℝ := if (q : ℤ) ∣ n then Long.mainValue R V b c else 0
  let F := Long.error q R V b c lo hi
  let I := Icc lo hi
  let J := Icc (-(6 * (X : ℤ))) (6 * (X : ℤ))
  have hf (x) (h : x ∉ I) : F x = 0 := by
    unfold I at h
    rw [mem_Icc] at h
    simp [F, Long.error,h]
  have hj (x) (hx : x ∈ I) (d) (hd : d ∈ A) : x+d ∈ J := by
    have hh := abs_le.mp (hA d hd)
    rw [mem_Icc] at hx ⊢
    omega
  have hd : (fun x => expenseSeries q R V b c lo hi x - poly I (fun n => P n) x) =
      poly I (fun n => F n) := by
    unfold expenseSeries
    rw [← poly_sub]
    funext x
    refine sum_congr rfl fun n hn => ?_
    simp [F, Long.error, P, mem_Icc.mp hn]
  refine (shift_mass_split (A := A) he (poly_cont _ _)
    (poly_cont I (fun n => P n))).trans ?_
  unfold expenseSeries at hd
  rw [hd,mass_translated_real I J A F hf hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hB
    (interval_dvd_far hM hW hq hU hE lo hi (Long.mainValue R V b c))) (by norm_num)

theorem long_transfer (hL : Long.Translation) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1/9 ∧
    ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
      ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
        ∀ {M W U D : ℕ} {A : Finset ℤ} {E : Set Torus},
        0 < M → 0 < W → (D : ℝ) ≤ (X : ℝ)^(1-ξ) → Walk.Shifts X W D κ A →
        MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
        ∀ (u v : ℝ) (q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ) (lo hi : ℤ),
        Long.domain δ u v →
        0 < q → (q : ℝ) ≤ (X : ℝ)^σ → q ≤ U →
        Long.box X u R → Long.box X v V →
        Long.coarse X κ₀ R → Long.coarse X κ₀ V →
        Long.coarse X (v - (2*(u+v)-1) + δ) V →
        (∀ l ∈ V, Squarefree l) →
        (∀ r ∈ R, |b r| ≤ 625) → (∀ l ∈ V, |c l| ≤ 625) →
        (X : ℤ) ≤ 16 * lo → hi ≤ 4 * (X : ℤ) →
        mass (shifted A (expenseSeries q R V b c lo hi)) E ≤
          2 * ((X : ℝ)^(1-σ) + 4 * (2 * q * (1250*1250 : ℝ))^2 * ((M : ℝ) * W)) := by
  obtain ⟨κ₀,h₀,h₁,h⟩ := hL δ hδ
  refine ⟨κ₀,h₀,h₁,?_⟩
  intro κ ξ hκ hκ' hξ hξ'
  obtain ⟨σ,hσ,ht⟩ := h κ ξ hκ hκ' hξ hξ'
  refine ⟨σ,hσ,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with X hX h1
  intro M W U D A E hM hW hD hA he hE u v q R V b c lo hi hdom hq hq' hU hR hV
    hr hv hv' hsq hb hc hl hu
  have hD' : D ≤ X := Nat.cast_le (α := ℝ) |>.mp (hD.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr h1 : 1 ≤ (X : ℝ)) (show 1-ξ ≤ 1 by linarith)))
  have hdiam (d) (hd : d ∈ A) : |d| ≤ (X : ℤ) :=
    (hA.2 d hd).1.trans (Int.ofNat_le.mpr hD')
  have hsize (d) (hd : d ∈ A) : (|d| : ℝ) ≤ (X : ℝ)^(1-ξ) := by
    refine le_trans ?_ hD
    exact_mod_cast (hA.2 d hd).1
  refine (long_shifted hM hW hq hU he hE hl hu hdiam
    (hX u v q R V b c lo hi A hdom hq hq' hR hV hr hv hv' hsq hb hc hl hu hA.1 hsize)).trans ?_
  have hh := mainValue_bound h1 hR hV hb hc
  gcongr

end
end AdjacentPair.Ord

end FileOrdLong

section FileOrdPile

/-! Factorization of a fixed marked box into two independent prime products. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X p r n q : ℕ} {s δ : ℝ} {c : Column} {u v t : Fin c.n → ℕ}
  {T : Finset (Fin c.n)}

def ribbons (X : ℕ) (s : ℝ) (c : Column) :=
  (strips X s c.n).filter fun v => c.contains (edge X s ∘ v)

def slice (X : ℕ) (s : ℝ) (c : Column) (v : Fin c.n → ℕ) :=
  (marksPool X s c).filter fun t => tag X s ∘ t = v

def pile (X : ℕ) (s : ℝ) (c : Column) (v : Fin c.n → ℕ) (T : Finset (Fin c.n)) :=
  (slice X s c v).image fun t => ∏ i ∈ T, t i

theorem ribbon_mem (h : BinReady X s) (ht : t ∈ marksPool X s c) :
    tag X s ∘ t ∈ ribbons X s c := by
  have hh := pool_values ht
  exact mem_filter.mpr ⟨mem_strips.mpr ⟨fun i =>
    label_mem h.gt_one h.pos ((share_lt h.gt_one (hh i).1.pos).mpr (hh i).2.1)
      ((share_le h.gt_one (hh i).1.pos).mpr (hh i).2.2),(mem_filter.mp ht).2.1⟩,
      (mem_filter.mp ht).2.2⟩

theorem slice_inj (ht : t ∈ slice X s c v) (hu : u ∈ slice X s c v) (he : pref t = pref u) :
    t = u := by
  have h1 := pool_values (mem_filter.mp ht).1
  have h2 := pool_values (mem_filter.mp hu).1
  have hmono := (mem_filter.mp (mem_filter.mp hu).1).2.1
  funext i
  have hd : t i ∣ pref u := he ▸ (show t i ∣ pref t from dvd_prod_of_mem _ (mem_univ _))
  obtain ⟨j,_,hj⟩ := ((h1 i).1.prime.dvd_finsetProd_iff u).mp hd
  have heq := (Nat.prime_dvd_prime_iff_eq (h1 i).1 (h2 j).1).mp hj
  have hi : tag X s ∘ u = tag X s ∘ t :=
    (mem_filter.mp hu).2.trans (mem_filter.mp ht).2.symm
  have he' : i = j := hmono.injective ((congrFun hi i).trans (congrArg (tag X s) heq))
  exact heq.trans (congrArg u he'.symm)

theorem slice_mix (ht : t ∈ slice X s c v) (hu : u ∈ slice X s c v)
    (T : Finset (Fin c.n)) :
    (fun i => if i ∈ T then t i else u i) ∈ slice X s c v := by
  obtain ⟨ht,het⟩ := mem_filter.mp ht
  obtain ⟨hu,heu⟩ := mem_filter.mp hu
  have he : tag X s ∘ (fun i => if i ∈ T then t i else u i) = v := by
    funext i
    rw [Function.comp_apply]
    split
    · exact congrFun het i
    · exact congrFun heu i
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩,he⟩
  · intro i
    split
    · exact Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i
    · exact Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i
  · rw [he,← het]
    exact (mem_filter.mp ht).2

theorem pile_sqfree (hr : r ∈ pile X s c v T) : Squarefree r := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  have hp := pool_values (mem_filter.mp ht).1
  have hm := (mem_filter.mp (mem_filter.mp ht).1).2.1
  refine squarefree_prod_of_pairwise_isCoprime ?_ (fun i _ => (hp i).1.prime.squarefree)
  intro i hi j hj hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp i).1 (hp j).1).mpr
    (fun he => hne (hm.injective (congrArg (tag X s) he))))

theorem pile_coarse (h : BinReady X s) {b : ℝ} (hb : ∀ i ∈ T, b ≤ edge X s (v i)) :
    Long.coarse X b (pile X s c v T) := by
  intro r hr p hp hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff t).mp hd
  have hu := (mem_filter.mp ht).1
  have heq := (Nat.prime_dvd_prime_iff_eq hp (pool_values hu i).1).mp hd
  have hs := pool_slot h hu
  rw [(mem_filter.mp ht).2] at hs
  rw [heq]
  exact (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h.gt_one.le : (1:ℝ) ≤ X) (hb i hi)).trans_lt
    (mem_primesIn.mp (ofFn_words_iff.mp hs i)).2.1

theorem pile_box (h : BinReady X s) (hk : c.n ≤ 5) :
    Long.box X (∑ i ∈ T, edge X s (v i)) (pile X s c v T) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
  have hs := pool_slot h (mem_filter.mp ht).1
  rw [(mem_filter.mp ht).2] at hs
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X from Nat.zero_lt_of_lt h.gt_one)
  have hh : T.card ≤ 9 := by
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  rw [Real.rpow_sum_of_pos hx]
  have hp := slot_subproduct hs T
  exact ⟨hp.1,hp.2.trans ((slot_small_product h hh v).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.narrow]) (prod_nonneg (fun _ _ => by simp only [slot];positivity))))⟩

theorem pile_splice {α : Type*} [AddCommMonoid α] (X : ℕ) (s : ℝ) (c : Column)
    (v : Fin c.n → ℕ) (T : Finset (Fin c.n)) (f : ℕ → α) :
    (∑ t ∈ slice X s c v, f (pref t)) =
      ∑ r ∈ pile X s c v Tᶜ, ∑ l ∈ pile X s c v T, f (r*l) := by
  rw [← sum_product']
  refine sum_bij (fun t _ => ((∏ i ∈ Tᶜ, t i), (∏ i ∈ T, t i))) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
  · intro t ht u hu he
    apply slice_inj ht hu
    simpa only [prod_compl_mul_prod,pref] using congrArg (fun x : ℕ × ℕ => x.1*x.2) he
  · rintro ⟨r,l⟩ h
    obtain ⟨hr,hl⟩ := mem_product.mp h
    obtain ⟨t,ht,ht'⟩ := mem_image.mp hr
    obtain ⟨u,hu,hu'⟩ := mem_image.mp hl
    refine ⟨_,slice_mix hu ht T,Prod.ext ?_ ?_⟩
    · exact (prod_congr rfl (fun i hi => ite_eq_right (mem_compl.mp hi))).trans ht'
    · exact (prod_congr rfl (fun i hi => ite_eq_left hi)).trans hu'
  · intro t ht
    exact congrArg f (prod_compl_mul_prod T t).symm

open Walk.Selberg

def sliceValue (X : ℕ) (s : ℝ) (c : Column) (v : Fin c.n → ℕ) (q n : ℕ) : ℝ :=
  ∑ t ∈ slice X s c v, if q * pref t ∣ n then 1 else 0

theorem slice_expense (X : ℕ) (s : ℝ) (c : Column) (v : Fin c.n → ℕ)
    (T : Finset (Fin c.n)) (q n : ℕ) :
    sliceValue X s c v q n = Long.expense q (pile X s c v Tᶜ) (pile X s c v T)
      (fun _ => 1) (fun _ => 1) (n:ℤ) := by
  rw [sliceValue,pile_splice X s c v T (fun m => if q*m ∣ n then (1:ℝ) else 0)]
  simp only [Long.expense,Int.natCast_dvd_natCast,one_mul,mul_assoc]

theorem pool_modulus {P : Pool} {z : ℕ} (hz : (z:ℝ) ≤ (X:ℝ)^s) (hP : P ⊆ little z)
    (ht : t ∈ marksPool X s c) :
    modulus P ∣ n ∧ pref t ∣ n ↔ modulus P * pref t ∣ n := by
  have hh : (modulus P).Coprime (pref t) := Nat.coprime_prod_left_iff.mpr
    (fun _ hp => (pool_coprime ht (mem_little.mp (hP hp)).1
      ((Nat.cast_le.mpr (mem_little.mp (hP hp)).2).trans hz)).symm)
  exact ⟨fun h => hh.mul_dvd_of_dvd_of_dvd h.1 h.2,fun h =>
    ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩

theorem taken_hit {P : Pool} {z : ℕ} (h : BinReady X s) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (hP : P ⊆ little z) (c : Column) (n : ℕ) :
    hitMod P n * (taken X s c n).card =
      ∑ v ∈ ribbons X s c, sliceValue X s c v (modulus P) n := by
  have he : (∑ v ∈ ribbons X s c, sliceValue X s c v (modulus P) n) =
      ∑ t ∈ marksPool X s c, if modulus P * pref t ∣ n then (1:ℝ) else 0 :=
    sum_fiberwise_of_maps_to (fun _ ht => ribbon_mem h ht) _
  rw [he,← nsmul_one,← sum_const,taken,sum_filter,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [hitMod,← pool_modulus hz hP ht]
  split_ifs <;> first | tauto | norm_num

theorem count_hit {P : Pool} {z : ℕ} (h : BinReady X s) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (hP : P ⊆ little z) (cs : List Column) (n : ℕ) :
    hitMod P n * countScore X s cs n = hitMod P n +
      (cs.map fun c => c.price * ∑ v ∈ ribbons X s c,
        sliceValue X s c v (modulus P) n).sum := by
  induction cs with
  | nil => simp [countScore]
  | cons c cs ih =>
    simp only [countScore,List.map_cons,List.sum_cons] at *
    rw [← taken_hit h hz hP c n]
    linarith

theorem long_domain (hδ : 0 < δ) (hl : Shares.long δ T (edge X s ∘ v)) :
    Long.domain δ (∑ i ∈ Tᶜ, (edge X s ∘ v) i) (∑ i ∈ T, (edge X s ∘ v) i) := by
  dsimp only [Shares.long] at hl
  unfold Long.domain
  rw [sum_compl_add_sum]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hl
  exact ⟨h₁,by linarith,by linarith,h₃,by linarith,by linarith⟩

theorem long_coarse (h : BinReady X s) (hl : Shares.long δ T (edge X s ∘ v)) :
    Long.coarse X ((∑ i ∈ T, (edge X s ∘ v) i) -
      (2*((∑ i ∈ Tᶜ, (edge X s ∘ v) i)+(∑ i ∈ T, (edge X s ∘ v) i))-1)+δ)
      (pile X s c v T) := by
  rw [sum_compl_add_sum]
  exact pile_coarse h hl.2.2.2.2.2.2.2

def markedLimit (X Q : ℕ) (δ : ℝ) := ⌈2 * Q * (X:ℝ)^((10/9 - δ)/2)⌉₊

theorem markedLimit_base (h : BinReady X s) {Q : ℕ} (hδ : δ ≤ 1)
    (hq : q ≤ Q) : q ≤ markedLimit X Q δ := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast h.gt_one.le
  have hh := Real.one_le_rpow hx (show 0 ≤ (10/9-δ)/2 by linarith)
  unfold markedLimit
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
  nlinarith [show (q:ℝ) ≤ Q by exact_mod_cast hq,Nat.cast_nonneg Q (α := ℝ)]

theorem slice_small (h : BinReady X s) {Q : ℕ} (hk : c.n ≤ 5)
    (hs : 2 * (∑ i, (edge X s ∘ v) i) + δ ≤ 1 + 1/9)
    (ht : t ∈ slice X s c v) (hq : q ≤ Q) : q * pref t ≤ markedLimit X Q δ := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast h.gt_one.le
  have hp := (pile_box (v := v) (T := univ) h hk _ (mem_image_of_mem _ ht)).2
  have hm := Real.rpow_le_rpow_of_exponent_le hx
    (show ∑ i, edge X s (v i) ≤ (10/9-δ)/2 by simp only [Function.comp_apply] at hs;linarith)
  have he : (pref t : ℝ) ≤ 2*(X:ℝ)^((10/9-δ)/2) :=
    hp.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
  rw [Nat.cast_mul]
  exact (mul_le_mul (Nat.cast_le.mpr hq) he (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (by ring)

end
end AdjacentPair.Ord

end FileOrdPile

section FileOrdLattice

/-! An elementary count for a thin strip of multiples. The lattice determinant
takes integer values. In a fiber of this determinant two successive denominators
are separated by the least admissible positive denominator. -/
namespace AdjacentPair.Ord
open Finset
open scoped Classical
noncomputable section

theorem spaced_ends (S : Finset ℕ) (a : ℕ) (hs : S.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → i + a ≤ j) :
    ∃ i ∈ S, ∃ j ∈ S, i + a * S.card ≤ j + a := by
  induction S using Finset.induction_on_max with
  | empty => simp at hs
  | insert u S hu ih =>
    have hnu : u ∉ S := fun h => (hu u h).false
    rw [card_insert_of_notMem hnu, Nat.mul_succ]
    rcases S.eq_empty_or_nonempty with rfl|hne
    · refine ⟨u,mem_insert_self _ _,u,mem_insert_self _ _,?_⟩
      simp
    obtain ⟨i,hi,j,hj,he⟩ := ih hne (fun i hi j hj =>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    refine ⟨i,mem_insert_of_mem hi,u,mem_insert_self _ _,?_⟩
    have hh := h j (mem_insert_of_mem hj) u (mem_insert_self _ _) (hu j hj)
    omega

def strip (β : ℝ) (X D N : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun d => d*N ≤ X ∧ ∃ k : ℤ, (N : ℝ) * |d*β - k| ≤ 1

theorem mem_strip {β : ℝ} {X D N d : ℕ} :
    d ∈ strip β X D N ↔ (1 ≤ d ∧ d ≤ D) ∧ d*N ≤ X ∧
      ∃ k : ℤ, (N : ℝ) * |d*β - k| ≤ 1 := by
  rw [strip,mem_filter,mem_Icc]

def det (a : ℕ) (k : ℕ → ℤ) (b : ℕ) : ℤ := (b : ℤ) * k a - a * k b

def err (β : ℝ) (k : ℕ → ℤ) (a : ℕ) : ℝ := a * β - k a

theorem det_eq (β : ℝ) (a b : ℕ) (k : ℕ → ℤ) :
    (det a k b : ℝ) = a * err β k b - b * err β k a := by
  unfold det err
  push_cast
  ring

theorem det_dist {a i j : ℕ} {k : ℕ → ℤ} (he : det a k i = det a k j)
    (hij : i ≤ j) (β : ℝ) :
    (a : ℝ) * |err β k j - err β k i| = ((j : ℝ) - i) * |err β k a| := by
  have h : (a : ℝ) * (err β k j - err β k i) = ((j : ℝ) - i) * err β k a := by
    have hh := congrArg (Int.cast (R := ℝ)) he
    rw [det_eq β,det_eq β] at hh
    linarith
  have ht := congrArg abs h
  rwa [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (a : ℝ) by positivity),
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))] at ht

theorem strip_spaced {β : ℝ} {a i j X D N : ℕ} {k : ℕ → ℤ}
    (ha : a ∈ strip β X D N) (hmin : ∀ b ∈ strip β X D N, a ≤ b)
    (he : det a k i = det a k j) (hij : i < j)
    (hk : (N : ℝ)*|err β k a| ≤ 1) : i + a ≤ j := by
  by_contra! h
  have hd : j - i < a := by omega
  obtain ⟨⟨ha₁,ha₂⟩,ha₃,_⟩ := mem_strip.mp ha
  apply hd.not_ge
  apply hmin
  refine mem_strip.mpr ⟨⟨by omega,by omega⟩,
    (Nat.mul_le_mul_right N hd.le).trans ha₃,k j - k i,?_⟩
  rw [Nat.cast_sub hij.le,Int.cast_sub,show ((j:ℝ)-i)*β - ((k j:ℝ)-k i) =
    err β k j - err β k i by unfold err; ring]
  have hb : (j : ℝ) - i ≤ a := by
    rw [← Nat.cast_sub hij.le]
    exact Nat.cast_le.mpr hd.le
  have hc : 0 < (a : ℝ) := Nat.cast_pos.mpr ha₁
  have ht := det_dist he hij.le β
  have h₁ : |err β k j - err β k i| ≤ |err β k a| :=
    (mul_le_mul_iff_right₀ hc).mp (ht.trans_le (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans hk

theorem strip_fiber {β : ℝ} {a X D N : ℕ} {k : ℕ → ℤ}
    (ha : a ∈ strip β X D N) (hmin : ∀ b ∈ strip β X D N, a ≤ b)
    (hk : ∀ b ∈ strip β X D N, (N : ℝ)*|err β k b| ≤ 1)
    (t : ℤ) (hs : ((strip β X D N).filter (fun i => det a k i = t)).Nonempty) :
    let B := ((strip β X D N).filter (fun i => det a k i = t)).card
    a * B ≤ D ∧ a * B * N ≤ X ∧ (B : ℝ) * N * |err β k a| ≤ 3 := by
  let S := (strip β X D N).filter (fun i => det a k i = t)
  let B := S.card
  have hh (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i < j) : i+a ≤ j :=
    strip_spaced ha hmin ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      hij (hk _ ha)
  obtain ⟨i,hi,j,hj,he⟩ := spaced_ends S a hs hh
  change i + a * B ≤ j + a at he
  obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
  have ha₀ : 0 < a := (mem_strip.mp ha).1.1
  have hb : a ≤ a * B := Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hs)
  have hi₀ := hmin i hi₁
  have hj₀ : a * B ≤ j := by omega
  refine ⟨hj₀.trans (mem_strip.mp hj₁).1.2,
    (Nat.mul_le_mul_right _ hj₀).trans (mem_strip.mp hj₁).2.1,?_⟩
  have he' : (a : ℝ)*B ≤ (j : ℝ) - i + a := by
    have ht : (i : ℝ) + a * B ≤ (j : ℝ) + a := by exact_mod_cast he
    linarith
  have hd := det_dist (hi₂.trans hj₂.symm) (by omega : i ≤ j) β
  have h₀ : 0 < (a : ℝ) := Nat.cast_pos.mpr ha₀
  have hc : (N : ℝ) * |err β k j - err β k i| ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left (abs_sub (err β k j) (err β k i))
      (Nat.cast_nonneg (α := ℝ) N),hk j hj₁,hk i hi₁]
  change (B : ℝ)*N*|err β k a| ≤ 3
  apply (mul_le_mul_iff_right₀ h₀).mp
  linarith only [mul_le_mul_of_nonneg_left hc h₀.le,
    mul_le_mul_of_nonneg_left (hk a ha) h₀.le,
    congrArg (fun y => (N : ℝ)*y) hd,
    mul_le_mul_of_nonneg_right he' (show 0 ≤ (N : ℝ)*|err β k a| by positivity)]

theorem int_card_bound {T : Finset ℤ} {N Y : ℝ} (hn : 0 < N) (hy : 0 ≤ Y)
    (ht : ∀ z ∈ T, N * |(z : ℝ)| ≤ Y) :
    N * T.card ≤ N + 2*Y := by
  let L := ⌊Y/N⌋
  have hl : 0 ≤ L := Int.floor_nonneg.mpr (div_nonneg hy hn.le)
  have hs : T ⊆ Icc (-L) L := by
    intro z hz
    have he : |z| ≤ L := Int.le_floor.mpr (by
      rw [Int.cast_abs,le_div_iff₀ hn,mul_comm]
      exact ht z hz)
    exact mem_Icc.mpr (abs_le.mp he)
  have hc : (T.card : ℝ) ≤ (L : ℝ) + 1 - (-L) := by
    have h : (T.card : ℤ) ≤ L + 1 - (-L) :=
      (Int.ofNat_le.mpr (card_le_card hs)).trans_eq (Int.card_Icc_of_le (-L) L (by omega))
    exact_mod_cast h
  have hf : (L : ℝ) * N ≤ Y := (le_div_iff₀ hn).mp (Int.floor_le _)
  linarith only [mul_le_mul_of_nonneg_left hc hn.le,hf]

theorem strip_count {β : ℝ} {X D N : ℕ} (hn : 0 < N) (hs : (strip β X D N).Nonempty) :
    ∃ a B : ℕ, ∃ k : ℤ, 0 < a ∧ a ≤ D ∧ 0 < B ∧ a*(N*B) ≤ X ∧
      ((N*B : ℕ) : ℝ) * |a*β-k| ≤ 3 ∧ N * (strip β X D N).card ≤ N*B + 8*D := by
  let S := strip β X D N
  let a := S.min' hs
  have ha : a ∈ S := S.min'_mem _
  have hk' : ∀ b : ℕ, ∃ k : ℤ, b ∈ S → (N : ℝ) * |b*β - k| ≤ 1 := by
    intro b
    by_cases h : b ∈ S
    · obtain ⟨k,hk⟩ := (mem_strip.mp h).2.2
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun hb => (h hb).elim⟩
  choose k hk using hk'
  let T := S.image (det a k)
  let sz (t : ℤ) := (S.filter (fun b => det a k b = t)).card
  obtain ⟨t,ht,hmax⟩ := T.exists_max_image sz (hs.image _)
  let B := sz t
  have hb : (S.filter (fun b => det a k b = t)).Nonempty := by
    obtain ⟨i,hi,he⟩ := mem_image.mp ht
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  obtain ⟨hab,hx,hb'⟩ := strip_fiber ha (fun _ h => S.min'_le _ h) hk t hb
  change a * B ≤ D at hab
  change a * B * N ≤ X at hx
  change (B : ℝ)*N*|err β k a| ≤ 3 at hb'
  have has := (mem_strip.mp ha).1
  refine ⟨a,B,k a,has.1,has.2,card_pos.mpr hb,?_,?_,?_⟩
  · rwa [Nat.mul_comm N,← Nat.mul_assoc]
  · rw [Nat.cast_mul,mul_comm (N : ℝ)]
    exact hb'
  have hc : S.card ≤ T.card * B := by
    have he : (∑ t ∈ T, sz t) = S.card := by
      rw [show (∑ t ∈ T, sz t) = _ from sum_card_fiberwise_eq_card_filter S T (det a k)]
      rw [filter_true_of_mem fun _ h => mem_image_of_mem _ h]
    rw [← he]
    exact (sum_le_sum hmax).trans_eq (by rw [sum_const,smul_eq_mul])
  have hT : (N : ℝ)*T.card ≤ N + 2*((a : ℝ) + D*N*|err β k a|) := by
    refine int_card_bound (by positivity) (by positivity) ?_
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hj₁ : (j : ℝ) ≤ D := Nat.cast_le.mpr (mem_strip.mp hj).1.2
    have hj₂ : (N : ℝ)*|err β k j| ≤ 1 := hk j hj
    rw [det_eq β]
    have h := abs_sub ((a : ℝ)*err β k j) (j*err β k a)
    simp only [abs_mul,Nat.abs_cast] at h
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left hj₂ (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right hj₁ (show 0 ≤ (N : ℝ)*|err β k a| by positivity)]
  have h₁ : (a : ℝ)*B ≤ D := by exact_mod_cast hab
  have h₂ : (S.card : ℝ) ≤ T.card * (B : ℝ) := by exact_mod_cast hc
  have h₃ : (N : ℝ) * S.card ≤ N*B + 8*(D : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α := ℝ) B),h₁,
      mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) D)]
  exact_mod_cast h₃

end
end AdjacentPair.Ord

end FileOrdLattice

section FileOrdPeaks

/-! Pointwise control of a divisor sum by finitely many progression energies. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

theorem phase_reduce (β : ℝ) (a : ℕ) (k : ℤ) :
    ‖1 - fourier (a : ℤ) (β : Torus)‖ =
      ‖Complex.exp (Complex.I * ((2 * Real.pi * (a*β - k) : ℝ) : ℂ)) - 1‖ := by
  have he : (((a : ℝ)*β-k : ℝ) : Torus) = (a : ℤ) • (β : Torus) := by
    have hk : (k : ℝ) = k • (1 : ℝ) := by rw [zsmul_eq_mul,mul_one]
    have ha : (a : ℝ)*β = (a : ℤ) • β := by rw [zsmul_eq_mul,Int.cast_natCast]
    rw [hk,ha,AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_zsmul,
      AddCircle.coe_period,smul_zero,sub_zero]
  rw [norm_sub_rev,fourier_apply,← fourier_one,← he,fourier_coe_apply]
  congr 3
  push_cast
  ring

theorem phase_lower (β : ℝ) (a : ℕ) :
    4 * |a*β - round (a*β)| ≤ ‖1 - fourier (a : ℤ) (β : Torus)‖ := by
  let t := (a:ℝ)*β - round (a*β)
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have hπ := Real.pi_pos
  have hu : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hπ]
    linarith only [mul_le_mul_of_nonneg_left ht hπ.le]
  have h := Real.mul_abs_le_abs_sin hu
  rw [abs_mul,abs_of_pos hπ,← mul_assoc,div_mul_cancel₀ _ hπ.ne'] at h
  rw [phase_reduce β a (round (a*β)),Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 4 * |t| ≤ 2 * |Real.sin (2*Real.pi*t/2)|
  rw [show 2*Real.pi*t/2 = Real.pi*t by ring]
  linarith

theorem phase_upper (β : ℝ) (a : ℕ) (k : ℤ) :
    ‖1 - fourier (a : ℤ) (β : Torus)‖ ≤ 8 * |a*β-k| := by
  rw [phase_reduce β a k]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

def waveLevels (X : ℕ) := Nat.log 2 X + 1

def selected (X M U a j : ℕ) := a*2^j ≤ X ∧ (a ≤ U → 2^j ≤ M)

open scoped Classical in
def peak (X D M U : ℕ) (x : Torus) : ℝ :=
  ∑ a ∈ Icc 1 D, ∑ j ∈ (range (waveLevels X)).filter (selected X M U a),
    ‖comb (2^j) a x‖^2

open scoped Classical

theorem peak_nonneg (X D M U : ℕ) (x : Torus) : 0 ≤ peak X D M U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem peak_le {X D M U a j : ℕ} (x : Torus) (ha : a ∈ Icc 1 D)
    (hj : j < waveLevels X) (hs : selected X M U a j) :
    ‖comb (2^j) a x‖ ≤ Real.sqrt (peak X D M U x) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (single_le_sum
    (f := fun b => ∑ i ∈ (range (waveLevels X)).filter (selected X M U b), ‖comb (2^i) b x‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ha)
  exact single_le_sum (f := fun i => ‖comb (2^i) a x‖^2)
    (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_range.mpr hj,hs⟩)

theorem peak_limit {X D M U a h : ℕ} {x : Torus} (hx : x ∈ far M U)
    (ha : a ∈ Icc 1 D) (hh : a*h ≤ X)
    (hg : (h : ℝ) * ‖1 - fourier (a : ℤ) x‖ ≤ 24) :
    (h : ℝ) ≤ 64 + 256 * Real.sqrt (peak X D M U x) := by
  by_cases h₀ : h < 64
  · have ht : (h : ℝ) < 64 := by exact_mod_cast h₀
    linarith [Real.sqrt_nonneg (peak X D M U x)]
  let j := Nat.log 2 (h/64)
  have ht : 0 < h / 64 := Nat.div_pos (by omega) (by omega)
  have hj : 64*2^j ≤ h := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp (Nat.pow_log_le_self _ ht.ne')
  have hj' : h < 128*2^j := by
    have h' : h/64 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h'
    omega
  have hu : x ∈ near (8*2^j) a := by
    have hr : 64*((2^j:ℕ) : ℝ) ≤ h := by exact_mod_cast hj
    change (((8*2^j : ℕ) : ℝ)) * ‖1 - fourier (a : ℤ) x‖ < 4
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hg,mul_le_mul_of_nonneg_right hr (norm_nonneg (1 - fourier (a : ℤ) x))]
  have he : 2^j ≤ h := by omega
  have hex : a * 2^j ≤ X := (Nat.mul_le_mul_left a he).trans hh
  have hle : 2^j ≤ X := (Nat.le_mul_of_pos_left _ (mem_Icc.mp ha).1).trans hex
  have hl : j < waveLevels X := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hle)
  have hs : selected X M U a j := by
    refine ⟨hex,fun hau => ?_⟩
    by_contra! hc
    have ht := hx a (mem_Icc.mpr ⟨(mem_Icc.mp ha).1,hau⟩)
    change ((8*2^j : ℕ) : ℝ) * ‖1 - fourier (a : ℤ) x‖ < 4 at hu
    apply not_le_of_gt hu
    exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (norm_nonneg _))
  have hb := (near_comb le_rfl hu).trans (peak_le x ha hl hs)
  have hc : (h:ℝ) < 128 * ((2^j : ℕ) : ℝ) := by exact_mod_cast hj'
  linarith

theorem strip_peak {X D M U N : ℕ} {β : ℝ} (hx : (β : Torus) ∈ far M U) (hn : 0 < N) :
    (N : ℝ) * (strip β X D N).card ≤ 8*D + 64 + 256 * Real.sqrt (peak X D M U β) := by
  rcases (strip β X D N).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨a,B,k,ha,hd,_,hh,hg,hc⟩ := strip_count hn he
  have ht : ((N*B : ℕ) : ℝ) * ‖1 - fourier (a : ℤ) (β : Torus)‖ ≤ 24 := by
    linarith only [mul_le_mul_of_nonneg_left (phase_upper β a k) (Nat.cast_nonneg (α := ℝ) (N*B)),hg]
  have hp := peak_limit hx (mem_Icc.mpr ⟨ha,hd⟩) hh ht
  have hc' : (N : ℝ)*(strip β X D N).card ≤ ((N*B : ℕ) : ℝ) + 8*D := by exact_mod_cast hc
  linarith

theorem dyadic_height {X : ℕ} (t : ℝ) (ht : t ≤ X) :
    t ≤ 1 + ∑ j ∈ range (waveLevels X), if ((2^j : ℕ) : ℝ) ≤ t then
      2 * ((2^j : ℕ) : ℝ) else 0 := by
  let f (j : ℕ) := if ((2^j : ℕ) : ℝ) ≤ t then 2 * ((2^j : ℕ) : ℝ) else 0
  have hf (j : ℕ) (_ : j ∈ range (waveLevels X)) : 0 ≤ f j := by unfold f; split <;> positivity
  by_cases h : 1 ≤ t
  · let n := ⌊t⌋₊
    let j := Nat.log 2 n
    have hn : 0 < n := Nat.floor_pos.mpr h
    have hj : 2^j ≤ n := Nat.pow_log_le_self _ hn.ne'
    have hx : n ≤ X := Nat.floor_le_of_le ht
    have hl : j ∈ range (waveLevels X) := mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (hj.trans hx)))
    have he : ((2^j : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by linarith))
    have hc : n+1 ≤ 2^j * 2 := by
      have hh : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
      rwa [pow_succ] at hh
    have ht' : t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc' : (n:ℝ)+1 ≤ ((2^j : ℕ) : ℝ)*2 := by exact_mod_cast hc
    refine le_trans ?_ (add_le_add le_rfl (single_le_sum hf hl))
    rw [show f j = 2 * ((2^j : ℕ) : ℝ) by unfold f; rw [ite_eq_left he]]
    linarith
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (sum_nonneg hf))

theorem short_level {X D M U N : ℕ} {x : Torus} (hx : x ∈ far M U) (hn : 0 < N)
    {T : ℕ → ℂ} (hs : ∀ d ∈ Icc 1 D, (d : ℝ) * ‖T d‖ ≤ X)
    (hg : ∀ d ∈ Icc 1 D, ‖T d‖ * ‖1 - fourier (d : ℤ) x‖ ≤ 4) :
    (∑ d ∈ Icc 1 D, if (N : ℝ) ≤ ‖T d‖ then 2*(N : ℝ) else 0) ≤
      2 * (8*D + 64 + 256 * Real.sqrt (peak X D M U x)) := by
  obtain ⟨β⟩ := x
  have h : (Icc 1 D).filter (fun d => (N : ℝ) ≤ ‖T d‖) ⊆ strip β X D N := by
    intro d hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    have h₁ : (d : ℝ) * N ≤ X := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (hs d hd)
    refine mem_strip.mpr ⟨mem_Icc.mp hd,by exact_mod_cast h₁, round (d*β),?_⟩
    have he := (mul_le_mul ht (phase_lower β d) (by positivity) (norm_nonneg _)).trans (hg d hd)
    linarith
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip_peak hx hn) (by norm_num : (0:ℝ) ≤ 2))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h))
    (show 0 ≤ 2*(N:ℝ) by positivity)).trans_eq (by ring)

theorem short_sum {X D M U : ℕ} {x : Torus} (hx : x ∈ far M U)
    {T : ℕ → ℂ} (hs : ∀ d ∈ Icc 1 D, (d : ℝ) * ‖T d‖ ≤ X)
    (hg : ∀ d ∈ Icc 1 D, ‖T d‖ * ‖1 - fourier (d : ℤ) x‖ ≤ 4) :
    ∑ d ∈ Icc 1 D, ‖T d‖ ≤ (D : ℝ) +
      (waveLevels X : ℝ)* (2 * (8*D + 64 + 256 * Real.sqrt (peak X D M U x))) := by
  have h (d : ℕ) (hd : d ∈ Icc 1 D) : ‖T d‖ ≤ X :=
    (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (mem_Icc.mp hd).1)).trans (hs d hd)
  refine (sum_le_sum fun d hd => dyadic_height _ (h d hd)).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, sum_comm]
  refine add_le_add le_rfl ((sum_le_sum fun j _ =>
    short_level hx (show 0 < 2^j by positivity) hs hg).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

theorem short_sq {X D M U : ℕ} {x : Torus} (hx : x ∈ far M U)
    {T : ℕ → ℂ} (hs : ∀ d ∈ Icc 1 D, (d : ℝ) * ‖T d‖ ≤ X)
    (hg : ∀ d ∈ Icc 1 D, ‖T d‖ * ‖1 - fourier (d : ℤ) x‖ ≤ 4) :
    (∑ d ∈ Icc 1 D, ‖T d‖)^2 ≤
      2 * (D + (waveLevels X : ℝ)*(16*D+128))^2 + 2*(512 * (waveLevels X : ℝ))^2 * peak X D M U x := by
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (short_sum hx hs hg) 2).trans ?_
  let A := (D : ℝ) + (waveLevels X : ℝ)*(16*D+128)
  let B := 512 * (waveLevels X : ℝ) * Real.sqrt (peak X D M U x)
  have h : (B : ℝ)^2 = (512 * (waveLevels X : ℝ))^2 * peak X D M U x := by
    unfold B
    rw [mul_pow, Real.sq_sqrt (peak_nonneg _ _ _ _ _)]
  rw [mul_assoc 2 ((512 * (waveLevels X : ℝ))^2),← h]
  rw [show (D : ℝ) + (waveLevels X : ℝ) * (2 * (8*D+64+256 * Real.sqrt (peak X D M U x))) =
    A + B by unfold A B; ring]
  change (A+B)^2 ≤ 2*A^2 + 2*B^2
  nlinarith [sq_nonneg (A-B)]

end
end AdjacentPair.Ord

end FileOrdPeaks

section FileOrdHit

/-! A complete shift average of the selected progressions. Nonzero differences
are charged only to their divisors. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem mode_count {ι : Type*} (I : Finset ι) (r : ι → ℤ) :
    (∫ x, ‖∑ i ∈ I, fourier (r i) x‖ ^ 2 ∂haar) =
      ∑ i ∈ I, ∑ j ∈ I, if r i = r j then (1 : ℝ) else 0 := by
  let F (i j : ι) (x : Torus) := fourier (-r j) x * fourier (r i) x
  have hi (i j : ι) : Integrable (F i j) haar :=
    ((fourier (T := 1) (-r j)).continuous.mul (fourier (r i)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : Torus) :
      ((‖∑ i ∈ I, fourier (r i) x‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ I, ∑ j ∈ I, F i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    simp only [F, fourier_neg]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (f := F i) (fun j _ => hi i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [F, mode_orthogonal, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero]

theorem target_integral (A : Finset ℤ) :
    (∫ x, targetEnergy A x ∂haar) = 1 / (A.card : ℝ) := by
  by_cases h : A.card = 0
  · simp [targetEnergy,h]
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  simp only [targetEnergy,targetSum,em, integral_div]
  rw [mode_count A (fun n => -n)]
  simp only [neg_inj, sum_ite_eq]
  simp
  field_simp

def hits (A : Finset ℤ) (a : ℕ) : ℝ :=
  ∑ s ∈ A, ∑ t ∈ A, if (a:ℤ) ∣ s-t then (1:ℝ) else 0

theorem hits_nonneg (A : Finset ℤ) (a : ℕ) : 0 ≤ hits A a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

theorem count_row (s t : ℤ) {a : ℕ} (ha : 0 < a) (i H : ℕ) :
    (∑ j ∈ range H, if s + (a:ℤ)*i = t + (a:ℤ)*j then (1:ℝ) else 0) ≤
      if (a : ℤ) ∣ s-t then (1:ℝ) else 0 := by
  by_cases h : ∃ j ∈ range H, s + (a:ℤ)*i = t + (a:ℤ)*j
  · obtain ⟨j,hj,he⟩ := h
    have hd : (a:ℤ) ∣ s-t := ⟨(j:ℤ)-i,by rw [mul_sub]; linarith⟩
    rw [sum_eq_single_of_mem j hj,ite_eq_left he,ite_eq_left hd]
    intro k hk hn
    have hp : (a:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    apply ite_eq_right
    intro hw
    exact hn (Nat.cast_injective (mul_left_cancel₀ hp (add_left_cancel (hw.symm.trans he))))
  · push Not at h
    rw [sum_eq_zero fun j hj => ite_eq_right (h j hj)]
    split <;> simp

theorem comb_hits (A : Finset ℤ) {a : ℕ} (ha : 0 < a) (H : ℕ) :
    (∫ x, targetEnergy A x * ‖comb H a x‖^2 ∂haar) ≤
      H * hits A a / (A.card : ℝ)^2 := by
  let I := A ×ˢ range H
  let r (p : ℤ × ℕ) := -p.1 + (a:ℤ)*p.2
  have he (x : Torus) : targetEnergy A x * ‖comb H a x‖^2 =
      ‖∑ i ∈ I, fourier (r i) x‖^2 / (A.card : ℝ)^2 := by
    rw [targetEnergy,div_mul_eq_mul_div,← mul_pow,← norm_mul]
    simp only [targetSum,em,comb,I,r,sum_product,sum_mul,mul_sum,fourier_add]
    rw [sum_comm]
  simp_rw [he]
  rw [integral_div,mode_count]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [I,r,sum_product,hits,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  refine (sum_le_sum fun i _ => count_row (-s) (-t) ha i H).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,show -s - -t = -(s-t) by ring]
  simp only [dvd_neg]

theorem hits_sum {A : Finset ℤ} {T : ℝ} {S : Finset ℕ} (ht : 0 ≤ T)
    (hdiv : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s-t).natAbs.divisors.card : ℝ) ≤ T) :
    ∑ a ∈ S, hits A a ≤ (S.card : ℝ) * A.card + (A.card : ℝ)^2*T := by
  have hp (s : ℤ) (hs : s ∈ A) (t : ℤ) (ht' : t ∈ A) :
      (∑ a ∈ S, if (a:ℤ) ∣ s-t then (1:ℝ) else 0) ≤
        (if s=t then (S.card : ℝ) else 0) + T := by
    by_cases he : s=t
    · simp [he,ht]
    rw [ite_eq_right he,zero_add,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hdiv s hs t ht' he)
    intro a ha
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp ha).2,
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr he)⟩
  unfold hits
  rw [sum_comm]
  have h (s : ℤ) (hs : s ∈ A) :
      (∑ a ∈ S, ∑ t ∈ A, if (a : ℤ) ∣ s-t then (1:ℝ) else 0) ≤
        (S.card : ℝ) + A.card * T := by
    rw [sum_comm]
    refine (sum_le_sum (hp s hs)).trans_eq ?_
    rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ hs, sum_const, nsmul_eq_mul]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul];ring)

def choices (X D M U j : ℕ) := (Icc 1 D).filter (fun a => selected X M U a j)

theorem peak_swap (X D M U : ℕ) (x : Torus) :
    peak X D M U x = ∑ j ∈ range (waveLevels X), ∑ a ∈ choices X D M U j, ‖comb (2^j) a x‖^2 := by
  simp only [peak,choices,sum_filter]
  rw [sum_comm]

theorem choices_length (X D M U j : ℕ) : 2^j * (choices X D M U j).card ≤ X := by
  have h : choices X D M U j ⊆ Icc 1 (X / 2^j) := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (Nat.le_div_iff_mul_le (by positivity)).mpr hx.1⟩
  have hh := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_le _ _)

theorem choices_width {X D M U j : ℕ} (hu : 0 < U) (h : (choices X D M U j).Nonempty) :
    ((2^j : ℕ) : ℝ) ≤ M + (X : ℝ) / U := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨_,hx⟩ := mem_filter.mp ha
  by_cases hh : a ≤ U
  · exact (Nat.cast_le.mpr (hx.2 hh)).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [le_div_iff₀ (Nat.cast_pos.mpr hu),mul_comm]
  exact_mod_cast (Nat.mul_le_mul_right (2^j) (le_of_not_ge hh)).trans hx.1

theorem choices_sum {A : Finset ℤ} {T : ℝ} {X D M U : ℕ} (hu : 0 < U) (ht : 0 ≤ T)
    (ha : 0 < A.card)
    (hdiv : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s-t).natAbs.divisors.card : ℝ) ≤ T)
    (j : ℕ) :
    ∑ a ∈ choices X D M U j, ((2^j : ℕ) : ℝ) * hits A a / (A.card : ℝ)^2 ≤
      (X : ℝ)/A.card + (M + (X : ℝ)/U)*T := by
  let S := choices X D M U j
  rcases S.eq_empty_or_nonempty with hs|hs
  · change (∑ a ∈ S, _) ≤ _
    rw [hs,sum_empty]
    positivity
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr ha
  have hl : ((2^j : ℕ):ℝ) * S.card ≤ X := by exact_mod_cast choices_length X D M U j
  have hw := choices_width hu hs
  rw [← sum_div,← mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hits_sum ht hdiv)
    (by positivity)) (sq_nonneg _)).trans ?_
  rw [div_le_iff₀ (by positivity),add_mul]
  rw [show (X:ℝ)/A.card * (A.card : ℝ)^2 = (X:ℝ) * A.card by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hl hp.le,
    mul_le_mul_of_nonneg_right hw (show 0 ≤ (A.card : ℝ)^2*T by positivity)]

theorem int_target_comb (A : Finset ℤ) (a H : ℕ) :
    Integrable (fun x => targetEnergy A x * ‖comb H a x‖^2) haar :=
  ((targetEnergy_cont _).mul ((comb_cont _ _).norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem peak_cont (X D M U : ℕ) : Continuous (peak X D M U) :=
  continuous_finsetSum _ (f := fun a x => ∑ j ∈ (range (waveLevels X)).filter (selected X M U a),
    ‖comb (2^j) a x‖^2) fun a _ => continuous_finsetSum _
      (f := fun j x => ‖comb (2^j) a x‖^2) fun _ _ => (comb_cont _ _).norm.pow 2

theorem peak_integral {A : Finset ℤ} {T : ℝ} (X D M : ℕ) {U : ℕ}
    (hu : 0 < U) (ht : 0 ≤ T) (ha : 0 < A.card)
    (hdiv : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s-t).natAbs.divisors.card : ℝ) ≤ T) :
    (∫ x, targetEnergy A x * peak X D M U x ∂haar) ≤
      (waveLevels X : ℝ) * ((X : ℝ)/A.card + (M + (X : ℝ)/U)*T) := by
  let B (j : ℕ) (x : Torus) := ∑ a ∈ choices X D M U j, targetEnergy A x * ‖comb (2^j) a x‖^2
  have hb (j : ℕ) : Integrable (B j) haar :=
    integrable_finsetSum (choices X D M U j) (f := fun (a : ℕ) x => targetEnergy A x * ‖comb (2^j) a x‖^2)
      (fun a _ => int_target_comb A a _)
  simp_rw [peak_swap,mul_sum]
  rw [integral_finsetSum _ (f := B) (fun j _ => hb j)]
  have h (j : ℕ) (_ : j ∈ range (waveLevels X)) :
      (∫ x, B j x ∂haar) ≤ (X : ℝ)/A.card + (M + (X : ℝ)/U)*T := by
    unfold B
    rw [integral_finsetSum (choices X D M U j) (fun a _ => int_target_comb A a _)]
    refine (sum_le_sum (s := choices X D M U j) fun a ha' => comb_hits A
      (mem_Icc.mp (mem_filter.mp ha').1).1 (2^j)).trans ?_
    exact choices_sum hu ht ha hdiv j
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end
end AdjacentPair.Ord

end FileOrdHit

section FileOrdShort

/-! Shifted short columns. The lower and upper interval endpoints may depend
on the full marked divisor. No periodicity of the integration region is used. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

def dvdWave (d lo hi : ℕ) (x : Torus) : ℂ :=
  ∑ n ∈ Ioc lo hi, if d ∣ n then fourier (n : ℤ) x else 0

theorem dvdWave_cont (d lo hi : ℕ) : Continuous (dvdWave d lo hi) := by
  unfold dvdWave
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases h : d ∣ i
  · simpa only [ite_eq_left h] using (fourier (T := 1) (i : ℤ)).continuous
  · simp [h, continuous_const]

theorem dvdWave_size (d lo hi : ℕ) (x : Torus) :
    (d : ℝ) * ‖dvdWave d lo hi x‖ ≤ hi := by
  unfold dvdWave
  rw [← sum_filter]
  have hs : (Ioc lo hi).filter (fun n => d ∣ n) ⊆ (Ioc 0 hi).filter (fun n => d ∣ n) :=
    filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  simp only [fourier_norm,sum_const,nsmul_eq_mul,mul_one]
  have hc := card_le_card hs
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
  exact_mod_cast (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le _ _)

theorem dvdWave_gap {d : ℕ} (hd : 0 < d) (lo hi : ℕ) (x : Torus) :
    ‖dvdWave d lo hi x‖ * ‖1 - fourier (d : ℤ) x‖ ≤ 4 := by
  have hp (m : ℕ) : ‖dvdWave d 0 m x‖ * ‖1 - fourier (d : ℤ) x‖ ≤ 2 := by
    unfold dvdWave
    rw [show Ioc 0 m = Icc 1 m by ext n; simp; omega,
      progress_sum hd,norm_mul,fourier_norm,one_mul]
    exact comb_gap_le _ _ _
  by_cases h : lo ≤ hi
  · have he : dvdWave d 0 lo x + dvdWave d lo hi x = dvdWave d 0 hi x :=
      sum_Ioc_consecutive (fun n => if d ∣ n then fourier (n : ℤ) x else 0) (Nat.zero_le lo) h
    have hh : dvdWave d lo hi x = dvdWave d 0 hi x - dvdWave d 0 lo x := by
      rw [← he,add_sub_cancel_left]
    rw [hh]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
    linarith only [hp hi,hp lo]
  · simp [dvdWave, Ioc_eq_empty_of_le (le_of_not_ge h)]

def shortSeries (D : ℕ) (lo hi : ℕ → ℕ) (b : ℕ → ℂ) (x : Torus) :=
  ∑ d ∈ Icc 1 D, b d * dvdWave d (lo d) (hi d) x

theorem shortSeries_cont (D : ℕ) (lo hi : ℕ → ℕ) (b : ℕ → ℂ) :
    Continuous (shortSeries D lo hi b) :=
  continuous_finsetSum _ (f := fun d x => b d * dvdWave d (lo d) (hi d) x)
    fun _ _ => continuous_const.mul (dvdWave_cont _ _ _)

def headSize (X D : ℕ) := 2 * ((D : ℝ) + (waveLevels X : ℝ)*(16*D+128))^2

def bandSize (X : ℕ) := 2*(512 * (waveLevels X : ℝ))^2

theorem short_point {X D M U : ℕ} {lo hi : ℕ → ℕ} {b : ℕ → ℂ} {C : ℝ}
    (_hc : 0 ≤ C) (hb : ∀ d ∈ Icc 1 D, ‖b d‖ ≤ C) (hiX : ∀ d ∈ Icc 1 D, hi d ≤ X)
    {x : Torus} (hx : x ∈ far M U) :
    ‖shortSeries D lo hi b x‖^2 ≤ C^2 * (headSize X D + bandSize X * peak X D M U x) := by
  let T (d : ℕ) := dvdWave d (lo d) (hi d) x
  have h : ‖shortSeries D lo hi b x‖ ≤ C * ∑ d ∈ Icc 1 D, ‖T d‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun d hd => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb d hd) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact short_sq hx (T := T) (fun d hd =>
    (dvdWave_size _ _ _ _).trans (Nat.cast_le.mpr (hiX d hd)))
    fun d hd => dvdWave_gap (mem_Icc.mp hd).1 _ _ _

def shortCost (A : Finset ℤ) (X D M U : ℕ) (T C : ℝ) :=
  C^2 * (headSize X D * (1 / (A.card : ℝ)) + bandSize X *
    ((waveLevels X : ℝ) * ((X : ℝ)/A.card + (M + (X : ℝ)/U)*T)))

theorem short_shifted {X D M U : ℕ} {lo hi : ℕ → ℕ} {b : ℕ → ℂ} {C T : ℝ}
    {A : Finset ℤ} {E : Set Torus}
    (hu : 0 < U) (ht : 0 ≤ T) (ha : 0 < A.card)
    (hdiv : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s-t).natAbs.divisors.card : ℝ) ≤ T)
    (hc : 0 ≤ C) (hb : ∀ d ∈ Icc 1 D, ‖b d‖ ≤ C) (hiX : ∀ d ∈ Icc 1 D, hi d ≤ X)
    (he : MeasurableSet E) (hE : E ⊆ far M U) :
    mass (shifted A (shortSeries D lo hi b)) E ≤ shortCost A X D M U T C := by
  let F (x : Torus) := C^2 * (headSize X D * targetEnergy A x +
    bandSize X * (targetEnergy A x * peak X D M U x))
  have h₀ : 0 ≤ headSize X D := by unfold headSize; positivity
  have h₁ : 0 ≤ bandSize X := by unfold bandSize; positivity
  have hp (x : Torus) : 0 ≤ F x := by
    have ht' := targetEnergy_nonneg A x
    have hP := peak_nonneg X D M U x
    unfold F
    positivity
  have hT : Integrable (targetEnergy A) haar := (targetEnergy_cont A).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun x => targetEnergy A x * peak X D M U x) haar := ((targetEnergy_cont A).mul (peak_cont X D M U)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf : Integrable F haar := ((hT.const_mul _).add (hi.const_mul _)).const_mul _
  refine le_trans ?_ ((setIntegral_le_integral (s := E) hf
    (Filter.Eventually.of_forall hp)).trans ?_)
  · apply setIntegral_mono_on (continuous_energy (shifted_cont A (shortSeries_cont _ _ _ _))).integrableOn
      hf.integrableOn he
    intro x hx
    rw [shifted,norm_mul,mul_pow,multiplier_sq]
    refine (mul_le_mul_of_nonneg_left (short_point (lo := lo) hc hb hiX (hE hx))
      (targetEnergy_nonneg _ _)).trans_eq ?_
    unfold F
    ring
  · unfold F
    rw [integral_const_mul,integral_add (hT.const_mul _) (hi.const_mul _),integral_const_mul,
      integral_const_mul,target_integral]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (peak_integral X D M hu ht ha hdiv) h₁)) (sq_nonneg _)

theorem short_far {X D M W U : ℕ} {lo hi : ℕ → ℕ} {b : ℕ → ℂ} {C T : ℝ}
    {A : Finset ℤ} {E : Set Torus}
    (hu : 0 < U) (ht : 0 ≤ T) (ha : 0 < A.card)
    (hdiv : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s-t).natAbs.divisors.card : ℝ) ≤ T)
    (hc : 0 ≤ C) (hb : ∀ d ∈ Icc 1 D, ‖b d‖ ≤ C) (hiX : ∀ d ∈ Icc 1 D, hi d ≤ X)
    (he : MeasurableSet E) (hE : E ⊆ (wheelNear M W U)ᶜ) :
    mass (shifted A (shortSeries D lo hi b)) E ≤ shortCost A X D (M*W) U T C :=
  short_shifted hu ht ha hdiv hc hb hiX he fun _ hx => outside_wheelNear (hE hx)

end
end AdjacentPair.Ord

end FileOrdShort

section FileOrdStrip

/-! The same product window for the short and the long dispersion estimates. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X D q Q W M U : ℕ} {s δ κ₀ B B' : ℝ} {c : Column} {v : Fin c.n → ℕ}
  {E : Set Torus} {A : Finset ℤ}

def leftEnd (X : ℕ) := (X-1)/5
def rightEnd (X : ℕ) := 15*X/8

def bandSeries (X : ℕ) (f : ℕ → ℝ) (x : Torus) :=
  ∑ n ∈ Ioc (leftEnd X) (rightEnd X), (f n : ℂ) * fourier (n:ℤ) x

theorem bandSeries_cont (X : ℕ) (f : ℕ → ℝ) : Continuous (bandSeries X f) := by
  unfold bandSeries
  fun_prop

theorem band_filter (h : 0 < X) :
    (Icc 1 (Y X)).filter (centralBand X) = Ioc (leftEnd X) (rightEnd X) := by
  ext n
  rw [mem_filter,mem_Icc,mem_Ioc]
  unfold centralBand leftEnd rightEnd Y
  omega

theorem band_signal (f : ℕ → ℝ) (h : 0 < X) :
    signal X (fun n => if centralBand X n then f n else 0) = bandSeries X f := by
  funext x
  rw [bandSeries,← band_filter h,sum_filter]
  simp only [signal,series,apply_ite,Complex.ofReal_zero,ite_mul,zero_mul]


def shortTrial (X D : ℕ) (A : Finset ℤ) (E : Set Torus) (B : ℝ) :=
  ∀ I : Finset ℕ, I ⊆ Icc 1 D →
    mass (shifted A (bandSeries X (fun n => ∑ d ∈ I, if d ∣ n then 1 else 0))) E ≤ B

theorem short_trial {T : ℝ} (hu : 0 < U) (ht : 0 ≤ T) (ha : 0 < A.card)
    (hdiv : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ((s-t).natAbs.divisors.card : ℝ) ≤ T)
    (he : MeasurableSet E) (hE : E ⊆ (wheelNear M W U)ᶜ) (X D : ℕ) :
    shortTrial X D A E (shortCost A (Y X) D (M*W) U T 1) := by
  intro I hI
  let b := fun d => if d ∈ I then (1:ℂ) else 0
  have hb : ∀ d ∈ Icc 1 D, ‖b d‖ ≤ 1 := by
    intro d _
    unfold b
    split <;> simp
  have hi : rightEnd X ≤ Y X := by unfold rightEnd Y;omega
  have heq : bandSeries X (fun n => ∑ d ∈ I, if d ∣ n then 1 else 0) =
      shortSeries D (fun _ => leftEnd X) (fun _ => rightEnd X) b := by
    funext x
    unfold bandSeries shortSeries b
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr hI]
    unfold dvdWave
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simp only [Complex.ofReal_sum,sum_mul,Complex.ofReal_one,one_mul]
    rw [sum_filter]
  rw [heq]
  exact short_far hu ht ha hdiv zero_le_one hb (fun _ _ => hi) he hE

theorem slice_short (h : BinReady X s) (hk : c.n ≤ 5)
    (hs : 2 * (∑ i, (edge X s ∘ v) i) + δ ≤ 1 + 1/9) (hp : 0 < q) (hq : q ≤ Q)
    (ht : shortTrial X (markedLimit X Q δ) A E B) :
    mass (shifted A (bandSeries X (sliceValue X s c v q))) E ≤ B := by
  let I := (slice X s c v).image fun t => q * pref t
  have hsub : I ⊆ Icc 1 (markedLimit X Q δ) := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    have hpos := pref_pos (mem_filter.mp (mem_filter.mp ht).1).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hp hpos,slice_small h hk hs ht hq⟩
  have heq : sliceValue X s c v q = fun n => ∑ d ∈ I, if d ∣ n then (1:ℝ) else 0 := by
    funext n
    unfold I sliceValue
    rw [sum_image]
    · intro t ht u hu he
      exact slice_inj ht hu (Nat.eq_of_mul_eq_mul_left hp he)
  rw [heq]
  exact ht _ hsub

def longTrial (X Q : ℕ) (δ κ₀ : ℝ) (A : Finset ℤ) (E : Set Torus) (B : ℝ) :=
  ∀ (u v : ℝ) (q : ℕ) (R V : Finset ℕ),
    Long.domain δ u v →
    0 < q → q ≤ Q →
    Long.box X u R → Long.box X v V →
    Long.coarse X κ₀ R → Long.coarse X κ₀ V →
    Long.coarse X (v - (2*(u+v)-1) + δ) V →
    (∀ l ∈ V, Squarefree l) →
    mass (shifted A (expenseSeries q R V (fun _ => 1) (fun _ => 1)
      ((leftEnd X:ℤ)+1) (rightEnd X))) E ≤ B

theorem band_expense (X q : ℕ) (R V : Finset ℕ) (b c : ℕ → ℝ) :
    bandSeries X (fun n => Long.expense q R V b c (n:ℤ)) =
      expenseSeries q R V b c ((leftEnd X:ℤ)+1) (rightEnd X) := by
  funext x
  unfold bandSeries expenseSeries poly
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    rw [mem_Ioc] at hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n _ m _ h
    exact_mod_cast h
  · intro n hn
    rw [mem_Icc] at hn
    exact ⟨n.toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem slice_long {T : Finset (Fin c.n)}
    (h : BinReady X s) (hk : c.n ≤ 5) (hδ : 0 < δ) (hs : κ₀ ≤ s)
    (hl : Shares.long δ T (edge X s ∘ v)) (hp : 0 < q) (hq : q ≤ Q)
    (ht : longTrial X Q δ κ₀ A E B') :
    mass (shifted A (bandSeries X (sliceValue X s c v q))) E ≤ B' := by
  have he : sliceValue X s c v q = fun n : ℕ =>
      Long.expense q (pile X s c v Tᶜ) (pile X s c v T)
        (fun _ => 1) (fun _ => 1) (n:ℤ) :=
    funext (slice_expense X s c v T q)
  rw [he,band_expense]
  exact ht _ _ _ _ _ (long_domain hδ hl) hp hq (pile_box h hk) (pile_box h hk)
    (pile_coarse h (fun _ _ => hs.trans (edge_lower _ _ _)))
    (pile_coarse h (fun _ _ => hs.trans (edge_lower _ _ _)))
    (long_coarse h hl) (fun _ hr => pile_sqfree hr)

theorem slice_cost (h : BinReady X s) (hδ : 0 < δ) (hs : κ₀ ≤ s)
    (hc : admitted δ c) (hv : v ∈ ribbons X s c) (hp : 0 < q) (hq : q ≤ Q)
    (ht : shortTrial X (markedLimit X Q δ) A E B) (hl : longTrial X Q δ κ₀ A E B') :
    mass (shifted A (bandSeries X (sliceValue X s c v q))) E ≤ max B B' := by
  have hm := (mem_filter.mp hv).2
  rcases hc.2.2.2 with h' | ⟨T,_,_,h'⟩
  · exact (slice_short h hc.2.1 (h' _ hm) hp hq ht).trans (le_max_left _ _)
  · exact (slice_long h hc.2.1 hδ hs (h' _ hm) hp hq hl).trans (le_max_right _ _)

def longCost (X Q M W : ℕ) (σ : ℝ) :=
  2 * ((X:ℝ)^(1-σ) + 4 * (2 * Q * (1250*1250 : ℝ))^2 * ((M:ℝ) * W))

theorem long_trials (hL : Long.Translation) (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1/9 ∧
    ∀ κ ξ : ℝ, κ₀ < κ → κ < 1/9 → 0 < ξ → ξ < 1/9 - κ →
      ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
        ∀ {M W U D Q : ℕ} {A : Finset ℤ} {E : Set Torus},
        0 < M → 0 < W → (D : ℝ) ≤ (X : ℝ)^(1-ξ) → Walk.Shifts X W D κ A →
        MeasurableSet E → E ⊆ (wheelNear M W U)ᶜ →
        (Q:ℝ) ≤ (X:ℝ)^σ → Q ≤ U →
        longTrial X Q δ κ₀ A E (longCost X Q M W σ) := by
  obtain ⟨k₀,h₀,h₁,h⟩ := long_transfer hL hδ
  refine ⟨k₀,h₀,h₁,?_⟩
  intro κ ξ hk hk' hξ hξ'
  obtain ⟨σ,hσ,h⟩ := h κ ξ hk hk' hξ hξ'
  refine ⟨σ,hσ,?_⟩
  filter_upwards [h] with X hx
  intro M W U D Q A E hM hW hD ha he hE hQ hU u v q R V hd hp hq hr hv hc ht ht' hl
  have hh := hx hM hW hD ha he hE u v q R V (fun _ => 1) (fun _ => 1)
    ((leftEnd X:ℤ)+1) (rightEnd X) hd hp ((Nat.cast_le.mpr hq).trans hQ)
    (hq.trans hU) hr hv hc ht ht' hl (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (by unfold leftEnd;omega) (by unfold rightEnd;omega)
  refine hh.trans ?_
  unfold longCost
  gcongr

theorem ribbons_bound (X : ℕ) (s : ℝ) (hc : c.n ≤ 5) :
    (ribbons X s c).card ≤ ((basket X s).card+1)^5 := by
  refine (card_filter_le _ _).trans ((strips_card X c.n s).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hc)

def priceNorm : List Column → ℝ
  | [] => 1
  | c :: cs => 2 * (c.price^2 + priceNorm cs)

theorem priceNorm_pos (cs : List Column) : 0 < priceNorm cs := by
  induction cs with
  | nil => rw [priceNorm];norm_num
  | cons c cs ih => rw [priceNorm];positivity

def bandCost (X : ℕ) (s B B' : ℝ) := (((basket X s).card:ℝ)+1)^10 * max B B'

theorem shortTrial_nonneg (h : shortTrial X D A E B) : 0 ≤ B :=
  (mass_nonneg _ _).trans (h ∅ (empty_subset _))

theorem ribbon_cost (h : BinReady X s) (hδ : 0 < δ) (hs : κ₀ ≤ s)
    (hc : admitted δ c) (hp : 0 < q) (hq : q ≤ Q)
    (ht : shortTrial X (markedLimit X Q δ) A E B) (hl : longTrial X Q δ κ₀ A E B') :
    mass (shifted A (bandSeries X (fun n => ∑ v ∈ ribbons X s c,
      sliceValue X s c v q n))) E ≤ bandCost X s B B' := by
  have he : shifted A (bandSeries X (fun n => ∑ v ∈ ribbons X s c, sliceValue X s c v q n)) =
      fun x => ∑ v ∈ ribbons X s c, shifted A (bandSeries X (sliceValue X s c v q)) x := by
    funext x
    simp only [shifted,bandSeries,Complex.ofReal_sum,sum_mul,← mul_sum]
    rw [sum_comm]
  rw [he]
  refine (mass_sum_bound (ribbons X s c) (fun v => shifted A (bandSeries X
    (sliceValue X s c v q))) (fun _ _ => shifted_cont _ (bandSeries_cont _ _))
    (fun _ hv => slice_cost h hδ hs hc hv hp hq ht hl)).trans ?_
  apply mul_le_mul_of_nonneg_right _ ((shortTrial_nonneg ht).trans (le_max_left _ _))
  have hb : ((ribbons X s c).card:ℝ) ≤ (((basket X s).card:ℝ)+1)^5 :=
    by exact_mod_cast ribbons_bound X s hc.2.1
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq (by rw [← pow_mul])

open Walk.Selberg

def selectedBand (X : ℕ) (s : ℝ) (cs : List Column) (P : Pool) (A : Finset ℤ) :=
  shifted A (bandSeries X (fun n => hitMod P n * countScore X s cs n))

theorem selectedBand_cons {P : Pool} {z : ℕ} (h : BinReady X s) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (hP : P ⊆ little z) (cs : List Column) (c : Column) (A : Finset ℤ) (x : Torus) :
    selectedBand X s (c::cs) P A x = (c.price:ℂ) * shifted A (bandSeries X
      (fun n => ∑ v ∈ ribbons X s c, sliceValue X s c v (modulus P) n)) x +
      selectedBand X s cs P A x := by
  have he (n : ℕ) : hitMod P n * countScore X s (c::cs) n =
      c.price * (∑ v ∈ ribbons X s c, sliceValue X s c v (modulus P) n) +
        hitMod P n * countScore X s cs n := by
    rw [count_hit h hz hP,count_hit h hz hP,List.map_cons,List.sum_cons]
    ring
  simp only [selectedBand,shifted,bandSeries,he,Complex.ofReal_add,Complex.ofReal_mul, add_mul,
    sum_add_distrib,← mul_assoc]
  simp only [mul_assoc (c.price:ℂ),← mul_sum]
  ring

theorem selectedBand_cont (X : ℕ) (s : ℝ) (cs : List Column) (P : Pool) (A : Finset ℤ) :
    Continuous (selectedBand X s cs P A) := shifted_cont A (bandSeries_cont _ _)

theorem selectedBand_cost {P : Pool} {z : ℕ} {cs : List Column}
    (h : BinReady X s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : κ₀ ≤ s)
    (hc : ∀ c ∈ cs, admitted δ c) (hz : (z:ℝ) ≤ (X:ℝ)^s) (hP : P ∈ divs (little z) Q)
    (he : MeasurableSet E)
    (ht : shortTrial X (markedLimit X Q δ) A E B) (hl : longTrial X Q δ κ₀ A E B') :
    mass (selectedBand X s cs P A) E ≤ priceNorm cs * bandCost X s B B' := by
  obtain ⟨hsub,hq⟩ := mem_divs.mp hP
  have hp := modulus_pos (sub_pool (little_prime z) hsub)
  induction cs with
  | nil =>
    have hb := ht {modulus P} (singleton_subset_iff.mpr
      (mem_Icc.mpr ⟨hp,markedLimit_base h hδ' hq⟩))
    simp only [priceNorm,one_mul,selectedBand,countScore,List.map_nil,List.sum_nil,add_zero,
      mul_one,hitMod]
    simp only [sum_singleton] at hb
    refine hb.trans ((le_max_left B B').trans ?_)
    exact le_mul_of_one_le_left ((shortTrial_nonneg ht).trans (le_max_left _ _))
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  | cons c cs ih =>
    let H := shifted A (bandSeries X
      (fun n => ∑ v ∈ ribbons X s c, sliceValue X s c v (modulus P) n))
    have ht' := ribbon_cost h hδ hs (hc _ List.mem_cons_self) hp hq ht hl
    have hne := ih (fun c h' => hc _ (List.mem_cons_of_mem _ h'))
    have heq : mass (fun x => (c.price:ℂ)*H x) E = c.price^2 * mass H E := by
      simp only [mass,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        MeasureTheory.integral_const_mul]
    refine (mass_linear (G := fun x => (c.price:ℂ)*H x) (selectedBand_cont X s (c::cs) P A)
      (continuous_const.mul (show Continuous H from shifted_cont A (bandSeries_cont _ _)))
      (selectedBand_cont X s cs P A) he (fun x _ => ?_)).trans ?_
    · rw [selectedBand_cons h hz hsub]
      exact norm_add_le _ _
    · rw [heq,priceNorm]
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)) hne)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def markedCost (X Q : ℕ) (s B B' : ℝ) (cs : List Column) :=
  ((Q:ℝ) * Real.log X)^2 * (priceNorm cs * bandCost X s B B')

theorem selectedBand_sum {z : ℕ} (hx : 0 < X) (s : ℝ) (cs : List Column) (A : Finset ℤ) :
    shifted A (signal X (shortWeight X s cs z Q)) = fun x =>
      ∑ P ∈ divs (little z) Q, (Real.log X:ℂ)*(-1:ℂ)^P.card * selectedBand X s cs P A x := by
  unfold shortWeight
  rw [band_signal _ hx]
  funext x
  simp only [selectedBand,shifted,bandSeries,truncValue,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem marked_cost [NeZero W] {z : ℕ} {cs : List Column} (a : ℤ)
    (h : BinReady X s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : κ₀ ≤ s)
    (hc : ∀ c ∈ cs, admitted δ c) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (he : MeasurableSet E) (hE : WheelStable W E)
    (ht : shortTrial X (markedLimit X Q δ) A E B) (hl : longTrial X Q δ κ₀ A E B') :
    mass (mask W a (shifted A (signal X (shortWeight X s cs z Q)))) E ≤
      markedCost X Q s B B' cs := by
  refine (mass_mask a (shifted_cont A (signal_cont _ _)) he hE).trans ?_
  rw [selectedBand_sum (Nat.zero_lt_of_lt h.gt_one)]
  have hlog := Real.log_natCast_nonneg X
  refine (mass_weighted_sum _ (fun P => selectedBand X s cs P A)
    (fun P => (Real.log X:ℂ)*(-1:ℂ)^P.card) (fun _ _ => selectedBand_cont _ _ _ _ _)
    (C := Real.log X) (fun _ _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
      simp only [norm_pow,norm_neg,norm_one,one_pow,mul_one,le_refl])
    (fun _ hp => selectedBand_cost h hδ hδ' hs hc hz hp he ht hl)).trans ?_
  have hb := shortTrial_nonneg ht
  have hn := priceNorm_pos cs
  unfold markedCost bandCost
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (divs_card (little_prime z) Q)) hlog) _

end
end AdjacentPair.Ord

end FileOrdStrip
