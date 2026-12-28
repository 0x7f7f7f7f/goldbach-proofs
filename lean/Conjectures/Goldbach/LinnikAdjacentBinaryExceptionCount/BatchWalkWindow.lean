import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkRoutes
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkPeriod
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkPairs

section FileWalkWindow

namespace AdjacentPair.Walk
open Finset
open scoped Classical
noncomputable section

/- The elementary two-residue CRT argument from Wheel.active_nonempty,
isolated here from the earlier convolution framework. -/
def active (q n : ℕ) : Finset ℕ :=
  (Ioc 0 (n-1)).filter fun i => i.Coprime q ∧ (n-i).Coprime q

theorem active_nonempty {q n : ℕ} (hq : 0 < q) (hn : 2*q ≤ n) (he : Even n) :
    (active q n).Nonempty := by
  let a : ℕ → ℕ := fun p => if n % p = 1 then 2 else 1
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a id q.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hp _ hr h => (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)).mpr h)
  let i := x % q + q
  have hi : i < n := by have := Nat.mod_lt x hq; unfold i; omega
  have good (p : ℕ) (hp : p.Prime) (hd : p ∣ q) : i % p ≠ 0 ∧ i % p ≠ n % p := by
    have hmod : i ≡ a p [MOD p] :=
      ((Nat.add_modulus_modEq_iff.mpr (Nat.mod_modEq x q)).of_dvd hd).trans
        (hx p (Nat.mem_primeFactors.mpr ⟨hp, hd, hq.ne'⟩))
    change i % p = a p % p at hmod
    rw [hmod]
    have hp2 := hp.two_le
    unfold a
    split
    · next h =>
      have : 2 < p := by
        by_contra! hle
        have h' : p = 2 := by omega
        rw [h', Nat.even_iff.mp he] at h
        contradiction
      rw [Nat.mod_eq_of_lt this]
      omega
    · rw [Nat.mod_eq_of_lt (show 1 < p by omega)]
      omega
  refine ⟨i, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold i; omega, by omega⟩, ?_, ?_⟩⟩
  · exact Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hd h =>
      (good p hp hd).1 (Nat.mod_eq_zero_of_dvd h))
  · exact Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hd h =>
      (good p hp hd).2 ((Nat.modEq_iff_dvd' hi.le).mpr h))


structure Window (X W : ℕ) (h a l r : ℤ) : Prop where
  left : Endpoints X W a l r
  right : Endpoints X W (h-a) (h-r) (h-l)
  gap : 2*r < h

def domain (W : ℕ) (h a l r : ℤ) := grid W a l r ∪ grid W (h-a) (h-r) (h-l)

variable {X W : ℕ} {h a l r : ℤ}

theorem exists_window (hx : 100 ≤ X) (hw : 0 < W) (hw' : 2*W ≤ X)
    (h1 : (X:ℤ) ≤ h) (h2 : h ≤ 2*X) (he : Even h) :
    ∃ a l r, Window X W h a l r := by
  have hp : 0 ≤ h := by omega
  have he' : Even h.toNat := by
    obtain ⟨d,rfl⟩ := he
    exact ⟨d.toNat,by omega⟩
  obtain ⟨b,hb⟩ := active_nonempty hw (by omega : 2*W ≤ h.toNat) he'
  obtain ⟨hm,hb1,hb2⟩ := mem_filter.mp hb
  have hb' := (mem_Ioc.mp hm).2
  refine ⟨b,((X:ℤ)+3)/4,(47*(X:ℤ))/100,?_,?_,by omega⟩
  · refine ⟨by omega,by omega,by omega,?_⟩
    simpa [Int.gcd] using hb1.gcd_eq_one
  · refine ⟨by omega,by omega,by omega,?_⟩
    rw [show h - b = ((h.toNat-b:ℕ):ℤ) by omega]
    simpa [Int.gcd] using hb2.gcd_eq_one

theorem grid_card (hw : 0 < W) (hw' : 10*W ≤ X) (he : Endpoints X W a l r) :
    (grid W a l r).Nonempty ∧ (X:ℝ) ≤ 10*W*(grid W a l r).card := by
  let n := X / (5*W)
  let b := l + (a-l) % W
  have hp : (0:ℤ) < W := by positivity
  have hl : l ≤ b := le_add_of_nonneg_right (Int.emod_nonneg _ hp.ne')
  have hr : b < l+W := add_lt_add_right (Int.emod_lt_of_pos _ hp) _
  have hb : b ≡ a [ZMOD (W:ℤ)] := by
    simpa [b] using (Int.mod_modEq (a-l) W).add_left l
  have hc : (range n).card ≤ (grid W a l r).card := by
    apply card_le_card_of_injOn (fun d : ℕ => b+(W:ℤ)*d)
    · intro d hd
      have hd' : (d+1)*(5*W) ≤ X :=
        (Nat.le_div_iff_mul_le (by positivity : 0 < 5*W)).mp (mem_range.mp hd)
      have hd'' : ((d:ℤ)+1)*(5*W) ≤ (X:ℤ) := by exact_mod_cast hd'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans (le_add_of_nonneg_right (by positivity)),?_⟩,?_⟩
      · linarith only [he.2.2.1,hd'',hr]
      · simpa using hb.add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (W:ℤ) (d:ℤ)))
    intro i _ j _ hh
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hp.ne' (add_left_cancel hh))
  rw [card_range] at hc
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity : 0 < 5*W)).mpr (by omega)
  have h1 : X < (5*W)*(n+1) := Nat.lt_mul_div_succ X (by positivity : 0 < 5*W)
  refine ⟨card_pos.mp (hn.trans hc),?_⟩
  exact_mod_cast (show X ≤ 10*W*(grid W a l r).card by
    nlinarith only [h1,Nat.mul_le_mul_right W (show n + 1 ≤ 2*(grid W a l r).card by omega)])

theorem Window.disjoint (w : Window X W h a l r) :
    Disjoint (grid W a l r) (grid W (h-a) (h-r) (h-l)) := by
  apply disjoint_left.mpr
  intro x h1 h2
  have h3 := (mem_Icc.mp (mem_filter.mp h1).1).2
  have h4 := (mem_Icc.mp (mem_filter.mp h2).1).1
  linarith only [h3,h4,w.gap]

theorem Window.both_sub (w : Window X W h a l r) (hw : 0 < W) (hw' : 10*W ≤ X)
    {f : ℤ → ℝ} {t : ℝ} (hh : ∀ b x y, Endpoints X W b x y → grid W b x y ⊆ domain W h a l r → av (grid W b x y) f ≤ t) :
    av (domain W h a l r) f ≤ t := by
  have h1 := hh _ _ _ w.left subset_union_left
  have h2 := hh _ _ _ w.right subset_union_right
  have hl := (grid_card hw hw' w.left).1.card_pos
  have hr := (grid_card hw hw' w.right).1.card_pos
  rw [av_apply,div_le_iff₀ (by positivity)] at h1 h2
  rw [domain,av_apply,sum_union w.disjoint,card_union_of_disjoint w.disjoint,Nat.cast_add,
    div_le_iff₀ (by positivity),mul_add]
  exact add_le_add h1 h2

theorem Window.both (w : Window X W h a l r) (hw : 0 < W) (hw' : 10*W ≤ X)
    {f : ℤ → ℝ} {t : ℝ} (hh : ∀ a l r, Endpoints X W a l r → av (grid W a l r) f ≤ t) :
    av (domain W h a l r) f ≤ t :=
  w.both_sub hw hw' fun b x y he _ => hh b x y he

theorem Window.ne (w : Window X W h a l r) (hw : 0 < W) (hw' : 10*W ≤ X) :
    (domain W h a l r).Nonempty :=
  (grid_card hw hw' w.left).1.mono subset_union_left

theorem Window.both_abs (w : Window X W h a l r) (hw : 0 < W) (hw' : 10*W ≤ X)
    {f : ℤ → ℝ} {t s : ℝ}
    (hh : ∀ a l r, Endpoints X W a l r → |av (grid W a l r) f - s| ≤ t) :
    |av (domain W h a l r) f - s| ≤ t := by
  have h1 : av (domain W h a l r) f ≤ t+s :=
    w.both hw hw' fun a l r e => sub_le_iff_le_add.mp (abs_le.mp (hh _ _ _ e)).2
  have h2 : av (domain W h a l r) (-f) ≤ t-s := by
    apply w.both hw hw'
    intro a l r e
    rw [map_neg]
    linarith only [(abs_le.mp (hh _ _ _ e)).1]
  rw [map_neg] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem reflect_grid {x : ℤ} (hx : x ∈ grid W a l r) :
    h-x ∈ grid W (h-a) (h-r) (h-l) := by
  obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_Icc.mp hx1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(Int.ModEq.refl _).sub hx2⟩

theorem reflect_domain {x : ℤ} (hx : x ∈ domain W h a l r) :
    h-x ∈ domain W h a l r := by
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_right _ (reflect_grid hx)
  · apply mem_union_left
    simpa using reflect_grid (h := h) hx

open Reflect

theorem inside_grid {I : Finset ℤ} {R : ℤ}
    (hsub : grid W a l r ⊆ I) (hs : ∀ y ∈ I, h-y ∈ I) {x : ℤ}
    (hx : x ∈ grid W a l r) (hin : l+R ≤ x ∧ x ≤ r-R) :
    Interior I h R W x := by
  have ha := (mem_filter.mp hx).2
  have ht (z : ℤ) (hz : |z| ≤ R) (hw : (W:ℤ) ∣ z) : x + z ∈ I := by
    apply hsub
    have hb := abs_le.mp hz
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by
      simpa using ha.add (Int.modEq_zero_iff_dvd.mpr hw)⟩
  rintro ⟨b,z⟩ hloc
  cases b with
  | false => exact ht z (by simpa [Local] using hloc.1) (by simpa [Local] using hloc.2)
  | true =>
    have he := hs _ (ht (z+h) hloc.1 hloc.2)
    rwa [show h-(x+(z+h)) = slotAt x (true,z) by simp [slotAt];ring] at he

theorem grid_fringe {I : Finset ℤ} {R : ℤ} (hr : 0 ≤ R)
    (hsub : grid W a l r ⊆ I) (hs : ∀ y ∈ I, h-y ∈ I) :
    av (grid W a l r) (fun x => event (¬Interior I h R W x)) ≤
      2 * R / (grid W a l r).card := by
  let T := (grid W a l r).filter fun x => ¬ Interior I h R W x
  have ht : T ⊆ Ico l (l+R) ∪ Ioc (r-R) r := by
    intro x hx
    obtain ⟨hg,hn⟩ := mem_filter.mp hx
    have e : ¬(l+R ≤ x ∧ x ≤ r-R) := fun hi => hn (inside_grid hsub hs hg hi)
    have hh := mem_Icc.mp (mem_filter.mp hg).1
    rw [mem_union,mem_Ico,mem_Ioc]
    omega
  have hc := (card_le_card ht).trans (card_union_le _ _)
  rw [Int.card_Ico,Int.card_Ioc] at hc
  rw [av_apply,show (∑ x ∈ grid W a l r, event (¬Interior I h R W x)) =
    ∑ _x ∈ T, (1:ℝ) by
      unfold T
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h₁ : Interior I h R W x <;> simp [h₁,event],
      sum_const,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (T.card:ℤ) ≤ 2*R by omega)

theorem Window.thin (w : Window X W h a l r) {Y : ℝ} {R : ℤ}
    (hw : 0 < W) (hw' : 10*W ≤ X)
    (hy : 20 ≤ Y) (hwy : (W:ℝ) ≤ Y) (hr : 0 ≤ R) (hry : (R:ℝ)*Y^8 ≤ X) :
    Thin (domain W h a l r) h R W (1/Y^4) := by
  apply w.both_sub hw hw'
  intro a' l' r' he hsub
  refine (grid_fringe hr hsub (fun _ hx => reflect_domain hx)).trans ?_
  obtain ⟨hi,hc⟩ := grid_card hw hw' he
  have hpos := hi.card_pos
  have hy1 : 1 ≤ Y := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 10*W)
  calc
    _ = (R:ℝ)*(20*W*Y^4) := by ring
    _ ≤ (R:ℝ)*(Y*Y*Y^4) := by gcongr
    _ = (R:ℝ)*Y^6 := by ring
    _ ≤ (R:ℝ)*Y^8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by decide)) (by positivity)
    _ ≤ X := hry
    _ ≤ _ := by simpa using hc

end
end AdjacentPair.Walk

end FileWalkWindow

section FileWalkSlot

namespace AdjacentPair.Walk
open Finset Selberg Reflect
open scoped Classical
noncomputable section

def major (X W : ℕ) (r : ℝ) : ℤ → ℝ := weight (sift X W r) (Selberg.cut X r)

def majorCap (X : ℕ) (r : ℝ) := (Selberg.cut X r : ℝ)^2

theorem rim_small {X W R m N : ℕ} {Y : ℝ} (hy : 20 ≤ Y) (hwy : (W:ℝ) ≤ Y)
    (hyX : Y^8 ≤ X) (hN : (X:ℝ) ≤ 10*W*N) (hn : 0 < N)
    (hR : ((R:ℝ)^2)^m ≤ Y) : rim R m W N ≤ 1 / Y := by
  have hy1 : 1 ≤ Y := by linarith
  have hy' : 0 < Y := by linarith
  have hne : 0 < (N:ℝ) := by positivity
  have hu : Y^8 ≤ 10*Y*N := hyX.trans (hN.trans (by gcongr))
  unfold rim
  calc
    _ ≤ Y * (2*Y*Y/N) := by gcongr
    _ ≤ 1 / Y := by
      rw [← mul_div_assoc,div_le_div_iff₀ hne hy']
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 10*Y)
      calc
        _ = 20*Y^5 := by ring
        _ ≤ Y*Y^5 := by gcongr
        _ = Y^6 := by ring
        _ ≤ Y^8 := pow_le_pow_right₀ hy1 (by decide)
        _ ≤ _ := by simpa using hu

theorem raw_prod (P : Pool) (R : ℕ) (ts : List Slot) (hn : (ts.map Prod.snd).Nodup) :
    raw (weight P R) ts = fun x => ∏ c ∈ (ts.map Prod.snd).toFinset, weight P R (x+c) := by
  ext x
  rw [List.prod_toFinset _ hn]
  clear hn
  induction ts with
  | nil => simp [raw]
  | cons t ts ih =>
    change weight P R (slotAt x t) * raw (weight P R) ts x = _
    simp only [ih,List.map_cons,List.prod_cons]
    unfold slotAt
    split
    · rw [weight_even]
    · rfl

variable {X W : ℕ} {h a l u R : ℤ} {Y r ε : ℝ} {i : ℕ}

def Premium (X W : ℕ) (r ε : ℝ) (i : ℕ) :=
  ∀ T : Finset ℤ, T.card ≤ degree i → (∀ t ∈ T, |t| ≤ 4*X) →
    premium (sift X W r) (fun t : ↥T => (t:ℤ)) - 1 ≤ ε/2

theorem make_sieve (w : Window X W h a l u) (hw : 0 < W) (hw' : 10*W ≤ X)
    (hh : |h| ≤ 2*X) (hy : 20 ≤ Y) (hwy : (W:ℝ) ≤ Y)
    (hyX : Y^8 ≤ X) (he : 1/Y ≤ ε/2) (hr : 0 < Selberg.cut X r)
    (hcap : majorCap X r ^ degree i ≤ Y) (hp : Premium X W r ε i)
    (hR : 2^(i+1)*R ≤ (X:ℤ)) :
    Sieve (domain W h a l u) h R W i (majorCap X r) ε (major X W r) := by
  have hm : 1 ≤ majorCap X r := one_le_pow₀ (by exact_mod_cast hr)
  have h0 (x : ℤ) : 1 ≤ 2 * major X W r x ∧ major X W r x ≤ majorCap X r :=
    weight_bound (prime_pool _ _) hr x
  refine ⟨fun x => ⟨by linarith only [(h0 x).1],(h0 x).2⟩,fun x => (h0 x).1,hm,?_⟩
  intro ts hs hl hn
  unfold major
  rw [raw_prod _ _ _ hn]
  apply w.both_abs hw hw'
  intro b s t hb
  obtain ⟨hI,hI'⟩ := grid_card hw hw' hb
  apply weight_mean (prime_pool _ _) (pool_coprime _ hw) hI hr
  intro T hT
  have ht : T.card ≤ degree i := (card_le_card hT).trans
    ((List.toFinset_card_le _).trans (by simpa using hs))
  have ht' : ∀ c ∈ T, |c| ≤ 4*X := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hT hc))
    have ha := abs_le.mp ((hl x hx).1.trans hR)
    have hh' := abs_le.mp hh
    rw [abs_le]
    split at ha <;> omega
  have hc := (pow_le_pow_right₀ hm ht).trans hcap
  have h1 := (rim_small hy hwy hyX hI' hI.card_pos hc).trans he
  exact (add_le_add h1 (hp T ht ht')).trans_eq (by ring)

def restrict (X : ℕ) (V : ℤ → ℝ) (x : ℤ) :=
  if (X:ℤ) ≤ 8*x ∧ x ≤ 2*X then V x else 0

def normCost (C r γ : ℝ) := 2 + (C+1)*(2 * scale r) + 2*γ

theorem normCost_two {C γ : ℝ} (hc : 0 < C) (hr : 0 < r) (hg : 0 < γ) :
    2 ≤ normCost C r γ := by
  have hp := scale_pos hr
  unfold normCost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem rough_prime {s : ℝ} (hx : (X:ℝ)^s * 8 < X) :
    RoughCol X W s 1 (primeCol X W) := by
  intro x hl _hu
  have h1 := Real.log_natCast_nonneg X
  have h0 : 0 < (X:ℤ) := by
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ (X:ℝ)^s * 8) hx
  have h2 : 0 < x := by omega
  unfold primeCol
  split
  · rename_i hp
    refine ⟨by rw [abs_of_nonneg (by positivity),one_mul],fun _ p hq hq' hd => ?_⟩
    have he : p = x.natAbs := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd.mp hd)
    have hh := (mul_le_mul_of_nonneg_right hq' (by norm_num : (0:ℝ) ≤ 8)).trans_lt hx
    have hp' : (p:ℤ)*8 < X := by exact_mod_cast hh
    omega
  · exact ⟨by rw [abs_zero];positivity,fun h => (h rfl).elim⟩

theorem rough_bound {s C : ℝ} {V : ℤ → ℝ} (hc : 0 < C) (hr : 0 < r)
    (hcut : 0 < Selberg.cut X r) (hP : (X:ℝ)^(r/4) ≤ (X:ℝ)^s)
    (hm : (W.totient:ℝ)/W * Real.log X ≤ scale r * H (sift X W r) (Selberg.cut X r))
    (hv : RoughCol X W s C V) :
    Dom (major X W r) (restrict X V) (C * (2 * scale r)) ∧
      Small (restrict X V) (C * Real.log X) := by
  have hs := scale_pos hr
  have hl := Real.log_natCast_nonneg X
  have h0 (x : ℤ) : 0 ≤ major X W r x := by
    have hh : 1 ≤ 2 * major X W r x := (weight_bound (prime_pool _ _) hcut x).1
    linarith
  have hu : (W.totient:ℝ)/W ≤ 1 := by
    rcases eq_or_ne W 0 with hw|hw
    · simp [hw]
    exact (div_le_one (by positivity : 0 < (W:ℝ))).mpr (by exact_mod_cast Nat.totient_le W)
  constructor
  · intro x
    unfold restrict
    split
    · rename_i hx
      by_cases h : V x = 0
      · rw [h,abs_zero];exact mul_nonneg (by positivity) (h0 x)
      have hh : major X W r x = (1 + H (sift X W r) (Selberg.cut X r))/2 := by
        apply weight_rough _ (prime_pool _ _) hcut
        intro p hp
        have hd := mem_primes.mp (mem_sdiff.mp hp).1
        exact (hv x hx.1 hx.2).2 h p hd.2 (hd.1.le.trans hP)
      refine (hv x hx.1 hx.2).1.trans ((mul_le_mul_of_nonneg_left hm hc.le).trans ?_)
      rw [hh]
      nlinarith only [mul_pos hc hs]
    · rw [abs_zero];exact mul_nonneg (by positivity) (h0 x)
  intro x
  unfold restrict
  split
  · rename_i hx
    exact (hv x hx.1 hx.2).1.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hl hu) hc.le)
  · rw [abs_zero];positivity

theorem restrict_grid {V : ℤ → ℝ} {x d : ℤ} (he : Endpoints X W a l u)
    (hx : x ∈ grid W a l u) (hd : 8*|d| ≤ (X:ℤ)) :
    restrict X V (x-d) = V (x-d) := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hx).1
  have h1 := he.1
  have h2 := he.2.1
  have h3 := abs_le.mp (le_refl |d|)
  exact ite_eq_left (by constructor <;> omega)

theorem restrict_base {V : ℤ → ℝ} {x : ℤ} (he : Endpoints X W a l u)
    (hx : x ∈ grid W a l u) : restrict X V x = V x := by
  simpa using restrict_grid (V := V) he hx (d := 0) (by simp)

theorem restrict_prime {x : ℤ} (hx : restrict X (primeCol X W) x ≠ 0) :
    0 ≤ x ∧ x.toNat.Prime := by
  unfold restrict at hx
  split at hx
  · rename_i h
    have hx' : 0 ≤ x := by omega
    unfold primeCol at hx
    split at hx
    · rename_i hp
      refine ⟨hx',?_⟩
      rwa [show x.toNat = x.natAbs by omega]
    · exact (hx rfl).elim
  · exact (hx rfl).elim

theorem make_data {s C γ η κ : ℝ} {j D : ℕ} {V : ℤ → ℝ}
    (w : Window X W h a l u) (hw : 0 < W) (hw' : 10*W ≤ X)
    (hc : 0 < C) (hr : 0 < r) (hg : 0 < γ)
    (hcut : 0 < Selberg.cut X r) (hP : (X:ℝ)^(r/4) ≤ (X:ℝ)^s)
    (hx : (X:ℝ)^(r/4) * 8 < X) (hK : 0 < (X:ℝ)^κ)
    (hm : (W.totient:ℝ)/W * Real.log X ≤ scale r * H (sift X W r) (Selberg.cut X r))
    (hv : RoughCol X W s C V) (ho : O2 X W D κ γ ε V) (hf : O5 X W η γ ε V)
    (hR : 2^(j+1)*R ≤ (D:ℤ)) (hd : 8*D ≤ X) :
    Data (domain W h a l u) h R W j (normCost C r γ) η γ ε ((X:ℝ)^κ)
      (C*Real.log X + γ) (major X W r) (restrict X V) (restrict X (primeCol X W)) := by
  obtain ⟨hV,hL⟩ := rough_bound hc hr hcut hP hm hv
  have hQ := (rough_bound zero_lt_one hr hcut le_rfl hm (rough_prime hx)).1
  have hs := scale_pos hr
  have h0 (x : ℤ) : 1 ≤ 2 * major X W r x := (weight_bound (prime_pool _ _) hcut x).1
  have ha (x : ℤ) : 0 ≤ major X W r x := by linarith only [h0 x]
  constructor
  · intro x
    have h := Real.log_natCast_nonneg X
    change (0:ℝ) ≤ _
    unfold restrict primeCol
    split_ifs <;> positivity
  · intro x
    exact (hQ x).trans (mul_le_mul_of_nonneg_right (by
      unfold normCost
      nlinarith only [mul_pos hc hs,hg]) (ha x))
  · intro x
    rw [Pi.sub_apply]
    apply (abs_sub _ _).trans
    rw [abs_of_pos hg]
    apply (add_le_add (hV x) le_rfl).trans
    unfold normCost
    nlinarith only [ha x,mul_le_mul_of_nonneg_left (h0 x) hg.le,mul_nonneg hs.le (ha x)]
  · intro x
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hL x) (abs_of_pos hg).le)
  · apply w.both_abs hw hw'
    intro b x y e
    rw [av_congr (g := primeCol X W) fun _ hx => restrict_base e hx]
    exact (hf b x y e).1
  · apply w.both_abs hw hw'
    intro b x y e
    rw [av_congr (g := V) fun _ hx => restrict_base e hx]
    exact (hf b x y e).2.1
  · apply w.both hw hw'
    intro b x y e
    apply le_trans _ (hf b x y e).2.2
    exact (av_congr fun _ hx => by rw [restrict_base e hx,restrict_base e hx]).le
  intro S hS hs'
  have hsh : Shifts X W D κ S :=
    ⟨hs', fun d he => ⟨(hS d he).1.trans hR, (hS d he).2⟩⟩
  have hn : S.Nonempty := card_pos.mp (by exact_mod_cast hK.trans_le hs')
  apply w.both hw hw'
  intro b x y e
  apply le_trans _ (ho b x y e S hsh)
  apply le_of_eq
  apply av_congr
  intro z hz
  unfold avg
  change |av S _| = |av S (fun d => V (z-d)) - γ|
  rw [← av_const hn γ,← av_sub]
  apply congrArg abs
  apply av_congr
  intro d hd'
  have ht := (hsh.2 d hd').1
  rw [Pi.sub_apply,restrict_grid e hz (by omega),av_const hn]

end
end AdjacentPair.Walk

end FileWalkSlot
