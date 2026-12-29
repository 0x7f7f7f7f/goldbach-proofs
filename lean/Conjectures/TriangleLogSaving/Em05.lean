import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.TypeIiSpacingBound

noncomputable section
namespace EM
open Finset Filter
open scoped Classical
abbrev Ed := ((ℕ × ℕ) × (ℕ × ℕ))
abbrev Key := ℕ × Finset ℕ
abbrev Slice := Finset Ed
structure Graph where
  pp : Slice
  pn : Slice
  np : Slice
  r : Ed → Key
  c : Ed → Key

def graph (n : ℕ) : Graph :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let J := Finset.Icc 1 n
  let Ed := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
  let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
    (ArithmeticFunction.moebius d : ℝ))
  let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
  let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
  let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
  let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
  let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
  let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ Ed ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
   (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
  let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
   @Finset.filter _ f (fun _ => Classical.propDecidable _) H
  let H := pick Ed allowed
  let pp := pick H fun e => pos e.1.1 ∧ pos e.1.2
  let pn := pick H fun e => pos e.1.1 ∧ neg e.1.2
  let np := pick H fun e => neg e.1.1 ∧ pos e.1.2
  ⟨pp,pn,np,sr,sc⟩

def deg (r : Ed → Key) (A : Slice) (x : Key) := (A.filter fun e => r e = x).card
def F (G : Graph) := G.pp.filter fun e =>
  0 < deg G.r G.pn (G.r e) ∧ 0 < deg G.c G.np (G.c e)
def share (G : Graph) (e : Ed) := min (1 : ℝ)
  (min ((deg G.r G.pn (G.r e) : ℝ) / deg G.r (F G) (G.r e))
       ((deg G.c G.np (G.c e) : ℝ) / deg G.c (F G) (G.c e)))
def W (G : Graph) := ∑ e ∈ F G, share G e
def seg (X : ℕ) := (Ico X (2*X)).filter Even

def bad (r : Ed → Key) (B A : Slice) (z : ℝ) (x : Key) :=
  (deg r B x : ℝ) ≤ z * deg r A x
def bill (A : Slice) (s : Ed → Prop) := ((A.filter s).card : ℝ)

lemma bad_cost (r : Ed → Key) (B A : Slice) {z : ℝ} (hz : 0 ≤ z) :
    bill B (fun e => bad r B A z (r e)) ≤ z * A.card := by
  let S := B.image r ∪ A.image r
  have aux (T : Slice) (ht : T ⊆ B ∨ T ⊆ A) :
      (T.card : ℝ) = ∑ x ∈ S, (deg r T x : ℝ) := by
    have h : ∀ e ∈ T, r e ∈ S := by
      intro e he
      exact mem_union.mpr (ht.imp (fun f => mem_image_of_mem _ (f he))
        (fun f => mem_image_of_mem _ (f he)))
    have eq := sum_fiberwise_of_maps_to h (fun _ => (1 : ℝ))
    simpa [deg] using eq.symm
  unfold bill
  rw [aux _ (.inl (filter_subset _ _)),aux A (.inr Subset.rfl),mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : bad r B A z x
  · have he : (B.filter (fun e => bad r B A z (r e))).filter (fun e => r e = x) =
        B.filter (fun e => r e = x) := by
      ext e
      simp only [mem_filter]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ h⟩,t.2⟩⟩
    unfold deg
    rw [he]
    exact h
  · have he : (B.filter (fun e => bad r B A z (r e))).filter (fun e => r e = x) = ∅ := by
      ext e
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun t => h (t.2 ▸ t.1.2)
    simp only [deg,he,card_empty,Nat.cast_zero]
    positivity

def cost (G : Graph) (r c : Key → Prop) :=
  bill G.pp (fun e => ¬ r (G.r e) ∧ ¬ c (G.c e)) +
  bill G.pn (fun e => r (G.r e)) + bill G.np (fun e => c (G.c e))

lemma cut (G : Graph) {z : ℝ} (hz : 0 < z) (ho : z ≤ 1) :
    ∃ r c, z * cost G r c ≤ W G + 2*z^2*(G.pp.card:ℝ) := by
  let r := bad G.r G.pn (F G) z
  let c := bad G.c G.np (F G) z
  let T := G.pp.filter (fun e => ¬ r (G.r e) ∧ ¬ c (G.c e))
  refine ⟨r,c,?_⟩
  have hgood (e : Ed) (he : e ∈ T) :
      e ∈ F G ∧ z ≤ share G e := by
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp he
    have hr := lt_of_not_ge h₁
    have hc := lt_of_not_ge h₂
    have h : e ∈ F G := mem_filter.mpr ⟨hp, by
      constructor
      · exact (Nat.cast_pos (α := ℝ)).mp (lt_of_le_of_lt (by positivity) hr)
      · exact (Nat.cast_pos (α := ℝ)).mp (lt_of_le_of_lt (by positivity) hc)⟩
    have hd (f : Ed → Key) : (0:ℝ) < deg f (F G) (f e) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨e,mem_filter.mpr ⟨h,rfl⟩⟩)
    exact ⟨h,le_min ho (le_min ((le_div_iff₀ (hd G.r)).mpr hr.le)
      ((le_div_iff₀ (hd G.c)).mpr hc.le))⟩
  have hw : z * (T.card:ℝ) ≤ W G := calc
    _ = ∑ _ ∈ T, z := by simp [mul_comm]
    _ ≤ ∑ e ∈ T, share G e := sum_le_sum fun e he => (hgood e he).2
    _ ≤ W G := sum_le_sum_of_subset_of_nonneg (fun e he => (hgood e he).1)
      fun e _ _ => by unfold share; positivity
  have ha : (F G).card ≤ G.pp.card := card_le_card (filter_subset _ _)
  have hb := (bad_cost G.r G.pn (F G) hz.le).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hz.le)
  have hd := (bad_cost G.c G.np (F G) hz.le).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hz.le)
  unfold cost
  have he : bill G.pp (fun e => ¬r (G.r e) ∧ ¬c (G.c e)) = (T.card:ℝ) := by
    unfold bill T
    congr
  rw [he]
  linarith only [hw,mul_le_mul_of_nonneg_left hb hz.le,mul_le_mul_of_nonneg_left hd hz.le]

def Upper (K : ℝ) (X : ℕ) :=
  (∑ n ∈ seg X, ((graph n).pp.card:ℝ)) * (1+Real.log X)^2 ≤ K * (X:ℝ)^2
def Lower (k : ℝ) (X : ℕ) :=
  ∀ r c : ℕ → Key → Prop, k * (X:ℝ)^2 ≤
    (∑ n ∈ seg X, cost (graph n) (r n) (c n)) * (1+Real.log X)^2

theorem combine {K k : ℝ} (hK : 0 < K) (hk : 0 < k)
    (hu : ∀ᶠ X in atTop, Upper K X) (hl : ∀ᶠ X in atTop, Lower k X) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ X : ℕ, N ≤ X →
      δ*(X:ℝ)^2/(1+Real.log X)^2 ≤ ∑ n ∈ seg X, W (graph n) := by
  let z := min 1 (k/(4*K))
  have hz : 0 < z := by unfold z; positivity
  have h : z * (4*K) ≤ k := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and hl)
  refine ⟨z*k/2,by positivity,max N 4,le_max_right ..,?_⟩
  intro X hX
  have hL : 0 < 1 + Real.log X := by
    have := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
    linarith
  obtain ⟨h₁,h₂⟩ := hN X (by omega)
  choose r c hc using fun n => cut (graph n) hz (show z ≤ 1 from min_le_left ..)
  have hs := sum_le_sum (s := seg X) fun n _ => hc n
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  apply (div_le_iff₀ (by positivity)).mpr
  unfold Upper at h₁
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (1+Real.log X)),
    mul_le_mul_of_nonneg_left (h₂ r c) hz.le,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg z),
    mul_le_mul_of_nonneg_right h (show 0 ≤ z*(X:ℝ)^2 by positivity)]

open Real Chebyshev
def invn (n : ℕ) := (n:ℝ)⁻¹
def band (x y : ℝ) := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime
lemma mb {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℕ} :
    p ∈ band x y ↔ x < p ∧ (p:ℝ) ≤ y ∧ p.Prime := by
  simp only [band,mem_filter,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hy,and_assoc]
lemma hsum (n : ℕ) : ∑ j ∈ Ioc 0 n, invn j = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast,invn]
  rw [show Ioc 0 n = Icc 1 n by ext; simp only [mem_Ioc,mem_Icc]; omega]
lemma hdif {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ Ioc m n, invn j = (harmonic n:ℝ) - harmonic m := by
  rw [← hsum,← hsum,← sum_Ioc_consecutive invn (Nat.zero_le m) h,add_sub_cancel_left]

set_option maxHeartbeats 700000 in
lemma partial_sum {m n : ℕ} (h : m ≤ n) :
    (∑ p ∈ (Ioc m n).filter Nat.Prime, log p * invn p) =
    theta n / (n+1) - theta m / (m+1) +
      ∑ i ∈ Ioc m n, theta i / (i+1) * invn i := by
  rw [sum_filter]
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hh : theta (↑(n+1 : ℕ)) =
        theta n + if (n+1).Prime then log ↑(n+1 : ℕ) else 0 := by
      simp only [theta,Nat.floor_natCast,sum_filter,sum_Ioc_succ_top (Nat.zero_le n)]
    rw [sum_Ioc_succ_top h,sum_Ioc_succ_top h,ih,hh]
    unfold invn
    push_cast
    split <;> field_simp <;> ring
lemma thetaB (n : ℕ) : theta n / (n+1) ≤ 2 := by
  have h := theta_le_log4_mul_x (Nat.cast_nonneg n)
  have : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith
lemma bandUp {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : 1 ≤ y) :
    (∑ p ∈ band x y, log p * invn p) ≤ 4 + 2 * (log y - log x) := by
  unfold band
  rw [partial_sum (Nat.floor_mono h)]
  have hh : (∑ i ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, theta i / (i+1) * invn i) ≤
      2*((harmonic ⌊y⌋₊:ℝ) - harmonic ⌊x⌋₊) := by
    rw [← hdif (Nat.floor_mono h),mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (thetaB i)
      (by unfold invn; positivity)
  linarith only [hh,thetaB ⌊y⌋₊,harmonic_floor_le_one_add_log y hy,
    log_le_harmonic_floor x hx,div_nonneg (theta_nonneg (⌊x⌋₊ : ℝ))
      (show (0:ℝ) ≤ (⌊x⌋₊:ℝ)+1 by positivity)]

lemma bandLow : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y →
    log y - log x - 9 ≤ (∑ p ∈ band x y, invn p) * (4 * log y) := by
  have he : ∀ᶠ t : ℝ in atTop, (1:ℝ)/2 ≤ theta t / t :=
    tendsto_theta_div_atTop.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨t,ht⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (1:ℝ)] with x hx hx1 y h
  have hs : (harmonic ⌊y⌋₊:ℝ) - harmonic ⌊x⌋₊ ≤
      4 * ∑ i ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, theta i / (i+1) * invn i := by
    rw [← hdif (Nat.floor_mono h),mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := (Nat.floor_lt (by linarith : 0 ≤ x)).mp (mem_Ioc.mp hi).1
    have ht' := (le_div_iff₀ (by linarith : (0:ℝ) < i)).mp (ht i (by linarith))
    rw [← mul_assoc]
    apply le_mul_of_one_le_left (by unfold invn; positivity)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have hu : (∑ p ∈ band x y, log p * invn p) ≤
      (∑ p ∈ band x y, invn p) * log y := by
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp',hp'',_⟩ := (mb (by linarith : 0 ≤ x) (by linarith : 0 ≤ y)).mp hp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) hp'') (by unfold invn; positivity)
  unfold band at hu ⊢
  rw [partial_sum (Nat.floor_mono h)] at hu
  linarith only [hu,hs,thetaB ⌊x⌋₊,harmonic_floor_le_one_add_log x hx1,
    log_le_harmonic_floor y (by linarith),div_nonneg (theta_nonneg (⌊y⌋₊ : ℝ))
      (show (0:ℝ) ≤ (⌊y⌋₊:ℝ)+1 by positivity)]

def pairs (z : ℝ) := ((band 0 (2*z)) ×ˢ (band 0 (2*z))).filter fun w =>
  z < (w.1:ℝ)*w.2 ∧ z < (w.2:ℝ)^2
set_option maxHeartbeats 800000 in
lemma pairUp {z : ℝ} (hz : 1 ≤ z) (hl : 1 ≤ log z) :
    ∑ w ∈ pairs z, invn w.1 * invn w.2 ≤ 240 := by
  let P := band 0 (2*z)
  have hz0 : 0 < z := by linarith
  have h (u : ℕ) (hu : u ∈ P) :
      (∑ v ∈ P, if z < (u:ℝ)*v ∧ z < (v:ℝ)^2 then invn u * invn v else 0) *
        log z ≤ 30 * (log u * invn u) := by
    obtain ⟨hu',_,hp⟩ := (mb le_rfl (by linarith : 0 ≤ 2*z)).mp hu
    have hlu := (log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ u by exact_mod_cast hp.two_le))
    have hb := bandUp (show (0:ℝ) ≤ z/u by positivity)
      (show z/u ≤ 2*z by
        rw [div_le_iff₀ hu']
        nlinarith [show (2:ℝ) ≤ u by exact_mod_cast hp.two_le]) (by linarith)
    rw [log_mul (by norm_num) hz0.ne',log_div hz0.ne' hu'.ne'] at hb
    have hh : 2*(∑ v ∈ band (z/u) (2*z), log v * invn v) ≤ 30 * log u := by
      linarith [log_two_gt_d9,log_two_lt_d9]
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (by unfold invn; positivity)
      |>.trans_eq (mul_assoc _ _ _))
    rw [sum_mul]
    have he : band (z/u) (2*z) = P.filter (fun v : ℕ => z/u < (v:ℝ)) := by
      ext v
      simp only [P,mem_filter,mb (show 0 ≤ z/u by positivity) (show 0 ≤ 2*z by linarith),
        mb (show (0:ℝ) ≤ 0 by norm_num) (show 0 ≤ 2*z by linarith)]
      have : 0 ≤ z/u := by positivity
      constructor
      · exact fun a => ⟨⟨this.trans_lt a.1,a.2⟩,a.1⟩
      · exact fun a => ⟨a.2,a.1.2⟩
    rw [he,sum_filter,mul_sum,sum_mul]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv',_,_⟩ := (mb le_rfl (by linarith : 0 ≤ 2*z)).mp hv
    have hlv := log_nonneg (show (1:ℝ) ≤ v by exact_mod_cast
      (show 1 ≤ v from Nat.cast_pos.mp hv'))
    split_ifs with a b
    · have he' := log_le_log hz0 a.2.le
      rw [log_pow] at he'
      push_cast at he'
      linarith only [mul_le_mul_of_nonneg_left he'
        (show 0 ≤ invn u * invn v by unfold invn; positivity)]
    · exact (b ((div_lt_iff₀ hu').mpr (by rw [mul_comm]; exact a.1))).elim
    · unfold invn
      rw [zero_mul]
      positivity
    · simp
  have hp := bandUp (x:=0) le_rfl (y:=2*z) (by linarith) (by linarith)
  rw [log_zero,log_mul (by norm_num) hz0.ne'] at hp
  apply le_of_mul_le_mul_right _ (by linarith : 0 < log z)
  unfold pairs
  rw [sum_filter,sum_product,sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  unfold P
  linarith [log_two_lt_d9]

def isR (z : ℝ) (t : ℕ) := ∀ j ∈ Ioc 0 ⌊√z⌋₊, Nat.Coprime t j

def rough (X : ℕ) (z : ℝ) :=
  (Ioc 0 (2*X)).filter (isR z)

lemma roughUp {X : ℕ} {z : ℝ} (hz : 1 ≤ z) (hl : 1 ≤ log z)
    (hx : (X:ℝ) = z^16) :
    ∑ t ∈ rough X z, invn t ≤ 80 := by
  let J := Ioc 0 ⌊√z⌋₊
  have hz0 : 0 < z := by linarith
  have hX : 0 < (X:ℝ) := by rw [hx]; positivity
  have hj : log z / 2 ≤ ∑ j ∈ J, invn j := by
    rw [hsum,← log_sqrt hz0.le]
    exact log_le_harmonic_floor _ (sqrt_nonneg _)
  have hb : (∑ t ∈ rough X z, invn t) * (∑ j ∈ J, invn j) ≤
      ∑ d ∈ Ioc 0 ((2*X)^2), invn d := by
    rw [sum_mul_sum,← sum_product _ _ (fun a => invn a.1 * invn a.2)]
    refine sum_le_sum_of_injOn (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨t,j⟩ ht ⟨u,k⟩ hu e
      obtain ⟨ht,hj'⟩ := mem_product.mp ht
      obtain ⟨hu,hk⟩ := mem_product.mp hu
      change t*j = u*k at e
      have et : t = u := Nat.dvd_antisymm
        (((mem_filter.mp ht).2 k hk).dvd_of_dvd_mul_right (e ▸ dvd_mul_right t j))
        (((mem_filter.mp hu).2 j hj').dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right u k))
      subst u
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_Ioc.mp (mem_filter.mp ht).1).1 e)
    · apply image_subset_iff.mpr
      rintro ⟨t,j⟩ h
      obtain ⟨ht,hj'⟩ := mem_product.mp h
      obtain ⟨ht0,ht'⟩ := mem_Ioc.mp (mem_filter.mp ht).1
      obtain ⟨hj0,hj''⟩ := mem_Ioc.mp hj'
      have hle : (j:ℝ) ≤ X := (Nat.le_floor_iff (sqrt_nonneg _)).mp hj'' |>.trans (by
        rw [hx]
        exact (sqrt_le_self_iff.mpr (.inr hz)).trans (le_self_pow₀ hz (by decide)))
      exact mem_Ioc.mpr ⟨mul_pos ht0 hj0,by
        rw [sq]
        exact Nat.mul_le_mul ht' ((Nat.cast_le.mp hle).trans (by omega))⟩
    · intro i _
      simp [invn,mul_comm]
    · intro i _ _
      unfold invn
      positivity
  rw [hsum ((2*X)^2)] at hb
  have h := (mul_le_mul_of_nonneg_left hj (show 0 ≤ ∑ t ∈ rough X z, invn t by
    unfold invn; positivity)).trans (hb.trans (harmonic_le_one_add_log _))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow,log_mul (by norm_num) hX.ne',hx,log_pow] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < log z by linarith)
  linarith [log_two_lt_d9]

def sig (n a : ℕ) := (Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ a
def reps (X : ℕ) (z : ℝ) := pairs z ×ˢ rough X z
def cf (w : (ℕ × ℕ) × ℕ) := w.1.1*w.1.2*w.2
lemma repr_pos {X n a : ℕ} {z : ℝ} (hz : 1 ≤ z) (hx : (X:ℝ) = z^16)
    (hX : X ≤ n) (hn : n < 2*X) (ha : 0 < a) (han : a ≤ n)
    (hs : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig n a = {1,u,v}) :
    ∃ w ∈ reps X z, cf w = a := by
  obtain ⟨u,v,hu,hv,huv,he⟩ := hs
  have su : u^16 ≤ n ∧ u ∣ a := (mem_filter.mp
    (show u ∈ sig n a by rw [he]; simp)).2
  have sv : v^16 ≤ n ∧ v ∣ a := (mem_filter.mp
    (show v ∈ sig n a by rw [he]; simp)).2
  have h := ((Nat.coprime_primes hu hv).mpr huv.ne).mul_dvd_of_dvd_of_dvd su.2 sv.2
  have hn' : (n:ℝ) < (2*z)^16 := by
    have hh : (n:ℝ) < 2*X := by exact_mod_cast hn
    rw [hx] at hh
    rw [mul_pow]
    exact hh.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hz0 : 0 < z := by linarith
  have hsmall {d : ℕ} (hp : 0 < d) (hd : d ∣ a) (hdz : (d:ℝ) ≤ z) :
      d = 1 ∨ d.Prime := by
    have hd' : d^16 ≤ n := by
      have : (d:ℝ)^16 ≤ n := (pow_le_pow_left₀ (Nat.cast_nonneg _) hdz 16).trans
        (hx ▸ Nat.cast_le.mpr hX)
      exact_mod_cast this
    have hm : d ∈ sig n a := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd ha hd).trans han⟩,hd',hd⟩
    rw [he] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hu
    · exact Or.inr hv
  have hlarge : z < (u:ℝ)*v := by
    by_contra! hd
    exact (hsmall (mul_pos hu.pos hv.pos) h (by exact_mod_cast hd)).elim
      (fun e => hu.ne_one (Nat.eq_one_of_dvd_one (e ▸ dvd_mul_right u v)))
      (Nat.not_prime_mul hu.ne_one hv.ne_one)
  have hv' : (v:ℝ) ≤ 2*z := by
    by_contra! h'
    exact (not_le_of_gt hn') ((pow_le_pow_left₀ (by positivity) h'.le 16).trans
      (by exact_mod_cast sv.1))
  obtain ⟨t,rfl⟩ := h
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  refine ⟨((u,v),t),mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hlarge,?_⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,?_⟩,?_⟩⟩,rfl⟩
  · exact (mb le_rfl (by positivity)).mpr ⟨by exact_mod_cast hu.pos,
      (Nat.cast_le.mpr huv.le).trans hv',hu⟩
  · exact (mb le_rfl (by positivity)).mpr ⟨by exact_mod_cast hv.pos,hv',hv⟩
  · rw [sq]
    exact hlarge.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr huv.le) (by positivity))
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hu.pos hv.pos)).trans (han.trans hn.le)
  intro j hj
  obtain ⟨hj0,hj'⟩ := mem_Ioc.mp hj
  apply Nat.coprime_of_dvd
  intro r hr hrt hrj
  have hr' := (Nat.le_floor_iff (sqrt_nonneg _)).mp ((Nat.le_of_dvd hj0 hrj).trans hj')
  have hrz : (r:ℝ)^2 ≤ z := (le_sqrt (by positivity) hz0.le).mp hr'
  have hr₁ : r ∈ sig n (u*v*t) := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos,
    (Nat.le_of_dvd ha (dvd_mul_of_dvd_right hrt _)).trans han⟩,by
      have hh := (pow_le_pow_left₀ (Nat.cast_nonneg _) (hr'.trans (sqrt_le_self_iff.mpr (.inr hz))) 16).trans
        (show z^16 ≤ (n:ℝ) by rw [← hx]; exact_mod_cast hX)
      exact_mod_cast hh,dvd_mul_of_dvd_right hrt _⟩
  rw [he] at hr₁
  simp only [mem_insert,mem_singleton] at hr₁
  have hdr : r ∣ u*v := hr₁.elim (fun e => (hr.ne_one e).elim) fun e =>
    e.elim (fun e => e.symm ▸ dvd_mul_right u v) (fun e => e.symm ▸ dvd_mul_left v u)
  have h₂ := hsmall (pow_pos hr.pos 2)
    (by rw [sq]; exact Nat.mul_dvd_mul hdr hrt) (by exact_mod_cast hrz)
  exact h₂.elim (fun h' => hr.not_dvd_one (h' ▸ dvd_pow_self r (by decide : 2 ≠ 0)))
    (Nat.Prime.not_prime_pow (by decide))

def pool (X : ℕ) (z : ℝ) :=
  (reps X z).biUnion fun w =>
    ((band 0 (2*X / (cf w:ℝ))).filter fun p => X < p^2).image fun p => (cf w,p)

lemma pool_bound {X : ℕ} {z : ℝ} (hz : 1 ≤ z) (hl : 1 ≤ log z) (hx : (X:ℝ) = z^16) :
    ((pool X z).card:ℝ) * (1 + log X) ≤ 460800 * X := by
  have hlX : 1 ≤ log X := by rw [hx,log_pow]; norm_num; linarith
  let Q := fun w => (band 0 (2*X / (cf w:ℝ))).filter fun p => X < p^2
  have hp (w) : ((Q w).card:ℝ) * (1+log X) ≤ 24 * X * invn (cf w) := by
    let y : ℝ := 2*X / (cf w:ℝ)
    have hy : 0 ≤ y := by unfold y; positivity
    have hx' : (0:ℝ) < X := by rw [hx]; positivity
    calc
      _ = ∑ _ ∈ Q w, (1+log X) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ Q w, 4*log (p:ℝ) := by
        apply sum_le_sum
        intro p hp'
        have hh := log_le_log hx' (show (X:ℝ) ≤ (p:ℝ)^2 by
          exact_mod_cast (mem_filter.mp hp').2.le)
        rw [log_pow] at hh
        push_cast at hh
        linarith
      _ ≤ 4 * theta y := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        change (∑ p ∈ Q w, log p) ≤ ∑ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, log p
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp' _ => ?_)
        · simpa only [Q,y,band,Nat.floor_zero] using (filter_subset (fun p : ℕ => X < p^2) (band 0 y))
        · exact log_nonneg (by exact_mod_cast (mem_filter.mp hp').2.one_le)
      _ ≤ 4 * (3*y) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (theta_le_log4_mul_x hy).trans (mul_le_mul_of_nonneg_right
          (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) hy)
      _ = 24 * X * invn (cf w) := by unfold y invn; ring
  have hb : (pool X z).card ≤ ∑ w ∈ reps X z, (Q w).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have h : (∑ w ∈ reps X z, invn (cf w)) ≤ 240*80 := by
    rw [reps,sum_product]
    have hb' := mul_le_mul (pairUp hz hl) (roughUp hz hl hx)
      (by unfold invn; positivity) (by norm_num)
    rw [sum_mul_sum] at hb'
    refine le_trans (sum_le_sum fun w _ => sum_le_sum fun t _ => ?_) hb'
    simp [cf,invn,mul_comm]
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hb)
    (show 0 ≤ 1+log X by linarith)
  rw [Nat.cast_sum,sum_mul] at hh
  refine (hh.trans (sum_le_sum fun w _ => hp w)).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) X)]

lemma ppool {X n a p : ℕ} {z : ℝ} (hz : 1 ≤ z) (hx : (X:ℝ) = z^16)
    (hX : X ≤ n) (hn : n < 2*X) (ha : 0 < a) (han : a ≤ n)
    (hs : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig n a = {1,u,v})
    (hp : p.Prime) (hp' : n < p^2) (hap : a*p ≤ n) :
    (a,p) ∈ pool X z := by
  obtain ⟨w,hw,rfl⟩ := repr_pos hz hx hX hn ha han hs
  refine mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨p,mem_filter.mpr ⟨?_,hX.trans_lt hp'⟩,rfl⟩⟩
  apply (mb le_rfl (by positivity)).mpr
  refine ⟨by exact_mod_cast hp.pos,?_,hp⟩
  rw [le_div_iff₀ (by exact_mod_cast ha : 0 < (cf w:ℝ)),mul_comm]
  exact_mod_cast hap.trans hn.le

lemma chosen {P : Ed → Prop} {T : Slice} {e : Ed} :
    e ∈ @Finset.filter _ P (fun _ => Classical.propDecidable _) T ↔ e ∈ T ∧ P e :=
  @Finset.mem_filter _ P (fun _ => Classical.propDecidable _) T e

set_option maxHeartbeats 1000000 in
lemma up (X : ℕ) {z : ℝ} (hz : 1 ≤ z) (hl : 1 ≤ log z) (hx : (X:ℝ) = z^16) :
    Upper (460800^2) X := by
  let T := (seg X).sigma fun n => (graph n).pp
  let f := fun t : Σ _ : ℕ, Ed => ((t.2.1.1,t.2.2.1),(t.2.1.2,t.2.2.2))
  have prop (t) (ht : t ∈ T) :
      f t ∈ pool X z ×ˢ pool X z ∧ t.2.1.1*t.2.2.1+t.2.1.2*t.2.2.2=t.1 := by
    obtain ⟨n,⟨⟨a,b⟩,p,q⟩⟩ := t
    obtain ⟨hn,he⟩ := mem_sigma.mp ht
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    obtain ⟨he,pa,pb⟩ := chosen.mp he
    obtain ⟨he,_⟩ := chosen.mp he
    obtain ⟨hj,heq,_,hp,hq,hp',hq',_⟩ := mem_filter.mp he
    obtain ⟨hab,_⟩ := mem_product.mp hj
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have e : a*p+b*q=n := heq
    exact ⟨mem_product.mpr ⟨ppool hz hx h₁ h₂ (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
      pa.2 hp hp' (by dsimp; omega),ppool hz hx h₁ h₂ (mem_Icc.mp hb).1 (mem_Icc.mp hb).2
      pb.2 hq hq' (by dsimp; omega)⟩,e⟩
  have hi : Set.InjOn f T := by
    rintro ⟨m,⟨⟨a,b⟩,p,q⟩⟩ hm ⟨n,⟨⟨a',b'⟩,p',q'⟩⟩ hn e
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
    have en := (prop _ hm).2.symm.trans (prop _ hn).2
    change m=n at en
    rw [en]
  have hc : T.card ≤ (pool X z ×ˢ pool X z).card :=
    (card_image_of_injOn hi).symm.le.trans
      (card_le_card (image_subset_iff.mpr fun t ht => (prop t ht).1))
  rw [card_product,← sq] at hc
  unfold Upper
  have hs : (T.card:ℝ) = ∑ n ∈ seg X, ((graph n).pp.card:ℝ) := by
    simp [T,card_sigma]
  rw [← hs]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)).trans ?_
  rw [Nat.cast_pow,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (by
    have hh : 0 ≤ log X := by rw [hx,log_pow]; positivity
    linarith)) (pool_bound hz hl hx) _

theorem upper : ∀ᶠ X : ℕ in atTop, Upper (460800^2) X := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with X hz hl
  refine up X (z:=(X:ℝ)^(1/16:ℝ)) hz hl ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  norm_num

open GoldbachMajorArc Conjectures.Goldbach.TypeIiSpacingBound_aux
open scoped ComplexConjugate
abbrev At := Σ _ : ℕ, ℕ
def loc (x : At) : ℕ := x.1*x.2
def mass (s : Finset ℕ) := ∑ d ∈ s, invn d
def wt (s : Finset ℕ) (x : At) := log x.2 / mass s
def line (X d : ℕ) := (Ioc (X/2/d) (X/d)).filter Nat.Prime
def pts (X : ℕ) (s : Finset ℕ) := s.sigma (line X)
def Big (X : ℕ) (R : ℝ) (d : ℕ) :=
  0 < d ∧ (d:ℝ)^2 ≥ R^6 * X ∧ X ≤ (X/2/d : ℕ)^20 ∧
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ R^2 → Nat.Coprime d q

structure Nice (X : ℕ) (R : ℝ) (s : Finset ℕ) : Prop where
  low : (1000000000000000 : ℝ)⁻¹ ≤ mass s
  big : ∀ d ∈ s, Big X R d
  inj : Set.InjOn loc (pts X s)

def AP (X : ℕ) (R : ℝ) :=
  ∀ n q b : ℕ, X ≤ n^20 → 0 < q → (q:ℝ) ≤ R^2 → b < q → b.Coprime q →
    |classMass (n+1) q b - (n:ℝ) / q.totient| ≤ (n:ℝ) / R^40

structure Size (X : ℕ) (R : ℝ) : Prop where
  lg : 10000000000000000 ≤ log X
  eq : R = (log X)^20
  grow : R^2000 ≤ (X:ℝ)
  ap : AP X R

variable {X : ℕ} {R : ℝ} {s : Finset ℕ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma sized : ∀ᶠ X : ℕ in atTop, Size X ((log X)^20) := by
  obtain ⟨C,hC,N,h⟩ := Conjectures.Goldbach.CosetLograngeAp 80 1601
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have ho : ∀ᶠ x : ℝ in atTop, (log x)^40000 ≤ x := by
    have he := (isLittleO_log_rpow_rpow_atTop (40000:ℕ) (show (0:ℝ)<1 by norm_num)).bound
      (show (0:ℝ)<1 by norm_num)
    filter_upwards [he,eventually_ge_atTop (1:ℝ)] with x hx hx1
    rw [rpow_natCast,rpow_one,Real.norm_eq_abs,one_mul,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ x)] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [ht.eventually ho,hl.eventually_ge_atTop 10000000000000000,
    hl.eventually_ge_atTop (20*C),eventually_ge_atTop (N^20+1)] with X hx hx1 hc hn
  change 10000000000000000 ≤ log X at hx1
  change 20*C ≤ log X at hc
  refine ⟨hx1,rfl,by rw [← pow_mul]; exact hx,?_⟩
  intro n q b hnX hq hqr hb hcop
  have hn' : N < n := lt_of_not_ge fun he =>
    (show N^20 < n^20 by omega).not_ge (Nat.pow_le_pow_left he 20)
  have h0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl' := log_le_log h0 (show (X:ℝ) ≤ (n:ℝ)^20 by exact_mod_cast hnX)
  rw [log_pow] at hl'
  push_cast at hl'
  have hL : log X ≤ (log n)^2 := by nlinarith only [hl',hx1]
  have hp : 0 < log n := by linarith
  have hLX : 0 < log X := by linarith only [hx1]
  have hs : (q:ℝ) ≤ (log n)^80 := hqr.trans (by
    rw [← pow_mul,show (log n)^80=((log n)^2)^(20*2) by rw [← pow_mul]]
    exact pow_le_pow_left₀ hLX.le hL _)
  refine (h n hn'.le q hq hs b hb hcop).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : ((log X)^20)^40 ≤ (log n)^1600 := by
    rw [← pow_mul,show (log n)^1600=((log n)^2)^(20*40) by rw [← pow_mul]]
    exact pow_le_pow_left₀ hLX.le hL _
  rw [pow_succ _ 1600]
  calc
    _ ≤ log n * n * (log n)^1600 := mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith only [hl',hc]) (Nat.cast_nonneg n)) hu
      (by positivity) (by positivity)
    _ = _ := by ring

lemma Size.hr (h : Size X R) : 10000000000000000 ≤ R :=
  by rw [h.eq]; exact h.lg.trans (le_self_pow₀ (by linarith [h.lg]) (by decide))
lemma Size.pos (h : Size X R) : 0 < (X:ℝ) := by
  have : 0 < R := by linarith [h.hr]
  exact lt_of_lt_of_le (by positivity) h.grow
set_option maxRecDepth 10000 in
lemma Size.large (h : Size X R) {n : ℕ} (hn : X ≤ n^20) : R^100 ≤ (n:ℝ) := by
  have hm := Nat.cast_le (α:=ℝ) |>.mpr hn
  rw [Nat.cast_pow] at hm
  apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (Nat.cast_nonneg n)
  rw [← pow_mul]
  exact h.grow.trans hm

lemma Nice.pos (h : Nice X R s) : 0 < mass s :=
  lt_of_lt_of_le (by norm_num) h.low

lemma mem_pt {x : At} : x ∈ pts X s ↔ x.1 ∈ s ∧
    X/2/x.1 < x.2 ∧ x.2 ≤ X/x.1 ∧ x.2.Prime := by
  simp only [pts,mem_sigma,line,mem_filter,mem_Ioc,and_assoc]

lemma Nice.atX (h : Nice X R s) {x : At} (hx : x ∈ pts X s) :
    X/2 < loc x ∧ loc x ≤ X := by
  obtain ⟨hd,h₁,h₂,_⟩ := mem_pt.mp hx
  have hd' := (h.big _ hd).1
  unfold loc
  rw [mul_comm]
  exact ⟨(Nat.div_lt_iff_lt_mul hd').mp h₁,(Nat.le_div_iff_mul_le hd').mp h₂⟩

lemma Nice.weight (h : Nice X R s) {x : At} (hx : x ∈ pts X s) :
    0 ≤ wt s x ∧ wt s x ≤ 1000000000000000 * log X := by
  obtain ⟨_,_,hl,hp⟩ := mem_pt.mp hx
  have hm := h.pos
  have ha : 0 ≤ log x.2 := log_nonneg (by exact_mod_cast hp.one_le)
  unfold wt
  refine ⟨by positivity, (div_le_iff₀ hm).mpr ?_⟩
  have hb := log_le_log (show (0:ℝ) < x.2 by exact_mod_cast hp.pos)
    (show (x.2:ℝ) ≤ X by exact_mod_cast hl.trans (Nat.div_le_self ..))
  linarith [mul_le_mul_of_nonneg_right h.low (ha.trans hb)]

lemma res {d q r : ℕ} (hd : d.Coprime q) (hq : 0 < q) (hr : r < q) :
    ∃ b < q, (b.Coprime q ↔ r.Coprime q) ∧
      ∀ t : ℕ, (d*t) % q = r ↔ t % q = b := by
  obtain ⟨w,h₁,h₂⟩ := Nat.chineseRemainder hd 0 r
  obtain ⟨b,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h₁
  have he := ((Nat.mod_modEq b q).mul_left d).trans h₂
  refine ⟨b % q,Nat.mod_lt _ hq,?_,?_⟩
  · have hc : (d*(b % q)).Coprime q ↔ r.Coprime q := by
      simp only [Nat.coprime_iff_gcd_eq_one,he.gcd_eq]
    rw [Nat.coprime_mul_iff_left] at hc
    exact ⟨fun h => hc.mp ⟨hd,h⟩,fun h => (hc.mpr h).2⟩
  · intro t
    rw [← Nat.mod_eq_of_lt hr] 
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hd.symm
      ((show d*t ≡ r [MOD q] from h).trans h₂.symm),
      fun h => ((show t ≡ b [MOD q] from h).mul_left d).trans h₂⟩

def piece (X d n q r : ℕ) :=
  ∑ t ∈ (line X d).filter (fun t => d*t ≤ n ∧ (d*t) % q = r), log t

def mainTerm (X n q r : ℕ) : ℝ := if r.Coprime q then ((n:ℝ) - ↑(X/2:ℕ))/q.totient else 0

set_option maxHeartbeats 800000 in
lemma piece_bound (sz : Size X R) {d n q r : ℕ} (hd : Big X R d)
    (hn : X/2 ≤ n) (hn' : n ≤ X) (hq : 0 < q) (hqr : (q:ℝ) ≤ R^2) (hr : r < q) :
    |piece X d n q r - invn d * mainTerm X n q r| ≤ invn d * (4*X/R^40) := by
  obtain ⟨hd0,_,hdX,hc⟩ := hd
  have hD : (0:ℝ) < d := by exact_mod_cast hd0
  have hR : 1 ≤ R := by linarith [sz.hr]
  have hR0 : 0 < R := by linarith
  have hbig := sz.large hdX
  have ht : q ≤ X/2/d := Nat.cast_le.mp (hqr.trans
    ((pow_le_pow_right₀ hR (by decide : 2 ≤ 100)).trans hbig))
  obtain ⟨b,hb,he,hf⟩ := res (hc q hq hqr) hq hr
  by_cases h : r.Coprime q
  · have eq : piece X d n q r = classMass (n/d+1) q b - classMass (X/2/d+1) q b := by
      let g (i : ℕ) := if i % q = b then primeWeight i else 0
      have hs (j : ℕ) : classMass j q b = ∑ i ∈ range j, g i := by rw [classMass,sum_filter]
      rw [hs,hs,← sum_range_add_sum_Ico g (Nat.succ_le_succ (Nat.div_le_div_right hn)), add_sub_cancel_left,
          Nat.succ_eq_add_one,Nat.succ_eq_add_one,Ico_add_one_add_one_eq_Ioc]
      unfold piece line
      have hset : (((Ioc (X/2/d) (X/d)).filter Nat.Prime).filter
          fun t => d*t ≤ n ∧ (d*t) % q = r) =
          (Ioc (X/2/d) (n/d)).filter (fun t => t % q = b ∧ t.Prime) := by
        ext t
        rw [mem_filter,mem_filter,mem_filter,mem_Ioc,mem_Ioc,hf,mul_comm,
          ← Nat.le_div_iff_mul_le hd0]
        have := Nat.div_le_div_right (c:=d) hn'
        grind
      rw [hset,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp [g,primeWeight,ite_and]
    have est (m : ℕ) (hm : X/2 ≤ m) (hm' : m ≤ X) :
        |classMass (m/d+1) q b - invn d * ((m:ℝ) / q.totient)| ≤ invn d * (2*X/R^40) := by
      have hd' := Nat.div_le_div_right (c:=d) hm
      have hsw := sz.ap (m/d) q b (hdX.trans (Nat.pow_le_pow_left hd' _)) hq hqr hb (he.mpr h)
      have h₁ : ((m/d:ℕ):ℝ) * d ≤ m := by exact_mod_cast Nat.div_mul_le_self m d
      have h₂ : (m:ℝ) < (((m/d:ℕ):ℝ) + 1) * d := by
        exact_mod_cast ((Nat.lt_div_mul_add hd0).trans_eq (show m/d*d+d=(m/d+1)*d by ring))
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have hφ' : (0:ℝ) < q.totient := by linarith
      have h₃ : (((m/d:ℕ):ℝ) / q.totient) ≤ invn d * ((m:ℝ) / q.totient) := by
        unfold invn
        field_simp
        linarith
      have h₄ : invn d * ((m:ℝ) / q.totient) ≤ ((m/d:ℕ):ℝ) / q.totient + 1 := by
        unfold invn
        field_simp
        nlinarith only [h₂,hφ,hD]
      have h₅ : R^40 ≤ ((m/d:ℕ):ℝ) := (pow_le_pow_right₀ hR (by decide : 40 ≤ 100)).trans
        (hbig.trans (Nat.cast_le.mpr hd'))
      have h₆ : 2*(((m/d:ℕ):ℝ) / R^40) ≤ invn d * (2*X/R^40) := by
        unfold invn
        field_simp
        linarith [show (m:ℝ) ≤ X by exact_mod_cast hm']
      have h₇ := (le_div_iff₀ (by positivity : 0 < R^40)).mpr
        (show 1 * R^40 ≤ ((m/d:ℕ):ℝ) by simpa using h₅)
      rw [abs_le] at hsw ⊢
      constructor <;> linarith
    rw [eq,mainTerm,ite_eq_left h,abs_le]
    have h₁ := abs_le.mp (est n hn hn')
    have h₂ := abs_le.mp (est (X/2) le_rfl (Nat.div_le_self ..))
    rw [show 4*(X:ℝ)/R^40=2*(2*X/R^40) by ring]
    constructor <;> simp only [sub_div,mul_sub] <;> linarith
  · have hemp : piece X d n q r = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨hi,_,hir⟩ := mem_filter.mp hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have hq' := ht.trans_lt (mem_Ioc.mp hi).1
      have hco : i.Coprime q := hp.coprime_iff_not_dvd.mpr fun hh =>
        hq'.not_ge (Nat.le_of_dvd hq hh)
      have hem : i ≡ b [MOD q] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt hb]
        exact (hf i).mp hir
      exact (h (he.mp (by simpa only [Nat.coprime_iff_gcd_eq_one,← hem.gcd_eq] using hco))).elim
    rw [hemp,mainTerm,ite_eq_right h,mul_zero,sub_zero,abs_zero]
    unfold invn
    positivity

def pref (X : ℕ) (s : Finset ℕ) (n q r : ℕ) :=
  ∑ x ∈ (pts X s).filter (fun x => loc x ≤ n ∧ loc x % q = r), wt s x

lemma pref_bound (sz : Size X R) (h : Nice X R s) {n q r : ℕ}
    (hn : X/2 ≤ n) (hn' : n ≤ X) (hq : 0 < q) (hqr : (q:ℝ) ≤ R^2) (hr : r < q) :
    |pref X s n q r - mainTerm X n q r| ≤ 4*X/R^40 := by
  have hm := h.pos
  have he : pref X s n q r = (∑ d ∈ s, piece X d n q r) / mass s := by
    rw [pref,pts,sum_filter,sum_sigma]
    simp only [wt,loc,piece,sum_filter,sum_div,ite_div,zero_div]
    refine sum_congr rfl fun d _ => sum_congr rfl fun t _ => ?_
    congr
  rw [he,div_sub' hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm (4*X/R^40),
    mass,sum_mul,sum_mul,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd =>
    piece_bound sz (h.big d hd) hn hn' hq hqr hr)

lemma total (sz : Size X R) (h : Nice X R s) :
    (X:ℝ)/4 ≤ ∑ x ∈ pts X s, wt s x := by
  have hR₀ : (↑(1:ℕ):ℝ) ≤ R^2 := by rw [Nat.cast_one]; exact one_le_pow₀ (by linarith [sz.hr])
  have e := (abs_le.mp (pref_bound sz h (Nat.div_le_self X 2) le_rfl
    (by decide : 0 < 1) hR₀
    (by decide : 0 < 1))).1
  have eq : (pts X s).filter (fun x => loc x ≤ X ∧ loc x % 1 = 0) = pts X s :=
    filter_true_of_mem fun x hx => ⟨(h.atX hx).2,Nat.mod_one _⟩
  rw [pref,eq] at e
  have ht : Nat.Coprime 0 1 := by decide
  rw [mainTerm,ite_eq_left ht,Nat.totient_one,Nat.cast_one,div_one] at e
  have hb : (↑(X/2:ℕ):ℝ)*2 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 2
  have hR : 16 ≤ R^40 := le_trans (by linarith [sz.hr] : 16 ≤ R)
    (le_self_pow₀ (by linarith [sz.hr]) (by decide))
  have hh : 4*X/R^40 ≤ (X:ℝ)/4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hR,sz.pos]
  linarith

def major (X : ℕ) (R α : ℝ) := ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^2 ∧
  ∃ a : ℤ, |α - a/q| ≤ R^4 / X
def ft {ι : Type} (S : Finset ι) (p : ι → ℕ) (w : ι → ℝ) (α : ℝ) :=
  ∑ x ∈ S, (w x:ℂ) * E (p x * α)
def wave (X : ℕ) (s : Finset ℕ) (α : ℝ) := ft (pts X s) loc (wt s) α
def init (X : ℕ) (s : Finset ℕ) (α : ℝ) (n : ℕ) :=
  ft ((pts X s).filter (fun x => loc x ≤ n)) loc (wt s) α

lemma eint (a : ℤ) : E a = 1 := by
  unfold E
  rw [show ((↑(2*π*(a:ℝ)) : ℂ)*Complex.I) = a*(2*(π:ℂ)*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma center {q : ℕ} (hq : 0 < q) (a : ℤ) (n : ℕ) :
    init X s (a/q) n =
      ∑ b ∈ range q, (pref X s n q b:ℂ) * E ((b:ℝ)*(a/q)) := by
  let T := (pts X s).filter (fun x => loc x ≤ n)
  refine (sum_fiberwise_of_maps_to (s:=T) (t:=range q) (g:=fun x => loc x % q)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ hq)) _).symm.trans ?_
  refine sum_congr rfl fun b _ => ?_
  unfold T
  rw [filter_filter,pref,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have h₁ := (mem_filter.mp hx).2.2
  have h₂ : (loc x:ℝ) = b + q * ((loc x/q:ℕ):ℝ) := by
    exact_mod_cast (show loc x = b+q*(loc x/q) by rw [← h₁,Nat.mod_add_div])
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  rw [h₂,show (b+q*((loc x/q:ℕ):ℝ))*(a/q) =
    (b:ℝ)*(a/q)+((((loc x/q:ℕ):ℤ)*a:ℤ):ℝ) by rw [Int.cast_mul,Int.cast_natCast]; field_simp,
    E_add,eint,mul_one]

def step (β : ℝ) (j : ℕ) := E (↑(j+1:ℕ)*β) - E (j*β)
lemma abel (h : Nice X R s) (α β : ℝ) :
    wave X s (α+β) = init X s α X * E (X*β) -
      ∑ j ∈ range X, init X s α j * step β j := by
  simp only [wave,init,ft,sum_filter,sum_mul]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hx' := (h.atX hx).2
  rw [ite_eq_left hx',mul_add,E_add,← mul_assoc]
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [← mul_sum,show (range X).filter (fun j => loc x ≤ j) = Ico (loc x) X by
    ext; simp [and_comm],show (∑ j ∈ Ico (loc x) X, step β j) = E (X*β)-E (loc x*β) from
      sum_Ico_sub (fun j : ℕ => E (j*β)) hx']
  ring

lemma step_bound (β : ℝ) (j : ℕ) : ‖step β j‖ ≤ 8*|β| := by
  unfold step
  rw [show (↑(j+1:ℕ):ℝ)*β=j*β+β by push_cast; ring,E_add,← mul_sub_one,norm_mul,norm_E,one_mul]
  unfold E
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

lemma major_bound {s' : Finset ℕ} (sz : Size X R) (h : Nice X R s)
    (h' : Nice X R s') {α : ℝ} (ha : major X R α) :
    ‖wave X s α - wave X s' α‖ ≤ X/R^30 := by
  obtain ⟨q,hq,hqr,a,hβ⟩ := ha
  let u : ℝ := a/q
  let β := α-u
  have hR : 1 ≤ R := by linarith [sz.hr]
  have hr : 0 < R := by linarith
  have hx := sz.pos
  have hi (j : ℕ) (hj : j ≤ X) :
      ‖init X s u j - init X s' u j‖ ≤ 8*X/R^38 := by
    by_cases h₁ : X/2 ≤ j
    · unfold u
      rw [center hq,center hq,← sum_sub_distrib]
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _ ∈ range q, 8*X/R^40 := by
          refine sum_le_sum fun b hb => ?_
          rw [← sub_mul,norm_mul,norm_E,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
          have h₂ := abs_le.mp (pref_bound sz h h₁ hj hq hqr (mem_range.mp hb))
          have h₃ := abs_le.mp (pref_bound sz h' h₁ hj hq hqr (mem_range.mp hb))
          rw [abs_le,show 8*(X:ℝ)/R^40 = 2*(4*X/R^40) by ring]
          constructor <;> linarith
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right hqr (by positivity : 0 ≤ 8*X/R^40)).trans_eq ?_
          field_simp
    · have he (t : Finset ℕ) (ht : Nice X R t) : init X t u j = 0 := by
        unfold init ft
        refine sum_eq_zero fun x hx' => ?_
        obtain ⟨hs,hl⟩ := mem_filter.mp hx'
        exact (h₁ ((ht.atX hs).1.le.trans hl)).elim
      rw [he _ h,he _ h',sub_zero,norm_zero]
      positivity
  have he : α=u+β := by unfold β; ring
  rw [he,abel h,abel h',sub_sub_sub_comm,← sub_mul,← sum_sub_distrib]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_E,mul_one]
  have hs := norm_sum_le (range X) (fun j => init X s u j * step β j - init X s' u j * step β j)
  refine (add_le_add (hi X le_rfl) (hs.trans (sum_le_sum
    (g:=fun _ => (8*X/R^38)*(8*(R^4/X))) fun j hj => ?_))).trans ?_
  · rw [← sub_mul,norm_mul]
    exact mul_le_mul (hi j (mem_range.mp hj).le) ((step_bound _ _).trans
      (mul_le_mul_of_nonneg_left hβ (by norm_num))) (norm_nonneg _) (by positivity)
  · rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
    have hg : 100 ≤ R^4 := le_trans (by linarith [sz.hr] : 100 ≤ R)
      (le_self_pow₀ hR (by decide))
    nlinarith only [hg,sq_nonneg (R^4-100)]

lemma chord (x : ℝ) : |x - round x| ≤ ‖1 - E x‖ := by
  let y := x - round x
  have he : E x = E y := by
    have h := E_add y (round x)
    rw [eint,mul_one,show y + round x = x by unfold y; ring] at h
    exact h
  have hy : |y| ≤ 1/2 := abs_sub_round x
  have h := mul_abs_le_abs_sin (show |π*y| ≤ π/2 by
    rw [abs_mul,abs_of_pos pi_pos]
    nlinarith [pi_pos])
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_ne_zero] at h
  rw [he,norm_sub_rev]
  unfold E
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),show 2*π*y/2=π*y by ring]
  change |y| ≤ _
  linarith [abs_nonneg y]

variable {M T : ℕ} {α : ℝ}

set_option maxHeartbeats 1600000 in
lemma rare (sz : Size X R) (hα : ¬ major X R α)
    (ht : R^2 ≤ (T:ℝ)) (hm : R^4*T ≤ (M:ℝ)) (hx : (X:ℝ) ≤ M*T)
    (l : ℕ) :
    (((range T).filter fun k : ℕ => ‖1-E (((k:ℝ)-l)*α)‖ ≤ R/M).card:ℝ) ≤ 2*T/R := by
  let S := (range T).filter fun k : ℕ => ‖1-E (((k:ℝ)-l)*α)‖ ≤ R/M
  have hr : 10 ≤ R := by linarith [sz.hr]
  have hr0 : 0 < R := by linarith
  have ht0 : (0:ℝ) < T := lt_of_lt_of_le (by positivity) ht
  have hm0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hm
  have hx0 := sz.pos
  by_contra! h
  change 2*T/R < S.card at h
  rw [show 2*(T:ℝ)/R = 2*(T/R) by ring] at h
  have h1 : (1:ℝ) ≤ T/R := by rw [le_div_iff₀ hr0]; nlinarith
  have h2 : (T:ℝ)/R^2 ≤ T/R := div_le_div_of_nonneg_left ht0.le hr0 (by nlinarith)
  let f (i : ℕ) := ⌊(i:ℝ)/R^2⌋₊
  have hc : (range (f T + 1)).card < S.card := by
    rw [card_range]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    unfold f
    linarith [Nat.floor_le (show 0 ≤ (T:ℝ)/R^2 by positivity)]
  have hm' (i : ℕ) (hi : i ∈ S) : i < T := mem_range.mp (mem_filter.mp hi).1
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=f) hc
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hm' i hi).le) (sq_nonneg R)))))
  have hd : ∃ a ∈ S, ∃ b ∈ S, b < a ∧ f a = f b :=
    (lt_or_gt_of_ne hne).elim (fun e => ⟨j,hj,i,hi,e,he.symm⟩)
      fun e => ⟨i,hi,j,hj,e,he⟩
  obtain ⟨a,ha,b,hb,hab,hf⟩ := hd
  have hsmall : ((a-b:ℕ):ℝ) ≤ R^2 := by
    have h' := Nat.lt_floor_add_one ((a:ℝ)/R^2)
    change (a:ℝ)/R^2 < (f a:ℝ)+1 at h'
    rw [hf] at h'
    have h'' := Nat.floor_le (show 0 ≤ (b:ℝ)/R^2 by positivity)
    rw [Nat.cast_sub hab.le]
    have hb' : (a:ℝ)/R^2 < b/R^2+1 := h'.trans_le (add_le_add_left h'' _)
    field_simp at hb'
    linarith
  have hs : S.Nonempty := ⟨i,hi⟩
  let u := S.max' hs
  let v := S.min' hs
  have hu : u ∈ S := max'_mem _ _
  have hv : v ∈ S := min'_mem _ _
  have huv : v ≤ u := min'_le _ _ hu
  have hlarge : (T:ℝ)/R ≤ ((u-v:ℕ):ℝ) := by
    have hsub : S ⊆ Icc v u := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
    have hh := card_le_card hsub
    rw [Nat.card_Icc] at hh
    have hc' : S.card ≤ u-v+1 := by omega
    have h₃ : (S.card:ℝ) ≤ ((u-v:ℕ):ℝ)+1 := by exact_mod_cast hc'
    linarith
  let z (i : ℕ) := round (((i:ℝ)-l)*α)
  have approx (c d : ℕ) (hc' : c ∈ S) (hd' : d ∈ S) (hdc : d ≤ c) :
      |((c-d:ℕ):ℝ)*α-((z c-z d:ℤ):ℝ)| ≤ 2*R/M := by
    have he' (k : ℕ) (hk : k ∈ S) : |((k:ℝ)-l)*α - (z k:ℝ)| ≤ R/M :=
      (chord _).trans (mem_filter.mp hk).2
    rw [Nat.cast_sub hdc,Int.cast_sub,abs_le,show 2*R/M=2*(R/M) by ring]
    have h₁ := abs_le.mp (he' c hc')
    have h₂ := abs_le.mp (he' d hd')
    constructor <;> linarith
  let q := a-b
  let p := u-v
  let r := z a-z b
  let s := z u-z v
  have hq : 0 < q := Nat.sub_pos_of_lt hab
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hp : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hlarge
  have eq : |(q:ℝ)*α-r| ≤ 2*R/M := approx a b ha hb hab.le
  have ep : |(p:ℝ)*α-s| ≤ 2*R/M := approx u v hu hv huv
  have hdet : (p:ℝ)*r = q*(s:ℝ) := by
    have h₁ : |(p:ℝ)*((q:ℝ)*α-r)| ≤ T*(2*R/M) := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul (Nat.cast_le.mpr ((Nat.sub_le u v).trans (hm' u hu).le)) eq
        (abs_nonneg _) (by positivity)
    have h₂ : |(q:ℝ)*((p:ℝ)*α-s)| ≤ T*(2*R/M) := by
      rw [abs_mul,abs_of_pos hq']
      exact mul_le_mul (hsmall.trans ht) ep (abs_nonneg _) (by positivity)
    have h₃ : (T:ℝ)*(2*R/M) < 1/2 := by
      rw [← mul_div_assoc,div_lt_iff₀ hm0]
      have hr' : 4*R < R^4 := lt_of_lt_of_le (by nlinarith : 4*R < R^2)
        (pow_le_pow_right₀ (by linarith) (by decide))
      nlinarith only [hm,mul_lt_mul_of_pos_right hr' ht0]
    have hh : |((p:ℝ)*r-q*(s:ℝ))| < 1 := by
      rw [abs_lt]
      rw [abs_le] at h₁ h₂
      constructor <;> linarith
    have hh' : |(p:ℤ)*r-q*s| < 1 := by exact_mod_cast hh
    rw [abs_lt] at hh'
    exact_mod_cast (show (p:ℤ)*r=q*s by omega)
  apply hα
  refine ⟨q,hq,hsmall,r,?_⟩
  rw [show (r:ℝ)/q=s/(p:ℝ) by rw [div_eq_div_iff hq'.ne' hp.ne']; linarith,
    ← mul_le_mul_iff_right₀ hp,show (p:ℝ)*|α - s/(p:ℝ)| = |(p:ℝ)*α-s| by
      rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']]
  refine ep.trans ?_
  have h₁ : (T:ℝ) ≤ p*R := (div_le_iff₀ hr0).mp hlarge
  have h₂ : 2*R*R ≤ R^4 := by nlinarith only [hr,sq_nonneg (R^2-2)]
  rw [← mul_div_assoc,div_le_div_iff₀ hm0 hx0]
  calc
    _ ≤ 2*R*(M*(p*R)) := mul_le_mul_of_nonneg_left (hx.trans (by gcongr)) (by positivity)
    _ = (2*R*R)*(M*p) := by ring
    _ ≤ R^4*(M*p) := by gcongr
    _ = _ := by ring

lemma block (sz : Size X R) (hα : ¬ major X R α)
    (ht : R^2 ≤ (T:ℝ)) (hm : R^4*T ≤ (M:ℝ)) (hx : (X:ℝ) ≤ M*T)
    (htX : T ≤ X) (N : ℕ) :
    (∑ d ∈ Ico M (M+M), ‖∑ t ∈ range T, (primeWeight t:ℂ) *
        (if d*t ≤ N then E (d*(t:ℝ)*α) else 0)‖^2) ≤
      (log X)^2 * T * (4*T*M/R) := by
  have hR : 0 < R := by linarith [sz.hr]
  have hL : 0 ≤ log X := by linarith [sz.lg]
  have hT : (0:ℝ) < T := lt_of_lt_of_le (by positivity) ht
  have hM : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hm
  have hp (i : ℕ) (hi : i ∈ range T) : ‖(primeWeight i:ℂ)‖ ≤ log X := by
    rw [primeWeight,Complex.norm_real,Real.norm_eq_abs]
    split
    next h =>
      rw [abs_of_nonneg (log_nonneg (by exact_mod_cast h.one_le : (1:ℝ) ≤ i))]
      exact log_le_log (by exact_mod_cast h.pos) (Nat.cast_le.mpr ((mem_range.mp hi).le.trans htX))
    next => simpa using hL
  refine (energy_le_correlations _ _ (fun i => (primeWeight i:ℂ))
    (fun d t => if d*t ≤ N then E (d*(t:ℝ)*α) else 0)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range T, (log X)^2 * (4*T*M/R) := by
      refine sum_le_sum fun l hl => ?_
      let B := fun k : ℕ => ‖1-E (((k:ℝ)-l)*α)‖ ≤ R/M
      let g := fun k : ℕ => (if B k then (M:ℝ) else 0)+2*M/R
      have hg : ∑ k ∈ range T, g k ≤ 4*T*M/R := by
        unfold g
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right (rare sz hα ht hm hx l) hM.le
        unfold B
        simp only [div_eq_mul_inv] at h ⊢
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun k hk => mul_le_mul ?_ ?_ (norm_nonneg _) (sq_nonneg _)
      · rw [sq]
        exact mul_le_mul (hp k hk) (hp l hl) (norm_nonneg _) hL
      refine (pair_bound N M M α k l).trans ?_
      unfold cap g B
      by_cases hb : ‖1 - E (((k:ℝ)-l)*α)‖ ≤ R/M
      · rw [ite_eq_left hb]
        split
        · exact le_add_of_nonneg_right (by positivity)
        · exact (min_le_left ..).trans (le_add_of_nonneg_right (by positivity))
      · have hh := lt_of_not_ge hb
        have he : E (((k:ℝ)-l)*α) ≠ 1 := by
          intro e
          rw [e,sub_self,norm_zero] at hh
          exact hh.not_ge (by positivity)
        rw [ite_eq_right he,ite_eq_right hb,zero_add]
        exact (min_le_right ..).trans
          ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hh.le).trans_eq
            (by field_simp))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

def B (X : ℕ) := 2*X+1
def ang (X k : ℕ) : ℝ := k/(B X:ℝ)
def row (X d : ℕ) (α : ℝ) :=
  ft (line X d) (fun t => d*t) (fun t => log t) α

lemma ortho {a b : ℕ} (ha : a < B X) (hb : b < B X) :
    ∑ k ∈ range (B X), E (a * ang X k) * conj (E (b * ang X k)) =
       if a = b then (B X:ℂ) else 0 := by
  have hn : (0:ℝ) < B X := by unfold B; positivity
  let t := ((a:ℝ)-b)/B X
  have he : ∀ k : ℕ, E (a * ang X k) * conj (E (b * ang X k)) = (E t)^k := by
    intro k
    rw [E_mul_star,E_pow]
    congr 1
    unfold ang t
    ring
  simp_rw [he]
  by_cases h : a=b
  · subst b
    simp [t,E]
  rw [ite_eq_right h]
  have ht : E t ≠ 1 := by
    intro hz
    have hp := chord t
    rw [hz,sub_self,norm_zero] at hp
    have hi := sub_eq_zero.mp (abs_nonpos_iff.mp hp)
    have hm : |t| < 1 := by
      unfold t
      rw [abs_div,abs_of_pos hn,div_lt_iff₀ hn,abs_lt]
      have h₁ := Nat.cast_lt (α:=ℝ) |>.mpr ha
      have h₂ := Nat.cast_lt (α:=ℝ) |>.mpr hb
      constructor <;> linarith
    rw [hi] at hm
    have h₀ : |round t| < 1 := by exact_mod_cast hm
    rw [abs_lt] at h₀
    have ht' : round t = 0 := by omega
    rw [ht',Int.cast_zero] at hi
    exact h (Nat.cast_injective (R:=ℝ) (sub_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right hn.ne')))
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr ht)
  rw [geom_sum_mul,E_pow,show (B X:ℝ)*t=(((a:ℤ)-b:ℤ):ℝ) by unfold t; push_cast; field_simp,
    eint,sub_self]

lemma parseval {ι : Type} (S : Finset ι) (p : ι → ℕ) (w : ι → ℝ)
    (hp : ∀ x ∈ S, p x < B X) (hi : Set.InjOn p S) :
    ∑ k ∈ range (B X), ‖ft S p w (ang X k)‖^2 = (B X:ℝ) * ∑ x ∈ S, w x ^ 2 := by
  apply Complex.ofReal_injective
  unfold ft
  rw [energy_identity (range (B X)) S (fun x => (w x:ℂ)) (fun k x => E (p x * ang X k)),
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem x hx]
  · rw [ortho (hp x hx) (hp x hx)]
    simp
    ring
  · intro y hy hyx
    rw [ortho (hp x hx) (hp y hy),ite_eq_right (fun e => hyx (hi hy hx e.symm)),mul_zero]

def hits (X d : ℕ) (s : Finset ℕ) (n : ℕ) :=
  ∑ t ∈ line X d, log t * ∑ x ∈ pts X s, if d*t + loc x = n then wt s x else 0
lemma four_hits {d : ℕ} (hd : 0 < d) (h : Nice X R s) (α : ℝ) :
    ft (range (B X)) id (hits X d s) α = row X d α * wave X s α := by
  unfold hits row wave ft
  rw [sum_mul_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul,apply_ite Complex.ofReal,Complex.ofReal_zero]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hn : d*t + loc x ∈ range (B X) := by
    have h₁ := (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp (mem_filter.mp ht).1).2
    have h₂ := (h.atX hx).2
    rw [mul_comm]
    simp only [mem_range,B]
    omega
  rw [sum_eq_single_of_mem _ hn]
  · simp only [ite_true,id_eq,Nat.cast_add,add_mul,E_add]
    ring
  · intro n _ hn'
    simp [Ne.symm hn']

lemma four_diff {d : ℕ} {s' : Finset ℕ} (hd : 0 < d) (h : Nice X R s)
    (h' : Nice X R s') :
    (B X:ℝ) * (∑ n ∈ range (B X), (hits X d s n - hits X d s' n)^2) =
      ∑ k ∈ range (B X), ‖row X d (ang X k)‖^2 *
        ‖wave X s (ang X k) - wave X s' (ang X k)‖^2 := by
  rw [← parseval (range (B X)) id (fun n => hits X d s n - hits X d s' n)
    (fun _ hi => mem_range.mp hi) (fun _ _ _ _ e => e)]
  refine sum_congr rfl fun k _ => ?_
  have he : ft (range (B X)) id (fun n => hits X d s n - hits X d s' n) (ang X k) =
      ft (range (B X)) id (hits X d s) (ang X k) -
        ft (range (B X)) id (hits X d s') (ang X k) := by
    simp only [ft,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [he,four_hits hd h,four_hits hd h',← mul_sub,norm_mul,mul_pow]

lemma row_sum (d : ℕ) (hd : 0 < d) (T : ℕ) (ht : X/d < T) (α : ℝ) :
    row X d α =
      (∑ t ∈ range T, (primeWeight t:ℂ) * (if d*t ≤ X then E (d*(t:ℝ)*α) else 0)) -
      (∑ t ∈ range T, (primeWeight t:ℂ) * (if d*t ≤ X/2 then E (d*(t:ℝ)*α) else 0)) := by
  have he : line X d = (range T).filter (fun t => X/2 < d*t ∧ d*t ≤ X ∧ t.Prime) := by
    ext t
    rw [line,mem_filter,mem_filter,mem_Ioc,mem_range,mul_comm,
      ← Nat.div_lt_iff_lt_mul hd,← Nat.le_div_iff_mul_le hd]
    grind
  rw [row,ft,he,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_mul,primeWeight]
  by_cases h₁ : d*t ≤ X/2
  · simp [h₁,h₁.trans (Nat.div_le_self X 2),not_lt.mpr h₁]
  · by_cases h₂ : d*t ≤ X
    · by_cases hp : t.Prime <;> simp [h₁,h₂,hp,lt_of_not_ge h₁]
    · simp [h₁,h₂]

lemma nsq (a b : ℂ) : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans
    (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

lemma Size.dle (sz : Size X R) {d : ℕ} (hd : Big X R d) : d ≤ X := by
  have hp : 0 < X := Nat.cast_pos.mp sz.pos
  have h : 0 < X/2/d := Nat.pos_of_ne_zero fun he => by
    have hb := hd.2.2.1
    rw [he] at hb
    norm_num at hb
    omega
  have hle := (Nat.le_div_iff_mul_le hd.1).mp (show 1 ≤ X/2/d from h)
  rw [one_mul] at hle
  exact hle.trans (Nat.div_le_self ..)

lemma smallblock (sz : Size X R) (hα : ¬ major X R α) (hm : 0 < M)
    (hh : ∃ d ∈ Ico M (M+M), Big X R d) :
    ∑ d ∈ Ico M (M+M), (d:ℝ) * ‖row X d α‖^2 ≤
      128*(log X)^2*(X:ℝ)^2/R := by
  obtain ⟨d,hd,hb⟩ := hh
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hd
  let t := X/M+1
  have hR : 10 ≤ R := by linarith [sz.hr]
  have hR' : 0 < R := by linarith
  have hm' : (0:ℝ)<M := by exact_mod_cast hm
  have hmX := h₁.trans (sz.dle hb)
  have hmx : (M:ℝ)*t ≤ 2*X := by
    have h := Nat.div_mul_le_self X M
    unfold t
    exact_mod_cast (show M*(X/M+1) ≤ 2*X by rw [mul_add,mul_comm M (X/M)]; omega)
  have hxt : (X:ℝ) ≤ M*t := by
    exact_mod_cast (show X ≤ M*t by rw [mul_comm]; exact
      ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le)
  have ht : R^2 ≤ (t:ℝ) := by
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 2 ≤ 100)).trans
      ((sz.large hb.2.2.1).trans (Nat.cast_le.mpr ?_))
    exact (Nat.div_le_div_right (Nat.div_le_self X 2)).trans
      ((Nat.div_le_div_left h₁ hm).trans (Nat.le_succ _))
  have htm : R^4*t ≤ (M:ℝ) := by
    have hd' : (d:ℝ) < M+M := by exact_mod_cast h₂
    have hd'' := hb.2.1
    have hx' := sz.pos
    have hl : 8*R^4 ≤ R^6 := by
      rw [show R^6=R^2*R^4 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    apply le_of_mul_le_mul_left _ hm'
    nlinarith only [mul_le_mul_of_nonneg_left hmx (show (0:ℝ) ≤ R^4 by positivity),
      hd'',mul_le_mul_of_nonneg_right hl hx'.le,
      pow_le_pow_left₀ (Nat.cast_nonneg d) hd'.le 2]
  have htX : t ≤ X := by
    have hM : 2 ≤ M := by
      have : (2:ℝ) ≤ M := le_trans (show (2:ℝ) ≤ R^4*t by
        exact le_trans (show (2:ℝ) ≤ t by nlinarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))))
        htm
      exact_mod_cast this
    have ht' : (2:ℝ)*t ≤ 2*X := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hM : (2:ℝ) ≤ M) (Nat.cast_nonneg t)).trans hmx
    exact Nat.cast_le.mp (by linarith : (t:ℝ) ≤ X)
  let g (N d : ℕ) := ∑ i ∈ range t, (primeWeight i:ℂ) *
    (if d*i ≤ N then E (d*(i:ℝ)*α) else 0)
  have hw (N : ℕ) : ∑ d ∈ Ico M (M+M), ‖g N d‖^2 ≤
      (log X)^2 * t * (4*t*M/R) := block sz hα ht htm hxt htX N
  calc
    _ ≤ ∑ d ∈ Ico M (M+M), (2*M:ℝ)*(2*(‖g X d‖^2+‖g (X/2) d‖^2)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hm1,hm2⟩ := mem_Ico.mp hi
      rw [row_sum i (hm.trans_le hm1) t (Nat.lt_succ_of_le (Nat.div_le_div_left hm1 hm))]
      exact mul_le_mul (by exact_mod_cast (show i ≤ 2*M by omega)) (nsq ..)
        (sq_nonneg _) (by positivity)
    _ ≤ 2*M*(2*((log X)^2*t*(4*t*M/R)+(log X)^2*t*(4*t*M/R))) := by
      rw [← mul_sum,← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (hw X) (hw (X/2))) (by norm_num)) (by positivity)
    _ ≤ _ := by
      have hsq := pow_le_pow_left₀ (by positivity) hmx 2
      simp only [div_eq_mul_inv]
      linarith only [mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ (log X)^2*R⁻¹ by positivity)]

def energy (X : ℕ) (A : Finset ℕ) (α : ℝ) :=
  ∑ d ∈ A, (d:ℝ)*‖row X d α‖^2

lemma minor_en (sz : Size X R) (h : Nice X R s) (hα : ¬ major X R α) :
    energy X s α ≤ 512 * log X ^ 3 * (X:ℝ)^2 / R := by
  have hR : 0 < R := by linarith [sz.hr]
  have hL := sz.lg
  have hb : (Nat.log 2 X:ℝ) ≤ 2*log X := by
    have ht := Real.natLog_le_logb X 2
    rw [Real.logb,Nat.cast_ofNat] at ht
    exact ht.trans ((div_le_iff₀ (by linarith [log_two_gt_d9])).mpr
      (by nlinarith [log_two_gt_d9]))
  have hf : ∀ d ∈ s, Nat.log 2 d ∈ range (Nat.log 2 X+1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (sz.dle (h.big d hd))))
  unfold energy
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _ ∈ range (Nat.log 2 X+1), 128 * log X ^ 2 * (X:ℝ)^2/R := by
      refine sum_le_sum fun i _ => ?_
      let T := s.filter (fun d => Nat.log 2 d = i)
      have hT : T ⊆ Ico (2^i) (2^i+2^i) := by
        intro d hd
        obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
        rw [← hd₂]
        exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (h.big d hd₁).1.ne',
          by simpa only [pow_succ,mul_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) d⟩
      rcases T.eq_empty_or_nonempty with he|⟨d,hd⟩
      · rw [show s.filter (fun d => Nat.log 2 d = i) = ∅ from he,sum_empty]
        positivity
      exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans
        (smallblock sz hα (by positivity) ⟨d,hT hd,h.big d (mem_filter.mp hd).1⟩)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have hh : (Nat.log 2 X:ℝ)+1 ≤ 4*log X := by linarith
      exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

lemma Size.b (sz : Size X R) : (B X:ℝ) ≤ 3*X := by
  have hh : 1 ≤ X := Nat.cast_pos.mp sz.pos
  exact_mod_cast (show B X ≤ 3*X by unfold B; omega)

lemma major_card (sz : Size X R) :
    (((range (B X)).filter fun k => major X R (ang X k)).card:ℝ) ≤ R^15 := by
  let J := Icc (-⌊4*R^6⌋) ⌊4*R^6⌋
  let Q := Icc 1 ⌊R^2⌋₊
  let S := (range (B X)).filter fun k => major X R (ang X k)
  have hR : 100 ≤ R := by linarith [sz.hr]
  have hr : 1 ≤ R := by linarith
  have hx := sz.pos
  have hn : (1:ℝ) ≤ B X := by unfold B; simp
  have hn' : (0:ℝ) < B X := by linarith
  have mem (z : ℤ) (hz : |(z:ℝ)| ≤ 4*R^6) : z ∈ J := by
    rw [abs_le] at hz
    exact mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),Int.le_floor.mpr hz.2⟩
  have enc (k : ℕ) (hk : k ∈ S) :
      ∃ w ∈ Q ×ˢ (J ×ˢ J), (k:ℤ)*w.1 = w.2.2 + w.2.1*B X := by
    obtain ⟨hk,q,hq,hqr,a,ha⟩ := mem_filter.mp hk
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have h₁ : |(k:ℝ)*q - a*B X| ≤ 3*R^6 := by
      unfold ang at ha
      rw [div_sub_div _ _ hn'.ne' hq'.ne',mul_comm (B X:ℝ) (a:ℝ),abs_div,abs_of_pos (mul_pos hn' hq'),
        div_le_iff₀ (mul_pos hn' hq')] at ha
      exact ha.trans ((mul_le_mul_of_nonneg_left (mul_le_mul sz.b hqr hq'.le (by positivity))
        (by positivity : 0 ≤ R^4/X)).trans_eq (by field_simp))
    have h₂ : |(a:ℝ)| ≤ 4*R^6 := by
      have hh : (k:ℝ)*q ≤ (B X:ℝ)*R^6 := mul_le_mul
        (Nat.cast_le.mpr (mem_range.mp hk).le)
        (hqr.trans (pow_le_pow_right₀ hr (by decide))) hq'.le hn'.le
      apply le_of_mul_le_mul_right _ hn'
      rw [← abs_of_pos hn',← abs_mul,abs_le]
      rw [abs_of_pos hn']
      rw [abs_le] at h₁
      have hb := mul_le_mul_of_nonneg_right hn (show 0 ≤ R^6 by positivity)
      constructor <;> linarith [show 0 ≤ (k:ℝ)*q by positivity]
    refine ⟨(q,a,(k:ℤ)*q-a*B X),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hqr⟩,mem_product.mpr ⟨mem _ h₂,mem _ ?_⟩⟩,by simp⟩
    push_cast
    linarith only [h₁,abs_nonneg ((k:ℝ)*q-a*B X)]
  choose! f hf he using enc
  have hc : S.card ≤ (Q ×ˢ (J ×ˢ J)).card := by
    apply card_le_card_of_injOn f hf
    intro k hk l hl e
    have h := he k hk
    rw [e,← he l hl] at h
    have hp : (0:ℤ) < (f l).1 := Int.natCast_pos.mpr (mem_Icc.mp (mem_product.mp (hf l hl)).1).1
    exact Int.ofNat_injective (mul_right_cancel₀ hp.ne' h)
  have hj : (J.card:ℝ) ≤ 9*R^6 := by
    have hn₀ : 0 ≤ ⌊4*R^6⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold J
    rw [Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (4*R^6),one_le_pow₀ (n:=6) hr]
  apply (Nat.cast_le.mpr hc).trans
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have hq : (Q.card:ℝ) ≤ R^2 := by
    simpa [Q,Nat.card_Icc] using Nat.floor_le (sq_nonneg R)
  refine (mul_le_mul hq (mul_le_mul hj hj (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hR (show (0:ℝ) ≤ R^14 by positivity),
    show 0 ≤ R^14 by positivity]

lemma massU (sz : Size X R) (h : Nice X R s) : mass s ≤ 2*log X := by
  have hs : s ⊆ Ioc 0 X := fun d hd => mem_Ioc.mpr ⟨(h.big d hd).1,sz.dle (h.big d hd)⟩
  unfold mass
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold invn; positivity)).trans ?_
  rw [hsum]
  linarith [harmonic_le_one_add_log X,sz.lg]

lemma enU (sz : Size X R) (h : Nice X R s) (α : ℝ) :
    energy X s α ≤ 2*log X^3*(X:ℝ)^2 := by
  have hl : 0 < log X := by linarith [sz.lg]
  have ht (d : ℕ) (hd : d ∈ s) : ‖row X d α‖ ≤ X/d * log X := by
    have hd' := (h.big d hd).1
    have hc : ((line X d).card:ℝ) ≤ X/d := by
      apply (le_div_iff₀ (by exact_mod_cast hd' : (0:ℝ)<d)).mpr
      have hb : (line X d).card ≤ X/d :=
        (card_filter_le ..).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
      exact_mod_cast (Nat.mul_le_mul_right d hb).trans (Nat.div_mul_le_self X d)
    unfold row ft
    refine (norm_sum_le ..).trans ?_
    refine le_trans (b := ∑ _ ∈ line X d, log X) (sum_le_sum ?_) ?_
    · intro t ht
      obtain ⟨hi,hp⟩ := mem_filter.mp ht
      rw [norm_mul,norm_E,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ t))]
      exact log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr
        ((mem_Ioc.mp hi).2.trans (Nat.div_le_self ..)))
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hl.le
  apply le_trans _ (show mass s * (log X^2*X^2) ≤ 2*log X^3*(X:ℝ)^2 from
    (mul_le_mul_of_nonneg_right (massU sz h) (by positivity)).trans_eq (by ring))
  unfold mass energy
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hd' : (0:ℝ) < d := by exact_mod_cast (h.big d hd).1
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht d hd) 2) hd'.le).trans_eq ?_
  unfold invn
  field_simp

lemma waveU (sz : Size X R) (h : Nice X R s) :
    ∑ k ∈ range (B X), ‖wave X s (ang X k)‖^2 ≤ (B X:ℝ)*(3*X*log X^4) := by
  have hp (x) (hx : x ∈ pts X s) : loc x < B X := by
    have := (h.atX hx).2
    unfold B
    omega
  have hc : (pts X s).card ≤ B X :=
    (card_le_card_of_injOn loc (fun x hx => mem_range.mpr (hp x hx)) h.inj).trans_eq (card_range _)
  unfold wave
  rw [parseval _ _ _ hp h.inj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ pts X s, log X^4 := by
      refine sum_le_sum fun x hx => ?_
      have hw := h.weight hx
      have he : wt s x ≤ log X^2 := by nlinarith [sz.lg,hw.2]
      exact (pow_le_pow_left₀ hw.1 he 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans sz.b) (by positivity)

variable {A s' : Finset ℕ}
def err (X : ℕ) (s s' : Finset ℕ) (d n : ℕ) := hits X d s n - hits X d s' n

set_option maxHeartbeats 1200000 in
lemma variance (sz : Size X R) (a : Nice X R A) (h : Nice X R s) (h' : Nice X R s') :
    ∑ d ∈ A, (d:ℝ) * ∑ n ∈ range (B X), err X s s' d n ^ 2 ≤
      10000 * (X:ℝ)^3 / log X^13 := by
  have hR : 1 ≤ R := by linarith [sz.hr]
  have hr : 0 < R := by linarith
  have hl : 0 < log X := by linarith [sz.lg]
  have hL : 1 ≤ log X := by linarith [sz.lg]
  have hx := sz.pos
  have hn : (0:ℝ) < B X := by unfold B; positivity
  let Z := fun k => ‖wave X s (ang X k) - wave X s' (ang X k)‖^2
  let I := range (B X)
  have he : (B X:ℝ) * (∑ d ∈ A, (d:ℝ) * ∑ n ∈ I, err X s s' d n^2) =
      ∑ k ∈ I, energy X A (ang X k) * Z k := by
    unfold energy err
    simp only [sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [mul_left_comm,four_diff (a.big d hd).1 h h',mul_sum]
    simp only [Z,mul_assoc]
    rfl
  have hw : ∑ k ∈ I, Z k ≤ 12 * B X * X * log X^4 := by
    refine (sum_le_sum (s:=I) fun k _ =>
      nsq (wave X s (ang X k)) (wave X s' (ang X k))).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add (waveU sz h) (waveU sz h'))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  let K := 512 * log X ^ 3 * (X:ℝ)^2/R
  let P := 2 * log X ^ 3 * (X:ℝ)^2 * (X/R^30)^2
  have hk : 0 ≤ K := by unfold K; positivity
  have hu (k) : energy X A (ang X k) * Z k ≤
      K * Z k + if major X R (ang X k) then P else 0 := by
    have hz : 0 ≤ Z k := sq_nonneg _
    split
    next hα =>
      exact (mul_le_mul (enU sz a _) (pow_le_pow_left₀ (norm_nonneg _) (major_bound sz h h' hα) 2)
          hz (by positivity)).trans (le_add_of_nonneg_left (mul_nonneg hk hz))
    next hα => rw [add_zero]; exact mul_le_mul_of_nonneg_right (minor_en sz a hα) hz
  apply le_of_mul_le_mul_left _ hn
  rw [he]
  refine (sum_le_sum fun k _ => hu k).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hw hk) (mul_le_mul_of_nonneg_right
    (major_card sz) (show 0 ≤ P by unfold P; positivity))).trans ?_
  have hp : R^15 * P ≤ 2 * (B X:ℝ) * X^3 * log X^7/R := by
    have hnX : (X:ℝ) ≤ B X := by exact_mod_cast (show X ≤ B X by unfold B; omega)
    unfold P
    field_simp
    have hu' : 1 ≤ log X^4 * R^44 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hL) (one_le_pow₀ hR)
    nlinarith only [hnX,mul_le_mul_of_nonneg_left hu' hn.le]
  apply le_trans (add_le_add (le_refl _) hp)
  unfold K
  rw [sz.eq]
  field_simp
  norm_num

def pay (X : ℕ) (A s : Finset ℕ) (g : ℕ → ℕ → Prop) :=
  ∑ x ∈ pts X A, ∑ y ∈ pts X s, if g x.1 (loc x + loc y) then wt A x * wt s y else 0

lemma pay_eq (a : Nice X R A) (h : Nice X R s) (g : ℕ → ℕ → Prop) :
    pay X A s g * mass A =
    ∑ d ∈ A, ∑ n ∈ range (B X), if g d n then hits X d s n else 0 := by
  unfold pay
  rw [pts,sum_sigma,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  simp only [hits,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have hp : d*t+loc y ∈ range (B X) := by
    have h₁ : d*t ≤ X := (a.atX (x:=⟨d,t⟩) (mem_sigma.mpr ⟨hd,ht⟩)).2
    have h₂ := (h.atX hy).2
    simp only [mem_range,B]
    omega
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_filter,hp,true_and]
  change (if g d (d*t+loc y) then log t / mass A * wt s y else 0) * mass A =
    if g d (d*t+loc y) then log t * wt s y else 0
  by_cases hg : g d (d*t+loc y)
  · rw [ite_eq_left hg,ite_eq_left hg]
    have := a.pos
    field_simp
  · rw [ite_eq_right hg,ite_eq_right hg,zero_mul]

set_option maxHeartbeats 1000000 in
lemma transfer (sz : Size X R) (a : Nice X R A) (h : Nice X R s) (h' : Nice X R s')
    (g : ℕ → ℕ → Prop) :
    pay X A s g ≤ pay X A s' g + (X:ℝ)^2/64 := by
  let L := log (X:ℝ)
  have hl : 10000000000000000 ≤ L := sz.lg
  have hp : 0 < L := by linarith
  have hx := sz.pos
  let u := (X:ℝ)/L^3
  have hu : 0 < u := by unfold u; positivity
  let I := range (B X)
  have one (d) (hd : d ∈ A) (n : ℕ) :
      (if g d n then hits X d s n else 0) - (if g d n then hits X d s' n else 0) ≤
      invn d * u + (d : ℝ)*err X s s' d n^2 / u := by
    have hd' : (0:ℝ)<d := by exact_mod_cast (a.big d hd).1
    unfold invn
    split
    · change err X s s' d n ≤ _
      field_simp
      nlinarith [sq_nonneg (u - (d:ℝ)*err X s s' d n),
        sq_nonneg (u + (d:ℝ)*err X s s' d n)]
    · rw [sub_zero]
      positivity
  rw [add_comm,← sub_le_iff_le_add]
  apply le_of_mul_le_mul_right _ a.pos
  rw [sub_mul,pay_eq a h,pay_eq a h',← sum_sub_distrib]
  have ht (d) (hd : d ∈ A) :
      (∑ n ∈ I, if g d n then hits X d s n else 0) -
      (∑ n ∈ I, if g d n then hits X d s' n else 0) ≤
      B X * (invn d * u) + ((d:ℝ) * ∑ n ∈ I, err X s s' d n^2) / u := by
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun n _ => one d hd n).trans_eq ?_
    unfold I
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum,card_range]
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_div]
  have hm : 0 ≤ mass A := a.pos.le
  refine (add_le_add (mul_le_mul sz.b (mul_le_mul_of_nonneg_right (massU sz a) hu.le)
    (mul_nonneg hm hu.le) (by positivity))
    (div_le_div_of_nonneg_right (variance sz a h h') hu.le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left a.low (show 0 ≤ (X:ℝ)^2/64 by positivity))
  change 3*X*(2*L*u) + 10000*(X:ℝ)^3/L^13/u ≤ _
  unfold u
  field_simp
  have h1 : 1 ≤ L^8 := one_le_pow₀ (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (show 10000000000000000^2 ≤ L^2 by gcongr)
    (show 0 ≤ L^8 by positivity)
  nlinarith only [h1,h2]

def coeff (n a : ℕ) := -(∑ d ∈ (Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
def posT (n a : ℕ) := coeff n a = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig n a = {1,u,v}
def negT (n a : ℕ) := coeff n a = -1 ∧ sig n a = {1}
def tag (b : Bool) (n a : ℕ) := if b then posT n a else negT n a

lemma coeff_sig {n a : ℕ} (ha : 0 < a) (han : a ≤ n) :
    coeff n a = -(∑ d ∈ sig n a, (ArithmeticFunction.moebius d : ℝ)) := by
  have h : (Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n) = sig n a := by
    ext d
    simp only [sig,mem_filter,mem_Icc]
    exact ⟨fun t => ⟨⟨t.1.1,t.1.2.trans han⟩,t.2.2,t.2.1⟩,
      fun t => ⟨⟨t.1.1,Nat.le_of_dvd ha t.2.2⟩,t.2.2,t.2.1⟩⟩
  rw [coeff,h]

lemma drop_large {n m p : ℕ} (hp : p.Prime) (h : n < p^16) :
    sig n (m*p) = sig n m := by
  ext d
  simp only [sig,mem_filter]
  refine ⟨fun t => ⟨t.1,t.2.1,?_⟩,fun t => ⟨t.1,t.2.1,dvd_mul_of_dvd_left t.2.2 _⟩⟩
  have hl : d < p := lt_of_not_ge fun he =>
    h.not_ge ((Nat.pow_le_pow_left he _).trans t.2.1)
  exact (hp.coprime_iff_not_dvd.mpr (fun he => hl.not_ge
    (Nat.le_of_dvd (mem_Icc.mp t.1).1 he))).symm.dvd_of_dvd_mul_right t.2.2

lemma uvSig {u v n : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hs : v^16 ≤ n) (hl : n < (u*v)^16) :
    sig n (u*v) = {1,u,v} := by
  have hvn : v ≤ n := (Nat.le_self_pow (by decide : 16 ≠ 0) v).trans hs
  have hun := huv.le.trans hvn
  ext d
  simp only [sig,mem_filter,mem_Icc,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,hd,hm⟩
    by_cases he : u ∣ d
    · obtain ⟨k,rfl⟩ := he
      rcases (Nat.dvd_prime hv).mp (Nat.dvd_of_mul_dvd_mul_left hu.pos hm) with rfl|rfl
      · exact .inr (.inl (mul_one _))
      · exact (hl.not_ge hd).elim
    exact ((Nat.dvd_prime hv).mp
      ((hu.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left hm)).imp_right Or.inr
  · rintro (rfl|rfl|rfl)
    · exact ⟨⟨le_rfl,hu.one_le.trans hun⟩,by simpa using hu.one_le.trans hun,one_dvd _⟩
    · exact ⟨⟨hu.one_le,hun⟩,(Nat.pow_le_pow_left huv.le _).trans hs,dvd_mul_right ..⟩
    · exact ⟨⟨hv.one_le,hvn⟩,hs,dvd_mul_left ..⟩

def base (b : Bool) (y : ℝ) :=
  if b then ((band (y^4) (y^5)) ×ˢ (band (y^5) (y^6))).image (fun p => p.1*p.2)
  else {1}
def Ds (y : ℝ) (k : ℕ) (b : Bool) :=
  ((band (y^k) (y^(k+1))) ×ˢ base b y).image fun p => p.1*p.2

structure Scale (X : ℕ) (R y : ℝ) : Prop extends Size X R where
  xy : (X:ℝ) = y^100
  ly : 100 ≤ log y
  yR : R ≤ y
  bands : ∀ k : ℕ, 4 ≤ k → k ≤ 72 → (1000:ℝ)⁻¹ ≤ mass (band (y^k) (y^(k+1)))
  sep : exp ((1+log (2*X))^(3/50:ℝ)) < y

variable {y : ℝ} {k : ℕ} {b : Bool}

lemma Scale.y1 (sy : Scale X R y) : 2 < y := by linarith [sy.hr,sy.yR]

lemma scale_exists : ∀ᶠ X : ℕ in atTop, ∃ y : ℝ, Scale X ((log X)^20) y := by
  let f (X : ℕ) := (X:ℝ)^(1/100:ℝ)
  have ht : Tendsto f atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨B₀,hB⟩ := eventually_atTop.mp bandLow
  filter_upwards [sized,ht.eventually_ge_atTop 2,ht.eventually_ge_atTop B₀,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1000] with X sz h2 hB' hl
  let y := f X
  change 2 ≤ y at h2
  change B₀ ≤ y at hB'
  change 1000 ≤ log y at hl
  have h1 : 1 ≤ y := by linarith
  have hy : 0 < y := by linarith
  have hx : (X:ℝ) = y^100 := by
    unfold y f
    rw [← rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  refine ⟨y,sz,hx,by linarith,?_,?_,?_⟩
  · refine le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) hy.le ?_
    rw [← hx]
    exact (pow_le_pow_right₀ (by linarith [sz.hr]) (by decide : 100 ≤ 2000)).trans sz.grow
  · intro k hk hk'
    have hh := hB (y^k) (hB'.trans (le_self_pow₀ h1 (by omega))) (y^(k+1))
      (pow_le_pow_right₀ h1 (by omega))
    rw [log_pow,log_pow] at hh
    push_cast at hh
    have hu : (k:ℝ) ≤ 72 := by exact_mod_cast hk'
    apply le_of_mul_le_mul_right _ (show 0 < 4*(((k:ℝ)+1)*log y) by
      have : 0 < log y := by linarith
      positivity)
    unfold mass
    nlinarith only [hh,hl,mul_le_mul_of_nonneg_right hu (show 0 ≤ log y by linarith)]
  · rw [← log_lt_log_iff (exp_pos _) hy,log_exp,log_mul (by norm_num) sz.pos.ne',hx,log_pow]
    push_cast
    have hp : 1 ≤ 1+ (log 2 + 100*log y) := by linarith [log_two_gt_d9]
    refine (rpow_le_rpow_of_exponent_le hp (by norm_num : (3/50:ℝ) ≤ 1/2)).trans_lt ?_
    rw [← sqrt_eq_rpow]
    exact (sqrt_lt (by linarith) (by linarith)).mpr (by nlinarith [log_two_lt_d9])

lemma base_prop (sy : Scale X R y) {m : ℕ} (hm : m ∈ base b y) :
    0 < m ∧ (m:ℝ) ≤ y^11 ∧ Odd m ∧
    (∀ q : ℕ, 0 < q → (q:ℝ) ≤ R^2 → m.Coprime q) ∧
    ∀ n, X ≤ n → n < 2*X →
      (if b then ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig n m = {1,u,v}
       else sig n m = {1}) := by
  have h1 : 1 ≤ y := by linarith [sy.y1]
  have hy : 0 < y := by linarith
  have hX : 0 < X := Nat.cast_pos.mp sy.pos
  cases b
  · simp only [base,Bool.false_eq_true,↓reduceIte,mem_singleton] at hm
    subst m
    refine ⟨one_pos,by simpa using (one_le_pow₀ (n:=11) h1),odd_one,
      fun q _ _ => Nat.coprime_one_left q,?_⟩
    intro n hn _
    change sig n 1 = {1}
    ext d
    simp only [sig,mem_filter,mem_Icc,mem_singleton,Nat.dvd_one]
    exact ⟨fun e => e.2.2,by rintro rfl; simp [show 1 ≤ n by omega]⟩
  · simp only [base,↓reduceIte] at hm
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hm
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hu₁,hu₂,hu⟩ := (mb (by positivity) (by positivity)).mp hu
    obtain ⟨hv₁,hv₂,hv⟩ := (mb (by positivity) (by positivity)).mp hv
    have hu' : 2 < u := by
      exact_mod_cast sy.y1.trans_le ((le_self_pow₀ h1 (by decide : 4 ≠ 0)).trans hu₁.le)
    have huv' : u < v := Nat.cast_lt.mp (hu₂.trans_lt hv₁)
    refine ⟨Nat.mul_pos hu.pos hv.pos,?_,(hu.odd_of_ne_two (by omega)).mul
      (hv.odd_of_ne_two (by omega)),?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hu₂ hv₂ (by positivity) (by positivity)).trans_eq (pow_add y 5 6).symm
    · intro q hq hq'
      have hqu : q < u := Nat.cast_lt.mp (hq'.trans_lt (((pow_le_pow_left₀ (by linarith [sy.hr]) sy.yR 2).trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4))).trans_lt hu₁))
      exact (hu.coprime_iff_not_dvd.mpr (fun h => hqu.not_ge (Nat.le_of_dvd hq h))).mul_left
        (hv.coprime_iff_not_dvd.mpr (fun h => (hqu.trans huv').not_ge (Nat.le_of_dvd hq h)))
    · intro n hn hn'
      refine ⟨u,v,hu,hv,huv',uvSig hu hv huv' ?_ ?_⟩
      · have h : (v:ℝ)^16 ≤ X := by
          rw [sy.xy]
          refine (pow_le_pow_left₀ (by positivity) hv₂ _).trans ?_
          rw [← pow_mul]
          exact pow_le_pow_right₀ h1 (by decide)
        exact (by exact_mod_cast h : v^16 ≤ X).trans hn
      · have h : (n:ℝ) < ((u:ℝ)*v)^16 := by
          have h₂ : (n:ℝ) < 2*X := by exact_mod_cast hn'
          refine h₂.trans_le ?_
          rw [sy.xy]
          calc
            _ ≤ y*y^100 := by gcongr; exact sy.y1.le
            _ ≤ (y^4*y^5)^16 := by
              rw [← pow_succ',← pow_add,← pow_mul]
              exact pow_le_pow_right₀ h1 (by decide)
            _ ≤ _ := by gcongr
        exact_mod_cast h

lemma split_prime {p q a c : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hc : 0 < c) (hl : c < p) (he : p*a=q*c) : p=q ∧ a=c := by
  have hd : p ∣ q*c := he ▸ dvd_mul_right p a
  have hp := (pp.dvd_mul.mp hd).resolve_right (fun h => hl.not_ge (Nat.le_of_dvd hc h))
  have eq := ((Nat.dvd_prime pq).mp hp).resolve_left pp.ne_one
  subst q
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left pp.pos he⟩

lemma mass_prod {P S : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hs : ∀ m ∈ S, 0 < m) (hl : ∀ p ∈ P, ∀ m ∈ S, m < p) :
    mass ((P ×ˢ S).image fun w => w.1*w.2) = mass P * mass S := by
  unfold mass
  rw [sum_image,sum_product,sum_mul_sum]
  · simp [invn,mul_comm]
  · rintro ⟨p,m⟩ hu ⟨q,n⟩ hv he
    obtain ⟨hu,_⟩ := mem_product.mp hu
    obtain ⟨hv,hw⟩ := mem_product.mp hv
    exact Prod.ext_iff.mpr (split_prime (hp p hu) (hp q hv) (hs n hw) (hl p hu n hw) he)

lemma base_low (sy : Scale X R y) (b : Bool) : (1000000:ℝ)⁻¹ ≤ mass (base b y) := by
  cases b
  · norm_num [base,mass,invn]
  · have hy : 0 < y := by linarith [sy.y1]
    simp only [base,↓reduceIte]
    have eq : mass (((band (y^4) (y^5)) ×ˢ band (y^5) (y^6)).image (fun p => p.1*p.2)) =
        mass (band (y^4) (y^5)) * mass (band (y^5) (y^6)) := by
      have h₁ (u) (hu : u ∈ band (y^4) (y^5)) := (mb (by positivity) (by positivity)).mp hu
      have h₂ (v) (hv : v ∈ band (y^5) (y^6)) := (mb (by positivity) (by positivity)).mp hv
      unfold mass
      rw [sum_image,sum_product,sum_mul_sum]
      · simp [invn,mul_comm]
      · rintro ⟨u,v⟩ h ⟨r,s⟩ h' he
        obtain ⟨hu,hv⟩ := mem_product.mp h
        obtain ⟨hr,hs⟩ := mem_product.mp h'
        change u*v = r*s at he
        rw [mul_comm,mul_comm r] at he
        have hh := split_prime (h₂ _ hv).2.2 (h₂ _ hs).2.2 (h₁ _ hr).2.2.pos
          (Nat.cast_lt.mp ((h₁ _ hr).2.1.trans_lt (h₂ _ hv).1)) he
        exact Prod.ext hh.2 hh.1
    rw [eq]
    have ha := sy.bands 4 (by decide) (by decide)
    have hb := sy.bands 5 (by decide) (by decide)
    exact le_trans (by norm_num : (1000000:ℝ)⁻¹ ≤ (1000:ℝ)⁻¹*1000⁻¹)
      (mul_le_mul ha hb (by norm_num) (by linarith))

structure Side (y : ℝ) (k : ℕ) (b : Bool) where
  p : ℕ → ℕ
  m : ℕ → ℕ
  good : ∀ d ∈ Ds y k b, p d ∈ band (y^k) (y^(k+1)) ∧ m d ∈ base b y ∧ p d * m d = d
  lo : 68 ≤ k
  hi : k ≤ 72

def side (y : ℝ) {k : ℕ} (b : Bool) (hk : 68 ≤ k) (hk' : k ≤ 72) : Side y k b := by
  have h (d) (hd : d ∈ Ds y k b) :
      ∃ p m, p ∈ band (y^k) (y^(k+1)) ∧ m ∈ base b y ∧ p*m = d := by
    obtain ⟨⟨p,m⟩,h,he⟩ := mem_image.mp hd
    exact ⟨p,m,(mem_product.mp h).1,(mem_product.mp h).2,he⟩
  choose! p m hm using h
  exact ⟨p,m,hm,hk,hk'⟩

variable (sy : Scale X R y) (D : Side y k b)
def Side.cof (D : Side y k b) (x : At) := D.m x.1 * x.2
def Side.key (D : Side y k b) (d n : ℕ) : Key := (D.p d,sig n (D.m d))

include sy D
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
lemma label_info {d : ℕ} (hd : d ∈ Ds y k b) :
    (D.p d).Prime ∧ y^k < (D.p d:ℝ) ∧ (D.p d:ℝ) ≤ y^(k+1) ∧
      y^68 < (D.p d:ℝ) ∧ (d:ℝ) ≤ y^84 ∧ Big X R d ∧
      y^11 ≤ ((X/2/d:ℕ):ℝ) := by
  obtain ⟨hp,hm,he⟩ := D.good d hd
  have h1 : 1 ≤ y := by linarith [sy.y1]
  have hy : 0 < y := by linarith
  have hr : 0 < R := by linarith [sy.hr]
  obtain ⟨hp₁,hp₂,hp⟩ := (mb (by positivity) (by positivity)).mp hp
  obtain ⟨hm₁,hm₂,_,hc,_⟩ := base_prop sy hm
  have hl : y^68 < (D.p d:ℝ) := lt_of_le_of_lt (pow_le_pow_right₀ h1 D.lo) hp₁
  have hd₁ : y^68 ≤ (d:ℝ) := hl.le.trans (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right _ hm₁).trans_eq he))
  have hd₂ : (d:ℝ) ≤ y^84 := by
    have he' : (d:ℝ) = D.p d * (D.m d:ℝ) := by exact_mod_cast he.symm
    rw [he']
    refine (mul_le_mul hp₂ hm₂ (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by have := D.hi; omega)
  have hd' : 0 < d := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd₁)
  have ht : y^11 ≤ ((X/2/d:ℕ):ℝ) := by
    have hx : (X:ℝ) < 2*((↑(X/2/d:ℕ):ℝ)+1)*d := by
      have h' := (Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self (X/2/d))
      have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp h'
      exact_mod_cast (show X < 2*(X/2/d+1)*d by nlinarith only [hh])
    by_contra! hn
    have ha : ((↑(X/2/d:ℕ):ℝ)+1) ≤ y*y^11 := by
      nlinarith only [sy.y1,hn,one_le_pow₀ (n:=11) h1, mul_le_mul_of_nonneg_right
        (by linarith [sy.y1] : 2 ≤ y) (show 0 ≤ y^11 by positivity)]
    apply hx.not_ge
    calc
      _ ≤ y * (y*y^11) * y^84 := by gcongr; linarith [sy.y1]
      _ ≤ (X:ℝ) := by rw [sy.xy,← pow_succ',← pow_succ',← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
  refine ⟨hp,hp₁,hp₂,hl,hd₂,⟨hd',?_,?_,?_⟩,ht⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd₁ 2)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le sy.yR 6) (Nat.cast_nonneg X)).trans
    rw [sy.xy,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  · have hh : (X:ℝ) ≤ ((↑(X/2/d:ℕ):ℝ))^20 := by
      rw [sy.xy]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht 20)
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1 (by decide)
    exact_mod_cast hh
  · intro q hq hq'
    have hqp : q < D.p d := Nat.cast_lt.mp (hq'.trans_lt
      (((pow_le_pow_left₀ hr.le sy.yR 2).trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 68))).trans_lt hl))
    have h := hp.coprime_iff_not_dvd.mpr (fun e => hqp.not_ge (Nat.le_of_dvd hq e))
    exact he ▸ h.mul_left (hc q hq hq')

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma point_info {x : At} (hx : x ∈ pts X (Ds y k b)) :
    loc x = D.p x.1 * D.cof x ∧ 0 < D.cof x ∧ (D.cof x:ℝ) ≤ y^(100-k) ∧
    y^(98-k) < (D.cof x:ℝ) ∧ y^11 < (x.2:ℝ) ∧
    2 < x.2 ∧ Odd (D.cof x) := by
  obtain ⟨hd,ht,ht',hp⟩ := mem_pt.mp hx
  obtain ⟨_,hm,he⟩ := D.good _ hd
  obtain ⟨hm',_,ho,_⟩ := base_prop sy hm
  have hy : 1 ≤ y := by linarith [sy.y1]
  have hy' : 0 < y := by linarith
  obtain ⟨_,hp₁,hp₂,_,_,hd',ht₁⟩ := label_info sy D hd
  have h₁ : y^11 < (x.2:ℝ) := ht₁.trans_lt (Nat.cast_lt.mpr ht)
  have h₂ : 2 < x.2 := by
    exact_mod_cast (sy.y1.trans_le (le_self_pow₀ hy (by decide : 11 ≠ 0))).trans h₁
  have h₃ : loc x = D.p x.1 * D.cof x := by rw [Side.cof,← mul_assoc,he,loc]
  have h₄ : (loc x:ℝ) = D.p x.1 * (D.cof x:ℝ) := by exact_mod_cast h₃
  have hk := D.hi
  refine ⟨h₃,Nat.mul_pos hm' hp.pos,?_,?_,h₁,h₂,ho.mul (hp.odd_of_ne_two (by omega))⟩
  · apply le_of_mul_le_mul_left _ (show 0 < y^k by positivity)
    calc
      _ ≤ D.p x.1 * (D.cof x:ℝ) := mul_le_mul_of_nonneg_right hp₁.le (Nat.cast_nonneg _)
      _ = (loc x:ℝ) := h₄.symm
      _ ≤ (X:ℝ) := by
        exact_mod_cast (show loc x ≤ X by rw [loc,mul_comm]; exact (Nat.le_div_iff_mul_le hd'.1).mp ht')
      _ = _ := by rw [sy.xy,← pow_add,show k + (100-k) = 100 by omega]
  · by_contra! hn
    have hh : (X:ℝ) < 2*loc x := by
      have hlt := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp
        ((Nat.div_lt_iff_lt_mul hd'.1).mp ht)
      rw [mul_comm x.2,mul_comm _ 2] at hlt
      unfold loc
      exact_mod_cast hlt
    apply hh.not_ge
    rw [h₄,sy.xy]
    calc
      _ ≤ y*(y^(k+1)*y^(98-k)) := by gcongr; linarith [sy.y1]
      _ = _ := by rw [← pow_add,← pow_succ',show k+1+(98-k)+1=100 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma nice : Nice X R (Ds y k b) := by
  have h1 : 1 ≤ y := by linarith [sy.y1]
  have hy : 0 < y := by linarith
  have hlo := D.lo
  have hhi := D.hi
  refine ⟨?_,fun d hd => (label_info sy D hd).2.2.2.2.2.1,?_⟩
  · have info (p) (hp : p ∈ band (y^k) (y^(k+1))) := (mb (by positivity) (by positivity)).mp hp
    unfold Ds
    rw [mass_prod (fun p hp => (info _ hp).2.2) (fun m hm => (base_prop sy hm).1)]
    · have hs := sy.bands k (by omega) hhi
      exact le_trans (by norm_num : (1000000000000000:ℝ)⁻¹ ≤ (1000:ℝ)⁻¹*1000000⁻¹)
        (mul_le_mul hs (base_low sy b) (by norm_num) (by linarith only [hs]))
    · intro p hp m hm
      exact Nat.cast_lt.mp (((base_prop sy hm).2.1.trans
        (pow_le_pow_right₀ h1 (by omega))).trans_lt (info _ hp).1)
  intro x hx z hz e
  obtain ⟨ex,_,_,_,hx₁,_⟩ := point_info sy D hx
  obtain ⟨ez,cz,cz',_⟩ := point_info sy D hz
  have hd := (mem_pt.mp hx).1
  have hd' := (mem_pt.mp hz).1
  obtain ⟨hp,_,_,hp',_⟩ := label_info sy D hd
  have hpz := (label_info sy D hd').1
  have he := split_prime hp hpz cz (Nat.cast_lt.mp
    ((cz'.trans (pow_le_pow_right₀ h1 (by omega : 100-k ≤ 68))).trans_lt hp')) (ex.symm.trans (e.trans ez))
  obtain ⟨hm,hm',_⟩ := base_prop sy (D.good _ hd').2.1
  have he' := he.2
  unfold Side.cof at he'
  rw [mul_comm,mul_comm (D.m z.1)] at he'
  have ht := split_prime (mem_pt.mp hx).2.2.2 (mem_pt.mp hz).2.2.2 hm
    (Nat.cast_lt.mp (hm'.trans_lt hx₁)) he'
  have eq : x.1 = z.1 := by
    calc
      _ = _ := (D.good _ hd).2.2.symm
      _ = D.p z.1 * D.m z.1 := by rw [he.1,ht.2]
      _ = _ := (D.good _ hd').2.2
  exact Sigma.ext eq (heq_of_eq ht.1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma signed {x : At} (hx : x ∈ pts X (Ds y k b)) {n : ℕ} (hn : X ≤ n) (hn' : n < 2*X) :
    sig n (D.cof x) = sig n (D.m x.1) ∧ tag b n (D.cof x) := by
  obtain ⟨hd,_,_,ht⟩ := mem_pt.mp hx
  obtain ⟨he,hc,_,_,hu,_⟩ := point_info sy D hx
  have hp := (label_info sy D hd).1
  have h1 : 1 ≤ y := by linarith [sy.y1]
  have hy : 0 < y := by linarith
  have hl : n < x.2^16 := by
    have h : (n:ℝ) < (x.2:ℝ)^16 := calc
      _ < 2*(X:ℝ) := by exact_mod_cast hn'
      _ ≤ y*y^100 := by rw [sy.xy]; gcongr; linarith [sy.y1]
      _ ≤ (y^11)^16 := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := by gcongr
    exact_mod_cast h
  have hsig : sig n (D.cof x) = sig n (D.m x.1) := drop_large ht hl
  have hco := coeff_sig hc ((Nat.le_mul_of_pos_left _ hp.pos).trans
    (he.ge.trans (((nice sy D).atX hx).2.trans hn)))
  rw [hsig] at hco
  have hm := (base_prop sy (D.good _ hd).2.1).2.2.2.2 n hn hn'
  refine ⟨hsig,?_⟩
  unfold tag
  split
  next e =>
    rw [ite_eq_left e] at hm
    obtain ⟨u,v,hu,hv,huv,h⟩ := hm
    refine ⟨?_,u,v,hu,hv,huv,hsig.trans h⟩
    rw [hco,h]
    simp [hu.ne_one.symm,hv.ne_one.symm,huv.ne,
      ArithmeticFunction.moebius_apply_prime hu,ArithmeticFunction.moebius_apply_prime hv]
  next e =>
    rw [ite_eq_right e] at hm
    refine ⟨?_,hsig.trans hm⟩
    rw [hco,hm]
    simp

omit sy D

def core (n : ℕ) (e : Ed) :=
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    let L := 1 + log n
    let m := ⌊(n:ℝ)/L^12⌋₊
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*exp (L^(3/50:ℝ)) < b

def typ (i j : Bool) (n : ℕ) :=
  if i then (if j then (graph n).pp else (graph n).pn) else (graph n).np

set_option maxHeartbeats 1000000 in
lemma join {i j : Bool} {n : ℕ} {e : Ed} (ij : i = true ∨ j = true)
    (he : core n e) (ha : Odd e.1.1) (hb : Odd e.1.2)
    (ta : tag i n e.1.1) (tb : tag j n e.1.2) : e ∈ typ i j n := by
  have h₁ : e.1.1*e.2.1+e.1.2*e.2.2=n := he.1
  have a : 0 < e.1.1 := Nat.pos_of_ne_zero (fun he => by simp [he] at ha)
  have b : 0 < e.1.2 := Nat.pos_of_ne_zero (fun he => by simp [he] at hb)
  have fa := he.2.2.1.pos
  have fb := he.2.2.2.1.pos
  have hs (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : x*y ≤ n) :
      x ∈ Icc 1 n ∧ y ∈ Icc 1 n := ⟨mem_Icc.mpr ⟨hx,(Nat.le_mul_of_pos_right _ hy).trans hz⟩,
        mem_Icc.mpr ⟨hy,(Nat.le_mul_of_pos_left _ hx).trans hz⟩⟩
  have h₂ := hs _ _ a fa ((Nat.le_add_right _ _).trans_eq h₁)
  have h₃ := hs _ _ b fb ((Nat.le_add_left _ _).trans_eq h₁)
  have h₄ : e ∈ (Icc 1 n ×ˢ Icc 1 n) ×ˢ (Icc 1 n ×ˢ Icc 1 n) := mem_product.mpr (And.intro (mem_product.mpr ⟨h₂.1,h₃.1⟩)
    (mem_product.mpr ⟨h₂.2,h₃.2⟩))
  have aa : posT n e.1.1 ∨ negT n e.1.1 := by cases i; exact .inr ta; exact .inl ta
  have bb : posT n e.1.2 ∨ negT n e.1.2 := by cases j; exact .inr tb; exact .inl tb
  cases i <;> cases j
  · simp at ij
  all_goals
    refine chosen.mpr ⟨chosen.mpr ⟨?_,?_,ha,hb,aa,bb⟩,ta,tb⟩ <;> exact mem_filter.mpr ⟨h₄,he⟩

variable {i j : Bool}
def edge (U : Side y 72 i) (V : Side y 68 j) (x z : At) : Ed :=
  ((U.cof x,V.cof z), U.p x.1,V.p z.1)
def num (x z : At) := loc x + loc z
lemma window (sz : Size X R) {n : ℕ} (hn : X ≤ n) (hh : n < 2*X) :
    ⌊(n:ℝ)/(1+log n)^12⌋₊ ≤ X/2 := by
  have hX := sz.pos
  have hn₁ := log_le_log hX (Nat.cast_le.mpr hn)
  have h₁ : 4 ≤ (1+log n)^12 :=
    le_trans (by linarith [sz.lg] : 4 ≤ 1+log n) (le_self_pow₀ (by linarith [sz.lg]) (by decide))
  have h₂ : (n:ℝ)/(1+log n)^12 ≤ X/2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [h₁,hX,show (n:ℝ) < 2*X by exact_mod_cast hh]
  have h₃ := (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/(1+log n)^12)).trans h₂
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp h₃

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
lemma in_graph (h : Scale X R y) (U : Side y 72 i) (V : Side y 68 j)
    (ij : i = true ∨ j = true) {x z : At}
    (hx : x ∈ pts X (Ds y 72 i)) (hz : z ∈ pts X (Ds y 68 j)) :
    let n := num x z
    let e := edge U V x z
    n ∈ seg X ∧ e ∈ typ i j n ∧ (graph n).r e = U.key x.1 n ∧
      (graph n).c e = V.key z.1 n := by
  intro n e
  have h₁ := (nice h U).atX hx
  have h₂ := (nice h V).atX hz
  obtain ⟨ex,ax,axu,axl,_,_,oxa⟩ := point_info h U hx
  obtain ⟨ez,az,azu,azl,_,_,ozb⟩ := point_info h V hz
  obtain ⟨hp,hlp,_,hlp',_⟩ := label_info h U (mem_pt.mp hx).1
  obtain ⟨hq,_,huq,hlq,_⟩ := label_info h V (mem_pt.mp hz).1
  have hy : 0 < y := by linarith [h.y1]
  have hy' : 1 ≤ y := by linarith [h.y1]
  have hpq : V.p z.1 < U.p x.1 := Nat.cast_lt.mp
    ((huq.trans (pow_le_pow_right₀ hy' (by decide : 68+1 ≤ 72))).trans_lt hlp)
  have hq2 : 2 < V.p z.1 := by
    exact_mod_cast (h.y1.trans_le (le_self_pow₀ hy' (by decide : 68 ≠ 0))).trans hlq
  have hne : loc x ≠ loc z := by
    intro eh
    have ht := split_prime hp hq az (Nat.cast_lt.mp
      ((azu.trans (pow_le_pow_right₀ hy' (by decide : 100-68 ≤ 68))).trans_lt hlp'))
      (ex.symm.trans (eh.trans ez))
    exact hpq.ne ht.1.symm
  have hn : X ≤ n := by unfold n num; omega
  have hn' : n < 2*X := by unfold n num; omega
  obtain ⟨a₁,a₂⟩ := signed h U hx hn hn'
  obtain ⟨b₁,b₂⟩ := signed h V hz hn hn'
  have hev : Even n := by
    unfold n num
    rw [ex,ez]
    exact ((hp.odd_of_ne_two (by omega)).mul oxa).add_odd ((hq.odd_of_ne_two (by omega)).mul ozb)
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,hev⟩,join ij ?_ oxa ozb a₂ b₂,
    Prod.ext rfl a₁,Prod.ext rfl b₁⟩
  have hb (r : ℕ) (hr : y^26 < (r:ℝ)) (d : ℕ) (hd : 101 ≤ 26*d) : n < r^d := by
    have h₃ : (n:ℝ) < (r:ℝ)^d := calc
      _ < 2*(X:ℝ) := by exact_mod_cast hn'
      _ ≤ y*y^100 := by rw [h.xy]; gcongr; linarith [h.y1]
      _ ≤ (y^26)^d := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ hy' hd
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr.le _
    exact_mod_cast h₃
  have hq' : n < V.p z.1 ^ 2 := by
    have h₃ : (n:ℝ) < (V.p z.1:ℝ)^2 := calc
      _ < 2*(X:ℝ) := by exact_mod_cast hn'
      _ ≤ y*y^100 := by rw [h.xy]; gcongr; linarith [h.y1]
      _ ≤ (y^68)^2 := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ hy' (by decide)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlq.le _
    exact_mod_cast h₃
  have hw := window h.toSize hn hn'
  have ha : U.cof x * U.p x.1 = loc x := (mul_comm ..).trans ex.symm
  have hd : V.cof z * V.p z.1 = loc z := (mul_comm ..).trans ez.symm
  refine ⟨congrArg₂ (·+·) ha hd,hpq.ne.symm,hp,hq,hq'.trans_le (Nat.pow_le_pow_left hpq.le _),
    hq',?_,?_,hb _ axl 4 (by decide),?_,?_⟩
  · exact (hw.trans_lt h₁.1).trans_eq ha.symm
  · change U.cof x * U.p x.1 + _ < n
    rw [ha]
    exact Nat.add_lt_add_left (hw.trans_lt h₂.1) _
  · have hh : (V.cof z:ℝ)^3 ≤ X := by
      rw [h.xy]
      refine (pow_le_pow_left₀ (by positivity) azu _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ hy' (by decide)
    exact (by exact_mod_cast hh : V.cof z^3 ≤ X).trans hn
  · have h₄ : (0:ℝ)<n := h.pos.trans_le (Nat.cast_le.mpr hn)
    have hh : exp ((1+log n)^(3/50:ℝ)) < y := by
      apply lt_of_le_of_lt _ h.sep
      have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp h₄))
      exact exp_le_exp.mpr (rpow_le_rpow (by positivity)
        (by linarith [log_le_log h₄ (by exact_mod_cast hn'.le : (n:ℝ) ≤ 2*X)]) (by norm_num))
    exact (mul_le_mul axu hh.le (exp_pos _).le (by positivity)).trans_lt
      (by rw [← pow_succ]; exact (pow_le_pow_right₀ hy' (by decide : 100-72+1 ≤ 98-68)).trans_lt azl)

def toll (X : ℕ) (P : ℕ → At → At → Prop) (A S : Finset ℕ) :=
  ∑ x ∈ pts X A, ∑ z ∈ pts X S, if P (num x z) x z then wt A x * wt S z else 0

def penalty (X : ℕ) := (1000000000000000 * (1+log X))^2

lemma charge (h : Scale X R y) (U : Side y 72 i) (V : Side y 68 j)
    (ij : i = true ∨ j = true) (P : ℕ → At → At → Prop) (Q : ℕ → Ed → Prop)
    (ok : ∀ x ∈ pts X (Ds y 72 i), ∀ z ∈ pts X (Ds y 68 j),
      P (num x z) x z → Q (num x z) (edge U V x z)) :
    toll X P (Ds y 72 i) (Ds y 68 j) ≤
      (∑ n ∈ seg X, bill (typ i j n) (Q n)) * penalty X := by
  let A := Ds y 72 i
  let C := Ds y 68 j
  let T := ((pts X A) ×ˢ (pts X C)).filter fun w => P (num w.1 w.2) w.1 w.2
  let S := (seg X).sigma (fun n => (typ i j n).filter (Q n))
  let f : At × At → Σ _ : ℕ, Ed := fun w => ⟨num w.1 w.2,edge U V w.1 w.2⟩
  have hc : T.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,z⟩ hw
      obtain ⟨hw,hp⟩ := mem_filter.mp hw
      obtain ⟨hx,hz⟩ := mem_product.mp hw
      have hg := in_graph h U V ij hx hz
      exact mem_sigma.mpr ⟨hg.1,mem_filter.mpr ⟨hg.2.1,ok x hx z hz hp⟩⟩
    · rintro ⟨x,z⟩ hw ⟨x',z'⟩ hw' he
      obtain ⟨hx,hz⟩ := mem_product.mp (mem_filter.mp hw).1
      obtain ⟨hx',hz'⟩ := mem_product.mp (mem_filter.mp hw').1
      have hq : edge U V x z = edge U V x' z' :=
        congrArg (fun w : Σ _ : ℕ, Ed => w.2) he
      simp only [edge,Prod.mk.injEq] at hq
      apply Prod.ext
      · apply (nice h U).inj hx hx'
        rw [(point_info h U hx).1,(point_info h U hx').1,hq.2.1,hq.1.1]
      · apply (nice h V).inj hz hz'
        rw [(point_info h V hz).1,(point_info h V hz').1,hq.2.2,hq.1.2]
  have he : toll X P A C = ∑ w ∈ T, wt A w.1 * wt C w.2 := by
    rw [show T = ((pts X A) ×ˢ (pts X C)).filter
      (fun w => P (num w.1 w.2) w.1 w.2) from rfl,sum_filter,sum_product]
    rfl
  change toll X P A C ≤ _
  rw [he]
  have eq : (∑ n ∈ seg X, bill (typ i j n) (Q n)) = (S.card:ℝ) := by
    simp [S,bill,card_sigma]
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (show 0 ≤ penalty X from sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨hx,hz⟩ := mem_product.mp (mem_filter.mp hw).1
  have h₁ := (show Nice X R A from nice h U).weight hx
  have h₂ := (show Nice X R C from nice h V).weight hz
  unfold penalty
  rw [sq]
  exact mul_le_mul (by linarith [h₁.2]) (by linarith [h₂.2]) h₂.1 (by linarith [h.lg])

set_option maxHeartbeats 1200000 in
lemma lower (h : Scale X R y) : Lower (1/(32*1000000000000000^2)) X := by
  intro r c
  let U := side y true (k:=72) (by decide) (by decide)
  let V := side y true (k:=68) (by decide) (by decide)
  let U' := side y false (k:=72) (by decide) (by decide)
  let V' := side y false (k:=68) (by decide) (by decide)
  let A := Ds y 72 true
  let C := Ds y 68 true
  let A' := Ds y 72 false
  let C' := Ds y 68 false
  let g := fun d n => r n (U.key d n)
  let f := fun d n => c n (V.key d n)
  let P := fun n (x z : At) => ¬g x.1 n ∧ ¬f z.1 n
  have hU : Nice X R A := nice h U
  have hV : Nice X R C := nice h V
  have h₁ := transfer h.toSize hU hV (nice h V') g
  have h₂ := transfer h.toSize hV hU (nice h U') f
  have h₃ : ((X:ℝ)/4)^2 ≤ toll X P A C + pay X A C g + pay X C A f := by
    have hp := mul_le_mul (total h.toSize hU) (total h.toSize hV)
      (by positivity) ((show 0 ≤ (X:ℝ)/4 by positivity).trans (total h.toSize hU))
    rw [sq]
    refine hp.trans ?_
    unfold toll pay
    rw [sum_mul_sum, sum_comm (s:=pts X C) (t:=pts X A), ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    unfold P num
    rw [Nat.add_comm (loc z),mul_comm (wt C z)]
    have hw := mul_nonneg (hU.weight hx).1 (hV.weight hz).1
    by_cases hg : g x.1 (loc x+loc z) <;> by_cases hf : f z.1 (loc x+loc z) <;>
      simp [hg,hf,hw]
  have hp : toll X P A C ≤ (∑ n ∈ seg X,
      bill (graph n).pp (fun e => ¬ r n ((graph n).r e) ∧ ¬ c n ((graph n).c e))) * penalty X := by
    refine charge h U V (.inl rfl) P
      (fun n e => ¬r n ((graph n).r e) ∧ ¬c n ((graph n).c e)) ?_
    intro x hx z hz hp
    obtain ⟨_,_,hr,hc⟩ := in_graph h U V (.inl rfl) hx hz
    rw [hr,hc]
    exact hp
  have hg : pay X A C' g ≤ (∑ n ∈ seg X, bill (graph n).pn (fun e =>
      r n ((graph n).r e))) * penalty X := by
    refine charge h U V' (.inl rfl) (fun n x _ => g x.1 n)
      (fun n e => r n ((graph n).r e)) ?_
    intro x hx z hz hp
    rw [(in_graph h U V' (.inl rfl) hx hz).2.2.1]
    exact hp
  have hf : pay X C A' f ≤ (∑ n ∈ seg X, bill (graph n).np (fun e =>
      c n ((graph n).c e))) * penalty X := by
    have e : pay X C A' f = toll X (fun n _ z => f z.1 n) A' C := by
      unfold pay toll
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
      rw [num,Nat.add_comm,mul_comm]
    rw [e]
    refine charge h U' V (.inr rfl) (fun n _ z => f z.1 n)
      (fun n e => c n ((graph n).c e)) ?_
    intro x hx z hz hp
    rw [(in_graph h U' V (.inr rfl) hx hz).2.2.2]
    exact hp
  unfold cost
  rw [sum_add_distrib,sum_add_distrib]
  unfold penalty at hp hg hf
  change pay X A C g ≤ pay X A C' g + _ at h₁
  change pay X C A f ≤ pay X C A' f + _ at h₂
  linarith only [h₁,h₂,h₃,hp,hg,hf]

theorem lower_all : ∀ᶠ X : ℕ in atTop, Lower (1/(32*1000000000000000^2)) X := by
  filter_upwards [scale_exists] with X h
  obtain ⟨y,hy⟩ := h
  exact lower hy

end EM
end

theorem Conjectures.TriangleLogSaving.Em05 : (open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ X : ℕ, N ≤ X →
let value := fun n : ℕ =>
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let J := Finset.Icc 1 n
  let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
  let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
    (ArithmeticFunction.moebius d : ℝ))
  let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
  let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
  let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
  let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
  let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
  let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
   (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
  let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
   @Finset.filter _ f (fun _ => Classical.propDecidable _) H
  let H := pick E allowed
  let pp := pick H fun e => pos e.1.1 ∧ pos e.1.2
  let pn := pick H fun e => pos e.1.1 ∧ neg e.1.2
  let np := pick H fun e => neg e.1.1 ∧ pos e.1.2
  let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
  let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
  let F := pp.filter fun e => 0 < dr pn (sr e) ∧ 0 < dc np (sc e)
  let W : ℝ := ∑ e ∈ F, min 1 (min ((dr pn (sr e):ℝ) / dr F (sr e)) ((dc np (sc e):ℝ) / dc F (sc e)))
  W
δ*(X:ℝ)^2/(1+Real.log X)^2 ≤ ∑ n ∈ (Finset.Ico X (2*X)).filter Even, value n) := by
  exact EM.combine (by norm_num) (by norm_num) EM.upper EM.lower_all
