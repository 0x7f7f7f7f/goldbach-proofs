import Mathlib
namespace ZITop
open Filter Finset

theorem density : ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in Filter.atTop,
    c * (K:ℝ) ≤ (((Finset.univ.filter (fun p : Fin (K+1) =>
      p.val.Prime ∧ K < 2*p.val)).card : ℝ) * Real.log K) := by
  refine ⟨1/4,by norm_num,?_⟩
  have large : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have fst := Chebyshev.tendsto_theta_div_atTop.comp large
  have snd := Chebyshev.tendsto_theta_div_atTop.comp
    (large.atTop_div_const (show (0:ℝ) < 2 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℕ),
    fst.eventually_const_lt (show (7:ℝ)/8 < 1 by norm_num),
    snd.eventually_lt_const (show (1:ℝ) < 5/4 by norm_num)] with K hk lo hi
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have kp : (0:ℝ) < K := lt_of_lt_of_le zero_lt_one hk'
  change 7/8 < Chebyshev.theta K / K at lo
  change Chebyshev.theta ((K:ℝ)/2) / ((K:ℝ)/2) < 5/4 at hi
  have diff : (1:ℝ)/4 * K ≤ Chebyshev.theta K - Chebyshev.theta ((K:ℝ)/2) := by
    linarith [(lt_div_iff₀ kp).mp lo,(div_lt_iff₀ (half_pos kp)).mp hi]
  let r := ⌊(K:ℝ)/2⌋₊
  let P := K.primesLE \ r.primesLE
  let B := univ.filter fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val
  have rn : r ≤ K := by
    have q : (r : ℝ) ≤ (K:ℝ)/2 := Nat.floor_le (by positivity)
    exact_mod_cast (q.trans (half_le_self kp.le))
  have eq : Chebyshev.theta K - Chebyshev.theta ((K:ℝ)/2) =
      ∑ p ∈ P, Real.log (p:ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,Nat.floor_natCast,
      sub_eq_iff_eq_add]
    exact (sum_sdiff (Nat.primesLE_mono rn)).symm
  have sub : P ⊆ B.image Fin.val := by
    intro p hp
    obtain ⟨u,v⟩ := mem_sdiff.mp hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp u
    have l : r < p := lt_of_not_ge fun q => v (Nat.mem_primesLE.mpr ⟨q,prime⟩)
    have lt : (K:ℝ)/2 < p := (Nat.floor_lt (by positivity)).mp l
    have ne : K < 2*p := by exact_mod_cast (show (K:ℝ) < 2*p by linarith)
    exact mem_image.mpr ⟨⟨p,by omega⟩,mem_filter.mpr ⟨mem_univ _,prime,ne⟩,rfl⟩
  have count : P.card ≤ B.card := (card_le_card sub).trans card_image_le
  rw [eq] at diff
  refine diff.trans ?_
  calc
    _ ≤ ∑ _p ∈ P, Real.log (K:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      exact Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast le)
    _ = (P.card:ℝ)*Real.log K := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.log_nonneg hk')
end ZITop

namespace ZIPhase
open Finset

private theorem chord (x : ℝ) : ‖1-Complex.exp (Complex.I * (x:ℂ))‖ ≤ |x| := by
  have h : ‖1-Complex.exp (Complex.I * (x:ℂ))‖^2 = 2 - 2 * Real.cos x := by
    rw [norm_sub_rev,Complex.sq_norm,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,Complex.norm_exp_I_mul_ofReal]
    simp only [map_one,mul_one]
    rw [mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]
    ring
  have c : Real.cos x = Real.cos (x/2)^2 - Real.sin (x/2)^2 := by
    simpa only [show 2*(x/2) = x by ring] using Real.cos_two_mul' (x/2)
  have s := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs,sq_abs] at s
  have t : ‖1-Complex.exp (Complex.I * (x:ℂ))‖^2 ≤ |x|^2 := by
    rw [h,sq_abs,c]
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  nlinarith [abs_nonneg x,norm_nonneg (1-Complex.exp (Complex.I * (x:ℂ)))]

private theorem estimate (K x y a : ℝ) (hx : 0 < x) (hy : x ≤ y)
    (hs : y ≤ x + (Real.log K)^3) (hpx : K^2 ≤ 4*x) (ha : 4 ≤ a) (hb : a ≤ 6) :
    K^2 * ‖1-Complex.exp (Complex.I * ((-a*(Real.log x - Real.log y) : ℝ):ℂ))‖ ≤
      24*(Real.log K)^3 := by
  have d : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hy)
  have l := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hy) hx)
  rw [Real.log_div (hx.trans_le hy).ne' hx.ne'] at l
  have p := (le_div_iff₀ hx).mp (by linarith : Real.log y - Real.log x + 1 ≤ y / x)
  have u : 0 ≤ -a*(Real.log x - Real.log y) := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left (chord _) (sq_nonneg K))
  rw [abs_of_nonneg u, show -a*(Real.log x - Real.log y) = a*(Real.log y - Real.log x) by ring]
  have g : K^2*a ≤ 4*x*6 := mul_le_mul hpx hb (by linarith) (by positivity)
  have w := mul_le_mul_of_nonneg_right g d
  linarith

theorem phase (K : ℕ) (hk : 100 ≤ K) :
    let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
    let pair := fun (k : Fin (K+1) → ℤ) =>
      ∃ p ∈ top, ∃ q ∈ top, ∃ r ∈ top, ∃ u ∈ top,
        p.val < q.val ∧ r.val < u.val ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧
        p.val*q.val < r.val*u.val ∧
        ((r.val*u.val:ℕ):ℝ) ≤ ((p.val*q.val:ℕ):ℝ) + (Real.log K)^3 ∧
        ∀ i, k i = if i = p ∨ i = q then 1 else if i = r ∨ i = u then -1 else 0
    ∀ k, pair k → ∀ a : ℝ, 4 ≤ a → a ≤ 6 →
      (K:ℝ)^2 * ‖1-Complex.exp (Complex.I *
        ((-a*∑ p : Fin (K+1), (k p:ℝ)*Real.log (p.val:ℝ):ℝ):ℂ))‖ ≤
        24*(Real.log K)^3 := by
  intro top pair k h a ha hb
  obtain ⟨p,hp,q,hq,r,hr,u,hu,pq,ru,pr,pu,qr,qu,hxy,hs,eq⟩ := h
  have npq : p ≠ q := by intro e;subst q;omega
  have nru : r ≠ u := by intro e;subst u;omega
  have split (i : Fin (K+1)) :
      (k i:ℝ) * Real.log (i.val:ℝ) =
      (if i = p then Real.log (i.val:ℝ) else 0) +
      (if i = q then Real.log (i.val:ℝ) else 0) -
      ((if i = r then Real.log (i.val:ℝ) else 0) +
       (if i = u then Real.log (i.val:ℝ) else 0)) := by
    rw [eq]
    by_cases ep : i=p
    · simp [ep,npq,pr,pu]
    by_cases eQ : i=q
    · simp [eQ,npq.symm,qr,qu]
    by_cases er : i=r
    · simp [er,pr.symm,qr.symm,nru]
    by_cases eu : i=u
    · simp [eu,pu.symm,qu.symm,nru.symm]
    simp [ep,eQ,er,eu]
  have pe := (mem_filter.mp hp).2
  have qe := (mem_filter.mp hq).2
  have re := (mem_filter.mp hr).2
  have ue := (mem_filter.mp hu).2
  have val (p : Fin (K+1)) (h : K < 2*p.val) : 0 < (p.val:ℝ) := by
    have big := lt_of_le_of_lt hk h
    exact_mod_cast (show 0 < p.val from Nat.pos_of_mul_pos_left (lt_trans (by decide : 0 < 100) big))
  have vp := val _ pe.2
  have vq := val _ qe.2
  have vr := val _ re.2
  have vu := val _ ue.2
  have total : (∑ p : Fin (K+1), (k p:ℝ)*Real.log (p.val:ℝ)) =
      Real.log ((p.val:ℝ)*q.val) - Real.log ((r.val:ℝ)*u.val) := by
    simp only [split,sum_sub_distrib,sum_add_distrib]
    simp [Real.log_mul vp.ne' vq.ne',Real.log_mul vr.ne' vu.ne']
  rw [total]
  apply estimate _ _ _ _ (mul_pos vp vq) _ _ _ ha hb
  · exact_mod_cast hxy.le
  · simpa only [Nat.cast_mul] using hs
  · have h' := Nat.mul_le_mul pe.2.le qe.2.le
    exact_mod_cast (by nlinarith : K^2 ≤ 4*(p.val*q.val))

end ZIPhase
namespace ZICount
open Finset Filter
open scoped Classical
noncomputable section
abbrev Idx (K : ℕ) := Fin (K+1)
abbrev Pair (K : ℕ) := Idx K × Idx K
def T (K : ℕ) := univ.filter (fun p : Idx K => p.val.Prime ∧ K < 2*p.val)
def Q (K : ℕ) := ((T K) ×ˢ (T K)).filter fun e => e.1.val < e.2.val
variable {K : ℕ}
def val (e : Pair K) := e.1.val * e.2.val
def gap (K : ℕ) := (Real.log K)^3
def Good (e : Pair K) := ∃ f ∈ Q K,
    val e < val f ∧ (val f:ℝ) ≤ (val e:ℝ) + gap K
def U (K : ℕ) := (Q K).filter Good

theorem parts {e : Pair K} (h : e ∈ Q K) :
    e.1 ∈ T K ∧ e.2 ∈ T K ∧ e.1.val < e.2.val := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp a).1,(mem_product.mp a).2,b⟩

theorem countQ (K : ℕ) :
    (T K).card * (T K).card ≤ 2*(Q K).card + (T K).card := by
  have cover : (T K) ×ˢ (T K) ⊆
      (Q K ∪ (Q K).image Prod.swap) ∪ (T K).image (fun i => (i,i)) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,lt⟩))
    · have e := Fin.ext eq
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,Prod.ext rfl e⟩)
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,gt⟩,rfl⟩))
  rw [←card_product,two_mul]
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le)

theorem prime {p : Idx K} (hp : p ∈ T K) : p.val.Prime := (mem_filter.mp hp).2.1

theorem divide {p q u : Idx K} (hp : p ∈ T K) (hq : q ∈ T K) (hu : u ∈ T K)
    (dvd : p.val ∣ q.val*u.val) : p = q ∨ p = u := by
  rcases (prime hp).dvd_mul.mp dvd with h|h
  · exact Or.inl (Fin.ext ((Nat.prime_dvd_prime_iff_eq (prime hp) (prime hq)).mp h))
  exact Or.inr (Fin.ext ((Nat.prime_dvd_prime_iff_eq (prime hp) (prime hu)).mp h))

theorem unique {e f : Pair K} (he : e ∈ Q K) (hf : f ∈ Q K)
    (eq : val e = val f) : e = f := by
  obtain ⟨hp,hq,l⟩ := parts he
  obtain ⟨hr,hu,r⟩ := parts hf
  unfold val at eq
  have a := divide hp hr hu (eq ▸ dvd_mul_right _ _)
  have b := divide hq hr hu (eq ▸ dvd_mul_left _ _)
  rcases a with a|a <;> rcases b with b|b
  · rw [a,b] at l; exact (lt_irrefl _ l).elim
  · exact Prod.ext a b
  · rw [a,b] at l; exact (not_lt_of_ge r.le l).elim
  · rw [a,b] at l; exact (lt_irrefl _ l).elim

theorem countBad (gp : 0 < gap K) :
    ((Q K).card:ℝ)*gap K ≤ (U K).card * gap K + ((K:ℝ)^2 + gap K) := by
  let B := (Q K).filter (fun e => ¬ Good e)
  let π (e : Pair K) := ⌊(val e:ℝ)/gap K⌋₊
  have le (e f : Pair K) (eq : π e = π f) : (val f:ℝ) ≤ val e + gap K := by
    have u : (π e:ℝ) ≤ (val e:ℝ)/gap K := Nat.floor_le (by positivity)
    have v : (val f:ℝ)/gap K < (π f:ℝ)+1 := Nat.lt_floor_add_one _
    rw [←eq] at v
    exact le_of_lt ((div_lt_iff₀ gp).mp v |>.trans_le (by linarith [(le_div_iff₀ gp).mp u]))
  have inj : Set.InjOn π (↑B : Set (Pair K)) := by
    intro e he f hf eq
    obtain ⟨qe,nb⟩ := mem_filter.mp he
    obtain ⟨qf,nc⟩ := mem_filter.mp hf
    rcases lt_trichotomy (val e) (val f) with h|h|h
    · exact (nb ⟨f,qf,h,le e f eq⟩).elim
    · exact unique qe qf h
    exact (nc ⟨e,qe,h,le f e eq.symm⟩).elim
  have sub : B.image π ⊆ range (⌊(K:ℝ)^2/gap K⌋₊ + 1) := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ gp.le
    have h : val e ≤ K^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega : e.1.val ≤ K) (by omega : e.2.val ≤ K)
    exact_mod_cast h
  have ct := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at ct
  have ct' : (B.card:ℝ) ≤ (↑⌊(K:ℝ)^2/gap K⌋₊ : ℝ)+1 := by exact_mod_cast ct
  have vb : (B.card:ℝ) ≤ (K:ℝ)^2/gap K+1 :=
    ct'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)
  have e : ((Q K).card:ℝ) = (U K).card + (B.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := Q K) Good).symm
  rw [e,add_mul]
  linarith [(le_div_iff₀ gp).mp (show (B.card:ℝ)-1 ≤ (K:ℝ)^2/gap K by linarith)]

theorem apart {p q r s : Idx K} (hp : p ∈ T K)
    (sm : 2*gap K ≤ K)
    (lt : p.val*q.val < r.val*s.val)
    (cl : ((r.val*s.val:ℕ):ℝ) ≤ ((p.val*q.val:ℕ):ℝ) + gap K) : p ≠ r := by
  rintro rfl
  have u : (K:ℝ) < 2*p.val := by exact_mod_cast (mem_filter.mp hp).2.2
  have e : q.val < s.val := Nat.lt_of_mul_lt_mul_left lt
  have t : ((p.val * q.val : ℕ) : ℝ) + p.val ≤ ((p.val*s.val:ℕ):ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_add] using (Nat.mul_le_mul_left p.val e) :
      p.val*q.val + p.val ≤ p.val*s.val)
  linarith

def admissible (K : ℕ) (k : Fin (K+1) → ℤ) :=
  ∃ p ∈ T K, ∃ q ∈ T K, ∃ r ∈ T K, ∃ u ∈ T K,
    p.val < q.val ∧ r.val < u.val ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧
    p.val*q.val < r.val*u.val ∧
    ((r.val*u.val:ℕ):ℝ) ≤ ((p.val*q.val:ℕ):ℝ) + (Real.log K)^3 ∧
    ∀ i, k i = if i = p ∨ i = q then 1 else if i = r ∨ i = u then -1 else 0

theorem vectors (sm : 2*gap K ≤ K) :
    ∃ E : Finset (Idx K → ℤ), E.card = (U K).card ∧ ∀ k ∈ E, admissible K k := by
  have h (e : ↥(U K)) := (mem_filter.mp e.property).2
  unfold Good at h
  choose b hb lo hi using h
  let k := fun (e : ↥(U K)) (i : Idx K) =>
    if i = e.val.1 ∨ i = e.val.2 then (1:ℤ) else
      if i = (b e).1 ∨ i = (b e).2 then -1 else 0
  have key (e : ↥(U K)) (i : Idx K) : k e i = 1 ↔ i = e.val.1 ∨ i = e.val.2 := by
    unfold k
    split_ifs <;> norm_num <;> tauto
  have qe (e : ↥(U K)) := (mem_filter.mp e.property).1
  have inj : Function.Injective k := by
    intro e f eq
    have a : e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 :=
      (key f _).mp (by rw [←eq]; exact (key e _).mpr (.inl rfl))
    have c : e.val.2 = f.val.1 ∨ e.val.2 = f.val.2 :=
      (key f _).mp (by rw [←eq]; exact (key e _).mpr (.inr rfl))
    have s := (parts (qe e)).2.2
    have t := (parts (qe f)).2.2
    apply Subtype.ext
    rcases a with a|a <;> rcases c with c|c
    · rw [a,c] at s;exact (lt_irrefl _ s).elim
    · exact Prod.ext a c
    · rw [a,c] at s;exact (not_lt_of_ge t.le s).elim
    · rw [a,c] at s;exact (lt_irrefl _ s).elim
  refine ⟨univ.image k,by rw [card_image_of_injective _ inj];simp,?_⟩
  intro v hv
  obtain ⟨e,_,rfl⟩ := mem_image.mp hv
  obtain ⟨hp,hq,pq⟩ := parts (qe e)
  obtain ⟨hr,hu,ru⟩ := parts (hb e)
  have a := lo e
  have c := hi e
  unfold val at a c
  refine ⟨_,hp,_,hq,_,hr,_,hu,pq,ru,?_,?_,?_,?_,a,c,fun _ => rfl⟩
  · exact apart hp sm a c
  · rw [Nat.mul_comm (b e).1.val] at a c
    exact apart hp sm a c
  · rw [Nat.mul_comm e.val.1.val] at a c
    exact apart hq sm a c
  · rw [Nat.mul_comm e.val.1.val,Nat.mul_comm (b e).1.val] at a c
    exact apart hq sm a c

theorem enough (c : ℝ) (cp : 0 < c) (hk : 100 ≤ K) (lp : 0 < Real.log K)
    (lg : 10/c^2 ≤ Real.log K) (sm : 2 * gap K ≤ K)
    (hd : c * (K:ℝ) ≤ ((T K).card:ℝ) * Real.log K) :
    c^2 / 4 * (K:ℝ)^2 ≤ ((U K).card:ℝ) * (Real.log K)^2 := by
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have kp : 0 < (K:ℝ) := by linarith
  have gp : 0 < gap K := by unfold gap;positivity
  have t : ((T K).card:ℝ) ≤ K+1 := by exact_mod_cast
    (show (T K).card ≤ K+1 by simpa [Idx] using card_le_univ (T K))
  have gq : gap K ≤ (K:ℝ)^2 := by nlinarith
  have small : ((T K).card:ℝ) * gap K ≤ (K:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show ((T K).card:ℝ) ≤ 2*K by linarith) gp.le,
      mul_le_mul_of_nonneg_right sm kp.le]
  have t2 : ((T K).card:ℝ) * (T K).card ≤ 2*(Q K).card + ((T K).card:ℝ) := by
    exact_mod_cast countQ K
  have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) lp.le
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < c^2)).mp lg)
    (sq_nonneg (K:ℝ))
  have q := mul_le_mul_of_nonneg_right t2 gp.le
  have b := countBad gp
  apply le_of_mul_le_mul_right _ lp
  unfold gap at small gq q b
  linarith

theorem eventual (c : ℝ) (cp : 0 < c) :
    ∀ᶠ k : ℕ in atTop, 100 ≤ k ∧ 0 < Real.log k ∧ 10/c^2 ≤ Real.log k ∧
      2 * gap k ≤ k := by
  have cast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := Real.tendsto_log_atTop.comp cast
  have l := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop 100, lg.eventually (eventually_gt_atTop 0),
    lg.eventually (eventually_ge_atTop (10/c^2)),cast.eventually l] with k k0 p a b
  refine ⟨k0,p,a,?_⟩
  change 0 < Real.log k at p
  change ‖Real.log k ^ 3‖ ≤ 1/2 * ‖(k:ℝ)‖ at b
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at b
  unfold gap
  linarith
end
end ZICount

theorem Conjectures.TriangleLogSaving.Zi05 : (∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
let pair := fun (k : Fin (K+1) → ℤ) =>
  ∃ p ∈ top, ∃ q ∈ top, ∃ r ∈ top, ∃ u ∈ top,
    p.val < q.val ∧ r.val < u.val ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧
    p.val*q.val < r.val*u.val ∧
    ((r.val*u.val:ℕ):ℝ) ≤ ((p.val*q.val:ℕ):ℝ) + (Real.log K)^3 ∧
    ∀ i, k i = if i = p ∨ i = q then 1 else if i = r ∨ i = u then -1 else 0
∃ E : Finset (Fin (K+1) → ℤ),
  c*(K:ℝ)^2 ≤ (E.card:ℝ)*(Real.log K)^2 ∧
  (∀ k ∈ E, pair k ∧ ∀ a : ℝ, 4 ≤ a → a ≤ 6 →
    (K:ℝ)^2 * ‖1-Complex.exp (Complex.I *
      ((-a*∑ p : Fin (K+1), (k p:ℝ)*Real.log (p.val:ℝ):ℝ):ℂ))‖ ≤
      24*(Real.log K)^3)) := by
  obtain ⟨c,cp,dens⟩ := ZITop.density
  obtain ⟨N,large⟩ := Filter.eventually_atTop.mp ((ZICount.eventual c cp).and dens)
  refine ⟨c^2/4,by positivity, max N 100, le_max_right _ _,?_⟩
  intro K hK top pair
  obtain ⟨⟨hk,lp,lg,sm⟩,hd⟩ := large K ((le_max_left _ _).trans hK)
  obtain ⟨E,eq,yes⟩ := ZICount.vectors sm
  refine ⟨E,?_,fun k mem => ⟨yes k mem,ZIPhase.phase K hk k (yes k mem)⟩⟩
  rw [eq]
  exact ZICount.enough c cp hk lp lg sm hd
