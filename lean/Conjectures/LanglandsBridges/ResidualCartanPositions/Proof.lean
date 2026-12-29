import Conjectures.LanglandsBridges.ResidualCartanPositions.Algebra
import Mathlib.Algebra.Module.End
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 45.12(1), pp. 2579–2582.
   The root signs and indices are those of the frozen statement.
   The nilpotence and D7 test follow Theorems 30.12 (p. 1560)
   and 38.11 (p. 2136). All finite certificates use kernel reduction. -/

/- Extension -/
section
namespace LiuA
open Polynomial
variable {K : Type} [CommRing K] [IsDomain K]
noncomputable def cubic (c : K) : K[X] := X^3 - C c
theorem embed_inj (c : K) : Function.Injective (AdjoinRoot.of (cubic c)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  rw [← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at hx
  have h := natDegree_le_of_dvd hx (C_ne_zero.mpr hn)
  simp [cubic] at h
omit [IsDomain K] in
theorem cube_root (c : K) : AdjoinRoot.root (cubic c) ^ 3 = AdjoinRoot.of (cubic c) c := by
  have h := AdjoinRoot.mk_self (f := cubic c)
  unfold cubic at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h
theorem cube_lift (c : K) (h3 : (3:K) = 0) :
    ∃ w : List (R × AdjoinRoot (cubic c)), (∀ p ∈ w, D p.1 p.1 = 1) ∧
    w.foldl step (0,datum 0) = (0,datum (AdjoinRoot.of (cubic c) c)) := by
  have h := congrArg (AdjoinRoot.of (cubic c)) h3
  rw [map_ofNat,map_zero] at h
  have hh := cube_conjugate (AdjoinRoot.root (cubic c)) h
  rw [cube_root] at hh
  exact ⟨_,hh⟩
end LiuA
end

/- BaseChange -/
section
namespace LiuA
variable {K L : Type} [CommRing K] [CommRing L]
set_option maxHeartbeats 1600000 in
def transfer (f : K →+* L) (v : Space K) : Space L := (fun i => f (v.1 i),fun b => f (v.2 b))
set_option maxHeartbeats 1600000 in
theorem transfer_zero (f : K →+* L) (v : Space K) (hi : Function.Injective f)
    (h : transfer f v = 0) : v = 0 := by
  apply Prod.ext
  · funext i; apply hi; simpa [transfer] using congrFun (congrArg Prod.fst h) i
  funext b; apply hi; simpa [transfer] using congrFun (congrArg Prod.snd h) b
set_option maxHeartbeats 1600000 in
theorem transfer_supp (f : K →+* L) (v : Space K) (hv : Supported v) :
    Supported (transfer f v) := by intro b hb; simp [transfer,hv b hb]
set_option maxHeartbeats 1600000 in
theorem transfer_initial (f : K →+* L) (c : K) :
    transfer f (0,datum c) = (0,datum (f c)) := by
  apply Prod.ext
  · funext i; simp [transfer]
  funext b; simp [transfer,datum,apply_ite f]
set_option maxHeartbeats 1600000 in
theorem transfer_br (f : K →+* L) (v w : Space K) :
    transfer f (bracket v w) = bracket (transfer f v) (transfer f w) := by
  apply Prod.ext
  · funext i
    simp [transfer,bracket,Prod.fst_sum,Finset.sum_apply,der,map_sum]
  funext b
  simp [transfer,bracket,Prod.snd_sum,Finset.sum_apply,der,map_sum,tor,apply_ite f,eps]
set_option maxHeartbeats 1600000 in
theorem transfer_ad (f : K →+* L) (v w : Space K) (n : ℕ) :
    transfer f ((bracket v)^[n] w) = (bracket (transfer f v))^[n] (transfer f w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,transfer_br]
set_option maxHeartbeats 1600000 in
theorem descend (f : K →+* L) (hi : Function.Injective f) (v : Space K)
    (h : Nil27 (transfer f v)) : Nil27 v := by
  intro w hw
  apply transfer_zero f _ hi
  rw [transfer_ad,h _ (transfer_supp f w hw)]
set_option maxHeartbeats 1600000 in
theorem datum_support (c : K) : Supported (0,datum c) := by
  intro b hb
  have hn : ¬ ∃ i : Fin 8, b = -e i := by
    rintro ⟨i,rfl⟩; rw [Dneg,root_e] at hb; contradiction
  have ht : b ≠ θ := by intro h; subst b; exact hb (by decide)
  simp [datum,hn,ht]
set_option maxHeartbeats 1600000 in
theorem nil_cube [IsDomain K] (c : K) (h3 : (3:K) = 0)
    (hn : Nil27 (0,datum (0 : AdjoinRoot (cubic c)))) : Nil27 (0,datum c) := by
  obtain ⟨w,hw,he⟩ := cube_lift c h3
  apply descend _ (embed_inj c)
  rw [transfer_initial,← he]
  apply nil_fold _ (datum_support _) hn _ w hw
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of (cubic c)) h3
end LiuA
end

/- Restricted -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
structure Derives (F : Space K → Space K) : Prop where
  add : ∀ v w, F (v+w) = F v + F w
  smul : ∀ (z : K) v, F (z • v) = z • F v
  supp : ∀ v, Supported v → Supported (F v)
  leib : ∀ v w, Supported v → Supported w → F (bracket v w) = bracket (F v) w + bracket v (F w)

set_option maxHeartbeats 1800000 in
theorem inner_der (x : Space K) (hx : Supported x) : Derives (bracket x) :=
  ⟨br_add_r x,fun z v => br_smul_r z x v,support_br x,fun v w => derivation x v w hx⟩
set_option maxHeartbeats 1800000 in
theorem three_zero (h3 : (3:K) = 0) (x : Space K) : x+x+x = 0 := by
  calc
    _ = ((1:K)+1+1) • x := by rw [add_smul,add_smul,one_smul]
    _ = 0 := by rw [show (1:K)+1+1=3 by ring,h3,zero_smul]
set_option maxHeartbeats 1800000 in
theorem deriv_cube (h3 : (3:K) = 0) {F : Space K → Space K} (d : Derives F) :
    Derives (F^[3]) := by
  change Derives (fun v => F (F (F v)))
  constructor
  · intro v w; simp only [d.add]
  · intro z v; simp only [d.smul]
  · intro v hv; exact d.supp _ (d.supp _ (d.supp _ hv))
  intro v w hv hw
  have hv' := d.supp _ hv
  have hw' := d.supp _ hw
  have hv'' := d.supp _ hv'
  have hw'' := d.supp _ hw'
  simp only [d.leib _ _ hv hw,d.add,d.leib _ _ hv' hw,d.leib _ _ hv hw',d.leib _ _ hv' hw',
    d.leib _ _ hv'' hw,d.leib _ _ hv hw'']
  have h := three_zero h3 (bracket (F (F v)) (F w) + bracket (F v) (F (F w)))
  calc
    _ = (bracket (F (F (F v))) w + bracket v (F (F (F w)))) + 0 := by rw [← h]; abel
    _ = _ := by rw [add_zero]
set_option maxHeartbeats 1800000 in
theorem deriv27 (h3 : (3:K) = 0) (x : Space K) (hx : Supported x) :
    Derives ((bracket x)^[27]) := by
  rw [show 27 = 3*(3*3) by decide,Function.iterate_mul,Function.iterate_mul]
  exact deriv_cube h3 (deriv_cube h3 (deriv_cube h3 (inner_der x hx)))
set_option maxHeartbeats 1800000 in
theorem deriv_sub {F G : Space K → Space K} (d : Derives F) (e : Derives G) :
    Derives (fun v => F v - G v) := by
  constructor
  · intro v w; rw [d.add,e.add]; abel
  · intro z v; rw [d.smul,e.smul,smul_sub]
  · intro v hv b hb; simp [d.supp v hv b hb,e.supp v hv b hb]
  intro v w hv hw
  rw [d.leib v w hv hw,e.leib v w hv hw]
  simp only [sub_eq_add_neg,br_add_l,br_add_r,br_neg_l,br_neg_r]
  abel
end LiuA
end

/- Separate -/
section
namespace LiuA
set_option maxHeartbeats 1600000 in
def dualRoot : Fin 8 → R := ![![30,15,20,10,24,18,12,6],
  ![15,8,10,5,12,9,6,3],
  ![20,10,14,7,16,12,8,4],
  ![10,5,7,4,8,6,4,2],
  ![24,12,16,8,20,15,10,5],
  ![18,9,12,6,15,12,8,4],
  ![12,6,8,4,10,8,6,3],
  ![6,3,4,2,5,4,3,2]]
set_option maxHeartbeats 1600000 in
theorem dual_eval (b : R) (i : Fin 8) : H b (dualRoot i) = b i := by
  fin_cases i <;> simp [dualRoot,H,D] <;> ring
set_option maxHeartbeats 1600000 in
theorem divisible3 (x : R) (h : ∀ i, x i % 3 = 0) (hs : D x x ≤ 4) : x = 0 := by
  let y : R := fun i => x i / 3
  have he : x = (3:ℤ) • y := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,y]
    have hi := h i
    omega
  rw [he,Dsmul_l,Dsmul_r] at hs
  by_cases h0 : y = 0
  · rw [he,h0,smul_zero]
  have hp := dpos y h0
  omega
set_option maxHeartbeats 1600000 in
theorem norm_diff_le (a b : R) (ha : D a a = 1) (hb : D b b = 1) : D (a-b) (a-b) ≤ 4 := by
  have h : 0 ≤ D (a+b) (a+b) := by
    by_cases he : a+b = 0
    · rw [he,zeroD]
    · exact le_trans (by decide : (0:ℤ) ≤ 1) (dpos _ he)
  rw [plus,ha,hb] at h
  rw [diff,ha,hb]; omega
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000 in
theorem mod3_zero (h3 : (3:K) = 0) (n : ℤ) (u : K) (hu : u ≠ 0) (h : (n:K)*u = 0) :
    n % 3 = 0 := by
  have e : ((n % 3:ℤ):K) * u = 0 := by rw [mod3 h3 n,h]
  have ht : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have h2 : (2:K) = -1 := eq_neg_of_add_eq_zero_left (by rw [show (2:K)+1=3 by ring,h3])
  rcases ht with t|t|t
  · exact t
  · rw [t] at e; simp [hu] at e
  · rw [t] at e; simp [h2,hu] at e
set_option maxHeartbeats 1600000 in
theorem separate (h3 : (3:K) = 0) (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (hne : a ≠ b) (u : K) (h : ∀ t, (H a t : K)*u = (H b t : K)*u) : u = 0 := by
  by_contra hu
  apply hne
  apply sub_eq_zero.mp
  refine divisible3 _ ?_ (norm_diff_le _ _ ha hb)
  intro i
  apply mod3_zero h3 _ u hu
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,sub_eq_zero]
  simpa only [dual_eval] using h (dualRoot i)
set_option maxHeartbeats 1600000 in
theorem separate0 (h3 : (3:K) = 0) (a : R) (ha : D a a = 1) (u : K)
    (h : ∀ t, (H a t : K)*u = 0) : u = 0 := by
  have he := h a
  rw [H,ha] at he
  have h2 : (2:K) = -1 := eq_neg_of_add_eq_zero_left (by rw [show (2:K)+1=3 by ring,h3])
  simpa [h2] using he
end LiuA
end

/- Grading -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
def Pure (n : ℤ) (v : Space K) : Prop :=
  (n ≠ 0 → ∀ i, v.1 i = 0) ∧ (∀ b, ht b ≠ n → v.2 b = 0)
set_option maxHeartbeats 1500000 in
theorem pure_cart (a : R) : Pure 0 (cartVec K a) :=
  ⟨fun h => False.elim (h rfl),fun _ _ => rfl⟩
set_option maxHeartbeats 1500000 in
theorem pure_root (a : R) : Pure (ht a) (rootVec K a) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro b hb
  have hn : b ≠ a := fun e => hb (by rw [e])
  simp [rootVec,hn]
set_option maxHeartbeats 1500000 in
theorem pure_datum : Pure (-1) (0,datum (0:K)) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro b hb
  have hn : ¬ ∃ i, b = -e i := by
    rintro ⟨i,rfl⟩
    apply hb
    rw [ht_neg,hte]
  simp [datum,hn]
set_option maxHeartbeats 1500000 in
theorem pure_tor (a : R) (n : ℤ) (v : Space K) (hv : Pure n v) (h : n ≠ 0) :
    tor a v = 0 := by simp [tor,hv.1 h]
set_option maxHeartbeats 1500000 in
theorem pure_br (m n : ℤ) (v w : Space K) (hv : Pure m v) (hw : Pure n w) :
    Pure (m+n) (bracket v w) := by
  constructor
  · intro h i
    simp only [bracket,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases he : ht a = m
    · have hs := hw.2 (-a) (by rw [ht_neg]; omega)
      simp [der,hs]
    · simp [hv.2 a he]
  intro b hb
  simp only [bracket,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
  have hz : tor b v * w.2 b = 0 := by
    by_cases h : m = 0
    · rw [hw.2 b (by omega),mul_zero]
    · rw [pure_tor b m v hv h,zero_mul]
  rw [hz,zero_add]
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : ht a = m
  · have hs := hw.2 (b-a) (by rw [ht_sub]; omega)
    by_cases hg : b = a
    · subst b
      simp [der,zeroD,pure_tor a n w hw (by omega)]
    · simp [der,hs,hg]
  · simp [hv.2 a he]
set_option maxHeartbeats 1500000 in
theorem grade_ad (n : ℕ) (m : ℤ) (v : Space K) (hv : Pure m v) :
    Pure (m-(n:ℤ)) ((bracket (0,datum (0:K)))^[n] v) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',show m-((n.succ:ℕ):ℤ) = -1 + (m-(n:ℤ)) by omega]
    exact pure_br _ _ _ _ pure_datum ih
end LiuA
end

/- InnerGrade -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
theorem cart_action (t : R) (v : Space K) : bracket (cartVec K t) v =
    ((0,fun b => (H b t : K) * v.2 b) : Space K) := by
  have hz : ∑ c ∈ rootSet, (cartVec K t).2 c • der c v = 0 := by simp [cartVec]
  rw [bracket,hz,add_zero]
  simp only [tor_cart]
set_option maxHeartbeats 1400000 in
theorem graded_zero (h3 : (3:K) = 0) (F : Space K → Space K) (d : Derives F)
    (hc : ∀ a, F (cartVec K a) = 0) (n : ℤ) (hn : n ≠ 0)
    (hg : ∀ m v, Pure m v → Pure (m+n) (F v)) (v : Space K) (hv : Supported v) : F v = 0 := by
  refine span_ind (fun x => F x = 0) v hv hc ?_ ?_ ?_
  · intro a ha
    have e (t : R) := d.leib (cartVec K t) (rootVec K a) (support_cart _) (support_root _ ha)
    have h (t : R) : (H a t : K) • F (rootVec K a) =
        ((0,fun b => (H b t : K) * (F (rootVec K a)).2 b) : Space K) := by
      have hh := e t; rw [br_cart_root,d.smul,hc,br_zero_l,zero_add,cart_action] at hh; exact hh
    apply Prod.ext
    · funext i
      apply separate0 h3 a ha
      intro t
      exact congrFun (congrArg Prod.fst (h t)) i
    funext b
    by_cases hb : D b b = 1
    · by_cases he : a = b
      · subst b
        exact (hg _ _ (pure_root a)).2 a (by omega)
      apply separate h3 a b ha hb he
      intro t
      exact congrFun (congrArg Prod.snd (h t)) b
    · exact d.supp _ (support_root a ha) b hb
  · intro x y hx hy; rw [d.add,hx,hy,add_zero]
  · intro z x hx; rw [d.smul,hx,smul_zero]

set_option maxHeartbeats 1400000 in
def beta : R := -![6,3,4,2,5,4,2,1]
set_option maxHeartbeats 1400000 in
theorem beta_root : D beta beta = 1 := by decide
set_option maxHeartbeats 1400000 in
theorem beta_ht : ht beta = -27 := by decide
set_option maxHeartbeats 1400000 in
theorem beta_unique (b : R) (hr : D b b = 1) (hh : ht b = -27) : b = beta := by
  have h := cover27 (-b) (by rw [Dneg,hr]) (by rw [ht_neg,hh]; decide)
  simp [roots27] at h
  exact neg_injective (by rw [h,beta,neg_neg])
set_option maxHeartbeats 1400000 in
theorem beta_pure (v : Space K) (hv : Supported v) (h : Pure (-27) v) :
    v = v.2 beta • rootVec K beta := by
  apply Prod.ext
  · funext i; simp [rootVec,h.1 (by decide)]
  funext b
  by_cases he : b = beta
  · subst b; simp [rootVec]
  by_cases hb : D b b = 1
  · simp [rootVec,he,h.2 b (fun t => he (beta_unique b hb t))]
  · simp [rootVec,he,hv b hb]
end LiuA
end

/- XiNil -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
def T0 := dualRoot 7
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem weight_T0 (v : Space K) (hv : Supported v) (hp : Pure (-27) v) :
    bracket (cartVec K T0) v = -v := by
  have h : H beta T0 = -1 := by decide
  rw [beta_pure v hv hp,br_smul_r,br_cart_root,h,Int.cast_neg,Int.cast_one,neg_smul,one_smul,
    smul_neg]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem deriv_zero {F : Space K → Space K} (d : Derives F) : F 0 = 0 := by
  simpa using d.smul 0 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem inner27 (h3 : (3:K) = 0) (F : Space K → Space K) (d : Derives F)
    (hg : ∀ m v, Pure m v → Pure (m+ -27) (F v)) (v : Space K) (hv : Supported v) :
    F v = bracket (F (cartVec K T0)) v := by
  let U := F (cartVec K T0)
  have hu : Supported U := d.supp _ (support_cart _)
  have hp (t : R) : Pure (-27) (F (cartVec K t)) := by simpa using hg _ _ (pure_cart t)
  have hc (t : R) : F (cartVec K t) - bracket U (cartVec K t) = 0 := by
    have h := d.leib (cartVec K T0) (cartVec K t) (support_cart _) (support_cart _)
    rw [br_cart_cart,deriv_zero d,weight_T0 _ (d.supp _ (support_cart _)) (hp t)] at h
    apply sub_eq_zero.mpr; symm; apply sub_eq_zero.mp; rw [sub_eq_add_neg]; exact h.symm
  have gs (m : ℤ) (x : Space K) (hx : Pure m x) : Pure (m+ -27) (F x - bracket U x) := by
    have h₁ := hg _ _ hx
    have h₂ : Pure (m+ -27) (bracket U x) := by
      rw [add_comm]; exact pure_br _ _ _ _ (hp T0) hx
    exact ⟨fun h i => by simp [h₁.1 h i,h₂.1 h i],fun b hb => by simp [h₁.2 b hb,h₂.2 b hb]⟩
  change F v = bracket U v
  apply sub_eq_zero.mp
  exact graded_zero h3 (fun x => F x - bracket U x) (deriv_sub d (inner_der U hu)) hc (-27) (by decide) gs v hv
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem beta_detect (u : K) (h : bracket (u • rootVec K beta) (0,datum (0:K)) = 0) : u = 0 := by
  rw [br_smul_l,bracket_root beta beta_root] at h
  have eqn := congrFun (congrArg Prod.snd h) (beta-e 6)
  have h1 : D (beta-e 6) (beta-e 6) = 1 := by decide
  have h2 : beta-e 6 ≠ beta := by decide
  have h3 : beta-e 6-beta = -e 6 := by abel
  have h4 : D (-e 6) (-e 6) = 1 := by decide
  simp [der,h1,h2,h3,h4,datum] at eqn
  unfold eps at eqn
  split at eqn <;> simpa using eqn
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem self_zero (h3 : (3:K) = 0) (v : Space K) (hv : Supported v) : bracket v v = 0 := by
  have h := three_zero h3 (bracket v v)
  have ht : bracket v v + bracket v v = 0 := by
    exact eq_neg_iff_add_eq_zero.mp (br_skew v v hv hv)
  rwa [ht,zero_add] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem nil_xi (h3 : (3:K) = 0) : Nil27 (0,datum (0:K)) := by
  let ξ : Space K := (0,datum 0)
  let F := (bracket ξ)^[27]
  have hs : Supported ξ := datum_support _
  have d : Derives F := deriv27 h3 _ hs
  have hg (m : ℤ) (v : Space K) (hv : Pure m v) : Pure (m+ -27) (F v) := by
    have h := grade_ad 27 m v hv
    rw [show m-((27:ℕ):ℤ) = m + -27 by omega] at h
    exact h
  have he : F ξ = 0 := by
    have ht (n : ℕ) : (bracket ξ)^[n] 0 = 0 :=
      Function.iterate_fixed (br_zero_r ξ) n
    change (bracket ξ)^[26+1] ξ = 0
    rw [Function.iterate_succ_apply,self_zero h3 ξ hs,ht]
  have hu := beta_pure _ (d.supp _ (support_cart T0))
    (show Pure (-27) (F (cartVec K T0)) by exact hg 0 _ (pure_cart T0))
  rw [inner27 h3 F d hg ξ hs,hu] at he
  have ht := beta_detect _ he
  intro w hw
  change F w = 0
  rw [inner27 h3 F d hg w hw,hu,ht,zero_smul,br_zero_l]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem nil_initial [IsDomain K] (c : K) (h3 : (3:K) = 0) : Nil27 (0,datum c) := by
  apply nil_cube c h3
  apply nil_xi
  simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of (cubic c)) h3
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem nil_any {k : Type} [Field k] [CharP k 3] (c : PowerSeries k)
    (w : List (R × PowerSeries k)) (hw : ∀ p ∈ w, D p.1 p.1 = 1) :
    Nil27 (w.foldl step (0,datum c)) :=
  nil_fold _ (datum_support c) (nil_initial c charThree) charThree _ hw
end LiuA
end

/- Natural -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
theorem supp_add {v w : Space K} (hv : Supported v) (hw : Supported w) : Supported (v+w) :=
  fun b hb => by simp [hv b hb,hw b hb]
set_option maxHeartbeats 1500000 in
theorem supp_smul (z : K) {v : Space K} (hv : Supported v) : Supported (z • v) :=
  fun b hb => by simp [hv b hb]
set_option maxHeartbeats 1500000 in
theorem supp_sub {v w : Space K} (hv : Supported v) (hw : Supported w) : Supported (v-w) :=
  fun b hb => by simp [hv b hb,hw b hb]
set_option maxHeartbeats 1500000 in
theorem br_sub_l (v w x : Space K) : bracket (v-w) x = bracket v x - bracket w x := by
  rw [sub_eq_add_neg,br_add_l,br_neg_l,sub_eq_add_neg]
set_option maxHeartbeats 1500000 in
theorem br_sub_r (v w x : Space K) : bracket v (w-x) = bracket v w - bracket v x := by
  rw [sub_eq_add_neg,br_add_r,br_neg_r,sub_eq_add_neg]
set_option maxHeartbeats 1500000 in
structure Morph (F : Space K → Space K) : Prop where
  supp : ∀ v, Supported v → Supported (F v)
  add : ∀ v w, Supported v → Supported w → F (v+w) = F v + F w
  smul : ∀ (z : K) v, Supported v → F (z • v) = z • F v
  br : ∀ v w, Supported v → Supported w → F (bracket v w) = bracket (F v) (F w)
set_option maxHeartbeats 1500000 in
theorem morph_step (h3 : (3:K) = 0) (a : R) (ha : D a a = 1) (z : K) :
    Morph (fun v => step v (a,z)) := by
  constructor
  · exact fun _ _ => supported_step _ _
  · intro v w hv hw
    have hq : quadratic a (v+w) = quadratic a v + quadratic a w := by
      simp [quadratic,add_smul]
    rw [step_exp a ha _ (supp_add hv hw),step_exp a ha _ hv,step_exp a ha _ hw,der_add,hq,
      smul_add z,smul_add (z^2)]
    abel
  · intro c v hv
    have hq : quadratic a (c • v) = c • quadratic a v := by simp [quadratic,mul_smul]
    rw [step_exp a ha _ (supp_smul c hv),step_exp a ha _ hv,der_smul,hq,smul_comm z c,smul_comm (z^2) c,
      smul_add c,smul_add c]
  · exact fun v w hv hw => step_br a ha v w hv hw z h3
set_option maxHeartbeats 1500000 in
theorem Morph.comp {F G : Space K → Space K} (h : Morph F) (g : Morph G) :
    Morph (fun v => F (G v)) where
  supp v hv := h.supp _ (g.supp _ hv)
  add v w hv hw := by rw [g.add _ _ hv hw,h.add _ _ (g.supp _ hv) (g.supp _ hw)]
  smul c v hv := by rw [g.smul c _ hv,h.smul c _ (g.supp _ hv)]
  br v w hv hw := by rw [g.br _ _ hv hw,h.br _ _ (g.supp _ hv) (g.supp _ hw)]
set_option maxHeartbeats 1500000 in
def expAct (x v : Space K) := v + bracket x v - bracket x (bracket x v)
set_option maxHeartbeats 1500000 in
theorem Morph.exp {F : Space K → Space K} (h : Morph F) (x v : Space K)
    (hx : Supported x) (hv : Supported v) : F (expAct x v) = expAct (F x) (F v) := by
  have hb := support_br x v hv
  have hc := support_br x _ hb
  rw [expAct,sub_eq_add_neg,← neg_one_smul K (bracket x (bracket x v)),
    h.add _ _ (supp_add hv hb) (supp_smul _ hc),h.add _ _ hv hb,h.smul _ _ hc,
    h.br x _ hx hb,h.br x v hx hv,neg_one_smul,expAct,sub_eq_add_neg]
set_option maxHeartbeats 1500000 in
theorem step_as_exp (h3 : (3:K) = 0) (a : R) (ha : D a a = 1) (z : K)
    (v : Space K) (hv : Supported v) :
    step v (a,z) = expAct (z • rootVec K a) v := by
  have h2 : (2:K) = -1 := eq_neg_of_add_eq_zero_left (by rw [show (2:K)+1=3 by ring,h3])
  rw [step_exp a ha _ hv,expAct,br_smul_l,br_smul_l,br_smul_r,bracket_root a ha,bracket_root a ha,
    der_sq a ha,h2,neg_one_smul,smul_neg,smul_neg,sub_neg_eq_add,smul_smul z z,pow_two]
set_option maxHeartbeats 1500000 in
theorem Morph.transport {F : Space K → Space K} (h : Morph F) (h3 : (3:K) = 0)
    (a b : R) (ha : D a a = 1) (hb : D b b = 1) (s : K)
    (he : F (rootVec K a) = s • rootVec K b) (z : K) (v : Space K) (hv : Supported v) :
    F (step v (a,z)) = step (F v) (b,z*s) := by
  rw [step_as_exp h3 a ha z v hv,h.exp _ _ (supp_smul _ (support_root a ha)) hv,
    h.smul _ _ (support_root _ ha),he,smul_smul,step_as_exp h3 b hb _ _ (h.supp _ hv)]
end LiuA
end

/- Swap -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
theorem root_fixed (a b : R) (ha : D a a = 1) (hb : D b b = 1) (hop : b ≠ -a)
    (hr : D (a+b) (a+b) ≠ 1) (z : K) (h3 : (3:K) = 0) :
    step (rootVec K b) (a,z) = rootVec K b := by
  rw [step_as_exp h3 a ha _ _ (support_root b hb),expAct,br_smul_l,bracket_rr a b ha hb]
  simp [hop,hr,br_zero_r]
set_option maxHeartbeats 1800000 in
theorem exp_commuting (h3 : (3:K) = 0) (x y v : Space K) (hx : Supported x)
    (hy : Supported y) (hv : Supported v) (he : bracket x y = 0)
    (hxx : bracket y (bracket x (bracket x v)) = 0)
    (hyy : bracket x (bracket y (bracket y v)) = 0) :
    expAct (x+y) v = expAct y (expAct x v) := by
  have hc (w : Space K) (hw : Supported w) :
      bracket x (bracket y w) = bracket y (bracket x w) := by
    rw [derivation x _ _ hx hy hw,he,br_zero_l,zero_add]
  have hz : bracket y (bracket y (bracket x v)) = 0 := by
    rw [← hc _ hv,← hc _ (support_br _ _ hv),hyy]
  have h3' := three_zero h3 (bracket y (bracket x v))
  have h2 : bracket y (bracket x v) + bracket y (bracket x v) = -bracket y (bracket x v) :=
    eq_neg_of_add_eq_zero_left h3'
  simp only [expAct,br_add_l,br_add_r,br_sub_r,hxx,hz,br_zero_r,hc _ hv]
  calc
    _ = v + bracket x v - bracket x (bracket x v) + bracket y v -
      (bracket y (bracket x v) + bracket y (bracket x v)) - bracket y (bracket y v) := by abel
    _ = _ := by rw [h2]; abel
set_option maxHeartbeats 1800000 in
theorem split_step (h3 : (3:K) = 0) (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (he : bracket (rootVec K a) (rootVec K b) = 0) (z u : K) (v : Space K) (hv : Supported v) :
    expAct (z • rootVec K a + u • rootVec K b) v = step (step v (a,z)) (b,u) := by
  rw [step_as_exp h3 b hb _ _ (supported_step _ _),step_as_exp h3 a ha _ _ hv]
  apply exp_commuting h3 _ _ _ (supp_smul _ (support_root _ ha)) (supp_smul _ (support_root _ hb)) hv
  · rw [br_smul_l,br_smul_r,he,smul_zero,smul_zero]
  · have hh := rr_skew (K:=K) b a hb ha
    rw [he,neg_zero] at hh
    simp only [br_smul_l,br_smul_r,bracket_root a ha,der_sq a ha,quadratic,hh,smul_zero]
  · simp only [br_smul_l,br_smul_r,bracket_root b hb,der_sq b hb,quadratic,he,smul_zero]
set_option maxHeartbeats 1800000 in
theorem swap_simple (h3 : (3:K) = 0) (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (hop : b ≠ -a) (z u : K) (v : Space K) (hv : Supported v) :
    step (step v (b,u)) (a,z) =
      if D (a+b) (a+b) = 1 then
        step (step (step v (a,z)) (b,u)) (a+b,u*(z*eps K a b))
      else step (step v (a,z)) (b,u) := by
  have h := morph_step h3 a ha z
  by_cases hr : D (a+b) (a+b) = 1
  · have hpair : H a b = -1 := by rw [plus,ha,hb] at hr; omega
    have hzero : bracket (rootVec K b) (rootVec K (a+b)) = 0 := by
      have hne : a+b ≠ -b := by
        intro e
        have g : H b (a+b) = 1 := by rw [Hsum,Hsymm b a,hpair,H,hb]; omega
        rw [e,Hneg,H,hb] at g; omega
      have hn : D (b+(a+b)) (b+(a+b)) ≠ 1 := by
        rw [plus,hb,hr,Hsum,Hsymm b a,hpair,H,hb]; omega
      simp [bracket_rr _ _ hb hr,hne,hn]
    have hroot : step (rootVec K b) (a,z) =
        rootVec K b + (z*eps K a b) • rootVec K (a+b) := by
      rw [step_exp a ha _ (support_root b hb),der_root _ _ ha hb,ite_eq_right hop,ite_eq_left hr,
        smul_smul,quadratic]
      simp [rootVec,Ne.symm hop]
    rw [ite_eq_left hr,step_as_exp h3 b hb u _ hv]
    have hh := h.exp _ _ (supp_smul u (support_root b hb)) hv
    rw [h.smul _ _ (support_root b hb)] at hh
    rw [hh,hroot,smul_add,smul_smul,split_step h3 b _ hb hr hzero _ _ _ (supported_step _ _)]
  · rw [ite_eq_right hr]
    have hh := h.transport h3 b b hb hb 1 (by rw [one_smul]; exact root_fixed a b ha hb hop hr z h3) u v hv
    simpa only [mul_one] using hh
end LiuA
end

/- WeylCoord -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000 in
theorem shift_root (a b : R) (hb : D b b = 1) (hr : D (b-a) (b-a) = 1) (v : Space K) :
    (step v (a,1)).2 b = v.2 b + eps K a (b-a)*v.2 (b-a) := by
  have hn : b ≠ a := by intro h; rw [h,sub_self,zeroD] at hr; omega
  simp [step,hb,hn,hr,eps]
set_option maxHeartbeats 1600000 in
theorem pair_action (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (hr : D (b-a) (b-a) = 1) (v : Space K) :
    (weyl a v).2 b = eps K a (b-a)*v.2 (b-a) ∧
    (weyl a v).2 (b-a) = -(eps K a (b-a))*v.2 b := by
  have hna : D (-a) (-a) = 1 := by rw [Dneg,ha]
  have he : b-a- -a = b := by simp
  have ht : D (b-a- -a) (b-a- -a) = 1 := by rw [he,hb]
  have h1 := prior (-a) (b-a) hna hr ht (step v (a,1)) 1
  rw [he,shift_root a b hb hr] at h1
  have h2 := shift_root (-a) (b-a) hr ht (step v (a,1))
  rw [he,eps_flip a b ha,prior a b ha hb hr,shift_root a b hb hr] at h2
  rw [weyl,shift_root a b hb hr,prior a b ha hb hr,h1,h2]
  unfold eps; split <;> constructor <;> ring
set_option maxHeartbeats 1600000 in
theorem stable (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (h : H a b = 0) (v : Space K) :
    (step v (a,1)).2 b = v.2 b := by
  have hn : b ≠ a := by intro he; rw [he,H,ha] at h; omega
  have hp : D (b-a) (b-a) ≠ 1 := by rw [diff,ha,hb,Hsymm,h]; omega
  simp [step,hb,hn,hp]
set_option maxHeartbeats 1600000 in
theorem weyl_zero (a b : R) (ha : D a a = 1) (hb : D b b = 1) (v : Space K) :
    (weyl a v).2 b = 0 ↔ v.2 (reflR a b) = 0 := by
  by_cases he : b = a
  · subst b; rw [weyl_pos a ha,refl_self a ha]
  by_cases hn : b = -a
  · subst b; rw [weyl_neg a ha,refl_neg,refl_self a ha,neg_neg]
  have h := pair_range b a hb ha he hn
  rw [Hsymm b a] at h
  have ht : H a b = 0 ∨ H a b = 1 ∨ H a b = -1 := by omega
  rcases ht with ht|ht|ht
  · have ht' : H (-a) b = 0 := by rw [Hsymm,Hneg,Hsymm,ht,neg_zero]
    rw [weyl,stable a b ha hb ht,stable (-a) b (by rw [Dneg,ha]) hb ht',stable a b ha hb ht]
    simp [reflR,ht]
  · have hr : D (b-a) (b-a) = 1 := by rw [diff,hb,ha,Hsymm,ht]; omega
    rw [(pair_action a b ha hb hr v).1,reflR,ht,one_smul]
    unfold eps; split <;> simp
  · have hr : D (b+a) (b+a) = 1 := by rw [plus,hb,ha,Hsymm,ht]; omega
    have hp := (pair_action a (b+a) ha hr (by simpa) v).2
    rw [add_sub_cancel_right] at hp
    rw [hp,reflR,ht,neg_smul,one_smul,sub_neg_eq_add]
    unfold eps; split <;> simp
end LiuA
end

/- Reduction -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
def red (v : Space (PowerSeries k)) : Space k :=
  (fun i => constantCoeff (v.1 i),fun b => constantCoeff (v.2 b))
set_option maxHeartbeats 1600000 in
def redp (p : R × PowerSeries k) := (p.1,constantCoeff p.2)
set_option maxHeartbeats 1600000 in
theorem red_step (v : Space (PowerSeries k)) (p : R × PowerSeries k) :
    red (step v p) = step (red v) (redp p) := by
  apply Prod.ext
  · funext i; simp [red,redp,step]
  funext b
  simp [red,redp,step,map_sum,apply_ite (constantCoeff (R := k))]
set_option maxHeartbeats 1600000 in
theorem red_fold (v : Space (PowerSeries k)) (w : List (R × PowerSeries k)) :
    red (w.foldl step v) = (w.map redp).foldl step (red v) := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih,red_step]
set_option maxHeartbeats 1600000 in
theorem red_initial (c : PowerSeries k) (hc : c.order = 1) :
    red (0,datum c) = (0,datum (0 : k)) := by
  have hv := const_init c hc
  apply Prod.ext
  · funext i; exact hv.1 i
  funext b
  change constantCoeff (datum c b) = datum (0 : k) b
  rw [show constantCoeff (datum c b) = xi k b from hv.2 b]
  simp [xi,datum]
set_option maxHeartbeats 1600000 in
def Par (κ : Fin 8 → ℕ) (v : Space k) := ∀ b, D b b = 1 → 0 < wtZ κ b → v.2 b = 0
set_option maxHeartbeats 1600000 in
theorem fits_par (κ : Fin 8 → ℕ) (v : Space (PowerSeries k)) (hf : Fits κ v) :
    Par κ (red v) := by
  intro b hb hh
  change constantCoeff (v.2 b) = 0
  rw [← coeff_zero_eq_constantCoeff_apply]
  apply X_pow_dvd_iff.mp (hf b hb)
  change 0 < (wtZ κ b).toNat
  omega
set_option maxHeartbeats 1600000 in
theorem par_fold (κ : Fin 8 → ℕ) (c : PowerSeries k) (hc : c.order = 1)
    (w : List (R × PowerSeries k)) (hf : Fits κ (w.foldl step (0,datum c))) :
    Par κ ((w.map redp).foldl step (0,datum (0 : k))) := by
  have hp := fits_par κ _ hf
  rwa [red_fold,red_initial c hc] at hp
end LiuA
end

/- WeylWord -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1000000 in
def move (w : List (Fin 8)) (b : R) : R := w.foldl (fun x i => reflR (e i) x) b
set_option maxHeartbeats 1000000 in
def moveV (w : List (Fin 8)) (v : Space K) : Space K := w.foldl (fun x i => weyl (e i) x) v
set_option maxHeartbeats 1000000 in
theorem move_cons (w : List (Fin 8)) (b : R) (i : Fin 8) :
    move (i::w) b = move w (reflR (e i) b) := rfl
set_option maxHeartbeats 1000000 in
theorem move_append (u w : List (Fin 8)) (b : R) :
    move (u++w) b = move w (move u b) := List.foldl_append
set_option maxHeartbeats 1000000 in
theorem move_norm (w : List (Fin 8)) (b : R) : D (move w b) (move w b) = D b b := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => rw [move_cons,ih,refl_norm _ _ (root_e i)]
set_option maxHeartbeats 1000000 in
theorem move_neg (w : List (Fin 8)) (b : R) : move w (-b) = -move w b := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => rw [move_cons,refl_neg,ih,move_cons]
set_option maxHeartbeats 1000000 in
theorem move_zero (w : List (Fin 8)) (b : R) (hb : D b b = 1) (v : Space K) :
    (moveV w v).2 (move w b) = 0 ↔ v.2 b = 0 := by
  induction w generalizing v b with
  | nil => rfl
  | cons i w ih =>
    have hr : D (reflR (e i) b) (reflR (e i) b) = 1 := by rw [refl_norm _ _ (root_e i),hb]
    change (moveV w (weyl (e i) v)).2 (move w (reflR (e i) b)) = 0 ↔ _
    rw [ih _ hr,weyl_zero _ _ (root_e i) hr,invol _ _ (root_e i)]
set_option maxHeartbeats 1000000 in
theorem dominant {k : Type} [Field k] (κ : Fin 8 → ℕ) (w : List (Fin 8)) (v : Space k)
    (hv : Negative v) (hp : Par κ (moveV w v)) (i : Fin 8) :
    0 ≤ wtZ κ (move w (e i)) := by
  by_contra! h
  have hr : D (-e i) (-e i) = 1 := by rw [Dneg,root_e]
  have hz := hp (move w (-e i)) (by rw [move_norm,hr]) (by
    rw [move_neg]
    simpa [wtZ,neg_mul] using h)
  rw [move_zero w _ hr,hv.2.2] at hz
  exact one_ne_zero hz
end LiuA
end

/- Lift -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
theorem weyl_unit (a b : R) (ha : D a a = 1) (hb : D b b = 1) (v : Space K) :
    ∃ u : Kˣ, (weyl a v).2 b = (u:K) * v.2 (reflR a b) := by
  by_cases he : b = a
  · subst b; rw [weyl_pos a ha,refl_self a ha]; exact ⟨1, by simp⟩
  by_cases hn : b = -a
  · subst b; rw [weyl_neg a ha,refl_neg,refl_self a ha,neg_neg]; exact ⟨1, by simp⟩
  have h := pair_range b a hb ha he hn
  rw [Hsymm b a] at h
  have ht : H a b = 0 ∨ H a b = 1 ∨ H a b = -1 := by omega
  rcases ht with ht|ht|ht
  · have ht' : H (-a) b = 0 := by rw [Hsymm,Hneg,Hsymm,ht,neg_zero]
    rw [weyl,stable a b ha hb ht,stable (-a) b (by rw [Dneg,ha]) hb ht',stable a b ha hb ht]
    exact ⟨1,by simp [reflR,ht]⟩
  · have hr : D (b-a) (b-a) = 1 := by rw [diff,hb,ha,Hsymm,ht]; omega
    rw [(pair_action a b ha hb hr v).1,reflR,ht,one_smul]
    unfold eps; split
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  · have hr : D (b+a) (b+a) = 1 := by rw [plus,hb,ha,Hsymm,ht]; omega
    have hp := (pair_action a (b+a) ha hr (by simpa) v).2
    rw [add_sub_cancel_right] at hp
    rw [hp,reflR,ht,neg_smul,one_smul,sub_neg_eq_add]
    unfold eps; split
    · exact ⟨-1,by simp⟩
    · exact ⟨1,by simp⟩
set_option maxHeartbeats 1800000 in
theorem weyl_morph (h3 : (3:K) = 0) (a : R) (ha : D a a = 1) :
    Morph (weyl (K:=K) a) :=
  (morph_step h3 a ha 1).comp ((morph_step h3 (-a) (by rw [Dneg,ha]) 1).comp (morph_step h3 a ha 1))
set_option maxHeartbeats 1800000 in
theorem weyl_image (a b : R) (ha : D a a = 1) (hb : D b b = 1) :
    ∃ u : Kˣ, weyl a (rootVec K b) = (u:K) • rootVec K (reflR a b) := by
  have hr := refl_norm a b ha
  rw [hb] at hr
  obtain ⟨u,hu⟩ := weyl_unit a _ ha hr (rootVec K b)
  rw [invol _ _ ha] at hu
  refine ⟨u,?_⟩
  apply Prod.ext
  · funext i
    rw [weyl_cart _ ha]
    simp [rootVec,tor]
  funext c
  by_cases he : c = reflR a b
  · subst c; simpa [rootVec] using hu
  have hz : (weyl a (rootVec K b)).2 c = 0 := by
    by_cases hc : D c c = 1
    · rw [weyl_zero _ _ ha hc]
      have hn : reflR a c ≠ b := by intro h; apply he; rw [← h,invol _ _ ha]
      simp [rootVec,hn]
    · exact supported_step _ _ _ hc
  rw [hz]; simp [rootVec,he]
set_option maxHeartbeats 1800000 in
structure Lift (F : Space K → Space K) (w : List (Fin 8)) : Prop where
  supp : ∀ v, Supported v → Supported (F v)
  coord : ∀ b, D b b = 1 → ∀ v, ∃ u : Kˣ, (F v).2 (move w b) = (u:K) * v.2 b
  transport : ∀ a, D a a = 1 → ∃ s : Kˣ, ∀ z v, Supported v →
    F (step v (a,z)) = step (F v) (move w a,z*(s:K))
set_option maxHeartbeats 1800000 in
theorem lift_id : Lift (K:=K) id [] where
  supp v h := h
  coord b _ v := ⟨1,by simp [move]⟩
  transport a _ := ⟨1,by intros; simp [move]⟩
set_option maxHeartbeats 1800000 in
theorem Lift.comp {F G : Space K → Space K} {u w : List (Fin 8)} (f : Lift F u) (g : Lift G w) :
    Lift (G ∘ F) (u++w) where
  supp v hv := g.supp _ (f.supp _ hv)
  coord b hb v := by
    obtain ⟨x,hx⟩ := f.coord b hb v
    obtain ⟨y,hy⟩ := g.coord (move u b) (by rw [move_norm,hb]) (F v)
    exact ⟨y*x,by rw [move_append,Function.comp_apply,hy,hx,Units.val_mul,mul_assoc]⟩
  transport a ha := by
    obtain ⟨s,hs⟩ := f.transport a ha
    obtain ⟨t,ht⟩ := g.transport (move u a) (by rw [move_norm,ha])
    refine ⟨s*t,fun z v hv => ?_⟩
    rw [move_append,Function.comp_apply,hs z v hv,ht _ _ (f.supp _ hv),Function.comp_apply,Units.val_mul,mul_assoc]
set_option maxHeartbeats 1800000 in
theorem lift_weyl (h3 : (3:K) = 0) (i : Fin 8) (a : R) (ha : D a a = 1)
    (he : ∀ b, reflR a b = reflR (e i) b) : Lift (weyl (K:=K) a) [i] where
  supp v hv := (weyl_morph h3 a ha).supp v hv
  coord b hb v := by
    obtain ⟨u,hu⟩ := weyl_unit a (reflR a b) ha (by rw [refl_norm _ _ ha,hb]) v
    rw [invol _ _ ha,he] at hu
    exact ⟨u,hu⟩
  transport b hb := by
    obtain ⟨u,hu⟩ := weyl_image (K:=K) a b ha hb
    rw [he] at hu
    exact ⟨u,fun z v hv => (weyl_morph h3 a ha).transport h3 b _ hb
      (by rw [refl_norm _ _ (root_e i),hb]) _ hu z v hv⟩
end LiuA
end

/- Scale -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
def scale (i : Fin 8) (u : Kˣ) (v : Space K) : Space K :=
  (v.1,fun b => (↑(u ^ b i) : K) * v.2 b)
set_option maxHeartbeats 1400000 in
theorem scale_inv (i : Fin 8) (u : Kˣ) (v : Space K) :
    scale i u (scale i u⁻¹ v) = v := by
  apply Prod.ext
  · rfl
  funext b
  simp only [scale,inv_zpow,← mul_assoc,Units.mul_inv,one_mul]
set_option maxHeartbeats 1400000 in
theorem scale_step (i : Fin 8) (u : Kˣ) (a : R) (v : Space K) (z : K) :
    scale i u (step v (a,z)) = step (scale i u v) (a,z*↑(u ^ a i)) := by
  have he : (↑(u ^ a i) : K) * ↑(u ^ (-a) i) = 1 := by simp [zpow_neg]
  have ho (b : R) : (↑(u ^ a i) : K) * ↑(u ^ (b-a) i) = ↑(u ^ b i) := by
    rw [← Units.val_mul,← zpow_add,Pi.sub_apply,show a i + (b i-a i) = b i by omega]
  apply Prod.ext
  · funext j
    simp only [scale,step]
    rw [mul_assoc z _ (_ * _),← mul_assoc (↑(u ^ a i) : K),he,one_mul]
  funext b
  by_cases hb : D b b = 1
  · simp only [scale,step,hb,ite_true,mul_add]
    congr 1
    · by_cases h : b=a
      · subst b
        simp only [ite_true,mul_sub,mul_pow,pow_two (↑(u ^ a i) : K)]
        have hq := congrArg (fun r : K => z^2 * (↑(u ^ a i) : K) * r * v.2 (-a)) he
        linear_combination -hq
      · simp [h]
    · split_ifs
      all_goals first | rw [← ho b]; ring | ring
  · simp [scale,step,hb]
set_option maxHeartbeats 1400000 in
theorem lift_scale (i : Fin 8) (u : Kˣ) : Lift (scale i u) [] where
  supp v h b hb := by simp [scale,h b hb]
  coord b _ v := ⟨u ^ b i,rfl⟩
  transport a _ := ⟨u ^ a i,fun z v _ => scale_step i u a v z⟩
end LiuA
end

/- RankOne -/
section
namespace LiuA
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
def rep (a : R) (u : Kˣ) (v : Space K) :=
  step (step (step v (a,↑u)) (-a,↑u⁻¹)) (a,↑u)
set_option maxHeartbeats 1400000 in
theorem scale_weyl (i : Fin 8) (a : R) (u : Kˣ) :
    scale i u ∘ weyl a ∘ scale i u⁻¹ = rep a (u ^ a i) := by
  funext v
  simp only [Function.comp_apply,weyl,scale_step,scale_inv,one_mul,Pi.neg_apply,zpow_neg,rep]
set_option maxHeartbeats 1400000 in
theorem refl_negaxis (a b : R) : reflR (-a) b = reflR a b := by
  rw [reflR,Hsymm,Hneg,Hsymm,neg_smul,smul_neg,neg_neg,reflR]
set_option maxHeartbeats 1400000 in
theorem lift_rep (h3 : (3:K) = 0) (i : Fin 8) (u : Kˣ) : Lift (rep (e i) u) [i] := by
  have h := (lift_scale i u⁻¹).comp ((lift_weyl h3 i (e i) (root_e i) (fun _ => rfl)).comp (lift_scale i u))
  rw [show (scale i u ∘ weyl (e i)) ∘ scale i u⁻¹ = rep (e i) (u ^ e i i) from scale_weyl _ _ _] at h
  simpa only [e,ite_true,zpow_one,List.nil_append,List.append_nil] using h
set_option maxHeartbeats 1400000 in
theorem lift_rep_neg (h3 : (3:K) = 0) (i : Fin 8) (u : Kˣ) : Lift (rep (-e i) u) [i] := by
  have h := (lift_scale i u⁻¹⁻¹).comp ((lift_weyl h3 i (-e i) (by rw [Dneg,root_e])
    (refl_negaxis _)).comp (lift_scale i u⁻¹))
  rw [show (scale i u⁻¹ ∘ weyl (-e i)) ∘ scale i u⁻¹⁻¹ = rep (-e i) (u⁻¹ ^ (-e i) i) from
    scale_weyl _ _ _] at h
  simpa only [e,ite_true,Pi.neg_apply,zpow_neg,zpow_one,inv_inv,List.nil_append,List.append_nil] using h
set_option maxHeartbeats 1400000 in
theorem factor_root (a : R) (ha : D a a = 1) (u : Kˣ) (v : Space K) (hv : Supported v) :
    step v (a,↑u) = step (rep (-a) u⁻¹ (step v (-a,-(↑u⁻¹:K)))) (-a,-(↑u⁻¹:K)) := by
  have hn : D (-a) (-a) = 1 := by rw [Dneg,ha]
  rw [rep,inv_inv,neg_neg,step_add _ hn v,neg_add_cancel,step_zero v hv,undo _ (supported_step _ _) _ hn]
set_option maxHeartbeats 1400000 in
theorem move_back (w : List (Fin 8)) (a : R) : move w (move w.reverse a) = a := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,move_append,move_cons]
    change move w (reflR (e i) (reflR (e i) (move w.reverse a))) = _
    rw [invol _ _ (root_e i),ih]
set_option maxHeartbeats 1400000 in
theorem Lift.pull {F : Space K → Space K} {w : List (Fin 8)} (f : Lift F w)
    (b : R) (hb : D b b = 1) (z : K) :
    ∃ y : K, ∀ v, Supported v → step (F v) (b,z) = F (step v (move w.reverse b,y)) := by
  obtain ⟨s,hs⟩ := f.transport (move w.reverse b) (by rw [move_norm,hb])
  refine ⟨z*↑s⁻¹,fun v hv => ?_⟩
  rw [hs _ _ hv,move_back,mul_assoc,Units.inv_mul,mul_one]
end LiuA
end

/- Paths -/
section
namespace LiuA
set_option maxHeartbeats 1400000 in
abbrev SeqV (K : Type) := ℕ → Space K
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
def Good (v : SeqV K) := ∀ n, Supported (v n)
set_option maxHeartbeats 1400000 in
def actS (v : SeqV K) (a : R) (z : K) : SeqV K := fun n => step (v n) (a,z)
set_option maxHeartbeats 1400000 in
theorem good_act (v : SeqV K) (a : R) (z : K) : Good (actS v a z) :=
  fun _ => supported_step _ _
set_option maxHeartbeats 1400000 in
theorem good_lift {F : Space K → Space K} {w : List (Fin 8)} (f : Lift F w)
    {v : SeqV K} (hv : Good v) : Good (F ∘ v) := fun n => f.supp _ (hv n)
set_option maxHeartbeats 1400000 in
inductive Path (P : R → Prop) (x : SeqV K) : SeqV K → Prop
| start : Path P x x
| more {v : SeqV K} (h : Path P x v) (a : R) (z : K) (ha : D a a = 1) (hh : ht a < 0)
    (hp : P a) : Path P x (actS v a z)
set_option maxHeartbeats 1400000 in
abbrev NegPath (x y : SeqV K) := Path (fun _ => True) x y
set_option maxHeartbeats 1400000 in
abbrev Away (i : Fin 8) (x y : SeqV K) := Path (fun a => a ≠ -e i) x y
variable {x v y : SeqV K} {P : R → Prop}
set_option maxHeartbeats 1400000 in
theorem Path.good (h : Path P x v) (hx : Good x) : Good v := by
  induction h with
  | start => exact hx
  | more => exact good_act _ _ _
set_option maxHeartbeats 1400000 in
theorem Path.trans (h : Path P x v) (g : Path P v y) : Path P x y := by
  induction g with
  | start => exact h
  | more _ a z ha hh hp ih => exact ih.more a z ha hh hp
set_option maxHeartbeats 1400000 in
theorem root_neg_i (i : Fin 8) : D (-e i) (-e i) = 1 := by rw [Dneg,root_e]
set_option maxHeartbeats 1400000 in
theorem ht_neg_i (i : Fin 8) : ht (-e i) < 0 := by rw [ht_neg,hte]; decide
set_option maxHeartbeats 1400000 in
theorem push (h3 : (3:K) = 0) (i : Fin 8) (hx : Good x)
    (h : Away i x v) (z : K) : Away i (actS x (-e i) z) (actS v (-e i) z) := by
  induction h with
  | start => exact .start
  | @more v h b u hb hh hp ih =>
    have hv := h.good hx
    have hop : b ≠ - -e i := by intro h; rw [h,neg_neg,hte] at hh; omega
    by_cases hr : D (-e i+b) (-e i+b) = 1
    · have he : actS (actS v b u) (-e i) z =
          actS (actS (actS v (-e i) z) b u) (-e i+b) (u*(z*eps K (-e i) b)) := by
        funext n
        simp only [actS,swap_simple h3 _ _ (root_neg_i i) hb hop z u _ (hv n),
          ite_eq_left hr]
      rw [he]
      apply (ih.more b u hb hh hp).more _ _ hr
      · rw [show ht (-e i+b) = ht (-e i) + ht b by simp [ht,Finset.sum_add_distrib],ht_neg,hte]; omega
      · intro he
        have hz : b = 0 := by apply add_left_cancel (a := -e i); rw [he,add_zero]
        rw [hz,zeroD] at hb; omega
    · have he : actS (actS v b u) (-e i) z = actS (actS v (-e i) z) b u := by
        funext n
        simp only [actS,swap_simple h3 _ _ (root_neg_i i) hb hop z u _ (hv n),ite_eq_right hr]
      rw [he]
      exact ih.more b u hb hh hp
set_option maxHeartbeats 1400000 in
theorem split_neg (h3 : (3:K) = 0) (i : Fin 8) (hx : Good x) (h : NegPath x v) :
    ∃ z : K, Away i (actS x (-e i) z) v := by
  induction h with
  | start =>
    have he : actS x (-e i) 0 = x := by funext n; exact step_zero _ (hx n) _
    exact ⟨0,by rw [he]; exact Path.start⟩
  | @more v h a u ha hh _ ih =>
    obtain ⟨z,hs⟩ := ih
    by_cases he : a = -e i
    · subst a
      have hp := push h3 i (good_act _ _ _) hs u
      have eq : actS (actS x (-e i) z) (-e i) u = actS x (-e i) (z+u) := by
        funext n; exact step_add _ ha _ z u
      exact ⟨z+u,eq ▸ hp⟩
    · exact ⟨z,hs.more _ _ ha hh he⟩
end LiuA
end

/- Bruhat -/
section
namespace LiuA
variable {k : Type} [Field k] {x y v : SeqV k}
set_option maxHeartbeats 2000000 in
theorem Lift.act {F : Space k → Space k} {w : List (Fin 8)} (f : Lift F w)
    (a : R) (ha : D a a = 1) (z : k) (hv : Good v) :
    ∃ u : k, F ∘ actS v a z = actS (F ∘ v) (move w a) u := by
  obtain ⟨s,hs⟩ := f.transport a ha
  exact ⟨z*↑s,by funext n; exact hs z _ (hv n)⟩
set_option maxHeartbeats 2000000 in
theorem Lift.pullS {F : Space k → Space k} {w : List (Fin 8)} (f : Lift F w)
    (a : R) (ha : D a a = 1) (z : k) (hv : Good v) :
    ∃ u : k, actS (F ∘ v) a z = F ∘ actS v (move w.reverse a) u := by
  obtain ⟨u,hu⟩ := f.pull a ha z
  exact ⟨u,by funext n; exact hu _ (hv n)⟩
set_option maxHeartbeats 2000000 in
theorem transport_away (i : Fin 8) {F : Space k → Space k} (f : Lift F [i])
    (hx : Good x) (h : Away i x y) : NegPath (F ∘ x) (F ∘ y) := by
  induction h with
  | start => exact .start
  | @more v h a z ha hh hp ih =>
    obtain ⟨r,he⟩ := f.act _ ha z (h.good hx)
    rw [he]
    refine ih.more _ r (by rw [move_norm,ha]) ?_ trivial
    have hpos := refl_pos i (-a) (by rw [Dneg,ha]) (by rw [ht_neg]; omega)
      (by intro e; apply hp; rw [← e,neg_neg])
    rw [refl_neg,ht_neg] at hpos
    change ht (reflR (e i) a) < 0
    omega
set_option maxHeartbeats 2000000 in
def Bruhat (x y : SeqV k) : Prop :=
  ∃ (v : SeqV k) (w : List (Fin 8)) (F : Space k → Space k),
    NegPath x v ∧ Lift F w ∧ NegPath (F ∘ v) y
set_option maxHeartbeats 2000000 in
theorem Bruhat.follow (h : Bruhat x y) (g : NegPath y v) : Bruhat x v := by
  obtain ⟨p,w,F,hu,hf,ht⟩ := h
  exact ⟨p,w,F,hu,hf,ht.trans g⟩
set_option maxHeartbeats 2000000 in
theorem Bruhat.neg (h : Bruhat x y) (a : R) (ha : D a a = 1) (hh : ht a < 0) (z : k) :
    Bruhat x (actS y a z) := h.follow ((Path.start).more _ z ha hh trivial)
set_option maxHeartbeats 2000000 in
theorem Bruhat.refl (x : SeqV k) : Bruhat x x :=
  ⟨x,[],id,.start,lift_id,.start⟩
set_option maxHeartbeats 2000000 in
theorem Bruhat.wall (h3 : (3:k) = 0) (i : Fin 8) {F : Space k → Space k} {w : List (Fin 8)}
    (f : Lift F w) {G : Space k → Space k} (g : Lift G [i]) (hx : Good x) (h : NegPath x v)
    (z : k) : Bruhat x (G ∘ actS (F ∘ v) (-e i) z) := by
  have hv := h.good hx
  have hy := good_lift f hv
  by_cases he : z = 0
  · subst z
    have hz : actS (F ∘ v) (-e i) 0 = F ∘ v := by funext n; exact step_zero _ (hy n) _
    rw [hz]
    exact ⟨v,_,_,h,f.comp g,.start⟩
  by_cases hp : ht (move w.reverse (-e i)) < 0
  · obtain ⟨u,hu⟩ := f.pullS _ (root_neg_i i) z hv
    rw [hu]
    exact ⟨_,_,_,h.more _ u (by rw [move_norm,root_neg_i]) hp trivial,f.comp g,.start⟩
  let t := (Units.mk0 z he)⁻¹
  have hs : actS (F ∘ v) (-e i) z =
      actS (rep (e i) t ∘ actS (F ∘ v) (e i) (-(t:k))) (e i) (-(t:k)) := by
    funext n
    have eq := factor_root (-e i) (root_neg_i i) (Units.mk0 z he) _ (hy n)
    rw [neg_neg] at eq
    exact eq
  obtain ⟨u,hu⟩ := f.pullS _ (root_e i) (-(t:k)) hv
  have hr : D (move w.reverse (e i)) (move w.reverse (e i)) = 1 := by rw [move_norm,root_e]
  have hm : ht (move w.reverse (e i)) < 0 := by
    rw [move_neg,ht_neg] at hp
    have hn := height_ne _ hr
    omega
  have ht := lift_rep h3 i t
  rw [hs,hu]
  obtain ⟨s,hs'⟩ := g.act _ (root_e i) (-(t:k)) (good_lift ht (good_lift f (good_act v _ u)))
  rw [hs']
  have hm' : move [i] (e i) = -e i := refl_self _ (root_e i)
  rw [hm']
  exact ⟨_,_,_,h.more _ u hr hm trivial,(f.comp ht).comp g,Path.start.more _ s (root_neg_i i) (ht_neg_i i) trivial⟩
set_option maxHeartbeats 2000000 in
theorem Bruhat.simple (h3 : (3:k) = 0) (hx : Good x) (h : Bruhat x y) (i : Fin 8)
    {G : Space k → Space k} (g : Lift G [i]) : Bruhat x (G ∘ y) := by
  obtain ⟨v,w,F,hv,f,hy⟩ := h
  obtain ⟨z,hz⟩ := split_neg h3 i (good_lift f (hv.good hx)) hy
  exact (Bruhat.wall h3 i f g hx hv z).follow (transport_away i g (good_act _ _ _) hz)
end LiuA
end

/- Decompose -/
section
namespace LiuA
variable {k : Type} [Field k] {x y : SeqV k}
set_option maxHeartbeats 1800000 in
theorem Bruhat.good (h : Bruhat x y) (hx : Good x) : Good y := by
  obtain ⟨v,w,F,hv,f,hy⟩ := h
  exact hy.good (good_lift f (hv.good hx))
set_option maxHeartbeats 1800000 in
theorem Bruhat.simple_pos (h : Bruhat x y) (h3 : (3:k) = 0) (hx : Good x)
    (i : Fin 8) (z : k) : Bruhat x (actS y (e i) z) := by
  have hy := h.good hx
  by_cases hz : z = 0
  · subst z
    have he : actS y (e i) 0 = y := by funext n; exact step_zero _ (hy n) _
    rwa [he]
  let u := Units.mk0 z hz
  have he : actS y (e i) z =
      actS (rep (-e i) u⁻¹ ∘ actS y (-e i) (-↑u⁻¹)) (-e i) (-↑u⁻¹) := by
    funext n; exact factor_root _ (root_e i) u _ (hy n)
  rw [he]
  have h₁ := h.neg _ (root_neg_i i) (ht_neg_i i) (-↑u⁻¹)
  exact (h₁.simple h3 hx i (lift_rep_neg h3 i u⁻¹)).neg _ (root_neg_i i) (ht_neg_i i) _
set_option maxHeartbeats 1800000 in
theorem rep_back (i : Fin 8) (v : Space k) (hv : Supported v) :
    rep (e i) (1:kˣ) (rep (e i) (-1:kˣ) v) = v := by
  simp only [rep,inv_one,inv_neg,Units.val_neg,Units.val_one]
  rw [step_add _ (root_e i) _ (-1) 1,neg_add_cancel,step_zero _ (supported_step _ _),
    step_add _ (root_neg_i i) _ (-1) 1,neg_add_cancel,step_zero _ (supported_step _ _),
    step_add _ (root_e i) v,neg_add_cancel,step_zero _ hv]
set_option maxHeartbeats 1800000 in
theorem Bruhat.positive (h3 : (3:k) = 0) (hx : Good x) (n : ℕ)
    (a : R) (ha : D a a = 1) (hh : ht a = 1+n) (h : Bruhat x y) (z : k) :
    Bruhat x (actS y a z) := by
  induction n generalizing a y z with
  | zero =>
    have hm := cover1 a ha (by omega)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact h.simple_pos h3 hx i z
  | succ n ih =>
    have hs (i : Fin 8) : a ≠ e i := by intro he; rw [he,hte] at hh; omega
    obtain ⟨i,_,hi⟩ := pred_root a ha (sign a ha (by omega)) hs
    have hp : H (e i) a = 1 := by rw [diff,ha,root_e,Hsymm] at hi; omega
    have he : move [i].reverse a = a-e i := by
      change reflR (e i) a = _
      rw [reflR,hp,one_smul]
    have g := lift_rep h3 i (1:kˣ)
    have h' := h.simple h3 hx i (lift_rep h3 i (-1:kˣ))
    obtain ⟨u,hu⟩ := g.pullS a ha z (h'.good hx)
    have hc : rep (e i) (1:kˣ) ∘ (rep (e i) (-1:kˣ) ∘ y) = y := by
      funext j; exact rep_back i _ (h.good hx j)
    rw [hc,he] at hu
    rw [hu]
    exact (ih _ hi (by rw [ht_sub,hte]; omega) h' u).simple h3 hx i g
set_option maxHeartbeats 1800000 in
theorem Bruhat.extend (h : Bruhat x y) (h3 : (3:k) = 0) (hx : Good x)
    (a : R) (ha : D a a = 1) (z : k) : Bruhat x (actS y a z) := by
  rcases lt_or_gt_of_ne (height_ne a ha) with hneg|hpos
  · exact h.neg _ ha hneg z
  · exact Bruhat.positive h3 hx (ht a-1).toNat a ha (by omega) h z
end LiuA
end

/- Exchange -/
section
namespace LiuA
set_option maxHeartbeats 1200000 in
theorem Hrefl_pair (a b c : R) (ha : D a a = 1) :
    H (reflR a b) (reflR a c) = H b c := by
  rw [(show reflR a b = b-H a b • a by rfl),Hsymm,Hsub,Hsmul,Hsymm _ a,Hrefl a c ha,Hsymm,reflR,Hsub,Hsmul,Hsymm b a]
  ring
set_option maxHeartbeats 1200000 in
theorem move_pair (w : List (Fin 8)) (a b : R) : H (move w a) (move w b) = H a b := by
  induction w generalizing a b with
  | nil => rfl
  | cons i w ih => rw [move_cons,move_cons,ih,Hrefl_pair _ _ _ (root_e i)]
set_option maxHeartbeats 1200000 in
theorem move_lin (w : List (Fin 8)) (a b : R) (z : ℤ) :
    move w (b-z • a) = move w b - z • move w a := by
  induction w generalizing a b with
  | nil => rfl
  | cons i w ih =>
    rw [move_cons,move_cons,move_cons,← ih]
    congr 1
    simp only [reflR,Hsub,Hsmul,sub_smul,mul_smul,smul_sub]
    abel
set_option maxHeartbeats 1200000 in
theorem move_refl (w : List (Fin 8)) (a b : R) :
    move w (reflR a b) = reflR (move w a) (move w b) := by
  rw [reflR,reflR,move_pair,move_lin]
set_option maxHeartbeats 1200000 in
theorem crosses (w : List (Fin 8)) (a : R) (hr : D a a = 1) (hp : 0 < ht a)
    (h : ¬ 0 < ht (move w a)) :
    ∃ u j v, w = u ++ j :: v ∧ move u a = e j := by
  induction w generalizing a with
  | nil => exact False.elim (h hp)
  | cons i w ih =>
    by_cases he : a = e i
    · exact ⟨[],i,w,rfl,he⟩
    obtain ⟨u,j,v,hu,hj⟩ := ih (reflR (e i) a) (by rw [refl_norm _ _ (root_e i),hr])
      (refl_pos i a hr hp he) h
    exact ⟨i::u,j,v,by rw [hu]; rfl,hj⟩
set_option maxHeartbeats 1200000 in
theorem exchange (i : Fin 8) (w : List (Fin 8)) (h : ¬ 0 < ht (move w (e i))) :
    ∃ t : List (Fin 8), t.length < (i::w).length ∧ move t = move (i::w) := by
  obtain ⟨u,j,v,rfl,hj⟩ := crosses w (e i) (root_e i) (by rw [hte]; decide) h
  refine ⟨u++v,by simp,?_⟩
  funext b
  rw [move_append,move_cons,move_append,move_refl,hj,move_cons,invol _ _ (root_e j)]
end LiuA
end

/- Stabilizes -/
section
namespace LiuA
set_option maxHeartbeats 1200000 in
theorem wtZ_lin (κ : Fin 8 → ℕ) (a b : R) (z : ℤ) :
    wtZ κ (b-z • a) = wtZ κ b - z * wtZ κ a := by
  rw [wtZ_sub]
  simp [wtZ,Finset.mul_sum,mul_assoc]
set_option maxHeartbeats 1200000 in
theorem wtZ_pos (κ : Fin 8 → ℕ) (x : R) (hr : D x x = 1) (hp : 0 < ht x) : 0 ≤ wtZ κ x :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (sign x hr hp i) (Int.natCast_nonneg _))
set_option maxHeartbeats 1200000 in
theorem stabilizes (κ : Fin 8 → ℕ) (w : List (Fin 8))
    (hd : ∀ i, 0 ≤ wtZ κ (move w (e i))) :
    ∀ b, wtZ κ (move w b) = wtZ κ b := by
  match w with
  | [] => exact fun b => rfl
  | i::w =>
    by_cases hp : 0 < ht (move w (e i))
    · have h₁ := wtZ_pos κ _ (by rw [move_norm,root_e]) hp
      have h₂ := hd i
      rw [move_cons,refl_self _ (root_e i),move_neg] at h₂
      have h₃ : wtZ κ (move w (e i)) = 0 := by
        have hn : wtZ κ (-move w (e i)) = -wtZ κ (move w (e i)) := by simp [wtZ]
        omega
      have he (b : R) : wtZ κ (move (i::w) b) = wtZ κ (move w b) := by
        rw [move_cons,reflR,move_lin,wtZ_lin,h₃,mul_zero,sub_zero]
      intro b
      rw [he]
      exact stabilizes κ w (fun j => by rw [← he]; exact hd j) b
    · obtain ⟨t,ht,he⟩ := exchange i w hp
      rw [← he] at hd ⊢
      exact stabilizes κ t hd
termination_by w.length
decreasing_by
  · simp
  · exact ht
end LiuA
end

/- Clip -/
section
namespace LiuA
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
def Clip (κ : Fin 8 → ℕ) (x : SeqV k) := ∀ (n : ℕ) b, D b b = 1 → (n:ℤ) < wtZ κ b → (x n).2 b = 0
variable {x y : SeqV k}
set_option maxHeartbeats 1400000 in
theorem clip_neg (κ : Fin 8 → ℕ) (x : SeqV k) (hx : Clip κ x)
    (a : R) (ha : D a a = 1) (hh : ht a < 0) (z : k) : Clip κ (actS x a z) := by
  have hw := negative_weight κ a ha hh
  intro n b hb hn
  have he : b ≠ a := by intro h; rw [h] at hn; omega
  simp only [actS,step,hb,ite_true,ite_eq_right he,hx _ _ hb hn,zero_add]
  split
  next hr => rw [hx n _ hr (by rw [wtZ_sub]; omega),mul_zero]
  next => rfl
set_option maxHeartbeats 1400000 in
theorem clip_pull (κ : Fin 8 → ℕ) (h : NegPath x y) (hx : Good x) (hy : Clip κ y) : Clip κ x := by
  induction h with
  | start => exact hy
  | @more v h a z ha hh _ ih =>
    have he : actS (actS v a z) a (-z) = v := by
      funext n; exact undo _ (h.good hx n) a ha z
    have ht := clip_neg κ _ hy a ha hh (-z)
    rw [he] at ht
    exact ih ht
set_option maxHeartbeats 1400000 in
theorem neg_path_zero (h : NegPath x y) (hx : Negative (x 0)) : Negative (y 0) := by
  induction h with
  | start => exact hx
  | more _ a z _ hh _ ih => exact neg_step _ ih a hh z
set_option maxHeartbeats 1400000 in
theorem clip_lift (κ : Fin 8 → ℕ) {w : List (Fin 8)} {F : Space k → Space k}
    (f : Lift F w) (hx : Negative (x 0)) (h : Clip κ (F ∘ x)) : Clip κ x := by
  have hd (i : Fin 8) : 0 ≤ wtZ κ (move w (e i)) := by
    by_contra! he
    have hz := h 0 _ (by rw [move_norm,root_neg_i] : D (move w (-e i)) (move w (-e i)) = 1)
      (by rw [move_neg]; simpa [wtZ] using he)
    obtain ⟨u,hu⟩ := f.coord _ (root_neg_i i) (x 0)
    rw [Function.comp_apply,hu,hx.2.2,mul_one] at hz
    exact u.ne_zero hz
  have hs := stabilizes κ w hd
  intro n b hb hn
  obtain ⟨u,hu⟩ := f.coord b hb (x n)
  have hz := h n (move w b) (by rw [move_norm,hb]) (by rw [hs]; exact hn)
  rw [Function.comp_apply,hu] at hz
  exact (mul_eq_zero.mp hz).resolve_left u.ne_zero
set_option maxHeartbeats 1400000 in
theorem bruhat_clip (κ : Fin 8 → ℕ) (h : Bruhat x y) (hx : Good x)
    (hn : Negative (x 0)) (hy : Clip κ y) : Clip κ x := by
  obtain ⟨v,w,F,hv,f,ht⟩ := h
  exact clip_pull κ hv hx (clip_lift κ f (neg_path_zero hv hn)
    (clip_pull κ ht (good_lift f (hv.good hx)) hy))
end LiuA
end

/- Top -/
section
namespace LiuA
open PowerSeries
set_option maxHeartbeats 1800000 in
theorem down (κ : Fin 8 → ℕ) (x : R) (i : Fin 8) :
    wt κ (x-e i) ≤ wt κ x := by
  apply Int.toNat_le_toNat
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  simp [e]; split <;> omega

set_option maxHeartbeats 1800000 in
theorem large12 (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (x : R) (hr : D x x = 1)
    (hx : ht x = 12) : 1 < wt κ x := by
  have hm := cover12 _ hr hx
  unfold Bound at hk
  simp [roots12] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp [wt,Fin.sum_univ_eight] <;> omega

set_option maxHeartbeats 1800000 in
theorem large (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (n : ℕ)
    (x : R) (hr : D x x = 1) (hx : ht x = 12+n) : 1 < wt κ x := by
  induction n generalizing x with
  | zero => exact large12 κ hk x hr (by omega)
  | succ n ih =>
    have hns (i : Fin 8) : x ≠ e i := by intro he; rw [he,hte] at hx; omega
    obtain ⟨i,_,hp⟩ := pred_root _ hr (sign x hr (by omega)) hns
    refine lt_of_lt_of_le (ih _ hp ?_) (down κ x i)
    have he : ht (x-e i) = ht x - ht (e i) := by simp [ht,Finset.sum_sub_distrib]
    rw [he,hx,hte]; omega

variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
theorem top (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (v : Space (PowerSeries k))
    (hf : Fits κ v) (x : R) (hr : D x x = 1) (hh : 11 ≤ ht x)
    (hn : coeff 1 (v.2 x) ≠ 0) : x = r21102221 := by
  have hs := small κ v hf x hr hn
  by_cases h : ht x = 11
  · have hm := cover11 _ hr h
    unfold Bound at hk
    simp [roots11] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    all_goals simp [wt,Fin.sum_univ_eight] at hs; omega
  · exact False.elim ((not_lt.mpr hs) (large κ hk (ht x-12).toNat x hr (by omega)))

set_option maxHeartbeats 1800000 in
theorem noW (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (v : Space (PowerSeries k))
    (hf : Fits κ v) (x : R) (hr : D x x = 1) (hh : ht x = 23) :
    coeff 2 (v.2 x) = 0 := by
  apply X_pow_dvd_iff.mp (hf _ hr)
  have hm := cover23 _ hr hh
  unfold Bound at hk
  simp [roots23] at hm
  rcases hm with rfl|rfl <;> simp [wt,Fin.sum_univ_eight] <;> omega
end LiuA
end

/- TopNonzero -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000 in
theorem top_nonzero (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (v : Space (PowerSeries k))
    (hf : Fits κ v) (hn : detect v ≠ 0) :
    coeff 1 (v.2 r21102221) ≠ 0 := by
  have zero (x : R) (hr : D x x = 1) (hh : 11 ≤ ht x) (hne : x ≠ r21102221) :
      coeff 1 (v.2 x) = 0 :=
    Classical.byContradiction fun h => hne (top κ hk v hf x hr hh h)
  intro h
  apply hn
  rw [detect,h,zero r21112211 (by decide) (by decide) (by decide),
    zero r21212111 (by decide) (by decide) (by decide),
    zero r21212210 (by decide) (by decide) (by decide),
    zero r31212110 (by decide) (by decide) (by decide),
    zero r32212100 (by decide) (by decide) (by decide)]
  ring
end LiuA
end

/- D7Config -/
section
namespace LiuA
set_option maxHeartbeats 1000000 in
def diagonal2 : R := ![1,-1,-1,0,1,1,1,0]
set_option maxHeartbeats 1000000 in
def entry52 : R := -![0,0,0,0,1,1,1,0]
set_option maxHeartbeats 1000000 in
def d7neg : List R := [-e 0,-e 1,-e 2,-e 4,-e 5,-e 6,-e 7]
set_option maxHeartbeats 1000000 in
def d7word : List T := (r21102221,1,1) :: d7neg.map (fun a => (a,0,1))
set_option maxHeartbeats 1000000 in
theorem d7valid : Valid d7word := by
  have h : d7word.all (fun x => decide (D x.1 x.1 = 1)) = true := by decide +kernel
  simpa only [Valid,List.all_eq_true,decide_eq_true_eq] using h
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1000000 in
def lin (t : K) : List T → Space K
  | [] => 0
  | x::xs => val t x • rootVec K x.1 + lin t xs
set_option maxHeartbeats 1000000 in
def MD (t : K) := lin t d7word
set_option maxHeartbeats 1000000 in
theorem lin_eval (t : K) (l : List T) (b : R) : (lin t l).2 b = ev t l b := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1=b
    · simp [lin,ev,term,rootVec,h,ih]
    · simp [lin,ev,term,rootVec,h,Ne.symm h,ih]
set_option maxHeartbeats 1000000 in
theorem lin_cart (t : K) (l : List T) : (lin t l).1 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [lin,rootVec,ih]
set_option maxHeartbeats 1000000 in
def off3 (b : R) := ∃ i : Fin 8, i ≠ 3 ∧ b = -e i
set_option maxHeartbeats 1000000 in
theorem md_coord (t : K) (b : R) :
    (MD t).2 b = (if b = r21102221 then t else 0) + (by classical exact if off3 b then 1 else 0) := by
  classical
  rw [MD,lin_eval,d7word,ev]
  congr 1
  · simp [term,val,eq_comm]
  · by_cases h : off3 b
    · rw [ite_eq_left h]
      obtain ⟨i,hi,rfl⟩ := h
      fin_cases i <;> first | contradiction | simp +decide [d7neg,ev,term,val]
    rw [ite_eq_right h]
    apply ev_absent
    intro x hx he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply h
    rw [← he]
    have hl : ∀ b ∈ d7neg, off3 b := by unfold off3; decide +kernel
    exact hl _ ha
end LiuA
end

/- Leading -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1300000 in
def Below (n : ℤ) (b : R) (j : ℕ) := ht b < 12 * (j:ℤ) + n ∨
  (ht b = 12 * (j:ℤ) + n ∧ b 3 < 0)
set_option maxHeartbeats 1300000 in
def Above (n : ℤ) (b : R) (j : ℕ) := ht b > 12 * (j:ℤ) + n ∨
  (ht b = 12 * (j:ℤ) + n ∧ b 3 > 0)
set_option maxHeartbeats 1300000 in
def Rel (n : ℤ) (b : R) (s t : PowerSeries k) := ∀ j : ℕ, j ≤ 2 →
  (Above n b j → coeff j s = 0 ∧ coeff j t = 0) ∧ (¬ Below n b j → coeff j s = coeff j t)
variable {n m : ℤ} {a b : R} {s t u v : PowerSeries k}
set_option maxHeartbeats 1300000 in
theorem rel_zero : Rel n a (0 : PowerSeries k) 0 := by simp [Rel]
set_option maxHeartbeats 1300000 in
theorem Rel.add (h : Rel n a s t) (g : Rel n a u v) : Rel n a (s+u) (t+v) := by
  intro j hj
  obtain ⟨hz,he⟩ := h j hj
  obtain ⟨gz,ge⟩ := g j hj
  constructor
  · intro ha; simp [(hz ha).1,(hz ha).2,(gz ha).1,(gz ha).2]
  · intro ha; simp [he ha,ge ha]
set_option maxHeartbeats 1300000 in
theorem Rel.neg (h : Rel n a s t) : Rel n a (-s) (-t) := by
  intro j hj
  obtain ⟨hz,he⟩ := h j hj
  constructor
  · intro ha; simp [(hz ha).1,(hz ha).2]
  · intro ha; simp [he ha]
set_option maxHeartbeats 1300000 in
theorem Rel.intmul (h : Rel n a s t) (z : ℤ) : Rel n a ((z : PowerSeries k)*s) ((z : PowerSeries k)*t) := by
  have e : (z : PowerSeries k) = C (z:k) := by rw [map_intCast]
  rw [e]
  intro j hj
  obtain ⟨hz,he⟩ := h j hj
  constructor
  · intro ha; simp [coeff_C_mul,(hz ha).1,(hz ha).2]
  · intro ha; simp [coeff_C_mul,he ha]
set_option maxHeartbeats 1300000 in
theorem rel_sum {ι : Type} (l : Finset ι) (x y : ι → PowerSeries k)
    (h : ∀ i ∈ l, Rel n a (x i) (y i)) : Rel n a (∑ i ∈ l, x i) (∑ i ∈ l, y i) := by
  intro j hj
  rw [map_sum,map_sum]
  exact ⟨fun ha => ⟨Finset.sum_eq_zero fun p hp => ((h p hp j hj).1 ha).1,
    Finset.sum_eq_zero fun p hp => ((h p hp j hj).1 ha).2⟩,
    fun he => Finset.sum_congr rfl fun p hp => (h p hp j hj).2 he⟩
set_option maxHeartbeats 1300000 in
theorem ht_add (a b : R) : ht (a+b) = ht a + ht b := by simp [ht,Finset.sum_add_distrib]
set_option maxHeartbeats 1300000 in
theorem Rel.mul (h : Rel n a s t) (g : Rel m b u v) : Rel (n+m) (a+b) (s*u) (t*v) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  have term (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal j) :
      (Above (n+m) (a+b) j → coeff p.1 s * coeff p.2 u = 0 ∧ coeff p.1 t * coeff p.2 v = 0) ∧
      (¬ Below (n+m) (a+b) j → coeff p.1 s * coeff p.2 u = coeff p.1 t * coeff p.2 v) := by
    have he := Finset.mem_antidiagonal.mp hp
    obtain ⟨hz,hs⟩ := h p.1 (by omega)
    obtain ⟨gz,gu⟩ := g p.2 (by omega)
    by_cases ha : Above n a p.1
    · simp [(hz ha).1,(hz ha).2]
    by_cases hb : Above m b p.2
    · simp [(gz hb).1,(gz hb).2]
    unfold Above at ha hb
    constructor
    · intro hh; simp only [Above,ht_add,Pi.add_apply] at hh; omega
    · intro hh
      simp only [Below,ht_add,Pi.add_apply] at hh
      rw [hs (by unfold Below; omega),gu (by unfold Below; omega)]
  exact ⟨fun ha => ⟨Finset.sum_eq_zero fun p hp => ((term p hp).1 ha).1,
    Finset.sum_eq_zero fun p hp => ((term p hp).1 ha).2⟩,
    fun he => Finset.sum_congr rfl fun p hp => (term p hp).2 he⟩
end LiuA
end

/- LeadLie -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
def Lead (n : ℤ) (v w : Space (PowerSeries k)) : Prop :=
  (∀ i, Rel n 0 (v.1 i) (w.1 i)) ∧ (∀ b, D b b = 1 → Rel n b (v.2 b) (w.2 b))
variable {n m : ℤ} {x y v w : Space (PowerSeries k)}
set_option maxHeartbeats 1400000 in
theorem Lead.tor_rel (h : Lead n v w) (a : R) : Rel n 0 (tor a v) (tor a w) := by
  apply rel_sum
  intro i _
  exact (h.1 i).intmul _
set_option maxHeartbeats 1400000 in
theorem Lead.der_cart_rel (h : Lead n v w) (a : R) (ha : D a a = 1) (i : Fin 8) :
    Rel n (-a) ((der a v).1 i) ((der a w).1 i) := by
  have g := (h.2 (-a) (by rw [Dneg,ha])).intmul (a i)
  simpa only [der,mul_comm (a i : PowerSeries k)] using g.neg
set_option maxHeartbeats 1400000 in
theorem Lead.der_root_rel (h : Lead n v w) (a b : R) (hb : D b b = 1) :
    Rel n (b-a) ((der a v).2 b) ((der a w).2 b) := by
  simp only [der,hb,ite_true]
  apply Rel.add
  · by_cases he : b = a
    · subst b; simp only [ite_true,sub_self]; exact (h.tor_rel a).neg
    · simp only [ite_eq_right he]; exact rel_zero
  by_cases hr : D (b-a) (b-a) = 1
  · simp only [ite_eq_left hr,eps]
    split
    · simpa using h.2 _ hr
    · simpa using (h.2 _ hr).neg
  · simp only [ite_eq_right hr]; exact rel_zero
set_option maxHeartbeats 1400000 in
theorem Lead.br (h : Lead n x y) (g : Lead m v w) :
    Lead (n+m) (bracket x v) (bracket y w) := by
  constructor
  · intro i
    simp only [bracket,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
    apply rel_sum
    intro a ha
    have hr := (root_iff a).mp ha
    simpa using (h.2 _ hr).mul (g.der_cart_rel a hr i)
  intro b hb
  simp only [bracket,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
  apply Rel.add
  · simpa using (h.tor_rel b).mul (g.2 _ hb)
  apply rel_sum
  intro a ha
  simpa using (h.2 _ ((root_iff a).mp ha)).mul (g.der_root_rel a b hb)
set_option maxHeartbeats 1400000 in
theorem Lead.ad (h : Lead (-1) x y) (g : Lead 0 v w) (j : ℕ) :
    Lead (-(j:ℤ)) ((bracket x)^[j] v) ((bracket y)^[j] w) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      show -((j.succ:ℕ):ℤ) = -1 + -(j:ℤ) by omega]
    exact h.br ih
set_option maxHeartbeats 1400000 in
theorem lead_cart (a : R) : Lead 0 (cartVec (PowerSeries k) a) (cartVec (PowerSeries k) a) := by
  constructor
  · intro i j hj
    have h : ¬ Above 0 0 j := by
      have hz : ht 0 = 0 := by simp [ht]
      simp only [Above,hz,Pi.zero_apply]; omega
    simp [h]
  · intro b _; exact rel_zero
end LiuA
end

/- D7Sparse -/
section
namespace LiuA.D7
set_option maxHeartbeats 1600000 in
abbrev Atom := Bool × R × ℕ × ℤ
set_option maxHeartbeats 1600000 in
def addTerm (r : Bool) (a : R) (n : ℕ) (z : ℤ) : List Atom → List Atom
  | [] => if z % 3 = 0 then [] else [(r,a,n,z % 3)]
  | x :: xs =>
    if r = x.1 ∧ a = x.2.1 ∧ n = x.2.2.1 then
      if (z + x.2.2.2) % 3 = 0 then xs else (r,a,n,(z+x.2.2.2) % 3) :: xs
    else x :: addTerm r a n z xs
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000 in
def vec (K : Type) [CommRing K] (r : Bool) (a : R) : Space K :=
  if r then rootVec K a else cartVec K a
set_option maxHeartbeats 1600000 in
def value (t : K) (x : Atom) := val t x.2 • vec K x.1 x.2.1
set_option maxHeartbeats 1600000 in
def eval (t : K) : List Atom → Space K
  | [] => 0
  | x::xs => value t x + eval t xs
set_option maxHeartbeats 1600000 in
theorem eval_add (h3 : (3:K) = 0) (t : K) (r : Bool) (a : R) (n : ℕ) (z : ℤ) (l : List Atom) :
    eval t (addTerm r a n z l) = value t (r,a,n,z) + eval t l := by
  induction l with
  | nil =>
    rw [addTerm]
    split
    next h =>
      have e : (z:K) = 0 := by rw [← mod3 h3 z,h,Int.cast_zero]
      simp [eval,value,val,e]
    · simp [eval,value,val,mod3 h3]
  | cons x xs ih =>
    rw [addTerm]
    split
    next h =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      rw [eval,← add_assoc]
      have he : value t (x.1,x.2.1,x.2.2.1,z) + value t x =
          value t (x.1,x.2.1,x.2.2.1,(z+x.2.2.2) % 3) := by
        simp [value,val,mod3 h3,add_mul,add_smul]
      rw [he]
      split
      next hz => simp [hz,value,val]
      · rfl
    · rw [eval,eval,ih,add_left_comm]
set_option maxHeartbeats 1600000 in
def Safe (l : List Atom) := ∀ x ∈ l, x.1 = true → D x.2.1 x.2.1 = 1
set_option maxHeartbeats 1600000 in
theorem safe_add (r : Bool) (a : R) (n : ℕ) (z : ℤ) (l : List Atom)
    (hr : r = true → D a a = 1) (hl : Safe l) : Safe (addTerm r a n z l) := by
  induction l with
  | nil =>
    rw [addTerm]
    split <;> simp [Safe]; exact hr
  | cons x xs ih =>
    have ht : Safe xs := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [addTerm]
    split
    · split
      · exact ht
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hr
        · exact ht _ hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hl _ (by simp)
      · exact ih ht _ hy
end LiuA.D7
end

/- D7Step -/
section
namespace LiuA.D7
set_option maxHeartbeats 1800000 in
def update (p : T) (l : List Atom) (x : Atom) : List Atom :=
  let a := p.1
  let b := x.2.1
  let n := p.2.1 + x.2.2.1
  let z := p.2.2 * x.2.2.2
  if x.1 then
    if b = -a then addTerm false a n (-z) l
    else if D (a+b) (a+b) = 1 then addTerm true (a+b) n (if D a b % 2 = 0 then z else -z) l
    else l
  else addTerm true a n (-(z * H a b)) l
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
theorem safe_update (p : T) (hp : D p.1 p.1 = 1) (l : List Atom) (hl : Safe l) (x : Atom) :
    Safe (update p l x) := by
  unfold update; dsimp only
  split_ifs <;> first | exact hl | apply safe_add _ _ _ _ _ _ hl; simp_all
set_option maxHeartbeats 1800000 in
theorem eval_update (h3 : (3:K) = 0) (t : K) (p : T) (hp : D p.1 p.1 = 1)
    (l : List Atom) (x : Atom) (hx : x.1 = true → D x.2.1 x.2.1 = 1) :
    eval t (update p l x) = bracket (val t p • rootVec K p.1) (value t x) + eval t l := by
  rcases p with ⟨a,n,z⟩
  rcases x with ⟨r,b,m,w⟩
  simp only [update,value,vec,br_smul_l,br_smul_r] at *
  cases r
  · simp only [Bool.false_eq_true,ite_false,eval_add h3,br_rc a b hp,value,vec,ite_true,val,
      Int.cast_neg,Int.cast_mul,pow_add,smul_smul]
    congr 2; ring
  · have hb : D b b = 1 := hx rfl
    simp only [ite_true,bracket_rr a b hp hb]
    by_cases he : b = -a
    · rw [ite_eq_left he,ite_eq_left he,eval_add h3]
      simp only [value,vec,Bool.false_eq_true,ite_false,val,Int.cast_neg,Int.cast_mul,pow_add,
        neg_mul,smul_neg,neg_smul,smul_smul]
      congr 3; ring
    rw [ite_eq_right he,ite_eq_right he]
    by_cases hr : D (a+b) (a+b) = 1
    · rw [ite_eq_left hr,ite_eq_left hr,eval_add h3]
      simp only [value,vec,ite_true,val,pow_add,eps,smul_smul]
      split <;> simp only [Int.cast_neg,Int.cast_mul] <;> congr 2 <;> ring
    · simp [hr]
end LiuA.D7
end

/- D7Fold -/
section
namespace LiuA.D7
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
theorem act_single (h3 : (3:K) = 0) (t : K) (p : T) (hp : D p.1 p.1 = 1)
    (l : List Atom) (hl : Safe l) (acc : List Atom) (hacc : Safe acc) :
    Safe (l.foldl (update p) acc) ∧
    eval t (l.foldl (update p) acc) =
      bracket (val t p • rootVec K p.1) (eval t l) + eval t acc := by
  induction l generalizing acc with
  | nil => simp [eval,br_zero_r,hacc]
  | cons x xs ih =>
    have ht : Safe xs := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    obtain ⟨hs,he⟩ := ih ht _ (safe_update p hp acc hacc x)
    refine ⟨hs,?_⟩
    rw [he,eval_update h3 t p hp acc x (hl x (by simp)),eval,br_add_r]
    abel
set_option maxHeartbeats 1500000 in
def actAll (l : List Atom) (acc : List Atom) (p : T) := l.foldl (update p) acc
set_option maxHeartbeats 1500000 in
theorem act_many (h3 : (3:K) = 0) (t : K) (w : List T) (hw : Valid w)
    (l : List Atom) (hl : Safe l) (acc : List Atom) (hacc : Safe acc) :
    Safe (w.foldl (actAll l) acc) ∧
    eval t (w.foldl (actAll l) acc) = bracket (lin t w) (eval t l) + eval t acc := by
  induction w generalizing acc with
  | nil => simp [lin,br_zero_l,hacc]
  | cons p ps ih =>
    have ht : Valid ps := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have h := act_single h3 t p (hw p (by simp)) l hl acc hacc
    rw [List.foldl_cons]
    obtain ⟨hs,he⟩ := ih ht _ h.1
    refine ⟨hs,?_⟩
    change eval t (ps.foldl (actAll l) (l.foldl (update p) acc)) = _
    rw [he,h.2,lin,br_add_l]
    abel
set_option maxHeartbeats 1500000 in
def iter (l : List Atom) := d7word.foldl (actAll l) []
set_option maxHeartbeats 1500000 in
def base : List Atom := [(false,diagonal2,0,1)]
set_option maxHeartbeats 1500000 in
theorem iter_eval (h3 : (3:K) = 0) (t : K) (n : ℕ) :
    Safe (iter^[n] base) ∧
    eval t (iter^[n] base) = (bracket (MD t))^[n] (cartVec K diagonal2) := by
  induction n with
  | zero => simp [base,Safe,eval,value,vec,val]
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have h := act_many h3 t d7word d7valid _ ih.1 [] (by simp [Safe])
    rw [eval,add_zero,ih.2] at h
    exact h
end LiuA.D7
end

/- D7Cert -/
section
namespace LiuA.D7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
abbrev stage0 := base
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage1 : List Atom := [(true,![2,1,1,0,2,2,2,1],1,2),
 (true,![0,0,0,0,0,0,-1,0],0,1),
 (true,![0,0,0,0,0,0,0,-1],0,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq1 : iter stage0 = stage1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage2 : List Atom := [(true,![2,1,1,0,2,2,1,1],1,2),
 (true,![0,0,0,0,0,-1,-1,0],0,2),
 (true,![0,0,0,0,0,0,-1,-1],0,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq2 : iter stage1 = stage2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage3 : List Atom := [(true,![2,1,1,0,2,2,1,0],1,2),
 (true,![0,0,0,0,-1,-1,-1,0],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq3 : iter stage2 = stage3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage4 : List Atom := [(true,![2,1,1,0,1,1,1,1],1,1),
 (true,![-1,0,0,0,-1,-1,-1,0],0,2),
 (true,![2,1,1,0,2,1,1,0],1,1),
 (true,![0,0,0,0,-1,-1,-1,-1],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq4 : iter stage3 = stage4 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage5 : List Atom := [(true,![1,1,1,0,1,1,1,1],1,1),
 (true,![-1,0,0,0,-1,-1,-1,-1],0,1),
 (true,![-1,-1,0,0,-1,-1,-1,0],0,2),
 (true,![-1,0,-1,0,-1,-1,-1,0],0,2),
 (true,![2,1,1,0,2,1,0,0],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq5 : iter stage4 = stage5 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage6 : List Atom := [(true,![1,1,1,0,1,1,1,0],1,1),
 (true,![-1,-1,-1,0,-1,-1,-1,0],0,1),
 (true,![2,1,1,0,1,1,0,0],1,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq6 : iter stage5 = stage6 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage7 : List Atom := [(true,![1,0,0,0,1,1,1,1],1,1),
 (true,![-2,-1,-1,0,-1,-1,-1,0],0,1),
 (true,![1,1,1,0,1,1,0,0],1,1),
 (true,![1,0,1,0,1,1,1,0],1,2),
 (true,![1,1,0,0,1,1,1,0],1,2),
 (true,![2,1,1,0,1,0,0,0],1,2),
 (true,![-1,-1,-1,0,-1,-1,-1,-1],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq7 : iter stage6 = stage7 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage8 : List Atom := [(true,![0,0,0,0,1,1,1,1],1,2),
 (true,![-2,-1,-1,0,-1,-1,-1,-1],0,2),
 (true,![-2,-1,-1,0,-2,-1,-1,0],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq8 : iter stage7 = stage8 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage9 : List Atom := [(true,![0,0,0,0,1,1,1,0],1,2),
 (true,![-2,-1,-1,0,-2,-2,-1,0],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq9 : iter stage8 = stage9 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage10 : List Atom := [(true,![0,0,0,0,0,0,1,1],1,1),
 (true,![0,0,0,0,0,1,1,0],1,2),
 (true,![0,0,0,0,1,1,0,0],1,1),
 (true,![-2,-1,-1,0,-2,-2,-1,-1],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq10 : iter stage9 = stage10 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage11 : List Atom := [(true,![0,0,0,0,0,1,0,0],1,2),
 (true,![0,0,0,0,1,0,0,0],1,2),
 (true,![0,0,0,0,0,0,0,1],1,1),
 (true,![-2,-1,-1,0,-2,-2,-2,-1],0,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq11 : iter stage10 = stage11 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage12 : List Atom := [(false,![2,1,1,0,2,2,2,1],1,2),
 (false,![0,0,0,0,-1,0,0,0],1,1),
 (false,![0,0,0,0,0,-1,0,0],1,1),
 (false,![0,0,0,0,0,0,0,-1],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq12 : iter stage11 = stage12 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage13 : List Atom := [(true,![2,1,1,0,2,2,2,1],2,2),
 (true,![-1,0,0,0,0,0,0,0],1,1),
 (true,![0,0,0,0,-1,0,0,0],1,2),
 (true,![0,0,0,0,0,-1,0,0],1,2),
 (true,![0,0,0,0,0,0,-1,0],1,2),
 (true,![0,0,0,0,0,0,0,-1],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq13 : iter stage12 = stage13 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage14 : List Atom := [(true,![-1,0,0,0,-1,0,0,0],1,2),
 (true,![-1,-1,0,0,0,0,0,0],1,1),
 (true,![-1,0,-1,0,0,0,0,0],1,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq14 : iter stage13 = stage14 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage15 : List Atom := [(true,![-1,-1,-1,0,0,0,0,0],1,2),
 (true,![-1,0,0,0,-1,-1,0,0],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq15 : iter stage14 = stage15 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage16 : List Atom := [(true,![-1,-1,0,0,-1,-1,0,0],1,2),
 (true,![-1,0,-1,0,-1,-1,0,0],1,2),
 (true,![-1,-1,-1,0,-1,0,0,0],1,2),
 (true,![-1,0,0,0,-1,-1,-1,0],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq16 : iter stage15 = stage16 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage17 : List Atom := [(true,![1,1,1,0,1,1,1,1],2,2),
 (true,![-2,-1,-1,0,-1,0,0,0],1,2),
 (true,![-1,-1,0,0,-1,-1,-1,0],1,1),
 (true,![-1,0,-1,0,-1,-1,-1,0],1,1),
 (true,![-1,0,0,0,-1,-1,-1,-1],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq17 : iter stage16 = stage17 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage18 : List Atom := [(true,![1,1,1,0,1,1,1,0],2,2),
 (true,![-1,-1,-1,0,-1,-1,-1,0],1,2),
 (true,![-2,-1,-1,0,-1,-1,0,0],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq18 : iter stage17 = stage18 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage19 : List Atom := [(true,![1,0,0,0,1,1,1,1],2,2),
 (true,![-2,-1,-1,0,-1,-1,-1,0],1,1),
 (true,![1,0,1,0,1,1,1,0],2,1),
 (true,![1,1,0,0,1,1,1,0],2,1),
 (true,![-2,-1,-1,0,-2,-1,0,0],1,2),
 (true,![1,1,1,0,1,1,0,0],2,1),
 (true,![-1,-1,-1,0,-1,-1,-1,-1],1,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq19 : iter stage18 = stage19 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage20 : List Atom := [(true,![1,0,1,0,1,1,0,0],2,1),
 (true,![1,1,0,0,1,1,0,0],2,1),
 (true,![1,1,1,0,1,0,0,0],2,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq20 : iter stage19 = stage20 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage21 : List Atom := [(true,![1,0,0,0,1,1,0,0],2,1),
 (true,![1,1,1,0,0,0,0,0],2,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq21 : iter stage20 = stage21 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage22 : List Atom := [(true,![0,0,0,0,1,1,0,0],2,1),
 (true,![1,0,1,0,0,0,0,0],2,2),
 (true,![1,1,0,0,0,0,0,0],2,2),
 (true,![1,0,0,0,1,0,0,0],2,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq22 : iter stage21 = stage22 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage23 : List Atom := [(true,![0,0,1,0,0,0,0,0],2,2),
 (true,![0,1,0,0,0,0,0,0],2,2),
 (true,![0,0,0,0,1,0,0,0],2,1),
 (true,![0,0,0,0,0,1,0,0],2,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq23 : iter stage22 = stage23 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage24 : List Atom := [(false,![0,-1,0,0,0,0,0,0],2,1),
 (false,![0,0,-1,0,0,0,0,0],2,1),
 (false,![0,0,0,0,-1,0,0,0],2,2),
 (false,![0,0,0,0,0,-1,0,0],2,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq24 : iter stage23 = stage24 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage25 : List Atom := [(true,![-1,0,0,0,0,0,0,0],2,1),
 (true,![0,-1,0,0,0,0,0,0],2,1),
 (true,![0,0,-1,0,0,0,0,0],2,1),
 (true,![0,0,0,0,-1,0,0,0],2,1),
 (true,![0,0,0,0,0,-1,0,0],2,1),
 (true,![0,0,0,0,0,0,-1,0],2,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq25 : iter stage24 = stage25 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage26 : List Atom := [(true,![2,1,1,0,2,2,1,1],3,2),
 (true,![0,0,0,0,0,-1,-1,0],2,2),
 (true,![0,0,0,0,0,0,-1,-1],2,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq26 : iter stage25 = stage26 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def stage27 : List Atom := [(true,![2,1,1,0,2,2,1,0],3,2),
 (true,![0,0,0,0,-1,-1,-1,0],2,1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem eq27 : iter stage26 = stage27 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem final_state : iter^[27] base = stage27 := by
  change iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (iter (stage0))))))))))))))))))))))))))) = stage27
  rw [eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8,eq9,eq10,eq11,eq12,eq13,eq14,eq15,eq16,eq17,eq18,eq19,eq20,eq21,eq22,eq23,eq24,eq25,eq26,eq27]
end LiuA.D7
end

/- Skew -/
section
namespace LiuA
namespace Skew
variable {K : Type} [CommRing K]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
abbrev V (K : Type) := Fin 14 → K
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
def M (t : K) : Module.End K (V K) where
  toFun v := ![t*v 8, v 0-t*v 7, v 1, v 2, v 3, v 4, v 5, -v 8, -v 9, -v 10,
    -v 11, -v 12, -v 13-v 6, v 5]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
def cart : Module.End K (V K) where
  toFun v := ![0,v 1,0,0,0,0,0,0,-v 8,0,0,0,0,0]
  map_add' x y := by funext i; fin_cases i <;> simp ; ring
  map_smul' c x := by funext i; fin_cases i <;> simp

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
def v2 : V K := ![0,1,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
def v5 : V K := ![0,0,0,0,1,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem cycle (t : K) : (M t ^ 12) v2 = (-4*t) • v2 := by
  funext i
  fin_cases i <;> simp [pow_succ,mul_apply_eq_comp,M,v2] <;> ring
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem shift (t : K) : (M t ^ 3) v2 = v5 := by
  funext i
  fin_cases i <;> simp [pow_succ,mul_apply_eq_comp,M,v2,v5]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem entry (t : K) : (M t ^ 27) v2 = (16*t^2) • v5 := by
  rw [show 27=3+(12+12) by decide,pow_add,pow_add,mul_apply_eq_comp,mul_apply_eq_comp,
    cycle,map_smul,cycle,map_smul,map_smul,shift,smul_smul]
  congr 1
  ring
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem commutator (t : K) : ((M t ^ 27 * (cart (K := K)) - (cart (K := K)) * M t ^ 27 : Module.End K (V K)) v2) 4 = 16*t^2 := by
  have he : (cart : Module.End K (V K)) v2 = v2 := by
    funext i; fin_cases i <;> simp [cart,v2]
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,he,entry]
  simp [cart,v5]
end Skew
end LiuA
end

/- Adjoint -/
section
namespace LiuA.Skew
set_option maxHeartbeats 1400000 in
def ad {S : Type} [Ring S] (x y : S) := x*y-y*x
set_option maxHeartbeats 1400000 in
theorem ad3 {S : Type} [Ring S] (hs : (3 : S) = 0) (x : S) :
    (ad x)^[3] = ad (x^3) := by
  funext y
  change ad x (ad x (ad x y)) = ad (x^3) y
  unfold ad
  calc
    _ = x^3*y - y*x^3 + 3*(x*y*x^2-x^2*y*x) := by noncomm_ring
    _ = _ := by rw [hs,zero_mul,add_zero]
set_option maxHeartbeats 1400000 in
theorem ad27 {S : Type} [Ring S] (hs : (3 : S) = 0) (x : S) :
    (ad x)^[27] = ad (x^27) := by
  rw [show 27 = 3*(3*3) by decide,Function.iterate_mul,ad3 hs,Function.iterate_mul,ad3 hs,
    ad3 hs,← pow_mul,← pow_mul]
variable {k : Type} [Field k] [CharP k 3]
open PowerSeries
set_option maxHeartbeats 1400000 in
theorem obstruction (a : k) (ha : a ≠ 0) :
    coeff 2 ((((ad (M (X * C a)))^[27]) (cart (K := PowerSeries k))) v2 4) ≠ 0 := by
  have hs : (3 : Module.End (PowerSeries k) (V (PowerSeries k))) = 0 := by
    have h3 := CharP.cast_eq_zero k 3
    have hh := congrArg (algebraMap k (Module.End (PowerSeries k) (V (PowerSeries k)))) h3
    rw [map_natCast,map_zero,Nat.cast_ofNat] at hh
    exact hh
  rw [ad27 hs,ad,commutator,mul_pow,← map_pow,← mul_assoc,mul_comm (16 : PowerSeries k),
    mul_assoc]
  have h3 : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h16 : (16 : k) = 1 := by calc
    (16 : k) = 5*3+1 := by ring
    _ = _ := by rw [h3,mul_zero,zero_add]
  rw [coeff_X_pow_mul (d := 0) (n := 2)]
  simp [h16,ha]
end LiuA.Skew
end

/- D7Entry -/
section
namespace LiuA.D7
open PowerSeries
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1200000 in
theorem entry (h3 : (3:K) = 0) (t : K) :
    ((bracket (MD t))^[27] (cartVec K diagonal2)).2 entry52 = t^2 := by
  rw [← (iter_eval h3 t 27).2,final_state]
  have hn : entry52 ≠ ![2,1,1,0,2,2,1,0] := by decide
  have he : entry52 = ![0,0,0,0,-1,-1,-1,0] := by decide
  simp +decide [entry52,stage27,eval,value,val,vec,rootVec,hn,he]
set_option maxHeartbeats 1200000 in
theorem matrix_match (h3 : (3:K) = 0) (t : K) :
    ((bracket (MD t))^[27] (cartVec K diagonal2)).2 entry52 =
    ((Skew.M t ^ 27 * (Skew.cart (K := K)) - (Skew.cart (K := K)) * Skew.M t ^ 27 :
      Module.End K (Skew.V K)) Skew.v2) 4 := by
  have h16 : (16:K) = 1 := by
    calc
      (16:K) = 5*3+1 := by ring
      _ = _ := by rw [h3,mul_zero,zero_add]
  rw [entry h3,Skew.commutator,h16,one_mul]
variable {k : Type} [Field k] [CharP k 3]
set_option maxHeartbeats 1200000 in
theorem nonzero (a : k) (ha : a ≠ 0) :
    coeff 2 (((bracket (MD (X * C a)))^[27] (cartVec (PowerSeries k) diagonal2)).2 entry52) ≠ 0 := by
  rw [matrix_match charThree,Skew.commutator,mul_pow,← map_pow,← mul_assoc,
    mul_comm (16 : PowerSeries k),mul_assoc]
  have h3 : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h16 : (16 : k) = 1 := by calc
    (16:k) = 5*3+1 := by ring
    _ = _ := by rw [h3,mul_zero,zero_add]
  rw [coeff_X_pow_mul (d := 0) (n := 2)]
  simp [h16,ha]
end LiuA.D7
end

/- D7Lead -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
theorem large23 (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (n : ℕ) (b : R)
    (hr : D b b = 1) (hh : ht b = 23+n) : 2 < wt κ b := by
  induction n generalizing b with
  | zero =>
    have hm := cover23 _ hr (by omega)
    unfold Bound at hk
    simp [roots23] at hm
    rcases hm with rfl|rfl <;> simp [wt,Fin.sum_univ_eight] <;> omega
  | succ n ih =>
    have hns (i : Fin 8) : b ≠ e i := by intro he; rw [he,hte] at hh; omega
    obtain ⟨i,_,hp⟩ := pred_root _ hr (sign b hr (by omega)) hns
    refine lt_of_lt_of_le (ih _ hp ?_) (down κ b i)
    rw [ht_sub,hte]; omega
set_option maxHeartbeats 1800000 in
theorem md_coeff (a : k) (b : R) :
    coeff 0 ((MD (X*C a)).2 b) = (by classical exact if off3 b then 1 else 0) ∧
    coeff 1 ((MD (X*C a)).2 b) = (if b = r21102221 then a else 0) ∧
    coeff 2 ((MD (X*C a)).2 b) = 0 := by
  classical
  rw [md_coord]
  split_ifs <;> simp [coeff_X]
set_option maxHeartbeats 1800000 in
theorem neg_position (b : R) (h : ∃ i, b = -e i) : ht b = -1 ∧ b 3 ≤ 0 ∧
    (¬ Below (-1) b 0 → off3 b) := by
  obtain ⟨i,rfl⟩ := h
  rw [ht_neg,hte]
  refine ⟨rfl,by simp [e]; split <;> omega,fun hn => ⟨i,?_,rfl⟩⟩
  intro he
  subst i; apply hn
  right; rw [ht_neg,hte]; simp [e]
set_option maxHeartbeats 1800000 in
theorem lead_d7 (κ : Fin 8 → ℕ) (hk : ¬ Bound κ) (v : Space (PowerSeries k))
    (hf : Fits κ v) (hs : Standard v) :
    Lead (-1) v (MD (X*C (coeff 1 (v.2 r21102221)))) := by
  classical
  constructor
  · intro i j hj
    rw [MD,lin_cart]
    have h0 : ht 0 = 0 := by simp [ht]
    by_cases he : j = 0
    · subst j; simp [hs.1 i]
    have hb : Below (-1) 0 j := Or.inl (by rw [h0]; omega)
    have ha : ¬ Above (-1) 0 j := by simp only [Above,h0,Pi.zero_apply]; omega
    simp [ha,hb]
  intro b hr j hj
  obtain ⟨h0,h1,h2⟩ := md_coeff (coeff 1 (v.2 r21102221)) b
  have he : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases he with rfl|rfl|rfl
  · rw [h0,coeff_zero_eq_constantCoeff_apply,hs.2,xi]
    by_cases he : ∃ i, b = -e i
    · obtain ⟨ht',hn,hf'⟩ := neg_position b he
      have ha : ¬ Above (-1) b 0 := by unfold Above; omega
      exact ⟨fun h => False.elim (ha h),fun h => by rw [ite_eq_left he,ite_eq_left (hf' h)]⟩
    have hg : ¬ off3 b := by rintro ⟨i,_,hi⟩; exact he ⟨i,hi⟩
    simp [he,hg]
  · rw [h1]
    by_cases he : b = r21102221
    · subst b
      have ha : ¬ Above (-1) r21102221 1 := by unfold Above; decide
      simp [ha]
    rw [ite_eq_right he]
    have hz (h : 11 ≤ ht b) : coeff 1 (v.2 b) = 0 :=
      Classical.byContradiction fun he' => he (top κ hk v hf b hr h he')
    exact ⟨fun h => ⟨hz (by unfold Above at h; omega),rfl⟩,fun h => hz (by unfold Below at h; omega)⟩
  · rw [h2]
    have hz (h : 23 ≤ ht b) : coeff 2 (v.2 b) = 0 :=
      X_pow_dvd_iff.mp (hf _ hr) 2 (large23 κ hk (ht b - 23).toNat b hr (by omega))
    exact ⟨fun h => ⟨hz (by unfold Above at h; omega),rfl⟩,fun h => hz (by unfold Below at h; omega)⟩
end LiuA
end

/- Necessity -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k] [CharP k 3]
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem force_bound (κ : Fin 8 → ℕ) (v : Space (PowerSeries k)) (hf : Fits κ v)
    (hs : Standard v) (hd : detect v ≠ 0) (hn : Nil27 v) : Bound κ := by
  by_contra hk
  let a := coeff 1 (v.2 r21102221)
  have ha : a ≠ 0 := top_nonzero κ hk v hf hd
  have h : Lead (-1) v (MD (X*C a)) := lead_d7 κ hk v hf hs
  have hiter := h.ad (lead_cart diagonal2) 27
  have hcoord := (hiter.2 entry52 (by decide) 2 (by decide)).2
    (show ¬ Below (-(27:ℤ)) entry52 2 by unfold Below; decide)
  apply D7.nonzero a ha
  rw [← hcoord,hn _ (support_cart _)]
  exact map_zero _
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
def Allowed (κ : Fin 8 → ℕ) :=
  (∑ i, θ i * (κ i : ℤ)) ≤ 1 ∨ (∃ j : ℕ, κ = ![0,1,0,0,0,0,0,j]) ∨
        κ = ![0,0,1,0,0,0,0,0]
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem necessary_standard (κ : Fin 8 → ℕ) (v : Space (PowerSeries k)) (hf : Fits κ v)
    (hs : Standard v) (hd : detect v ≠ 0) (hn : Nil27 v) : Allowed κ :=
  classify κ v hf hd (force_bound κ v hf hs hd hn)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem necessary_norm (c : PowerSeries k) (hc : c.order = 1) (κ : Fin 8 → ℕ)
    (w : List (R × PowerSeries k)) (hw : Normalized w)
    (hf : Fits κ (w.foldl step (0,datum c))) : Allowed κ := by
  apply necessary_standard κ _ hf _ (jet_nonzero _ hc w hw)
    (nil_any c w (fun p hp => (hw p hp).1))
  suffices h : ∀ v : Space (PowerSeries k), Standard v → Standard (w.foldl step v) from
    h _ (const_init c hc)
  clear hf
  induction w with
  | nil => exact fun _ hv => hv
  | cons p ps ih =>
    intro v hv
    exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _
      (const_step v hv p.1 p.2 (hw p (by simp)).2)
end LiuA
end

/- Jets -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1500000 in
noncomputable def jets (v : Space (PowerSeries k)) : SeqV k := fun n =>
  (fun i => coeff n (v.1 i),fun b => coeff n (v.2 b))
set_option maxHeartbeats 1500000 in
theorem jets_good (v : Space (PowerSeries k)) (hv : Supported v) : Good (jets v) := by
  intro n b hb
  simp [jets,hv _ hb]
set_option maxHeartbeats 1500000 in
theorem jets_zero (v : Space (PowerSeries k)) : jets v 0 = red v := by
  apply Prod.ext <;> funext i <;> simp [jets,red]
set_option maxHeartbeats 1500000 in
theorem fits_clip (κ : Fin 8 → ℕ) (v : Space (PowerSeries k)) : Fits κ v ↔ Clip κ (jets v) := by
  constructor
  · intro h n b hb hn
    exact X_pow_dvd_iff.mp (h b hb) n (by change n < (wtZ κ b).toNat; omega)
  · intro h b hb
    apply X_pow_dvd_iff.mpr
    intro n hn
    change n < (wtZ κ b).toNat at hn
    exact h n b hb (by omega)
set_option maxHeartbeats 1500000 in
theorem coeff_const_mul (z : k) (n : ℕ) (u : PowerSeries k) :
    coeff n (C z * u) = z * coeff n u := by simp
set_option maxHeartbeats 1500000 in
theorem coeff_int_mul (z : ℤ) (n : ℕ) (u : PowerSeries k) :
    coeff n ((z : PowerSeries k) * u) = (z : k) * coeff n u := by
  simpa only [map_intCast] using coeff_const_mul (z:k) n u
set_option maxHeartbeats 1500000 in
theorem coeff_mul_int (z : ℤ) (n : ℕ) (u : PowerSeries k) :
    coeff n (u * (z : PowerSeries k)) = coeff n u * (z : k) := by
  rw [mul_comm,coeff_int_mul,mul_comm]
set_option maxHeartbeats 1500000 in
theorem jets_step (a : R) (z : k) (v : Space (PowerSeries k)) :
    jets (step v (a,C z)) = actS (jets v) a z := by
  funext n
  apply Prod.ext
  · funext i
    simp only [jets,actS,step,map_sub,coeff_mul_int,coeff_const_mul]
  funext b
  simp only [jets,actS,step,apply_ite (coeff n),map_add,map_sub,map_zero,
    ← map_pow,coeff_const_mul,map_sum,coeff_int_mul]
  split_ifs <;> simp
set_option maxHeartbeats 1500000 in
theorem jets_add (n : ℕ) (v w : Space (PowerSeries k)) :
    jets (v+w) n = jets v n + jets w n := by
  apply Prod.ext <;> funext i <;> simp [jets]
set_option maxHeartbeats 1500000 in
theorem jets_small (a : R) (ha : D a a = 1) (z : PowerSeries k) (hz : constantCoeff z = 0)
    (v : Space (PowerSeries k)) (hv : Supported v) :
    jets (step v (a,z)) 1 = jets v 1 + bracket (coeff 1 z • rootVec k a) (red v) := by
  have hs (w : Space (PowerSeries k)) : jets (z • w) 1 = coeff 1 z • red w := by
    apply Prod.ext <;> funext i <;> simp [jets,red,linear_coeff _ _ hz]
  have hq (w : Space (PowerSeries k)) : jets (z^2 • w) 1 = 0 := by
    rw [pow_two,mul_smul,hs]
    apply Prod.ext <;> funext i <;> simp [red,hz]
  have hd : red (der a v) = der a (red v) := by
    apply Prod.ext <;> funext i <;>
      simp [der,red,tor,eps,apply_ite (constantCoeff (R := k)),map_sum]
  rw [step_exp _ ha _ hv,jets_add,jets_add,hs,hq,add_zero,hd,br_smul_l,bracket_root _ ha]
end LiuA
end

/- Functional -/
section
namespace LiuA
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
def functional (v : Space k) :=
  2 * v.2 r21102221 - 2 * v.2 r21112211 + v.2 r21212111 +
    v.2 r21212210 + v.2 r31212110 + v.2 r32212100
set_option maxHeartbeats 1600000 in
theorem func_add (v w : Space k) :
    functional (v+w) = functional v + functional w := by simp [functional]; ring
set_option maxHeartbeats 1600000 in
theorem func_smul (z : k) (v : Space k) :
    functional (z • v) = z * functional v := by simp [functional]; ring
set_option maxHeartbeats 1600000 in
theorem delta_root (a b : R) (ha : D a a = 1) (hb : D b b = 1) :
    (bracket (rootVec k a) (0,datum (0:k))).2 b = Z11 0 (spike a 1) b := by
  rw [bracket_root _ ha,← tangent a b ha]
  simp [der,tor,eps,datum,xi,hb]
set_option maxHeartbeats 1600000 in
theorem kill (v : Space k) (hv : Supported v) :
    functional (bracket v (0,datum (0:k))) = 0 := by
  refine span_ind (fun x => functional (bracket x (0,datum (0:k))) = 0) v hv ?_ ?_ ?_ ?_
  · intro a
    rw [cart_action]
    simp +decide [functional,datum]
  · intro a ha
    rw [functional,delta_root _ _ ha (by decide),delta_root _ _ ha (by decide),
      delta_root _ _ ha (by decide),delta_root _ _ ha (by decide),
      delta_root _ _ ha (by decide),delta_root _ _ ha (by decide)]
    exact detects 0 (spike a 1)
  · intro v w h g; rw [br_add_l,func_add,h,g,add_zero]
  · intro z v h; rw [br_smul_l,func_smul,h,mul_zero]
end LiuA
end

/- UndoWord -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
abbrev SeriesWord (k : Type) [Field k] := List (R × PowerSeries k)
set_option maxHeartbeats 1400000 in
noncomputable def constp (p : R × PowerSeries k) := (p.1,C (constantCoeff p.2))
set_option maxHeartbeats 1400000 in
noncomputable def inversep (p : R × PowerSeries k) := (p.1,-C (constantCoeff p.2))
set_option maxHeartbeats 1400000 in
noncomputable def back (w : SeriesWord k) := w.reverse.map inversep
set_option maxHeartbeats 1400000 in
def validWord (w : SeriesWord k) := ∀ p ∈ w, D p.1 p.1 = 1
set_option maxHeartbeats 1400000 in
theorem back_valid (w : SeriesWord k) (hw : validWord w) : validWord (back w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hw q (List.mem_reverse.mp hq)
set_option maxHeartbeats 1400000 in
theorem sfold (w : SeriesWord k) (v : Space (PowerSeries k)) (hv : Supported v) :
    Supported (w.foldl step v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons p ps ih => exact ih _ (supported_step _ _)
set_option maxHeartbeats 1400000 in
theorem back_cancel (w : SeriesWord k) (hw : validWord w)
    (v : Space (PowerSeries k)) (hv : Supported v) :
    (back w).foldl step ((w.map constp).foldl step v) = v ∧
    (w.map constp).foldl step ((back w).foldl step v) = v := by
  induction w generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have hp := hw p (by simp)
    have hs : validWord ps := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have he : back (p::ps) = back ps ++ [inversep p] := by simp [back]
    rw [he,List.map_cons,List.foldl_cons,List.foldl_append,(ih hs _ (supported_step _ _)).1,
      List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    simp only [inversep,constp,step_add _ hp,add_neg_cancel,neg_add_cancel,step_zero _ hv,
      step_zero _ (sfold _ _ hv)]
    exact ⟨trivial,(ih hs v hv).2⟩
set_option maxHeartbeats 1400000 in
theorem const_bruhat (h3 : (3:k) = 0) (w : SeriesWord k) (hw : validWord w)
    (v : Space (PowerSeries k)) (hv : Supported v) :
    Bruhat (jets v) (jets ((w.map constp).foldl step v)) := by
  have h (l : SeriesWord k) (hl : validWord l) (u : Space (PowerSeries k))
      (hb : Bruhat (jets v) (jets u)) :
      Bruhat (jets v) (jets ((l.map constp).foldl step u)) := by
    induction l generalizing u with
    | nil => exact hb
    | cons p ps ih =>
      rw [List.map_cons,List.foldl_cons]
      apply ih (fun q hq => hl _ (List.mem_cons_of_mem _ hq))
      rw [constp,jets_step]
      exact hb.extend h3 (jets_good v hv) _ (hl p (by simp)) _
  exact h w hw v (Bruhat.refl _)
set_option maxHeartbeats 1400000 in
theorem recover_fits [CharP k 3] (κ : Fin 8 → ℕ) (w : SeriesWord k) (hw : validWord w)
    (v : Space (PowerSeries k)) (hv : Supported v) (hf : Fits κ v)
    (hs : Negative (red ((back w).foldl step v))) : Fits κ ((back w).foldl step v) := by
  have h3 : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h := const_bruhat h3 w hw _ (sfold (back w) v hv)
  rw [(back_cancel w hw v hv).2] at h
  apply (fits_clip _ _).mpr
  exact bruhat_clip _ h (jets_good _ (sfold _ _ hv)) (by rw [jets_zero]; exact hs)
    ((fits_clip _ _).mp hf)
end LiuA
end

/- Tangent -/
section
namespace LiuA
open PowerSeries
variable {k : Type} [Field k] [CharP k 3]
set_option maxHeartbeats 1600000 in
def Tang (v u : Space (PowerSeries k)) : Prop :=
  red v = red u ∧ ∃ X : Space k, Supported X ∧
    jets v 1 = jets u 1 + bracket X (red u)
omit [CharP k 3] in
set_option maxHeartbeats 1600000 in
theorem red_supp (u : Space (PowerSeries k)) (hu : Supported u) : Supported (red u) := by
  intro b hb; simp [red,hu b hb]
set_option maxHeartbeats 1600000 in
theorem tang_const (a : R) (ha : D a a = 1) (z : k) (v u : Space (PowerSeries k))
    (hu : Supported u) (ht : Tang v u) : Tang (step v (a,C z)) (step u (a,C z)) := by
  have h3 : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have hm := morph_step h3 a ha z
  obtain ⟨he,Y,hy,hj⟩ := ht
  refine ⟨by rw [red_step,red_step,he],step Y (a,z),supported_step _ _,?_⟩
  rw [jets_step,jets_step,red_step]
  simp only [actS,redp,constantCoeff_C]
  rw [hj]
  have h := hm.add _ _ (jets_good u hu 1) (support_br Y _ (red_supp _ hu))
  have g := hm.br Y _ hy (red_supp _ hu)
  rw [h,g]
omit [CharP k 3] in
set_option maxHeartbeats 1600000 in
theorem tang_small (a : R) (ha : D a a = 1) (z : PowerSeries k) (hz : constantCoeff z = 0)
    (v u : Space (PowerSeries k)) (hv : Supported v) (ht : Tang v u) :
    Tang (step v (a,z)) u := by
  obtain ⟨he,Y,hy,hj⟩ := ht
  refine ⟨?_,Y + coeff 1 z • rootVec k a,supp_add hy (supp_smul _ (support_root a ha)),?_⟩
  · rw [red_step,redp,hz,step_zero _ (red_supp v hv),he]
  · rw [jets_small a ha z hz v hv,hj,he,br_add_l,add_assoc]
set_option maxHeartbeats 1600000 in
theorem tang_letter (a : R) (ha : D a a = 1) (z : PowerSeries k)
    (v u : Space (PowerSeries k)) (hu : Supported u) (ht : Tang v u) :
    Tang (step v (a,z)) (step u (a,C (constantCoeff z))) := by
  have h := tang_const a ha (constantCoeff z) v u hu ht
  have g := tang_small a ha (z-C (constantCoeff z)) (by simp) _ _ (supported_step _ _) h
  rwa [step_add _ ha,show C (constantCoeff z) + (z - C (constantCoeff z)) = z by abel] at g
set_option maxHeartbeats 1600000 in
theorem tang_fold (w : SeriesWord k) (hw : validWord w)
    (v u : Space (PowerSeries k)) (hu : Supported u) (ht : Tang v u) :
    Tang (w.foldl step v) ((w.map constp).foldl step u) := by
  induction w generalizing v u with
  | nil => exact ht
  | cons p ps ih =>
    exact ih (fun q hq => hw _ (List.mem_cons_of_mem _ hq)) _ _ (supported_step _ _)
      (tang_letter p.1 (hw p (by simp)) p.2 _ _ hu ht)
set_option maxHeartbeats 1600000 in
theorem tang_back (w : SeriesWord k) (hw : validWord w) (u : Space (PowerSeries k))
    (hu : Supported u) : Tang ((back w).foldl step (w.foldl step u)) u := by
  have h := tang_fold w hw u u hu ⟨rfl,0,fun _ _ => rfl,by rw [br_zero_l,add_zero]⟩
  have g := tang_fold (back w) (back_valid _ hw) _ _ (sfold _ u hu) h
  have he : (back w).map constp = back w := by
    rw [back,List.map_map]
    have hc : constp ∘ inversep (k:=k) = inversep := by
      funext p; simp [Function.comp,constp,inversep]
    rw [hc]
  rwa [he,(back_cancel w hw u hu).1] at g
end LiuA
end

/- Suff -/
section
namespace LiuA
variable {k : Type} [Field k] [CharP k 3]

set_option maxHeartbeats 800000 in
theorem suff (c : PowerSeries k) (hc : PowerSeries.order c = 1) (κ : Fin 8 → ℕ)
    (hl : (∑ i, θ i * (κ i : ℤ)) ≤ 1 ∨
        (∃ j : ℕ, κ = ![0,1,0,0,0,0,0,j]) ∨
        κ = ![0,0,1,0,0,0,0,0]) : Attained c κ := by
  rcases hl with h|⟨j,rfl⟩|rfl
  · refine ⟨[], by simp, fun b _ => ?_⟩
    change PowerSeries.X ^ wt κ b ∣ datum c b
    rw [datum]
    split
    next he =>
      obtain ⟨i,rfl⟩ := he
      simp [wt,e,ite_mul]
    next =>
      split
      next he =>
        subst b
        have hd := PowerSeries.X_pow_order_dvd (φ := c)
        rw [hc] at hd
        exact dvd_trans (pow_dvd_pow _ (by simp [wt]; omega)) hd
      · exact dvd_zero _
  · apply certify c hc _ single verify.2.1
    intro x hx
    have hs := List.all_eq_true.mp verify.2.2.2 x hx
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    have hn : x.1 7 * (j : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.2 (Int.natCast_nonneg _)
    simp [wt,Fin.sum_univ_eight]
    omega
  · apply certify c hc _ word verify.1
    intro x hx
    have hs := List.all_eq_true.mp verify.2.2.1 x hx
    simp only [decide_eq_true_eq] at hs
    simp [wt,Fin.sum_univ_eight]
    omega
end LiuA
end

/- Finish -/
section
namespace LiuA
variable {k : Type} [Field k] [CharP k 3]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem necessary (c : PowerSeries k) (hc : c.order = 1) (κ : Fin 8 → ℕ)
    (hwit : Attained c κ) : Allowed κ := by
  obtain ⟨w,hw,hf⟩ := hwit
  let v := w.foldl step (0,datum c)
  let u := (back w).foldl step v
  have hs : Supported v := sfold _ _ (datum_support c)
  have hnil : Nil27 u := nil_fold v hs (nil_any c w hw) charThree (back w) (back_valid w hw)
  have ht : Tang u (0,datum c) := tang_back w hw _ (datum_support c)
  obtain ⟨he,Y,hy,hj⟩ := ht
  rw [red_initial c hc] at he hj
  have hn : Negative (red u) := by rw [he]; exact neg_initial
  have hfit : Fits κ u := recover_fits κ w hw v hs hf hn
  have hstd : Standard u := by
    constructor
    · intro i; exact congrFun (congrArg Prod.fst he) i
    intro b
    have hb : PowerSeries.constantCoeff (u.2 b) = datum (0:k) b :=
      congrFun (congrArg Prod.snd he) b
    rw [hb]; simp [datum,xi]
  have hd : detect u ≠ 0 := by
    change functional (jets u 1) ≠ 0
    rw [hj,func_add,kill _ hy,add_zero]
    exact jet_nonzero c hc [] (by simp [Normalized])
  exact necessary_standard κ u hfit hstd hd hnil
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem result (c : PowerSeries k) (hc : c.order = 1) (κ : Fin 8 → ℕ) :
    Attained c κ ↔ Allowed κ := ⟨necessary c hc κ,suff c hc κ⟩
end LiuA
end
