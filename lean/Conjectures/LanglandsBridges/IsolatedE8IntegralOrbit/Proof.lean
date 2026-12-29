import Conjectures.LanglandsBridges.IsolatedE8IntegralOrbit.Algebra
import Mathlib.Algebra.Module.End
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 45.12(3), pp. 2581–2583.
   The root signs and indices are those of the frozen statement.
   All finite certificates use kernel reduction. -/

/- Extension -/
section
namespace LiuA45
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
end LiuA45
end

/- BaseChange -/
section
namespace LiuA45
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
end LiuA45
end

/- Restricted -/
section
namespace LiuA45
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
end LiuA45
end

/- Separate -/
section
namespace LiuA45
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
end LiuA45
end

/- Natural -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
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
end LiuA45
end

/- Swap -/
section
namespace LiuA45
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
end LiuA45
end

/- WeylCoord -/
section
namespace LiuA45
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
end LiuA45
end

/- Reduction -/
section
namespace LiuA45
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
end LiuA45
end

/- WeylWord -/
section
namespace LiuA45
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
end LiuA45
end

/- Lift -/
section
namespace LiuA45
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
end LiuA45
end

/- Scale -/
section
namespace LiuA45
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
end LiuA45
end

/- RankOne -/
section
namespace LiuA45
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
end LiuA45
end

/- Paths -/
section
namespace LiuA45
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
end LiuA45
end

/- Bruhat -/
section
namespace LiuA45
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
end LiuA45
end

/- Decompose -/
section
namespace LiuA45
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
end LiuA45
end

/- Exchange -/
section
namespace LiuA45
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
end LiuA45
end

/- Stabilizes -/
section
namespace LiuA45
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
end LiuA45
end

/- Clip -/
section
namespace LiuA45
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
end LiuA45
end

/- Jets -/
section
namespace LiuA45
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
end LiuA45
end

/- UndoWord -/
section
namespace LiuA45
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
end LiuA45
end

/- Tangent -/
section
namespace LiuA45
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
end LiuA45
end


section
namespace LiuA45
variable {K : Type} [CommRing K]

theorem cart_action (t : R) (v : Space K) : bracket (cartVec K t) v =
    ((0,fun b => (H b t : K) * v.2 b) : Space K) := by
  have hz : ∑ c ∈ rootSet, (cartVec K t).2 c • der c v = 0 := by simp [cartVec]
  rw [bracket,hz,add_zero]
  simp only [tor_cart]
theorem ht_add (a b : R) : ht (a+b) = ht a + ht b := by simp [ht,Finset.sum_add_distrib]
end LiuA45
end

/- Orbit -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
abbrev Point (k : Type) := Space (PowerSeries k)
set_option maxHeartbeats 1600000 in
abbrev Wd (k : Type) := List (R × PowerSeries k)
set_option maxHeartbeats 1600000 in
def bound (m : ℕ) (v : Point k) :=
  (∀ i, X ^ m ∣ v.1 i) ∧ ∀ b : R, D b b = 1 → X ^ ((m : ℤ) + b 2).toNat ∣ v.2 b
set_option maxHeartbeats 1600000 in
def same (u w : Wd k) := ∀ (m : ℕ) (v : Point k),
  bound m (u.foldl step v) ↔ bound m (w.foldl step v)
set_option maxHeartbeats 1600000 in
def highSet (S : Finset R) := ∀ b : R, b ∈ S ↔ D b b = 1 ∧ 1 < b 2
set_option maxHeartbeats 1600000 in
abbrev Idx (S : Finset R) := Fin 3 × ↥S
set_option maxHeartbeats 1600000 in
noncomputable def level {S : Finset R} (z : Idx S → k) (j : Fin 3) : Wd k :=
  S.attach.toList.map fun a => (a.val,C (z (j,a)) * X ^ (j.val + 1))
set_option maxHeartbeats 1600000 in
noncomputable def word {S : Finset R} (z : Idx S → k) : Wd k :=
  (List.finRange 3).flatMap (level z)
set_option maxHeartbeats 1600000 in
def active {S : Finset R} (z : Idx S → k) := ∀ (j : Fin 3) (a : ↥S),
  a.val 2 ≤ (j.val : ℤ) + 1 → z (j,a) = 0
set_option maxHeartbeats 1600000 in
def ok (c : PowerSeries k) {S : Finset R} (z : Idx S → k) :=
  active z ∧ bound 0 ((word z).foldl step (0,datum c))

set_option maxHeartbeats 1600000 in
theorem reach (w : Wd k) (hw : validWord w) (v : Point k) (hv : Supported v) :
    ∃ u : Point k, Supported u ∧ w.foldl step u = v := by
  induction w with
  | nil => exact ⟨v,hv,rfl⟩
  | cons p ps ih =>
    obtain ⟨u,hu,he⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    refine ⟨step u (p.1,-p.2),supported_step _ _,?_⟩
    rcases p with ⟨a,z⟩
    dsimp only
    have ha : D a a = 1 := hw (a,z) (by simp)
    rw [List.foldl_cons,step_add a ha,neg_add_cancel,step_zero u hu,he]
set_option maxHeartbeats 1600000 in
theorem valid_level {S : Finset R} (hs : highSet S) (z : Idx S → k) (j : Fin 3) :
    validWord (level z j) := by
  intro p hp
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  exact ((hs a.val).mp a.property).1
set_option maxHeartbeats 1600000 in
theorem valid_flat {S : Finset R} (hs : highSet S) (z : Idx S → k) (l : List (Fin 3)) :
    validWord (l.flatMap (level z)) := by
  intro p hp
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hp
  exact valid_level hs z j _ h
set_option maxHeartbeats 1600000 in
theorem coeff_first (n : ℕ) (z u : PowerSeries k) (hz : X^n ∣ z) :
    coeff n (z*u) = coeff n z * constantCoeff u := by
  obtain ⟨r,rfl⟩ := hz
  have h (s : PowerSeries k) : coeff n (X^n*s) = constantCoeff s := by
    simpa using (coeff_X_pow_mul (d:=0) (n:=n) (p:=s))
  rw [mul_assoc,h,h,map_mul]
set_option maxHeartbeats 1600000 in
theorem bound_cart (b : R) : bound 0 (cartVec (PowerSeries k) b) := by
  constructor
  · intro i; simp
  intro a _
  exact dvd_zero _
end LiuA45.Orbit
end

/- FirstOrder -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
def Small (n : ℕ) (w : Wd k) := ∀ p ∈ w, D p.1 p.1 = 1 ∧ X^n ∣ p.2
set_option maxHeartbeats 1800000 in
theorem positive_zero (n : ℕ) (hn : 0 < n) (z : PowerSeries k) (hz : X^n ∣ z) :
    constantCoeff z = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact X_pow_dvd_iff.mp hz 0 hn
set_option maxHeartbeats 1800000 in
theorem reduce_one (n : ℕ) (hn : 0 < n) (v : Point k) (hv : Supported v)
    (a : R) (z : PowerSeries k) (hz : X^n ∣ z) :
    red (step v (a,z)) = red v := by
  rw [red_step,redp,positive_zero _ hn _ hz,step_zero _ (red_supp v hv)]
set_option maxHeartbeats 1800000 in
theorem reduce_many (n : ℕ) (hn : 0 < n) (w : Wd k) (hw : Small n w)
    (v : Point k) (hv : Supported v) : red (w.foldl step v) = red v := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) _ (supported_step _ _)]
    exact reduce_one n hn v hv _ _ (hw p (by simp)).2
set_option maxHeartbeats 1800000 in
theorem leading_step (n : ℕ) (hn : 0 < n) (v : Point k) (a b d : R)
    (hb : D b b = 1) (hc : red v = cartVec k d)
    (z : PowerSeries k) (hz : X^n ∣ z) :
    coeff n ((step v (a,z)).2 b) =
      coeff n (v.2 b) - (if b = a then coeff n z else 0) * (H b d : k) := by
  have hv (r : R) : constantCoeff (v.2 r) = 0 := congrFun (congrArg Prod.snd hc) r
  have ht : constantCoeff (tor a v) = (H a d : k) := by
    rw [← tor_cart a d,← hc]
    simp [tor,map_sum,red]
  have he : coeff n (z^2*v.2 (-a)) = 0 := by
    rw [pow_two,mul_assoc,coeff_first _ _ _ hz,map_mul,hv,mul_zero,mul_zero]
  have hq : coeff n (z * tor a v) = coeff n z * (H a d : k) := by
    rw [coeff_first _ _ _ hz,ht]
  unfold tor H at hq
  simp only [step,hb,ite_true,map_add,apply_ite (coeff n),map_sub,map_zero,he,hq]
  by_cases hf : b = a
  · subst b; simp [zeroD,H,sub_eq_add_neg]
  simp only [ite_eq_right hf,add_zero,zero_mul,sub_zero]
  split_ifs <;> simp [coeff_first _ _ _ hz,hv]
set_option maxHeartbeats 1800000 in
noncomputable def shot (n : ℕ) (b : R) (p : R × PowerSeries k) :=
  if b = p.1 then coeff n p.2 else 0
set_option maxHeartbeats 1800000 in
theorem leading_fold (n : ℕ) (hn : 0 < n) (w : Wd k) (hw : Small n w)
    (v : Point k) (hv : Supported v) (b d : R) (hb : D b b = 1) (hc : red v = cartVec k d) :
    coeff n ((w.foldl step v).2 b) =
      coeff n (v.2 b) - (w.map (shot n b)).sum * (H b d : k) := by
  induction w generalizing v with
  | nil => simp
  | cons p ps ih =>
    have hp := (hw p (by simp)).2
    have ht : Small n ps := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rw [List.foldl_cons,ih ht _ (supported_step _ _) ((reduce_one _ hn _ hv _ _ hp).trans hc),
      leading_step _ hn _ _ _ _ hb hc _ hp,List.map_cons,List.sum_cons,shot]
    ring
end LiuA45.Orbit
end

/- Level -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1600000 in
theorem level_small (hs : highSet S) (z : Idx S → k) (j : Fin 3) (n : ℕ) (hn : n ≤ j.val+1) :
    Small n (level z j) := by
  intro p hp
  refine ⟨valid_level hs z j p hp,?_⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _
set_option maxHeartbeats 1600000 in
theorem sum_one {ι : Type} (f : ι → k) (l : List ι) (hl : l.Nodup)
    (a : ι) (ha : a ∈ l) (h : ∀ b, b ≠ a → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb,hn⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · have hz : (l.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact h i (by rintro rfl; contradiction)
      rw [hz,add_zero]
    · rw [h b (by rintro rfl; contradiction),zero_add,ih hn ha]
set_option maxHeartbeats 1600000 in
theorem level_shot (z : Idx S → k) (j : Fin 3) (a : ↥S) :
    ((level z j).map (shot (j.val+1) a.val)).sum = z (j,a) := by
  rw [level,List.map_map]
  rw [sum_one _ _ S.attach.nodup_toList a (by simp)]
  · simp [shot]
  intro b hb
  have he : a.val ≠ b.val := fun h => hb (Subtype.ext h.symm)
  simp [shot,he]
set_option maxHeartbeats 1600000 in
theorem tail_small (hs : highSet S) (z : Idx S → k) (j : Fin 3) (l : List (Fin 3))
    (hl : ∀ i ∈ l, j < i) : Small (j.val+2) (l.flatMap (level z)) := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
  have hh := hl i hi
  exact level_small hs z i _ (by omega) _ hp
set_option maxHeartbeats 1600000 in
theorem tail_shot (hs : highSet S) (z : Idx S → k) (j : Fin 3) (l : List (Fin 3))
    (hl : ∀ i ∈ l, j < i) (b : R) :
    ((l.flatMap (level z)).map (shot (j.val+1) b)).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  have h := X_pow_dvd_iff.mp (tail_small hs z j l hl _ hp).2 _ (Nat.lt_succ_self (j.val+1))
  simp [shot,h]
set_option maxHeartbeats 1600000 in
theorem suffix_small (hs : highSet S) (z : Idx S → k) (j : Fin 3) (l : List (Fin 3))
    (hl : ∀ i ∈ l, j < i) : Small (j.val+1) ((j::l).flatMap (level z)) := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
  have h : j ≤ i := by
    rcases List.mem_cons.mp hi with h | h
    · exact le_of_eq h.symm
    · exact (hl _ h).le
  exact level_small hs z i _ (by omega) _ hp
set_option maxHeartbeats 1600000 in
theorem suffix_lead (hs : highSet S) (z : Idx S → k) (j : Fin 3) (l : List (Fin 3))
    (hl : ∀ i ∈ l, j < i) (a : ↥S) (v : Point k) (hv : Supported v)
    (hc : red v = cartVec k a.val) :
    coeff (j.val+1) ((((j::l).flatMap (level z)).foldl step v).2 a.val) =
      coeff (j.val+1) (v.2 a.val) - z (j,a) * 2 := by
  have hr := ((hs a.val).mp a.property).1
  rw [leading_fold _ (by omega) _ (suffix_small hs z j l hl) _ hv _ _ hr hc,
    List.flatMap_cons,List.map_append,List.sum_append,level_shot,tail_shot hs z j l hl,add_zero,H,hr]
  norm_num
end LiuA45.Orbit
end

/- Unique -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] [CharP k 3] {S : Finset R}
set_option maxHeartbeats 1600000 in
def tests (u w : Wd k) := ∀ v : Point k, Supported v →
  bound 0 (u.foldl step v) → bound 0 (w.foldl step v)
omit [CharP k 3] in
set_option maxHeartbeats 1600000 in
theorem tests_cancel (p u w : Wd k) (hp : validWord p) (h : tests (p++u) (p++w)) :
    tests u w := by
  intro v hv hb
  obtain ⟨v',hs,he⟩ := reach p hp _ hv
  have e := h _ hs
  rw [List.foldl_append,List.foldl_append,he] at e
  exact e hb
omit [CharP k 3] in
set_option maxHeartbeats 1600000 in
theorem first_level_eq {z z' : Idx S → k} (j : Fin 3)
    (h : ∀ a, z (j,a) = z' (j,a)) : level z j = level z' j := by
  unfold level; simp only [h]
set_option maxHeartbeats 1600000 in
theorem suffix_unique (hs : highSet S) (z z' : Idx S → k) (hz : active z) (hz' : active z')
    (j : Fin 3) (l : List (Fin 3)) (hl : ∀ i ∈ l, j < i)
    (ht : tests ((j::l).flatMap (level z)) ((j::l).flatMap (level z'))) (a : ↥S) :
    z (j,a) = z' (j,a) := by
  by_cases hle : a.val 2 ≤ (j.val:ℤ)+1
  · rw [hz _ _ hle,hz' _ _ hle]
  let H := cartVec (PowerSeries k) a.val
  obtain ⟨v,hv,he⟩ := reach _ (valid_flat hs z (j::l)) H (support_cart _)
  have h0 : bound 0 (((j::l).flatMap (level z)).foldl step v) := by rw [he]; exact bound_cart _
  have h1 := ht _ hv h0
  have hc : red v = cartVec k a.val := by
    rw [← reduce_many _ (by omega) _ (suffix_small hs z j l hl) _ hv,he]
    apply Prod.ext <;> funext i <;> simp [red,H,cartVec]
  have hr := ((hs a.val).mp a.property).1
  have hd : j.val+1 < ((0:ℤ)+a.val 2).toNat := by omega
  have h := X_pow_dvd_iff.mp (h0.2 _ hr) _ hd
  have g := X_pow_dvd_iff.mp (h1.2 _ hr) _ hd
  rw [suffix_lead hs z j l hl a v hv hc] at h
  rw [suffix_lead hs z' j l hl a v hv hc] at g
  have h3 : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h2 : (2:k) ≠ 0 := by
    rw [show (2:k) = -1 from eq_neg_of_add_eq_zero_left (by rw [show (2:k)+1=3 by ring,h3])]
    simp
  exact mul_right_cancel₀ h2 ((sub_eq_zero.mp h).symm.trans (sub_eq_zero.mp g))
set_option maxHeartbeats 1600000 in
theorem canonical_unique (hs : highSet S) (z z' : Idx S → k) (hz : active z) (hz' : active z')
    (ht : tests (word z) (word z')) : z = z' := by
  have he : List.finRange 3 = [0,1,2] := by decide
  rw [word,word,he] at ht
  have h0 := suffix_unique hs z z' hz hz' 0 [1,2] (by decide) ht
  rw [List.flatMap_cons,List.flatMap_cons (f:=level z'),first_level_eq (z:=z) (z':=z') 0 h0] at ht
  have ht' := tests_cancel _ _ _ (valid_level hs z' 0) ht
  have h1 := suffix_unique hs z z' hz hz' 1 [2] (by decide) ht'
  rw [List.flatMap_cons,List.flatMap_cons (f:=level z'),first_level_eq (z:=z) (z':=z') 1 h1] at ht'
  have ht'' := tests_cancel _ _ _ (valid_level hs z' 1) ht'
  have h2 := suffix_unique hs z z' hz hz' 2 [] (by decide) ht''
  funext p
  obtain ⟨j,a⟩ := p
  fin_cases j
  · exact h0 a
  · exact h1 a
  · exact h2 a
end LiuA45.Orbit
end

/- Mono -/
section
namespace LiuA45.Orbit
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000 in
structure Mono (F : Space K → Space K) (w : List (Fin 8)) : Prop extends Lift F w where
  cart : ∀ v, (F v).1 = 0 ↔ v.1 = 0
set_option maxHeartbeats 1600000 in
theorem mono_id : Mono (K:=K) id [] := ⟨lift_id,fun _ => Iff.rfl⟩
set_option maxHeartbeats 1600000 in
theorem Mono.comp {F G : Space K → Space K} {u w : List (Fin 8)} (f : Mono F u) (g : Mono G w) :
    Mono (G ∘ F) (u++w) := ⟨f.toLift.comp g.toLift,fun v => (g.cart _).trans (f.cart v)⟩
set_option maxHeartbeats 1600000 in
theorem mono_scale (i : Fin 8) (u : Kˣ) : Mono (scale i u) [] :=
  ⟨lift_scale i u,fun _ => Iff.rfl⟩
set_option maxHeartbeats 1600000 in
theorem mono_weyl (h3 : (3:K) = 0) (i : Fin 8) (a : R) (ha : D a a = 1)
    (he : ∀ b, reflR a b = reflR (e i) b) : Mono (weyl (K:=K) a) [i] := by
  refine ⟨lift_weyl h3 i a ha he,?_⟩
  intro v
  constructor
  · intro hz
    have h (i : Fin 8) : v.1 i = tor a v * (a i : K) := by
      apply sub_eq_zero.mp
      rw [← weyl_cart a ha,hz]; rfl
    have hh : (∑ i, (a i : K) * (H a (e i) : K)) = 2 := by
      have g := congrArg (fun x : ℤ => (x : K)) (sum_pair a)
      simpa [ha] using g
    have htor : tor a v = tor a v * 2 := by
      rw [← hh,Finset.mul_sum]
      unfold tor
      apply Finset.sum_congr rfl
      intro j _
      change (H a (e j) : K) * v.1 j = tor a v * _
      rw [h]; ring
    have ht : tor a v = 0 := by
      have g : tor a v + tor a v = tor a v + 0 := by rw [← mul_two,← htor,add_zero]
      exact add_left_cancel g
    funext j
    rw [h,ht,zero_mul];rfl
  · intro hz; funext j
    rw [weyl_cart _ ha]; simp [tor,hz]
set_option maxHeartbeats 1600000 in
theorem mono_rep (h3 : (3:K) = 0) (i : Fin 8) (u : Kˣ) : Mono (rep (e i) u) [i] := by
  have h := (mono_scale i u⁻¹).comp ((mono_weyl h3 i (e i) (root_e i) (fun _ => rfl)).comp (mono_scale i u))
  rw [show (scale i u ∘ weyl (e i)) ∘ scale i u⁻¹ = rep (e i) (u ^ e i i) from scale_weyl _ _ _] at h
  simpa only [e,ite_true,zpow_one,List.nil_append,List.append_nil] using h
set_option maxHeartbeats 1600000 in
theorem mono_rep_neg (h3 : (3:K) = 0) (i : Fin 8) (u : Kˣ) : Mono (rep (-e i) u) [i] := by
  have h := (mono_scale i u⁻¹⁻¹).comp ((mono_weyl h3 i (-e i) (by rw [Dneg,root_e])
    (refl_negaxis _)).comp (mono_scale i u⁻¹))
  rw [show (scale i u⁻¹ ∘ weyl (-e i)) ∘ scale i u⁻¹⁻¹ = rep (-e i) (u⁻¹ ^ (-e i) i) from
    scale_weyl _ _ _] at h
  simpa only [e,ite_true,Pi.neg_apply,zpow_neg,zpow_one,inv_inv,List.nil_append,List.append_nil] using h
set_option maxHeartbeats 1600000 in
theorem factor_root (a : R) (ha : D a a = 1) (u : Kˣ) (v : Space K) (hv : Supported v) :
    step v (a,↑u) = step (rep (-a) u⁻¹ (step v (-a,-(↑u⁻¹:K)))) (-a,-(↑u⁻¹:K)) := by
  have hn : D (-a) (-a) = 1 := by rw [Dneg,ha]
  rw [rep,inv_inv,neg_neg,step_add _ hn v,neg_add_cancel,step_zero v hv,undo _ (supported_step _ _) _ hn]
end LiuA45.Orbit
end

/- Cells -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k] {x y v : SeqV k}
set_option maxHeartbeats 2000000 in
theorem transport_away (i : Fin 8) {F : Space k → Space k} (f : Mono F [i])
    (hx : Good x) (h : Away i x y) : NegPath (F ∘ x) (F ∘ y) := by
  induction h with
  | start => exact .start
  | @more v h a z ha hh hp ih =>
    obtain ⟨r,he⟩ := f.toLift.act _ ha z (h.good hx)
    rw [he]
    refine ih.more _ r (by rw [move_norm,ha]) ?_ trivial
    have hpos := refl_pos i (-a) (by rw [Dneg,ha]) (by rw [ht_neg]; omega)
      (by intro e; apply hp; rw [← e,neg_neg])
    rw [refl_neg,ht_neg] at hpos
    change ht (reflR (e i) a) < 0
    omega
set_option maxHeartbeats 2000000 in
def Cells (x y : SeqV k) : Prop :=
  ∃ (v : SeqV k) (w : List (Fin 8)) (F : Space k → Space k),
    NegPath x v ∧ Mono F w ∧ NegPath (F ∘ v) y
set_option maxHeartbeats 2000000 in
theorem Cells.follow (h : Cells x y) (g : NegPath y v) : Cells x v := by
  obtain ⟨p,w,F,hu,hf,ht⟩ := h
  exact ⟨p,w,F,hu,hf,ht.trans g⟩
set_option maxHeartbeats 2000000 in
theorem Cells.neg (h : Cells x y) (a : R) (ha : D a a = 1) (hh : ht a < 0) (z : k) :
    Cells x (actS y a z) := h.follow ((Path.start).more _ z ha hh trivial)
set_option maxHeartbeats 2000000 in
theorem Cells.refl (x : SeqV k) : Cells x x :=
  ⟨x,[],id,.start,mono_id,.start⟩
set_option maxHeartbeats 2000000 in
theorem Cells.wall (h3 : (3:k) = 0) (i : Fin 8) {F : Space k → Space k} {w : List (Fin 8)}
    (f : Mono F w) {G : Space k → Space k} (g : Mono G [i]) (hx : Good x) (h : NegPath x v)
    (z : k) : Cells x (G ∘ actS (F ∘ v) (-e i) z) := by
  have hv := h.good hx
  have hy := good_lift f.toLift hv
  by_cases he : z = 0
  · subst z
    have hz : actS (F ∘ v) (-e i) 0 = F ∘ v := by funext n; exact step_zero _ (hy n) _
    rw [hz]
    exact ⟨v,_,_,h,f.comp g,.start⟩
  by_cases hp : ht (move w.reverse (-e i)) < 0
  · obtain ⟨u,hu⟩ := f.toLift.pullS _ (root_neg_i i) z hv
    rw [hu]
    exact ⟨_,_,_,h.more _ u (by rw [move_norm,root_neg_i]) hp trivial,f.comp g,.start⟩
  let t := (Units.mk0 z he)⁻¹
  have hs : actS (F ∘ v) (-e i) z =
      actS (rep (e i) t ∘ actS (F ∘ v) (e i) (-(t:k))) (e i) (-(t:k)) := by
    funext n
    have eq := factor_root (-e i) (root_neg_i i) (Units.mk0 z he) _ (hy n)
    rw [neg_neg] at eq
    exact eq
  obtain ⟨u,hu⟩ := f.toLift.pullS _ (root_e i) (-(t:k)) hv
  have hr : D (move w.reverse (e i)) (move w.reverse (e i)) = 1 := by rw [move_norm,root_e]
  have hm : ht (move w.reverse (e i)) < 0 := by
    rw [move_neg,ht_neg] at hp
    have hn := height_ne _ hr
    omega
  have ht := mono_rep h3 i t
  rw [hs,hu]
  obtain ⟨s,hs'⟩ := g.toLift.act _ (root_e i) (-(t:k)) (good_lift ht.toLift (good_lift f.toLift (good_act v _ u)))
  rw [hs']
  have hm' : move [i] (e i) = -e i := refl_self _ (root_e i)
  rw [hm']
  exact ⟨_,_,_,h.more _ u hr hm trivial,(f.comp ht).comp g,Path.start.more _ s (root_neg_i i) (ht_neg_i i) trivial⟩
set_option maxHeartbeats 2000000 in
theorem Cells.simple (h3 : (3:k) = 0) (hx : Good x) (h : Cells x y) (i : Fin 8)
    {G : Space k → Space k} (g : Mono G [i]) : Cells x (G ∘ y) := by
  obtain ⟨v,w,F,hv,f,hy⟩ := h
  obtain ⟨z,hz⟩ := split_neg h3 i (good_lift f.toLift (hv.good hx)) hy
  exact (Cells.wall h3 i f g hx hv z).follow (transport_away i g (good_act _ _ _) hz)
set_option maxHeartbeats 2000000 in
theorem Cells.good (h : Cells x y) (hx : Good x) : Good y := by
  obtain ⟨v,w,F,hv,f,hy⟩ := h
  exact hy.good (good_lift f.toLift (hv.good hx))
set_option maxHeartbeats 2000000 in
theorem Cells.simple_pos (h : Cells x y) (h3 : (3:k) = 0) (hx : Good x)
    (i : Fin 8) (z : k) : Cells x (actS y (e i) z) := by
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
  exact (h₁.simple h3 hx i (mono_rep_neg h3 i u⁻¹)).neg _ (root_neg_i i) (ht_neg_i i) _
set_option maxHeartbeats 2000000 in
theorem rep_back (i : Fin 8) (v : Space k) (hv : Supported v) :
    rep (e i) (1:kˣ) (rep (e i) (-1:kˣ) v) = v := by
  simp only [rep,inv_one,inv_neg,Units.val_neg,Units.val_one]
  rw [step_add _ (root_e i) _ (-1) 1,neg_add_cancel,step_zero _ (supported_step _ _),
    step_add _ (root_neg_i i) _ (-1) 1,neg_add_cancel,step_zero _ (supported_step _ _),
    step_add _ (root_e i) v,neg_add_cancel,step_zero _ hv]
set_option maxHeartbeats 2000000 in
theorem Cells.positive (h3 : (3:k) = 0) (hx : Good x) (n : ℕ)
    (a : R) (ha : D a a = 1) (hh : ht a = 1+n) (h : Cells x y) (z : k) :
    Cells x (actS y a z) := by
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
    have g := mono_rep h3 i (1:kˣ)
    have h' := h.simple h3 hx i (mono_rep h3 i (-1:kˣ))
    obtain ⟨u,hu⟩ := g.toLift.pullS a ha z (h'.good hx)
    have hc : rep (e i) (1:kˣ) ∘ (rep (e i) (-1:kˣ) ∘ y) = y := by
      funext j; exact rep_back i _ (h.good hx j)
    rw [hc,he] at hu
    rw [hu]
    exact (ih _ hi (by rw [ht_sub,hte]; omega) h' u).simple h3 hx i g
set_option maxHeartbeats 2000000 in
theorem Cells.extend (h : Cells x y) (h3 : (3:k) = 0) (hx : Good x)
    (a : R) (ha : D a a = 1) (z : k) : Cells x (actS y a z) := by
  rcases lt_or_gt_of_ne (height_ne a ha) with hneg|hpos
  · exact h.neg _ ha hneg z
  · exact Cells.positive h3 hx (ht a-1).toNat a ha (by omega) h z
end LiuA45.Orbit
end

/- Window -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
def window (d : ℤ) (v : Space k) :=
  (d < 0 → v.1 = 0) ∧ (∀ b, D b b = 1 → d < b 2 → v.2 b = 0)
set_option maxHeartbeats 1600000 in
theorem grade_neg (a : R) (ha : D a a = 1) (hh : ht a < 0) : a 2 ≤ 0 := by
  have h := sign (-a) (by rw [Dneg,ha]) (by rw [ht_neg]; omega) 2
  simpa using h
set_option maxHeartbeats 1600000 in
theorem window_neg (d : ℤ) (v : Space k) (hv : window d v)
    (a : R) (ha : D a a = 1) (hh : ht a < 0) (z : k) : window d (step v (a,z)) := by
  have h := grade_neg _ ha hh
  have hg (hd : d < 0) : v.2 (-a) = 0 :=
    hv.2 _ (by rw [Dneg,ha]) (by rw [Pi.neg_apply]; omega)
  constructor
  · intro hd; funext i; simp [step,hg hd,hv.1 hd]
  intro b hb hd
  have hz : (if D (b-a) (b-a) = 1 then
      (if D a (b-a) % 2 = 0 then z else -z) * v.2 (b-a) else 0) = 0 := by
    split
    next hr => rw [hv.2 _ hr (by rw [Pi.sub_apply]; omega),mul_zero]
    next => rfl
  simp only [step,hb,ite_true,hv.2 b hb hd,hz,zero_add,add_zero]
  split
  next he =>
    subst b
    have ht : d < 0 := by omega
    simp [hg ht,hv.1 ht]
  next => rfl
set_option maxHeartbeats 1600000 in
theorem window_path (d : ℤ) {x y : SeqV k} (hx : Good x) (h : NegPath x y) (n : ℕ) :
    window d (y n) ↔ window d (x n) := by
  induction h with
  | start => rfl
  | @more v h a z ha hh _ ih =>
    rw [← ih]
    refine ⟨fun hw => ?_,fun hw => window_neg _ _ hw _ ha hh z⟩
    have e := window_neg d _ hw _ ha hh (-z)
    change window d (step (step (v n) (a,z)) (a,-z)) at e
    rwa [undo _ (h.good hx n) a ha] at e

set_option maxHeartbeats 1600000 in
def nu : Fin 8 → ℕ := fun i => if 2=i then 1 else 0
set_option maxHeartbeats 1600000 in
theorem nu_eval (b : R) : wtZ nu b = b 2 := by simp [wtZ,nu,mul_ite]
set_option maxHeartbeats 1600000 in
theorem window_mono {w : List (Fin 8)} {F : Space k → Space k} (f : Mono F w)
    {x : SeqV k} (hx : Negative (x 0)) (hp : window 0 (F (x 0))) (n : ℕ) (d : ℤ) :
    window d (F (x n)) ↔ window d (x n) := by
  have hd (i : Fin 8) : 0 ≤ wtZ nu (move w (e i)) := by
    rw [nu_eval]
    by_contra! he
    have h := hp.2 (move w (-e i)) (by rw [move_norm,root_neg_i])
      (by rw [move_neg,Pi.neg_apply]; omega)
    obtain ⟨u,hu⟩ := f.coord _ (root_neg_i i) (x 0)
    rw [hu,hx.2.2,mul_one] at h
    exact u.ne_zero h
  have hs (b : R) : move w b 2 = b 2 := by simpa only [nu_eval] using stabilizes nu w hd b
  constructor
  · intro h
    refine ⟨fun ht => (f.cart _).mp (h.1 ht),?_⟩
    intro b hb hh
    have e := h.2 (move w b) (by rw [move_norm,hb]) (by rw [hs]; exact hh)
    obtain ⟨u,hu⟩ := f.coord b hb (x n)
    rw [hu] at e
    exact (mul_eq_zero.mp e).resolve_left u.ne_zero
  intro h
  refine ⟨fun ht => (f.cart _).mpr (h.1 ht),?_⟩
  intro b hb hh
  have hr : D (move w.reverse b) (move w.reverse b) = 1 := by rw [move_norm,hb]
  obtain ⟨u,hu⟩ := f.coord _ hr (x n)
  have e := hs (move w.reverse b)
  rw [move_back] at e hu
  rw [hu,h.2 _ hr (by omega),mul_zero]
set_option maxHeartbeats 1600000 in
theorem window_cells {x y : SeqV k} (hx : Good x) (h : Cells x y)
    (hn : Negative (x 0)) (hp : window 0 (y 0)) (n : ℕ) (d : ℤ) :
    window d (y n) ↔ window d (x n) := by
  obtain ⟨v,w,F,hv,f,ht⟩ := h
  have hg := good_lift f.toLift (hv.good hx)
  have e := (window_path 0 hg ht 0).mp hp
  exact (window_path d hg ht n).trans ((window_mono f (neg_path_zero hv hn) e n d).trans
    (window_path d hx hv n))
end LiuA45.Orbit
end

/- Normalize -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
theorem bound_window (m : ℕ) (v : Point k) :
    bound m v ↔ ∀ n : ℕ, window ((n:ℤ)-m) (jets v n) := by
  constructor
  · intro hv n
    constructor
    · intro hn; funext i; exact X_pow_dvd_iff.mp (hv.1 i) n (by omega)
    intro b hb h
    exact X_pow_dvd_iff.mp (hv.2 _ hb) n (by omega)
  intro h
  constructor
  · intro i
    apply X_pow_dvd_iff.mpr
    intro n hn
    exact congrFun ((h n).1 (by omega)) i
  intro b hb
  apply X_pow_dvd_iff.mpr
  intro n hn
  exact (h n).2 b hb (by omega)
set_option maxHeartbeats 1400000 in
def clean {K : Type} [CommRing K] (v : Space K) : Space K :=
  (v.1, fun b => if D b b = 1 then v.2 b else 0)
set_option maxHeartbeats 1400000 in
theorem clean_support {K : Type} [CommRing K] (v : Space K) : Supported (clean v) :=
  fun b hb => by simp [clean,hb]
set_option maxHeartbeats 1400000 in
theorem bound_clean (m : ℕ) (v : Point k) : bound m (clean v) ↔ bound m v := by
  simp only [bound,clean]
  constructor
  · exact fun h => ⟨h.1,fun b hb => by simpa [hb] using h.2 b hb⟩
  · exact fun h => ⟨h.1,fun b hb => by simpa [hb] using h.2 b hb⟩
set_option maxHeartbeats 1400000 in
theorem step_clean {K : Type} [CommRing K] (v : Space K) (a : R) (ha : D a a = 1) (z : K) :
    step (clean v) (a,z) = step v (a,z) := by
  apply Prod.ext
  · funext i; simp [step,clean,Dneg,ha]
  funext b; simp only [step,clean,Dneg,ha,ite_true]; split_ifs <;> rfl
set_option maxHeartbeats 1400000 in
theorem fold_clean (v : Point k) (w : Wd k) (hw : validWord w) :
    clean (w.foldl step v) = w.foldl step (clean v) := by
  cases w with
  | nil => rfl
  | cons p ps =>
    obtain ⟨a,z⟩ := p
    rw [List.foldl_cons,List.foldl_cons,step_clean _ _ (hw (a,z) (by simp))]
    have h := sfold ps _ (supported_step v (a,z))
    apply Prod.ext
    · rfl
    funext b
    by_cases hb : D b b = 1
    · simp [clean,hb]
    · simp [clean,hb,h b hb]
set_option maxHeartbeats 1400000 in
theorem fold_jet (w : Wd k) (v : Point k) (n : ℕ) :
    jets ((w.map constp).foldl step v) n = (w.map redp).foldl step (jets v n) := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons,List.foldl_cons,ih,constp,jets_step]
    rfl
variable [CharP k 3]
set_option maxHeartbeats 1400000 in
theorem all_cells (w : Wd k) (hw : validWord w) (x : SeqV k) (hx : Good x) :
    Cells x (fun n => (w.map redp).foldl step (x n)) := by
  have h3 : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have h (l : Wd k) (hl : validWord l) (y : SeqV k) (hb : Cells x y) :
      Cells x (fun n => (l.map redp).foldl step (y n)) := by
    induction l generalizing y with
    | nil => exact hb
    | cons p ps ih =>
      exact ih (fun q hq => hl _ (List.mem_cons_of_mem _ hq)) _
        (hb.extend h3 hx _ (hl p (by simp)) (constantCoeff p.2))
  exact h w hw x (Cells.refl x)
set_option maxHeartbeats 1400000 in
theorem const_window (w : Wd k) (hw : validWord w)
    (hp : window 0 ((w.map redp).foldl step (0,datum (0:k))))
    (v : Space k) (hv : Supported v) (d : ℤ) :
    window d ((w.map redp).foldl step v) ↔ window d v := by
  let x : SeqV k := fun n => if n=0 then (0,datum 0) else v
  have hx : Good x := by intro n; unfold x; split; exact datum_support _; exact hv
  exact window_cells hx (all_cells w hw x hx) neg_initial hp 1 d
set_option maxHeartbeats 1400000 in
theorem normalize_bound (w : Wd k) (hw : validWord w)
    (hp : window 0 ((w.map redp).foldl step (0,datum (0:k))))
    (m : ℕ) (v : Point k) (hv : Supported v) :
    bound m ((back w).foldl step v) ↔ bound m v := by
  rw [bound_window,bound_window]
  apply forall_congr'
  intro n
  have h := const_window w hw hp (jets ((back w).foldl step v) n)
    (jets_good _ (sfold _ _ hv) n) ((n:ℤ)-m)
  rw [← fold_jet,(back_cancel _ hw v hv).2] at h
  exact h.symm
set_option maxHeartbeats 1400000 in
theorem normalize_same (w : Wd k) (hw : validWord w) (c : PowerSeries k) (hc : c.order = 1)
    (hf : bound 0 (w.foldl step (0,datum c))) : same w (w ++ back w) := by
  have hp := (bound_window _ _).mp hf 0
  rw [jets_zero,red_fold,red_initial _ hc] at hp
  have ht : validWord (w ++ back w) := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · exact hw _ h
    · exact back_valid _ hw _ h
  intro m v
  rw [← bound_clean m (w.foldl step v),← bound_clean m ((w ++ back w).foldl step v),
    fold_clean _ _ hw,fold_clean _ _ ht,List.foldl_append]
  exact (normalize_bound w hw hp _ _ (sfold _ _ (clean_support _))).symm
end LiuA45.Orbit
end

/- SeriesBr -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
theorem jets_der (v : Point k) (n : ℕ) (a : R) : jets (der a v) n = der a (jets v n) := by
  apply Prod.ext
  · funext i
    simp only [der,jets,map_neg,coeff_mul_int]
  funext b
  simp only [der,jets,apply_ite (coeff n),map_add,map_neg,map_zero,tor,map_sum,coeff_int_mul,eps]
  split_ifs <;> simp
set_option maxHeartbeats 1600000 in
theorem jets_tor (v : Point k) (n : ℕ) (a : R) : coeff n (tor a v) = tor a (jets v n) := by
  simp only [tor,map_sum,coeff_int_mul,jets]
set_option maxHeartbeats 1600000 in
theorem jets_smul (v : Point k) (n : ℕ) (z : PowerSeries k) :
    jets (z • v) n = ∑ p ∈ Finset.antidiagonal n, coeff p.1 z • jets v p.2 := by
  apply Prod.ext
  · funext i; simp [jets,coeff_mul,Prod.fst_sum,Finset.sum_apply]
  funext b; simp [jets,coeff_mul,Prod.snd_sum,Finset.sum_apply]
set_option maxHeartbeats 1600000 in
theorem jets_sum {ι : Type} (l : Finset ι) (v : ι → Point k) (n : ℕ) :
    jets (∑ i ∈ l, v i) n = ∑ i ∈ l, jets (v i) n := by
  apply Prod.ext
  · funext i; simp [jets,map_sum,Prod.fst_sum,Finset.sum_apply]
  funext b; simp [jets,map_sum,Prod.snd_sum,Finset.sum_apply]
set_option maxHeartbeats 1600000 in
theorem jets_br (v w : Point k) (n : ℕ) :
    jets (bracket v w) n = ∑ p ∈ Finset.antidiagonal n, bracket (jets v p.1) (jets w p.2) := by
  simp only [bracket,jets_add,jets_sum,jets_smul,jets_der,Finset.sum_add_distrib]
  refine congrArg₂ (·+·) ?_ ?_
  · apply Prod.ext
    · funext i; simp [jets,Prod.fst_sum,Finset.sum_apply]
    funext b
    simp only [Prod.snd_sum,Finset.sum_apply]
    change coeff n (tor b v * w.2 b) = _
    rw [coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [jets_tor]; rfl
  · rw [Finset.sum_comm]; rfl
set_option maxHeartbeats 1600000 in
theorem window_zero (d : ℤ) : window d (0:Space k) := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
set_option maxHeartbeats 1600000 in
theorem win_sum {ι : Type} (d : ℤ) (l : Finset ι) (v : ι → Space k)
    (h : ∀ i ∈ l, window d (v i)) : window d (∑ i ∈ l, v i) := by
  constructor
  · intro hd
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1 hd
  intro b hb he
  rw [Prod.snd_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => (h i hi).2 b hb he
set_option maxHeartbeats 1600000 in
theorem window_add (d : ℤ) (v w : Space k) (hv : window d v) (hw : window d w) :
    window d (v+w) := by
  exact ⟨fun hd => by simp [hv.1 hd,hw.1 hd],fun b hb he => by simp [hv.2 b hb he,hw.2 b hb he]⟩
set_option maxHeartbeats 1600000 in
theorem window_sub (d : ℤ) (v w : Space k) (hv : window d v) (hw : window d w) :
    window d (v-w) := by
  exact ⟨fun hd => by simp [hv.1 hd,hw.1 hd],fun b hb he => by simp [hv.2 b hb he,hw.2 b hb he]⟩
set_option maxHeartbeats 1600000 in
theorem win_br (d e : ℤ) (v w : Space k) (hv : window d v) (hw : window e w) :
    window (d+e) (bracket v w) := by
  constructor
  · intro hd; funext i
    simp only [bracket,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have hr := (root_iff _).mp ha
    by_cases h : d < a 2
    · simp [hv.2 a hr h]
    · simp [der,hw.2 (-a) (by rw [Dneg,hr]) (by rw [Pi.neg_apply]; omega)]
  intro b hb hi
  simp only [bracket,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
  have hz : tor b v * w.2 b = 0 := by
    by_cases h : d < 0
    · simp [tor,hv.1 h]
    · simp [hw.2 b hb (by omega)]
  rw [hz,zero_add]
  apply Finset.sum_eq_zero
  intro a ha
  have hr := (root_iff _).mp ha
  by_cases h : d < a 2
  · simp [hv.2 a hr h]
  have hz' : (if b = a then -tor a w else 0) = 0 := by
    split
    next he => subst b; simp [tor,hw.1 (by omega)]
    next => rfl
  simp only [der,hb,ite_true,hz',zero_add,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  split
  next h => rw [hw.2 _ h (by rw [Pi.sub_apply]; omega),mul_zero,mul_zero]
  next => ring
end LiuA45.Orbit
end

/- LeadingAction -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
def trunc (n : ℕ) (d : ℤ) (v : Point k) :=
  ∀ i : ℕ, i < n → window (d + (i:ℤ)) (jets v i)
set_option maxHeartbeats 1800000 in
def stage (n : ℕ) (F : Point k → Point k) : Prop :=
  (∀ a, trunc n 0 (F (cartVec _ a))) ∧
  ∀ b, D b b = 1 → trunc n (b 2) (F (rootVec _ b))
set_option maxHeartbeats 1800000 in
def idRed (F : Point k → Point k) : Prop :=
  ∀ v, Supported v → red (F v) = red v
set_option maxHeartbeats 1800000 in
def killed (n : ℕ) (F : Point k → Point k) : Prop :=
  ∀ a, D a a = 1 → (n:ℤ) < a 2 → (jets (F (cartVec _ a)) n).2 a = 0

set_option maxHeartbeats 1800000 in
theorem edges (n : ℕ) (hn : 0 < n) (d e : ℤ) (v w : Point k)
    (hv : trunc n d v) (hw : trunc n e w) :
    window (d+e+n) (jets (bracket v w) n -
      (bracket (jets v n) (red w) + bracket (red v) (jets w n))) := by
  let l := Finset.antidiagonal n
  let term : ℕ × ℕ → Space k := fun p => bracket (jets v p.1) (jets w p.2)
  have h1 : (n,0) ∈ l := by simp [l]
  have h2 : (0,n) ∈ l.erase (n,0) := by simp [l,hn.ne']
  have he : jets (bracket v w) n =
      (∑ p ∈ (l.erase (n,0)).erase (0,n), term p) + (bracket (jets v n) (red w) + bracket (red v) (jets w n)) := by
    rw [jets_br]
    change ∑ p ∈ l, term p = _
    rw [← Finset.add_sum_erase _ term h1,← Finset.add_sum_erase _ term h2]
    simp only [term,jets_zero]; abel
  rw [he,add_sub_cancel_right]
  apply win_sum
  intro p hp
  obtain ⟨h₁,h₂,hp⟩ : p ≠ (0,n) ∧ p ≠ (n,0) ∧ p ∈ l := by simpa only [Finset.mem_erase] using hp
  have hp' := Finset.mem_antidiagonal.mp hp
  have ht : p.1 < n := by
    by_contra! h; exact h₂ (Prod.ext (by omega) (by omega))
  have hu : p.2 < n := by
    by_contra! h; exact h₁ (Prod.ext (by omega) (by omega))
  rw [show d+e+(n:ℤ) = (d+p.1)+(e+p.2) by omega]
  exact win_br _ _ _ _ (hv _ ht) (hw _ hu)
set_option maxHeartbeats 1800000 in
theorem red_cart (a : R) : red (cartVec (PowerSeries k) a) = cartVec k a := by
  apply Prod.ext <;> funext i <;> simp [red,cartVec]
set_option maxHeartbeats 1800000 in
theorem red_root (a : R) : red (rootVec (PowerSeries k) a) = rootVec k a := by
  apply Prod.ext <;> funext i <;> simp [red,rootVec,apply_ite (constantCoeff (R:=k))]
set_option maxHeartbeats 1800000 in
theorem morph_zero {F : Point k → Point k} (f : Morph F) : F 0 = 0 := by
  simpa using f.smul 0 _ (support_cart 0)
set_option maxHeartbeats 1800000 in
theorem cart_kill (h3 : (3:k) = 0) (n : ℕ) (hn : 0 < n) {F : Point k → Point k} (f : Morph F)
    (h0 : idRed F) (h : stage n F) (hz : killed n F) (a : R) :
    window (n:ℤ) (jets (F (cartVec _ a)) n) := by
  refine ⟨fun h => False.elim (by omega),?_⟩
  intro b hb hh
  have he := edges n hn _ _ _ _ (h.1 b) (h.1 a)
  rw [← f.br _ _ (support_cart _) (support_cart _),br_cart_cart,morph_zero f,
    h0 _ (support_cart _),h0 _ (support_cart _),red_cart,red_cart,
    br_skew _ _ (jets_good _ (f.supp _ (support_cart _)) n) (support_cart a),
    cart_action,cart_action,zero_add,zero_add] at he
  have he' := he.2 b hb hh
  have ht := hz b hb hh
  simp only [jets] at ht
  have h2 : ((H b b : ℤ):k) = -1 := by
    rw [show H b b = 2 by rw [H,hb]; omega,Int.cast_ofNat]
    exact eq_neg_of_add_eq_zero_left (by rw [show (2:k)+1=3 by ring,h3])
  simp [jets,h2,ht] at he'
  exact he'
end LiuA45.Orbit
end

/- Raise -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
theorem window_root (a : R) : window (a 2) (rootVec k a) := by
  refine ⟨fun _ => rfl,?_⟩
  intro b _ hb
  have h : b ≠ a := by intro he; rw [he] at hb; omega
  simp [rootVec,h]
set_option maxHeartbeats 1800000 in
theorem jets_zsmul (n : ℕ) (z : ℤ) (v : Point k) :
    jets ((z:PowerSeries k) • v) n = (z:k) • jets v n := by
  apply Prod.ext <;> funext i <;> simp [jets,coeff_int_mul]
set_option maxHeartbeats 1800000 in
theorem root_kill (h3 : (3:k) = 0) (n : ℕ) (hn : 0 < n) {F : Point k → Point k}
    (f : Morph F) (h0 : idRed F) (h : stage n F) (hz : killed n F) (a : R) (ha : D a a = 1) :
    window (a 2+n) (jets (F (rootVec _ a)) n) := by
  let V := jets (F (rootVec (PowerSeries k) a)) n
  have he (t : R) : window (a 2+n)
      ((H a t:k) • V - ((0,fun b => (H b t : k) * V.2 b) : Space k)) := by
    have h1 := edges n hn _ _ _ _ (h.1 t) (h.2 a ha)
    rw [← f.br _ _ (support_cart _) (support_root _ ha),br_cart_root,f.smul _ _ (support_root _ ha),
      jets_zsmul,h0 _ (support_cart _),h0 _ (support_root _ ha),red_cart,red_root,
      cart_action,zero_add] at h1
    have h2 := win_br _ _ _ _ (cart_kill h3 n hn f h0 h hz t) (window_root a)
    rw [add_comm (n:ℤ)] at h2
    have g := window_add _ _ _ h1 h2
    rw [show ∀ x y z : Space k, x-(y+z)+y=x-z by intros; abel] at g
    exact g
  constructor
  · intro hd; funext i
    apply separate0 h3 a ha
    intro t
    have g := congrFun ((he t).1 hd) i
    simpa only [Prod.fst_sub,Prod.smul_fst,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,
      smul_eq_mul,sub_zero] using g
  intro b hb hh
  have hne : a ≠ b := by intro h; subst b; omega
  apply separate h3 a b ha hb hne
  intro t
  exact sub_eq_zero.mp ((he t).2 b hb hh)
set_option maxHeartbeats 1800000 in
theorem raise_stage (h3 : (3:k) = 0) (n : ℕ) (hn : 0 < n) {F : Point k → Point k}
    (f : Morph F) (h0 : idRed F) (h : stage n F) (hz : killed n F) : stage (n+1) F := by
  constructor
  · intro a i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|he
    · exact h.1 a _ hl
    · subst i; rw [zero_add]; exact cart_kill h3 n hn f h0 h hz a
  intro a ha i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|he
  · exact h.2 a ha _ hl
  · subst i; exact root_kill h3 n hn f h0 h hz a ha
end LiuA45.Orbit
end

/- Shift -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem stage_all (h3 : (3:k) = 0) {F : Point k → Point k} (f : Morph F)
    (h0 : idRed F) (h : stage 4 F) (n : ℕ) : stage n F := by
  induction n with
  | zero => exact ⟨fun _ _ hi => by omega,fun _ _ _ hi => by omega⟩
  | succ n ih =>
    by_cases hn : n < 4
    · exact ⟨fun a i hi => h.1 a _ (by omega),fun a ha i hi => h.2 a ha _ (by omega)⟩
    apply raise_stage h3 n (by omega) f h0 ih
    intro a ha he
    have hp := grade_four a ha
    omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem shift_coeff (d e : ℤ) (m : ℕ) (z w : PowerSeries k)
    (hz : X ^ ((m:ℤ)+d).toNat ∣ z)
    (hw : ∀ i : ℕ, d+i < e → coeff i w = 0) :
    X ^ ((m:ℤ)+e).toNat ∣ z*w := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  by_cases h : p.1 < ((m:ℤ)+d).toNat
  · rw [X_pow_dvd_iff.mp hz _ h,zero_mul]
  · rw [hw p.2 (by omega),mul_zero]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem shift_bound (m : ℕ) (d : ℤ) (v : Point k) (z : PowerSeries k)
    (hv : ∀ i : ℕ, window (d+i) (jets v i)) (hz : X ^ ((m:ℤ)+d).toNat ∣ z) :
    bound m (z • v) := by
  constructor
  · intro i
    have h := shift_coeff d 0 m z (v.1 i) hz (fun n hn => congrFun ((hv n).1 hn) i)
    simpa using h
  intro b hb
  exact shift_coeff d (b 2) m z (v.2 b) hz (fun n hn => (hv n).2 b hb hn)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem badd {m : ℕ} {x y : Point k} (hx : bound m x) (hy : bound m y) : bound m (x+y) :=
  ⟨fun i => dvd_add (hx.1 i) (hy.1 i),fun b h => dvd_add (hx.2 b h) (hy.2 b h)⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem bsub {m : ℕ} {x y : Point k} (hx : bound m x) (hy : bound m y) : bound m (x-y) :=
  ⟨fun i => dvd_sub (hx.1 i) (hy.1 i),fun b h => dvd_sub (hx.2 b h) (hy.2 b h)⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem sum_preserve {ι : Type} {F : Point k → Point k} (f : Morph F)
    (m : ℕ) (l : Finset ι) (v : ι → Point k)
    (h : ∀ i ∈ l, Supported (v i) ∧ bound m (F (v i))) :
    Supported (∑ i ∈ l, v i) ∧ bound m (F (∑ i ∈ l, v i)) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp [morph_zero f,bound,Supported]
  | @insert i l hi ih =>
    obtain ⟨hs,hb⟩ := h i (by simp)
    obtain ⟨ht,hc⟩ := ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi,f.add _ _ hs ht]
    exact ⟨supp_add hs ht,badd hb hc⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem stage_bound (h3 : (3:k) = 0) {F : Point k → Point k} (f : Morph F)
    (h0 : idRed F) (h : stage 4 F) (m : ℕ) (v : Point k) (hv : Supported v) (hb : bound m v) :
    bound m (F v) := by
  have ha := stage_all h3 f h0 h
  have c := sum_preserve f m Finset.univ (fun i => v.1 i • cartVec (PowerSeries k) (e i)) (by
    intro i _
    refine ⟨supp_smul _ (support_cart _),?_⟩
    rw [f.smul _ _ (support_cart _)]
    exact shift_bound m 0 _ _ (fun n => (ha (n+1)).1 (e i) n (by omega)) (by simpa using hb.1 i))
  have r := sum_preserve f m rootSet (fun a => v.2 a • rootVec (PowerSeries k) a) (by
    intro a ha'
    have hr := (root_iff _).mp ha'
    refine ⟨supp_smul _ (support_root _ hr),?_⟩
    rw [f.smul _ _ (support_root _ hr)]
    exact shift_bound m (a 2) _ _ (fun n => (ha (n+1)).2 a hr n (by omega)) (hb.2 _ hr))
  rw [basis_expand v hv,f.add _ _ c.1 r.1]
  exact badd c.2 r.2
end LiuA45.Orbit
end

/- Preserve -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1500000 in
theorem fsub {F : Point k → Point k} (f : Morph F) (x y : Point k)
    (hx : Supported x) (hy : Supported y) : F (x-y) = F x - F y := by
  rw [sub_eq_add_neg,← neg_one_smul (PowerSeries k) y,f.add _ _ hx (supp_smul _ hy),
    f.smul _ _ hy,neg_one_smul,sub_eq_add_neg]
set_option maxHeartbeats 1500000 in
def multiple (n : ℕ) (v : Point k) := ∃ u : Point k, Supported u ∧ v = (X:PowerSeries k)^n • u
set_option maxHeartbeats 1500000 in
theorem multiple_zero (v : Point k) (hv : Supported v) : multiple 0 v :=
  ⟨v,hv,by simp⟩
set_option maxHeartbeats 1500000 in
theorem multiple_supp {n : ℕ} {v : Point k} (h : multiple n v) : Supported v := by
  obtain ⟨u,hu,rfl⟩ := h
  exact supp_smul _ hu
set_option maxHeartbeats 1500000 in
theorem factor_x (v : Point k) (hv : Supported v) (hz : red v = 0) : multiple 1 v := by
  have hc (i : Fin 8) : X ^ 1 ∣ v.1 i := by
    apply X_pow_dvd_iff.mpr
    intro j hj; have h : j = 0 := by omega
    rw [h,coeff_zero_eq_constantCoeff_apply]
    exact congrFun (congrArg Prod.fst hz) i
  have hr (b : R) : X ^ 1 ∣ v.2 b := by
    apply X_pow_dvd_iff.mpr
    intro j hj; have h : j = 0 := by omega
    rw [h,coeff_zero_eq_constantCoeff_apply]
    exact congrFun (congrArg Prod.snd hz) b
  choose c hc using hc
  choose r hr using hr
  refine ⟨clean (c,r),clean_support _,?_⟩
  apply Prod.ext
  · funext i; exact hc i
  funext b
  by_cases h : D b b = 1
  · simpa [clean,h] using hr b
  · simp [clean,h,hv b h]
set_option maxHeartbeats 1500000 in
theorem gain {F : Point k → Point k} (f : Morph F) (h0 : idRed F)
    {n : ℕ} {v : Point k} (h : multiple n v) : multiple (n+1) (v-F v) := by
  obtain ⟨u,hu,rfl⟩ := h
  have hz : red (u-F u) = 0 := by
    rw [show red (u-F u) = red u - red (F u) by apply Prod.ext <;> funext i <;> simp [red],h0 u hu,sub_self]
  obtain ⟨w,hw,he⟩ := factor_x _ (supp_sub hu (f.supp _ hu)) hz
  refine ⟨w,hw,?_⟩
  rw [f.smul _ _ hu,← smul_sub,he,smul_smul,← pow_add]
set_option maxHeartbeats 1500000 in
theorem deep (m n : ℕ) (v : Point k) (hv : multiple n v) (hd : m+4 ≤ n) : bound m v := by
  obtain ⟨w,_,rfl⟩ := hv
  refine ⟨fun i => dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : m ≤ n)) _,?_⟩
  intro a ha
  have h := grade_four a ha
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : ((m:ℤ)+a 2).toNat ≤ n)) _
set_option maxHeartbeats 1500000 in
theorem preserve (h3 : (3:k) = 0) {F : Point k → Point k} (f : Morph F)
    (h0 : idRed F) (h : stage 4 F) (m : ℕ) (v : Point k) (hv : Supported v) :
    bound m (F v) ↔ bound m v := by
  refine ⟨?_,stage_bound h3 f h0 h m v hv⟩
  suffices ∀ (j n : ℕ) (u : Point k), m+4 ≤ n+j → multiple n u → bound m (F u) → bound m u from
    this (m+4) 0 v (by omega) (multiple_zero v hv)
  intro j
  induction j with
  | zero => intro n u hd hm _; exact deep m n _ hm (by omega)
  | succ j ih =>
    intro n u hd hm hb
    have hu := multiple_supp hm
    have hh : bound m (F (u-F u)) := by
      rw [fsub f _ _ hu (f.supp _ hu)]
      exact bsub hb (stage_bound h3 f h0 h m _ (f.supp _ hu) hb)
    have hg := ih (n+1) _ (by omega) (gain f h0 hm) hh
    simpa using badd hg hb
end LiuA45.Orbit
end

/- Inverse -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
noncomputable def flipP (p : R × PowerSeries k) := (p.1,-p.2)
noncomputable def revword (w : SeriesWord k) := w.reverse.map flipP
theorem revword_valid (w : SeriesWord k) (hw : validWord w) : validWord (revword w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hw q (List.mem_reverse.mp hq)
theorem revword_cancel (w : SeriesWord k) (hw : validWord w)
    (v : Space (PowerSeries k)) (hv : Supported v) :
    (revword w).foldl step (w.foldl step v) = v ∧
    w.foldl step ((revword w).foldl step v) = v := by
  induction w generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have hp := hw p (by simp)
    have hs : validWord ps := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have he : revword (p::ps) = revword ps ++ [flipP p] := by simp [revword]
    rw [he,List.foldl_cons,List.foldl_append,(ih hs _ (supported_step _ _)).1,
      List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    simp only [flipP,step_add _ hp,add_neg_cancel,neg_add_cancel,step_zero _ hv,
      step_zero _ (sfold _ _ hv)]
    exact ⟨trivial,(ih hs v hv).2⟩
theorem rev_small {n : ℕ} {w : Wd k} (h : Small n w) : Small n (revword w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨(h q (List.mem_reverse.mp hq)).1,dvd_neg.mpr (h q (List.mem_reverse.mp hq)).2⟩
theorem fold_morph (h3 : (3:k)=0) (w : Wd k) (hw : validWord w) :
    Morph (fun v => w.foldl step v) := by
  induction w with
  | nil => change Morph (fun v : Point k => v); exact ⟨fun _ h => h,fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons p ps ih =>
    have hh : (3:PowerSeries k)=0 := by simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R := k)) h3
    exact (ih (fun q h => hw q (List.mem_cons_of_mem _ h))).comp
      (morph_step hh p.1 (hw _ (by simp)) p.2)
theorem difference {n : ℕ} (w : Wd k) (hw : Small n w) (v : Point k) (hv : Supported v) :
    multiple n (w.foldl step v - v) := by
  induction w generalizing v with
  | nil => exact ⟨v-v,supp_sub hv hv,by simp⟩
  | cons p ps ih =>
    obtain ⟨a,z⟩ := p
    obtain ⟨ha,r,hr⟩ := hw (a,z) (by simp)
    change z = X^n*r at hr
    obtain ⟨u,hu,he⟩ := ih (fun q h => hw q (List.mem_cons_of_mem _ h)) (step v (a,z)) (supported_step _ _)
    refine ⟨u + r • der a v + (r*z) • quadratic a v,
      supp_add (supp_add hu (supp_smul _ (der_support _ _)))
        (supp_smul _ (supp_smul _ (support_root _ ha))),?_⟩
    rw [List.foldl_cons,smul_add,smul_add,← he,smul_smul,smul_smul,← mul_assoc,← hr,
      step_exp a ha _ hv,← pow_two]
    abel
end LiuA45.Orbit
end

/- Taylor -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
theorem below {n : ℕ} {v : Point k} (h : multiple n v) (i : ℕ) (hi : i < n) :
    jets v i = 0 := by
  obtain ⟨u,hu,rfl⟩ := h
  apply Prod.ext <;> funext b <;> apply X_pow_dvd_iff.mp _ i hi <;> exact dvd_mul_right _ _
set_option maxHeartbeats 1800000 in
theorem jsub (v w : Point k) (n : ℕ) : jets (v-w) n = jets v n - jets w n := by
  apply Prod.ext <;> funext b <;> simp [jets]
set_option maxHeartbeats 1800000 in
theorem taylor {n : ℕ} {F : Point k → Point k} (f : Morph F) (h0 : idRed F)
    (w : Wd k) (hw : Small n w) (v : Point k) (hv : Supported v) (i : ℕ) (hi : i ≤ n) :
    jets (F (w.foldl step v)) i - jets (F v) i = jets (w.foldl step v - v) i := by
  have e := below (gain f h0 (difference w hw v hv)) i (by omega)
  rw [jsub,sub_eq_zero,fsub f _ _ (sfold _ _ hv) hv,jsub (F _) (F _)] at e
  exact e.symm
set_option maxHeartbeats 1800000 in
theorem prior {n : ℕ} {F : Point k → Point k} (f : Morph F) (h0 : idRed F)
    (w : Wd k) (hw : Small n w) (h : stage n F) : stage n (fun v => F (w.foldl step v)) := by
  have e (v : Point k) (hv : Supported v) (i : ℕ) (hi : i < n) :
      jets (F (w.foldl step v)) i = jets (F v) i :=
    sub_eq_zero.mp ((taylor f h0 w hw v hv i hi.le).trans (below (difference w hw v hv) i hi))
  constructor
  · intro a i hi
    rw [e _ (support_cart _) i hi]
    exact h.1 a i hi
  intro a ha i hi
  rw [e _ (support_root _ ha) i hi]
  exact h.2 a ha i hi
set_option maxHeartbeats 1800000 in
theorem initial_stage {F : Point k → Point k} (h0 : idRed F) : stage 1 F := by
  constructor
  · intro a i hi
    have e : i = 0 := by omega
    rw [e,jets_zero,h0 _ (support_cart _),red_cart]
    exact ⟨fun h => by simp at h,fun _ _ _ => rfl⟩
  intro a ha i hi
  have e : i = 0 := by omega
  rw [e,jets_zero,h0 _ (support_root _ ha),red_root,Nat.cast_zero,add_zero]
  exact window_root a
end LiuA45.Orbit
end

/- Extract -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1800000 in
noncomputable def adjust (F : Point k → Point k) (j : Fin 3) (z : Idx S → k) :=
  fun v => F ((revword (level z j)).foldl step v)
set_option maxHeartbeats 1800000 in
theorem extract (hs : highSet S) (h3 : (3:k) = 0) (j : Fin 3) {F : Point k → Point k}
    (f : Morph F) (h0 : idRed F) (st : stage (j.val+1) F) :
    ∃ z : Idx S → k, active z ∧ Morph (adjust F j z) ∧ idRed (adjust F j z) ∧
      stage (j.val+2) (adjust F j z) := by
  let z : Idx S → k := fun p =>
    if p.2.val 2 ≤ (p.1.val:ℤ)+1 then 0 else
    (jets (F (cartVec _ p.2.val)) (p.1.val+1)).2 p.2.val
  have h := level_small hs z j _ (le_refl _)
  have hv := valid_level hs z j
  have g : Morph (adjust F j z) := f.comp (fold_morph h3 _ (revword_valid _ hv))
  have e : idRed (adjust F j z) := by
    intro v hv
    rw [adjust,h0 _ (sfold _ _ hv),reduce_many _ (by omega) _ (rev_small h) _ hv]
  refine ⟨z,fun i a ha => if_pos ha,g,e,raise_stage h3 _ (by omega) g e
    (prior f h0 _ (rev_small h) st) ?_⟩
  intro a ha hn
  let b : ↥S := ⟨a,(hs _).mpr ⟨ha,by omega⟩⟩
  let u := cartVec (PowerSeries k) a
  let w := revword (level z j)
  have hu : Supported u := support_cart _
  have hr : red (w.foldl step u) = cartVec k a := by
    rw [reduce_many _ (by omega) _ (rev_small h) _ hu,red_cart]
  have hl := leading_fold _ (by omega) _ h _ (sfold w _ hu) _ _ ha hr
  rw [(revword_cancel _ hv _ hu).2,show a = b.val from rfl,level_shot,H,show D b.val b.val=1 from ha] at hl
  have he : z (j,b) = (jets (F u) (j.val+1)).2 a := if_neg (by change ¬ a 2 ≤ (j.val:ℤ)+1; omega)
  rw [he] at hl
  norm_num [cartVec,u] at hl
  have ht := congrFun (congrArg Prod.snd (taylor f h0 w (rev_small h) u hu _ (le_refl _))) a
  rw [jsub] at ht
  change (jets (F (w.foldl step u)) (j.val+1)).2 a -
    (jets (F u) (j.val+1)).2 a = coeff (j.val+1) ((w.foldl step u).2 a) - coeff (j.val+1) (0:PowerSeries k) at ht
  rw [map_zero,sub_zero] at ht
  change (jets (F (w.foldl step u)) (j.val+1)).2 a = 0
  change 0 = coeff (j.val+1) ((w.foldl step u).2 a) - (jets (F u) (j.val+1)).2 a * 2 at hl
  linear_combination ht - hl + (jets (F u) (j.val+1)).2 a * h3
end LiuA45.Orbit
end

/- Canonical -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] [CharP k 3] {S : Finset R}
set_option maxHeartbeats 1800000 in
theorem canonical (hs : highSet S) (w : Wd k) (hw : validWord w) (c : PowerSeries k)
    (hc : c.order = 1) (hf : bound 0 (w.foldl step (0,datum c))) :
    ∃! z : Idx S → k, ok c z ∧ same w (word z) := by
  have h3 : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  have ht : validWord (w ++ back w) := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · exact hw _ h
    · exact back_valid _ hw _ h
  let F := fun v => (w ++ back w).foldl step v
  have hr : idRed F := by
    intro v hv
    unfold F
    rw [List.foldl_append]
    exact (tang_back w hw v hv).1
  obtain ⟨x,hx,fx,ex,sx⟩ := extract hs h3 0 (fold_morph h3 _ ht) hr (initial_stage hr)
  obtain ⟨y,hy,fy,ey,sy⟩ := extract hs h3 1 fx ex sx
  obtain ⟨d,hd,fd,ed,sd⟩ := extract hs h3 2 fy ey sy
  let z : Idx S → k := fun p => ![x,y,d] p.1 p
  have ha : active z := by
    intro j a h
    fin_cases j
    · exact hx _ _ h
    · exact hy _ _ h
    · exact hd _ _ h
  have he : word z = level x 0 ++ (level y 1 ++ level d 2) := by
    rw [word,show List.finRange 3 = [0,1,2] by decide]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  have hh : same w (word z) := by
    intro m v
    refine (normalize_same w hw c hc hf m v).trans ?_
    rw [← bound_clean m ((w ++ back w).foldl step v),← bound_clean m ((word z).foldl step v),
       fold_clean _ _ ht,fold_clean _ (word z) (valid_flat hs z _),he]
    have hu := clean_support v
    have h := preserve h3 fd ed sd m _ (sfold (level x 0 ++ (level y 1 ++ level d 2)) _ hu)
    unfold adjust at h
    simp only [List.foldl_append] at h ⊢
    rw [(revword_cancel _ (valid_level hs d 2) _ (sfold _ _ (sfold _ _ hu))).1,
      (revword_cancel _ (valid_level hs y 1) _ (sfold _ _ hu)).1,
      (revword_cancel _ (valid_level hs x 0) _ hu).1] at h
    exact h
  refine ⟨z,⟨⟨ha,(hh 0 _).mp hf⟩,hh⟩,?_⟩
  intro t h
  exact canonical_unique hs t z h.1.1 ha (fun v _ hv => (hh 0 v).mp ((h.2 0 v).mpr hv))
end LiuA45.Orbit
end
