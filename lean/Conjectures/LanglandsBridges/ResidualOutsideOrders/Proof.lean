import Conjectures.LanglandsBridges.ResidualOutsideOrders.Algebra
import Mathlib.Algebra.Module.End
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
/- BaseChange -/
section
namespace LiuAOutside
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
theorem datum_support (c : K) : Supported (0,datum c) := by
  intro b hb
  have hn : ¬ ∃ i : Fin 8, b = -e i := by
    rintro ⟨i,rfl⟩; rw [Dneg,root_e] at hb; contradiction
  have ht : b ≠ θ := by intro h; subst b; exact hb (by decide)
  simp [datum,hn,ht]
end LiuAOutside
end
/- Separate -/
section
namespace LiuAOutside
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
end LiuAOutside
end
/- InnerGrade -/
section
namespace LiuAOutside
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
theorem three_zero (h3 : (3:K) = 0) (x : Space K) : x+x+x = 0 := by
  calc
    _ = ((1:K)+1+1) • x := by rw [add_smul,add_smul,one_smul]
    _ = 0 := by rw [show (1:K)+1+1=3 by ring,h3,zero_smul]
set_option maxHeartbeats 1400000 in
theorem cart_action (t : R) (v : Space K) : bracket (cartVec K t) v =
    ((0,fun b => (H b t : K) * v.2 b) : Space K) := by
  have hz : ∑ c ∈ rootSet, (cartVec K t).2 c • der c v = 0 := by simp [cartVec]
  rw [bracket,hz,add_zero]
  simp only [tor_cart]
end LiuAOutside
end
/- Natural -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Swap -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- WeylCoord -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Reduction -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- WeylWord -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Lift -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Scale -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- RankOne -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Paths -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Bruhat -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Decompose -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Exchange -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Stabilizes -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Clip -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Jets -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Functional -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- UndoWord -/
section
namespace LiuAOutside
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
end LiuAOutside
end

/- Tangent -/
section
namespace LiuAOutside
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
end LiuAOutside
end


/- Base -/
section
namespace LiuAOutside.Outside
open PowerSeries
set_option maxHeartbeats 1400000 in
abbrev O (k : Type) := PowerSeries k
set_option maxHeartbeats 1400000 in
abbrev K (k : Type) [Field k] := FractionRing (O k)
set_option maxHeartbeats 1400000 in
abbrev V (k : Type) [Field k] := Space (K k)
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
noncomputable def inc (k : Type) [Field k] := algebraMap (O k) (K k)
set_option maxHeartbeats 1400000 in
noncomputable def s (k : Type) [Field k] := inc k X
set_option maxHeartbeats 1400000 in
noncomputable def extS (a : O k) := inc k (subst ((X : O k)^3) a)
set_option maxHeartbeats 1400000 in
def integral (a : K k) := ∃ u : O k, a = inc k u
set_option maxHeartbeats 1400000 in
def whole (v : V k) := (∀ i, integral (v.1 i)) ∧ ∀ b, D b b = 1 → integral (v.2 b)
set_option maxHeartbeats 1400000 in
def exactOrd (a : K k) (r : ℤ) := ∃ u : O k, IsUnit u ∧ a = s k ^ r * inc k u
set_option maxHeartbeats 1400000 in
theorem inc_inj : Function.Injective (inc k) := IsFractionRing.injective (O k) (K k)
set_option maxHeartbeats 1400000 in
theorem inc_ne {a : O k} (h : a ≠ 0) : inc k a ≠ 0 := by
  intro hx; exact h (inc_inj (hx.trans (map_zero _).symm))
set_option maxHeartbeats 1400000 in
theorem s_ne : s k ≠ 0 := inc_ne X_ne_zero
set_option maxHeartbeats 1400000 in
theorem ord_inc {a : O k} (h : a ≠ 0) : exactOrd (inc k a) a.order.toNat := by
  refine ⟨a.divXPowOrder,isUnit_divided_by_X_pow_order h,?_⟩
  rw [zpow_natCast,s,← map_pow,← map_mul,X_pow_order_mul_divXPowOrder]
set_option maxHeartbeats 1400000 in
theorem ext_eq (a : O k) : extS a = inc k (expand 3 (by decide) a) := by
  rw [expand_apply];rfl
set_option maxHeartbeats 1400000 in
theorem ord_ext {a : O k} (h : a ≠ 0) : exactOrd (extS a) (3 * (a.order.toNat:ℤ)) := by
  rw [ext_eq]
  have hn : expand 3 (by decide) a ≠ 0 := by
    apply order_finite_iff_ne_zero.mp
    rw [order_expand,nsmul_eq_mul,← ENat.natCast_toNat (order_finite_iff_ne_zero.mpr h).ne]
    rw [← Nat.cast_mul]; exact ENat.coe_lt_top _
  have e := ord_inc hn
  rw [order_expand,nsmul_eq_mul,ENat.toNat_mul] at e
  simpa using e
set_option maxHeartbeats 1400000 in
theorem arc_parameter [IsAlgClosed k] [CharP k 3] (c : O k) (h : c.order = 1) :
    ∃ u : O k, u.order = 1 ∧ extS c = (inc k u)^3 := by
  choose a ha using (fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (coeff n c) (by decide : 0 < 3))
  let u := PowerSeries.mk a
  have hu (i : ℕ) : (coeff i u)^3 = coeff i c := by rw [show u = PowerSeries.mk a from rfl,coeff_mk,ha]
  have hm : PowerSeries.map (frobenius k 3) u = c := by
    ext i; rw [coeff_map,frobenius_def,hu]
  have hc := (order_eq_nat (n:=1)).mp h
  refine ⟨u,(order_eq_nat (n:=1)).mpr ⟨?_,?_⟩,?_⟩
  · intro he; exact hc.1 (by rw [← hu,he];simp)
  · intro i hi; exact eq_zero_of_pow_eq_zero ((hu i).trans (hc.2 i hi))
  rw [ext_eq,← map_pow,← map_frobenius_expand 3 (by decide),map_expand,hm]
set_option maxHeartbeats 1400000 in
theorem cleared [IsAlgClosed k] [CharP k 3] (c : O k) (h : c.order = 1) :
    ∃ u : O k, u.order=1 ∧
    (cube.map (letter (inc k u))).foldl step (0,datum (0:K k)) = (0,datum (extS c)) := by
  obtain ⟨u,hu,he⟩ := arc_parameter c h
  have h3 : (3:PowerSeries k)=0 := charThree
  have hf : (3:K k)=0 := by simpa only [map_ofNat,map_zero] using congrArg (inc k) h3
  refine ⟨u,hu,?_⟩
  rw [he,(cube_conjugate _ hf).2]
end LiuAOutside.Outside
end

/- Ord -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k] {x y : K k} {i j : ℤ}
set_option maxHeartbeats 1100000 in
theorem ord_power (i : ℤ) : exactOrd (s k ^ i) i := ⟨1,isUnit_one,by simp⟩
set_option maxHeartbeats 1100000 in
theorem ord_one : exactOrd (1:K k) 0 := by simpa using (ord_power (k:=k) 0)
set_option maxHeartbeats 1100000 in
theorem exactOrd.ne (h : exactOrd x i) : x ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := h
  exact mul_ne_zero (zpow_ne_zero _ s_ne) (inc_ne hu.ne_zero)
set_option maxHeartbeats 1100000 in
theorem exactOrd.mul (h : exactOrd x i) (g : exactOrd y j) : exactOrd (x*y) (i+j) := by
  obtain ⟨u,hu,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u*v,hu.mul hv,by rw [zpow_add₀ s_ne,map_mul];ring⟩
set_option maxHeartbeats 1100000 in
theorem exactOrd.inv (h : exactOrd x i) : exactOrd x⁻¹ (-i) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨a,rfl⟩ := hu
  refine ⟨↑(a⁻¹),Units.isUnit _,?_⟩
  rw [zpow_neg,mul_inv]
  rw [show inc k (↑(a⁻¹)) = (inc k ↑a)⁻¹ by
    apply eq_inv_of_mul_eq_one_left;rw [← map_mul,Units.inv_mul,map_one]]
set_option maxHeartbeats 1100000 in
theorem exactOrd.div (h : exactOrd x i) (g : exactOrd y j) : exactOrd (x/y) (i-j) := by
  rw [div_eq_mul_inv,sub_eq_add_neg];exact h.mul g.inv
set_option maxHeartbeats 1100000 in
theorem ord_exists (hx : x ≠ 0) : ∃ i, exactOrd x i := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (O k) x
  change inc k a / inc k b = x at he
  have ha : a ≠ 0 := by rintro rfl; rw [map_zero,zero_div] at he;exact hx he.symm
  rw [← he]
  exact ⟨_,(ord_inc ha).div (ord_inc (nonZeroDivisors.ne_zero hb))⟩
set_option maxHeartbeats 1100000 in
theorem integral_inc (a : O k) : integral (inc k a) := ⟨a,rfl⟩
set_option maxHeartbeats 1100000 in
theorem integral_zero : integral (0:K k) := ⟨0,(map_zero _).symm⟩
set_option maxHeartbeats 1100000 in
theorem integral_one : integral (1:K k) := ⟨1,(map_one _).symm⟩
set_option maxHeartbeats 1100000 in
theorem integral.neg (h : integral x) : integral (-x) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨-a,(map_neg _ _).symm⟩
set_option maxHeartbeats 1100000 in
theorem integral.mul (h : integral x) (g : integral y) : integral (x*y) := by
  obtain ⟨a,rfl⟩ := h;obtain ⟨b,rfl⟩ := g;exact ⟨a*b,(map_mul _ _ _).symm⟩
set_option maxHeartbeats 1100000 in
theorem integral.add (h : integral x) (g : integral y) : integral (x+y) := by
  obtain ⟨a,rfl⟩ := h;obtain ⟨b,rfl⟩ := g;exact ⟨a+b,(map_add _ _ _).symm⟩
set_option maxHeartbeats 1100000 in
theorem integral.sub (h : integral x) (g : integral y) : integral (x-y) := by
  rw [sub_eq_add_neg];exact h.add g.neg
set_option maxHeartbeats 1100000 in
theorem integral_power (h : 0 ≤ i) : integral (s k ^ i) := by
  lift i to ℕ using h
  rw [zpow_natCast,s,← map_pow];exact integral_inc _
set_option maxHeartbeats 1100000 in
theorem exactOrd.int_iff (h : exactOrd x i) : integral x ↔ 0 ≤ i := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨?_,fun g => (integral_power g).mul (integral_inc u)⟩
  rintro ⟨v,hv⟩
  by_contra hn
  have hlt : 0 < -i := by omega
  have he : inc k u = s k ^ (-i)*inc k v := by
    rw [← hv,← mul_assoc,← zpow_add₀ s_ne,neg_add_cancel,zpow_zero,one_mul]
  have hn' : ((-i).toNat:ℤ) = -i := by omega
  rw [← hn',zpow_natCast,s,← map_pow,← map_mul] at he
  have he' := inc_inj he
  have hzero : constantCoeff u = 0 := by
    rw [he',map_mul,map_pow,constantCoeff_X,zero_pow (by omega : (-i).toNat ≠ 0),zero_mul]
  exact (hu.map constantCoeff).ne_zero hzero
set_option maxHeartbeats 1100000 in
theorem exactOrd.unique (h : exactOrd x i) (g : exactOrd x j) : i=j := by
  have h1 := (h.div g).int_iff.mp (by rw [div_self h.ne]; exact integral_one)
  have h2 := (g.div h).int_iff.mp (by rw [div_self h.ne]; exact integral_one)
  omega
end LiuAOutside.Outside
end

/- Group -/
section
namespace LiuAOutside.Outside
set_option maxHeartbeats 1300000 in
abbrev ValidV (L : Type) [CommRing L] := {v : Space L // Supported v}
set_option maxHeartbeats 1300000 in
abbrev G (L : Type) [CommRing L] := Equiv.Perm (ValidV L)
variable {L : Type} [CommRing L]
set_option maxHeartbeats 1300000 in
def rt (a : R) (z : L) : G L :=
  if ha : D a a=1 then
    {toFun := fun v => ⟨step v.val (a,z),supported_step _ _⟩
     invFun := fun v => ⟨step v.val (a,-z),supported_step _ _⟩
     left_inv := fun v => Subtype.ext (undo _ v.property _ ha z)
     right_inv := fun v => Subtype.ext (by simpa using undo _ v.property _ ha (-z))}
  else 1
set_option maxHeartbeats 1300000 in
theorem rt_apply (a : R) (ha : D a a=1) (z : L) (v : ValidV L) :
    (rt a z v).val = step v.val (a,z) := by rw [rt,dif_pos ha]; rfl
set_option maxHeartbeats 1300000 in
theorem prod_apply (x y : G L) (v : ValidV L) : (x*y) v = x (y v) := rfl
set_option maxHeartbeats 1300000 in
theorem rt_mul (a : R) (z w : L) : rt a z * rt a w = rt a (z+w) := by
  by_cases ha : D a a=1
  · apply Equiv.ext;intro v;apply Subtype.ext
    rw [prod_apply,rt_apply _ ha,rt_apply _ ha,step_add _ ha,add_comm,rt_apply _ ha]
  simp [rt,ha]
set_option maxHeartbeats 1300000 in
theorem rt_zero (a : R) : rt a (0:L) = 1 := by
  by_cases ha : D a a=1
  · apply Equiv.ext;intro v;apply Subtype.ext
    rw [rt_apply _ ha,step_zero _ v.property]; rfl
  simp [rt,ha]
set_option maxHeartbeats 1300000 in
theorem rt_inv (a : R) (z : L) : (rt a z)⁻¹ = rt a (-z) := by
  apply inv_eq_of_mul_eq_one_right;rw [rt_mul,add_neg_cancel,rt_zero]
set_option maxHeartbeats 1300000 in
theorem rt_swap (h3 : (3:L)=0) (a b : R) (ha : D a a=1) (hb : D b b=1)
    (hop : b ≠ -a) (z w : L) :
    rt a z * rt b w = (if D (a+b) (a+b)=1 then rt (a+b) (w*(z*eps L a b)) else 1)
        * rt b w * rt a z := by
  apply Equiv.ext;intro v;apply Subtype.ext
  simp only [prod_apply,rt_apply a ha,rt_apply b hb,swap_simple h3 a b ha hb hop _ _ _ v.property]
  split
  next h => rw [rt_apply _ h,rt_apply _ hb,rt_apply _ ha]
  next => change _ = (rt b w (rt a z v)).val;rw [rt_apply _ hb,rt_apply _ ha]
set_option maxHeartbeats 1300000 in
def wordG (w : List (R × L)) : G L := w.foldl (fun g p => rt p.1 p.2*g) 1
set_option maxHeartbeats 1300000 in
def legal (w : List (R × L)) := ∀ p ∈ w, D p.1 p.1=1
set_option maxHeartbeats 1300000 in
theorem wordG_apply (w : List (R × L)) (hw : legal w) (v : ValidV L) :
    (wordG w v).val = w.foldl step v.val := by
  suffices ∀ g : G L, (w.foldl (fun t p => rt p.1 p.2*t) g v).val = w.foldl step (g v).val from this 1
  induction w with
  | nil => intro g;rfl
  | cons p w ih =>
    intro g
    rw [List.foldl_cons,List.foldl_cons,ih (fun q h => hw q (List.mem_cons_of_mem _ h)),
      prod_apply,rt_apply _ (hw p (by simp))]
set_option maxHeartbeats 1300000 in
inductive Built (P : R → L → Prop) : G L → Prop
  | one : Built P 1
  | more {g : G L} (h : Built P g) (a : R) (z : L) (ha : D a a=1) (hz : P a z) :
    Built P (rt a z * g)
variable {P Q : R → L → Prop} {x y : G L}
set_option maxHeartbeats 1300000 in
theorem Built.single {a : R} {z : L} (ha : D a a=1) (h : P a z) : Built P (rt a z) := by
  simpa using Built.more Built.one a z ha h
set_option maxHeartbeats 1300000 in
theorem Built.mul (h : Built P x) (g : Built P y) : Built P (x*y) := by
  induction h with
  | one => simpa
  | more _ a z ha hz ih => rw [mul_assoc];exact ih.more a z ha hz
set_option maxHeartbeats 1300000 in
theorem Built.inv (h : Built P x) (hp : ∀ a z, P a z → P a (-z)) : Built P x⁻¹ := by
  induction h with
  | one => rw [inv_one];exact .one
  | more _ a z ha hz ih => rw [mul_inv_rev,rt_inv];exact ih.mul (.single ha (hp a z hz))
set_option maxHeartbeats 1300000 in
theorem Built.mono (h : Built P x) (hp : ∀ a z, D a a=1 → P a z → Q a z) : Built Q x := by
  induction h with
  | one => exact .one
  | more _ a z ha hz ih => exact ih.more a z ha (hp a z ha hz)
end LiuAOutside.Outside
end

/- Torus -/
section
namespace LiuAOutside.Outside
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
def diagAct (i : R) (u : Kˣ) (v : Space K) : Space K :=
  (v.1,fun b => (↑(u ^ H i b) : K) * v.2 b)
set_option maxHeartbeats 1400000 in
theorem diagAct_inv (i : R) (u : Kˣ) (v : Space K) :
    diagAct i u (diagAct i u⁻¹ v) = v := by
  apply Prod.ext
  · rfl
  funext b
  simp only [diagAct,inv_zpow,← mul_assoc,Units.mul_inv,one_mul]
set_option maxHeartbeats 1400000 in
theorem diagAct_step (i : R) (u : Kˣ) (a : R) (v : Space K) (z : K) :
    diagAct i u (step v (a,z)) = step (diagAct i u v) (a,z*↑(u ^ H i a)) := by
  have he : (↑(u ^ H i a) : K) * ↑(u ^ H i (-a)) = 1 := by simp [Hneg,zpow_neg]
  have ho (b : R) : (↑(u ^ H i a) : K) * ↑(u ^ H i (b-a)) = ↑(u ^ H i b) := by
    rw [← Units.val_mul,← zpow_add,Hsub,show H i a + (H i b-H i a) = H i b by omega]
  apply Prod.ext
  · funext j
    simp only [diagAct,step]
    rw [mul_assoc z _ (_ * _),← mul_assoc (↑(u ^ H i a) : K),he,one_mul]
  funext b
  by_cases hb : D b b = 1
  · simp only [diagAct,step,hb,ite_true,mul_add]
    congr 1
    · by_cases h : b=a
      · subst b
        simp only [ite_true,mul_sub,mul_pow,pow_two (↑(u ^ H i a) : K)]
        have hq := congrArg (fun r : K => z^2 * (↑(u ^ H i a) : K) * r * v.2 (-a)) he
        linear_combination -hq
      · simp [h]
    · split_ifs
      all_goals first | rw [← ho b]; ring | ring
  · simp [diagAct,step,hb]
set_option maxHeartbeats 1400000 in
def twist (u : Kˣ) (i : R) : G K where
  toFun v := ⟨diagAct i u v.val,fun b hb => by simp [diagAct,v.property b hb]⟩
  invFun v := ⟨diagAct i u⁻¹ v.val,fun b hb => by simp [diagAct,v.property b hb]⟩
  left_inv v := Subtype.ext (by simpa using diagAct_inv i u⁻¹ v.val)
  right_inv v := Subtype.ext (diagAct_inv i u v.val)
set_option maxHeartbeats 1400000 in
theorem twist_apply (u : Kˣ) (i : R) (v : ValidV K) :
    (twist u i v).val = diagAct i u v.val := rfl
set_option maxHeartbeats 1400000 in
theorem twist_rt (u : Kˣ) (i a : R) (z : K) :
    twist u i * rt a z = rt a (z*↑(u ^ H i a)) * twist u i := by
  by_cases ha : D a a=1
  · apply Equiv.ext;intro v;apply Subtype.ext
    rw [prod_apply,prod_apply,twist_apply,rt_apply _ ha,rt_apply _ ha,twist_apply,diagAct_step]
  simp [rt,ha]
set_option maxHeartbeats 1400000 in
theorem twist_add (u : Kˣ) (i j : R) :
    twist u (i+j) = twist u i * twist u j := by
  apply Equiv.ext;intro v;apply Subtype.ext
  rw [prod_apply,twist_apply,twist_apply,twist_apply]
  apply Prod.ext
  · rfl
  funext b
  simp [diagAct,Hsymm (i+j),Hsum,Hsymm b i,Hsymm b j,zpow_add,mul_assoc]
set_option maxHeartbeats 1400000 in
theorem twist_mul (u w : Kˣ) (i : R) :
    twist (u*w) i = twist u i * twist w i := by
  apply Equiv.ext;intro v;apply Subtype.ext
  rw [prod_apply,twist_apply,twist_apply,twist_apply]
  simp [diagAct,mul_zpow,mul_assoc]
end LiuAOutside.Outside
end

/- Weyl -/
section
namespace LiuAOutside.Outside
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
def repG (a : R) (u : Kˣ) : G K :=
  rt a (↑u : K) * rt (-a) (↑u⁻¹ : K) * rt a (↑u : K)
set_option maxHeartbeats 1500000 in
theorem repG_apply (a : R) (ha : D a a=1) (u : Kˣ) (v : ValidV K) :
    (repG a u v).val = rep a u v.val := by
  rw [repG,prod_apply,prod_apply,rt_apply _ ha,rt_apply _ (show D (-a) (-a)=1 by rw [Dneg,ha]),rt_apply _ ha]
  rfl
set_option maxHeartbeats 1500000 in
theorem W_apply (a : R) (ha : D a a=1) (v : ValidV K) :
    (repG a 1 v).val = weyl a v.val := by rw [repG_apply _ ha];simp [rep,weyl]
set_option maxHeartbeats 1500000 in
theorem w_scale (a b : R) (ha : D a a=1) (hb : D b b=1)
    (v w : Space K) (z : K) (hv : v.2 (reflR a b)=z*w.2 (reflR a b)) :
    (weyl a v).2 b=z*(weyl a w).2 b := by
  by_cases he : b = a
  · subst b;rw [refl_self a ha] at hv;rw [weyl_pos a ha,weyl_pos a ha,hv]
  by_cases hn : b = -a
  · subst b;rw [refl_neg,refl_self a ha,neg_neg] at hv;rw [weyl_neg a ha,weyl_neg a ha,hv]
  have h := pair_range b a hb ha he hn
  rw [Hsymm b a] at h
  have ht : H a b = 0 ∨ H a b = 1 ∨ H a b = -1 := by omega
  rcases ht with ht|ht|ht
  · have ht' : H (-a) b = 0 := by rw [Hsymm,Hneg,Hsymm,ht,neg_zero]
    simp only [weyl,stable a b ha hb ht,stable (-a) b (by rw [Dneg,ha]) hb ht']
    simpa [reflR,ht] using hv
  · have hr : D (b-a) (b-a) = 1 := by rw [diff,hb,ha,Hsymm,ht]; omega
    rw [reflR,ht,one_smul] at hv
    rw [(pair_action a b ha hb hr v).1,(pair_action a b ha hb hr w).1,hv]; ring
  · have hr : D (b+a) (b+a) = 1 := by rw [plus,hb,ha,Hsymm,ht]; omega
    rw [reflR,ht,neg_smul,one_smul,sub_neg_eq_add] at hv
    have hp (x : Space K) := (pair_action a (b+a) ha hr (by simpa) x).2
    simp only [add_sub_cancel_right] at hp
    rw [hp,hp,hv];ring
set_option maxHeartbeats 1500000 in
theorem W_twist (a i : R) (ha : D a a=1) (u : Kˣ) :
    repG a 1 * twist u i = twist u (reflR a i) * repG a 1 := by
  apply Equiv.ext;intro v;apply Subtype.ext
  rw [prod_apply,prod_apply]
  apply Prod.ext
  · funext j
    rw [W_apply _ ha,twist_apply,twist_apply,W_apply _ ha,weyl_cart _ ha]
    simp [diagAct,weyl_cart _ ha,tor]
  funext b
  by_cases hb : D b b=1
  · rw [W_apply _ ha,twist_apply,twist_apply,W_apply _ ha]
    apply w_scale _ _ ha hb
    have he : H i (reflR a b)=H (reflR a i) b := by
      rw [Hsymm (reflR a i),reflR,reflR,Hsub,Hsub,Hsmul,Hsmul,Hsymm b i,Hsymm b a,Hsymm i a,mul_comm]
    simp [diagAct,he]
  rw [(repG a 1 (twist u i v)).property b hb,(twist u (reflR a i) (repG a 1 v)).property b hb]
set_option maxHeartbeats 1500000 in
theorem twist_negi (u : Kˣ) (i : R) : twist u (-i) = twist u⁻¹ i := by
  apply Equiv.ext;intro v;apply Subtype.ext
  rw [twist_apply,twist_apply]
  simp [diagAct,Hsymm (-i),Hneg,fun b => Hsymm b i,zpow_neg,inv_zpow]
set_option maxHeartbeats 1500000 in
theorem rep_eq_twist (i : Fin 8) (u : Kˣ) :
    repG (e i) u = twist u (e i) * repG (e i) 1 := by
  have he : repG (e i) u = twist u (dualRoot i) * (repG (e i) 1 * twist u⁻¹ (dualRoot i)) := by
    apply Equiv.ext;intro v;apply Subtype.ext
    rw [prod_apply,prod_apply,repG_apply _ (root_e i),twist_apply,W_apply _ (root_e i),twist_apply]
    have he' (z : Kˣ) : diagAct (dualRoot i) z = scale i z := by
      funext w; simp [diagAct,scale,Hsymm (dualRoot i),dual_eval]
    rw [he',he']
    simpa only [Function.comp_apply,e,ite_true,zpow_one] using
      (congrFun (scale_weyl i (e i) u) v.val).symm
  rw [he,W_twist _ _ (root_e i),← twist_negi,← mul_assoc,← twist_add,reflR,dual_eval,
    show e i i=1 by simp [e],one_smul,← sub_eq_add_neg,sub_sub_cancel]
set_option maxHeartbeats 1500000 in
theorem rt_factor (i : Fin 8) (u : Kˣ) :
    rt (-e i) (u:K) = rt (e i) (-↑u⁻¹:K) * repG (e i) u⁻¹ * rt (e i) (-↑u⁻¹:K) := by
  rw [repG,inv_inv,← mul_assoc,← mul_assoc,rt_mul,neg_add_cancel,rt_zero,one_mul,mul_assoc,
    rt_mul,add_neg_cancel,rt_zero,mul_one]
end LiuAOutside.Outside
end

/- Neg -/
section
namespace LiuAOutside.Outside
variable {L : Type} [CommRing L]
set_option maxHeartbeats 1100000 in
def InJ (a : R) := a 6=0 ∧ a 7=0
set_option maxHeartbeats 1100000 in
theorem InJ.plus {a b : R} (ha : InJ a) (hb : InJ b) : InJ (a+b) := by
  simp [InJ,ha.1,ha.2,hb.1,hb.2]
set_option maxHeartbeats 1100000 in
theorem heights (a b : R) : ht (a+b)=ht a+ht b := by simp [ht,Finset.sum_add_distrib]
set_option maxHeartbeats 1100000 in
abbrev low (h : ℤ) (a : R) := InJ a ∧ ht a ≤ -h
set_option maxHeartbeats 1100000 in
abbrev gen (P : R → Prop) (g : G L) := Built (fun a _ => P a) g
set_option maxHeartbeats 1100000 in
inductive Track (P : R → Prop) (b : R) : G L → L → Prop
  | one : Track P b 1 0
  | more {g : G L} {x : L} (h : Track P b g x) (a : R) (z : L) (ha : D a a=1) (hz : P a) :
    Track P b (rt a z * g) ((if a=b then z else 0)+x)
variable {P Q : R → Prop} {g : G L} {b : R} {x : L}
set_option maxHeartbeats 1100000 in
theorem track_some (hg : gen P g) (b : R) : ∃ x, Track P b g x := by
  induction hg with
  | one => exact ⟨0,.one⟩
  | more _ a z ha hz ih => obtain ⟨x,hx⟩ := ih;exact ⟨_,hx.more a z ha hz⟩
set_option maxHeartbeats 1100000 in
theorem Track.mono (hg : Track P b g x) (hp : ∀ a, P a → Q a) : Track Q b g x := by
  induction hg with
  | one => exact .one
  | more _ a z ha hz ih => exact ih.more a z ha (hp a hz)
set_option maxHeartbeats 1100000 in
theorem Track.generated (hg : Track P b g x) : gen P g := by
  induction hg with
  | one => exact .one
  | more _ a z ha hz ih => exact ih.more a z ha hz
set_option maxHeartbeats 1100000 in
theorem push_letter (h3 : (3:L)=0) (hg : gen P g) (hb : D b b=1) (z : L)
    (hop : ∀ a, D a a=1 → P a → a ≠ -b)
    (hadd : ∀ a, D a a=1 → P a → D (b+a) (b+a)=1 → P (b+a)) :
    ∃ q, gen P q ∧ rt b z * g = q * rt b z := by
  induction hg with
  | one => exact ⟨1,.one,by simp⟩
  | more _ a y ha hy ih =>
    obtain ⟨r,hr,he⟩ := ih
    rw [← mul_assoc,rt_swap h3 _ _ hb ha (hop a ha hy),mul_assoc _ (rt b z),he,← mul_assoc]
    refine ⟨_,?_,rfl⟩
    split
    next h => exact (Built.more .one _ _ h (hadd a ha hy h) |>.mul (.single ha hy)).mul hr
    next => rw [one_mul];exact hr.more a y ha hy
set_option maxHeartbeats 1100000 in
abbrev ExceptR (P : R → Prop) (b a : R) := P a ∧ a ≠ b
set_option maxHeartbeats 1100000 in
theorem push_low (h3 : (3:L)=0) {h : ℤ} (hh : 0<h)
    (hp : ∀ a, P a → low h a) (hq : ∀ a, low (h+1) a → P a)
    (hb : D b b=1) (hj : InJ b) (hd : ht b= -h)
    (hg : gen (ExceptR P b) g) (z : L) :
    ∃ q, gen (ExceptR P b) q ∧ rt b z * g = q * rt b z := by
  apply push_letter h3 hg hb z
  · intro a _ ha he
    have ht' := (hp a ha.1).2
    rw [he,ht_neg,hd] at ht';omega
  intro a _ ha _
  have ht' := (hp a ha.1).2
  exact ⟨hq _ ⟨hj.plus (hp a ha.1).1, by rw [heights];omega⟩,
    fun he => by have e := heights b a;rw [he] at e;omega⟩
set_option maxHeartbeats 1100000 in
theorem Track.split_right (h3 : (3:L)=0) {h : ℤ} (hh : 0<h)
    (hp : ∀ a, P a → low h a) (hq : ∀ a, low (h+1) a → P a)
    (hb : D b b=1) (hj : InJ b) (hd : ht b= -h)
    (hg : Track P b g x) :
    ∃ q, gen (ExceptR P b) q ∧ g = q * rt b x := by
  induction hg with
  | one => exact ⟨1,.one,by simp [rt_zero]⟩
  | more _ a y ha hy ih =>
    obtain ⟨r,hr,he⟩ := ih
    by_cases hab : a=b
    · subst a
      obtain ⟨q,hq',eq⟩ := push_low h3 hh hp hq hb hj hd hr y
      refine ⟨q,hq',?_⟩
      rw [he,← mul_assoc,eq,mul_assoc,rt_mul,if_pos rfl]
    exact ⟨_,hr.more a y ha ⟨hy,hab⟩,by rw [if_neg hab,zero_add,he,mul_assoc]⟩
set_option maxHeartbeats 1100000 in
theorem Track.split_left (h3 : (3:L)=0) {h : ℤ} (hh : 0<h)
    (hp : ∀ a, P a → low h a) (hq : ∀ a, low (h+1) a → P a)
    (hb : D b b=1) (hj : InJ b) (hd : ht b= -h)
    (hg : Track P b g x) :
    ∃ q, gen (ExceptR P b) q ∧ g = rt b x * q := by
  obtain ⟨r,hr,he⟩ := hg.split_right h3 hh hp hq hb hj hd
  obtain ⟨q,hq',eq⟩ := push_low h3 hh hp hq hb hj hd hr (-x)
  refine ⟨q,hq',?_⟩
  rw [← rt_inv,inv_mul_eq_iff_eq_mul] at eq
  rw [he,eq,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
end LiuAOutside.Outside
end

/- Away -/
section
namespace LiuAOutside.Outside
variable {L : Type} [CommRing L] {g : G L} {i : Fin 8}
set_option maxHeartbeats 1200000 in
theorem InJ.minus {a : R} (ha : InJ a) : InJ (-a) := by simp [InJ,ha.1,ha.2]
set_option maxHeartbeats 1200000 in
theorem InJ.refl {a b : R} (ha : InJ a) (hb : InJ b) : InJ (reflR a b) := by
  simp [reflR,InJ,ha.1,ha.2,hb.1,hb.2]
set_option maxHeartbeats 1200000 in
theorem W_away (h3 : (3:L)=0) (hj : InJ (e i))
    (hg : gen (ExceptR (low 1) (-e i)) g) :
    ∃ q, gen (low 1) q ∧ repG (e i) 1 * g = q * repG (e i) 1 := by
  induction hg with
  | one => exact ⟨1,.one,by simp⟩
  | more _ a z ha hp ih =>
    obtain ⟨r,hr,he⟩ := ih
    obtain ⟨u,hu⟩ := (lift_weyl h3 i (e i) (root_e i) (fun _ => rfl)).transport a ha
    have hpos := refl_pos i (-a) (by rw [Dneg,ha]) (by rw [ht_neg];have := hp.1.2;omega)
      (by intro e; apply hp.2; rw [← e,neg_neg])
    rw [refl_neg,ht_neg] at hpos
    have hh : D (reflR (e i) a) (reflR (e i) a)=1 := by rw [refl_norm _ _ (root_e i),ha]
    have eq : repG (e i) 1 * rt a z = rt (reflR (e i) a) (z * ↑u) * repG (e i) 1 := by
      apply Equiv.ext;intro v;apply Subtype.ext
      rw [prod_apply,prod_apply,W_apply _ (root_e i),rt_apply _ ha,rt_apply _ hh,W_apply _ (root_e i)]
      exact hu z v.val v.property
    exact ⟨_,hr.more _ (z * ↑u) hh ⟨hj.refl hp.1.1,by omega⟩,
      by rw [← mul_assoc,eq,mul_assoc,he,mul_assoc]⟩
set_option maxHeartbeats 1200000 in
theorem pos_away (h3 : (3:L)=0) (hj : InJ (e i))
    (hg : gen (ExceptR (low 1) (-e i)) g) (z : L) :
    ∃ q, gen (ExceptR (low 1) (-e i)) q ∧ rt (e i) z * g = q * rt (e i) z := by
  apply push_letter h3 hg (root_e i) z (fun _ _ ha => ha.2)
  intro a ha hp hadd
  have hne := height_ne _ hadd
  rw [heights,hte] at hne
  have hl := hp.1.2
  refine ⟨⟨hj.plus hp.1.1,by rw [heights,hte];omega⟩,?_⟩
  intro he
  have h : a = -(e i) - e i := by rw [← he];abel
  rw [h,diff,Dneg,root_e,Hsymm,Hneg,H,root_e] at ha
  omega
set_option maxHeartbeats 1200000 in
theorem track_raise (h3 : (3:L)=0) (hj : InJ (e i)) {b : R} {h : ℤ}
    (hh : 1<h) (hd : ht b= -h) (hs : D (e i+b) (e i+b)=1)
    {x : L} (hg : Track (low h) b g x) :
    ∃ q, Track (low (h-1)) (e i+b) q (x*eps L (e i) b) ∧ rt (e i) 1 * g = q * rt (e i) 1 := by
  induction hg with
  | one => exact ⟨1,by rw [zero_mul];exact .one,by simp⟩
  | @more g x _ a z ha hp ih =>
    obtain ⟨r,hr,he⟩ := ih
    have hl := hp.2
    have hn : a ≠ -e i := by intro e;rw [e,ht_neg,hte] at hl;omega
    have hne : a ≠ e i+b := by intro e;rw [e,heights,hte] at hl;omega
    have ht := hr.more a z ha ⟨hp.1,by omega⟩
    rw [if_neg hne,zero_add] at ht
    rw [← mul_assoc,rt_swap h3 _ _ (root_e i) ha hn,mul_assoc _ (rt (e i) 1),he,← mul_assoc]
    refine ⟨_,?_,rfl⟩
    rw [mul_assoc]
    split
    next had =>
      have hu := ht.more (e i+a) (z*(1*eps L (e i) a)) had ⟨hj.plus hp.1,by rw [heights,hte];omega⟩
      by_cases hab : a=b
      · subst a;simpa [add_mul] using hu
      simpa [hab] using hu
    next had =>
      have hab : a ≠ b := by intro e;subst a;exact had hs
      simpa [hab] using ht
end LiuAOutside.Outside
end

/- Compact -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k]
set_option maxHeartbeats 1300000 in
noncomputable def su (k : Type) [Field k] : (K k)ˣ := Units.mk0 _ s_ne
set_option maxHeartbeats 1300000 in
noncomputable abbrev T (k : Type) [Field k] (l : R) := twist (su k) l
set_option maxHeartbeats 1300000 in
theorem su_val (m : ℤ) : (↑(su k ^ m):K k)=s k ^ m := by rw [Units.val_zpow_eq_zpow_val];rfl
set_option maxHeartbeats 1300000 in
abbrev Cpt (g : G (K k)) := Built (fun a z => InJ a ∧ integral z) g
variable {g n q x y : G (K k)} {l m : R} {i : Fin 8}
set_option maxHeartbeats 1300000 in
theorem cpt_inv (h : Cpt g) : Cpt g⁻¹ := h.inv (fun _ _ h => ⟨h.1,h.2.neg⟩)
set_option maxHeartbeats 1300000 in
theorem cpt_rep (hj : InJ (e i)) (u : (K k)ˣ) (hu : integral (u:K k)) (hv : integral (↑u⁻¹:K k)) :
    Cpt (repG (e i) u) :=
  ((Built.single (root_e i) ⟨hj,hu⟩ : Cpt _).mul
    (.single (by rw [Dneg,root_e]) ⟨hj.minus,hv⟩)).mul (.single (root_e i) ⟨hj,hu⟩)
set_option maxHeartbeats 1300000 in
theorem cpt_W (k : Type) [Field k] (hj : InJ (e i)) : Cpt (repG (e i) (1:(K k)ˣ)) :=
  cpt_rep hj 1 integral_one (by simp;exact integral_one)
set_option maxHeartbeats 1300000 in
theorem cpt_twist (hj : InJ (e i)) (u : (K k)ˣ) (hu : exactOrd (u:K k) 0) :
    Cpt (twist u (e i)) := by
  have hv : integral (↑u⁻¹:K k) := by
    rw [Units.val_inv_eq_inv_val];exact hu.inv.int_iff.mpr (by decide)
  have hh := (cpt_rep hj u (hu.int_iff.mpr le_rfl) hv).mul (cpt_inv (cpt_W k hj))
  rwa [rep_eq_twist,mul_assoc,mul_inv_cancel,mul_one] at hh
set_option maxHeartbeats 1300000 in
def Reach (g : G (K k)) (l : R) (n : G (K k)) :=
  ∃ x y, Cpt x ∧ Cpt y ∧ T k l * n = x * g * y
set_option maxHeartbeats 1300000 in
def Peak (g : G (K k)) (l : R) :=
  ∀ m n, gen (low 1) n → Reach g m n → ht m ≤ ht l
set_option maxHeartbeats 1300000 in
theorem Reach.shift (hr : Reach g l n) (hx : Cpt x) (hy : Cpt y)
    (he : T k m * q = x * (T k l * n) * y) : Reach g m q := by
  obtain ⟨a,b,ha,hb,h⟩ := hr
  exact ⟨x*a,b*y,hx.mul ha,hb.mul hy,by rw [he,h];simp only [mul_assoc]⟩
set_option maxHeartbeats 1300000 in
theorem Reach.peel (hr : Reach g l n) (hx : Cpt x) (hy : Cpt y)
    (he : T k l * n = x * (T k m * q) * y) : Reach g m q := by
  apply hr.shift (cpt_inv hx) (cpt_inv hy)
  rw [he,← mul_assoc _ _ y,inv_mul_cancel_left,mul_inv_cancel_right]
set_option maxHeartbeats 1300000 in
theorem twist_int (i : Fin 8) (u : (K k)ˣ) (d : ℤ) :
    twist (u ^ d) (e i) = twist u (d • e i) := by
  apply Equiv.ext;intro v;apply Subtype.ext
  rw [twist_apply,twist_apply]
  simp only [diagAct,Hsymm (d • e i),Hsmul,fun b => Hsymm b (e i),zpow_mul]
set_option maxHeartbeats 1300000 in
theorem T_rt (k : Type) [Field k] (l a : R) (z : K k) :
    T k l * rt a z = rt a (z*s k ^ H a l) * T k l := by
  rw [T,twist_rt,su_val,Hsymm]
set_option maxHeartbeats 1300000 in
theorem T_rep (hj : InJ (e i)) (u : (K k)ˣ) {d : ℤ} (hu : exactOrd (u:K k) d) (l : R) :
    ∃ x, Cpt x ∧ T k l * repG (e i) u = x * T k (l+d • e i) * repG (e i) 1 := by
  let w := u/(su k ^ d)
  have hw : exactOrd (w:K k) 0 := by
    rw [show (w:K k)=(u:K k)/s k ^ d by rw [← su_val];simp [w]]
    simpa using hu.div (ord_power d)
  refine ⟨_,cpt_twist hj w hw,?_⟩
  have h : twist u (e i)=twist w (e i)*T k (d • e i) := by
    rw [T,← twist_int,← twist_mul];simp [w]
  have hc : T k l * twist w (e i)=twist w (e i) * T k l := by
    apply Equiv.ext;intro v;apply Subtype.ext
    rw [prod_apply,prod_apply,T,twist_apply,twist_apply,twist_apply,twist_apply]
    apply Prod.ext
    · rfl
    funext b; simp only [diagAct];ring
  rw [rep_eq_twist,h,← mul_assoc,← mul_assoc,hc,mul_assoc _ (T k l),← twist_add]
end LiuAOutside.Outside
end

/- Peak -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n q : G (K k)} {l : R} {i : Fin 8}
set_option maxHeartbeats 1500000 in
theorem ht_mult (d : ℤ) (i : Fin 8) : ht (d • e i) = d := by
  simp [ht,Pi.smul_apply,e]
set_option maxHeartbeats 1500000 in
theorem peak_reflect (h3 : (3:K k)=0) (hj : InJ (e i)) (hp : Peak g l)
    (hr : Reach g l n) (hn : gen (ExceptR (low 1) (-e i)) n) : 0 ≤ H (e i) l := by
  obtain ⟨q,hq,he⟩ := W_away h3 hj hn
  have hm : Reach g (reflR (e i) l) q := by
    apply hr.shift (cpt_W k hj) (cpt_inv (cpt_W k hj))
    rw [← mul_assoc,W_twist _ _ (root_e i),mul_assoc _ _ n,he,← mul_assoc,mul_inv_cancel_right]
  have h := hp _ _ hq hm
  rw [reflR,ht_sub,ht_mult] at h;omega
set_option maxHeartbeats 1500000 in
theorem peak_pivot (h3 : (3:K k)=0) (hj : InJ (e i)) (hp : Peak g l)
    (u : (K k)ˣ) (hr : Reach g l (rt (-e i) (u:K k)*n))
    (hn : gen (ExceptR (low 1) (-e i)) n) {d : ℤ}
    (hu : exactOrd (u:K k) d) (hδ : d < H (e i) l) : 0 ≤ d := by
  by_contra! hd
  have hv : exactOrd (↑u⁻¹:K k) (-d) := by rw [Units.val_inv_eq_inv_val];exact hu.inv
  obtain ⟨r,hr',er⟩ := pos_away h3 hj hn (-↑u⁻¹)
  obtain ⟨q,hq,eq⟩ := W_away h3 hj hr'
  obtain ⟨x,hx,ex⟩ := T_rep hj u⁻¹ hv l
  have hy : Cpt (rt (e i) (-↑u⁻¹:K k)) :=
    .single (root_e i) ⟨hj,(hv.int_iff.mpr (by omega)).neg⟩
  have hz : Cpt (rt (e i) ((-↑u⁻¹:K k)*s k ^ H (e i) l)) := by
    rw [neg_mul];exact .single (root_e i) ⟨hj,((hv.mul (ord_power _)).int_iff.mpr (by omega)).neg⟩
  have hm : Reach g (l+(-d) • e i) q := by
    apply hr.peel (hz.mul hx) ((cpt_W k hj).mul hy)
    rw [rt_factor,mul_assoc _ (rt (e i) _) n,er,mul_assoc (rt (e i) _),← mul_assoc,T_rt,
      mul_assoc (rt (e i) _) (T k l),← mul_assoc (T k l),ex]
    simp only [mul_assoc]
    rw [← mul_assoc (repG (e i) 1) r,eq,mul_assoc q]
  have h := hp _ _ hq hm
  rw [heights,ht_mult] at h;omega
set_option maxHeartbeats 1500000 in
theorem peak_simple (h3 : (3:K k)=0) (hj : InJ (e i)) (hp : Peak g l)
    (hr : Reach g l n) {z : K k} (hn : Track (low 1) (-e i) n z) :
    0 ≤ H (e i) l ∧ integral z := by
  obtain ⟨r,hr',he⟩ := hn.split_left h3 (by decide : (0:ℤ)<1) (fun _ h => h)
    (fun _ h => ⟨h.1,by have := h.2;omega⟩) (by rw [Dneg,root_e]) hj.minus (by rw [ht_neg,hte])
  rw [he] at hr
  by_cases hz : z=0
  · rw [hz,rt_zero,one_mul] at hr
    exact ⟨peak_reflect h3 hj hp hr hr',hz.symm ▸ integral_zero⟩
  obtain ⟨d,hd⟩ := ord_exists hz
  by_cases hδ : d < H (e i) l
  · have h := peak_pivot h3 hj hp (Units.mk0 z hz) hr hr' hd hδ
    exact ⟨by omega,hd.int_iff.mpr h⟩
  have hy : Cpt (rt (-e i) (z*s k ^ H (-e i) l)) := by
    rw [Hsymm,Hneg,Hsymm]
    exact .single (by rw [Dneg,root_e]) ⟨hj.minus,(hd.mul (ord_power _)).int_iff.mpr (by omega)⟩
  have hm : Reach g l r := by
    apply hr.peel hy (Built.one : Cpt (1:G (K k)))
    rw [← mul_assoc,T_rt,mul_assoc,mul_one]
  have h := peak_reflect h3 hj hp hm hr'
  exact ⟨h,hd.int_iff.mpr (by omega)⟩
end LiuAOutside.Outside
end

/- All -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n q : G (K k)} {l : R} {i : Fin 8}
set_option maxHeartbeats 1500000 in
def Domin (l : R) := ∀ i, InJ (e i) → 0 ≤ H (e i) l
set_option maxHeartbeats 1500000 in
theorem dominant (h3 : (3:K k)=0) (hp : Peak g l) (hr : Reach g l n)
    (hn : gen (low 1) n) : Domin l := by
  intro i hj
  obtain ⟨z,hz⟩ := track_some hn (-e i)
  exact (peak_simple h3 hj hp hr hz).1
set_option maxHeartbeats 1500000 in
theorem peak_all {n : G (K k)} (h3 : (3:K k)=0) (hp : Peak g l) (hl : Domin l) (hr : Reach g l n)
    {h : ℤ} (hh : 0<h) {b : R} (hb : D b b=1) (hj : InJ b) (hd : ht b= -h)
    {z : K k} (hn : Track (low h) b n z) : integral z := by
  by_cases he : h=1
  · subst h
    have hs := cover1 (-b) (by rw [Dneg,hb]) (by rw [ht_neg,hd];omega)
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hs
    have he' : b= -e i := by rw [hi,neg_neg]
    rw [he'] at hn
    exact (peak_simple h3 (by rw [hi];exact hj.minus) hp hr hn).2
  have hn' : D (-b) (-b)=1 := by rw [Dneg,hb]
  obtain ⟨i,hi,ha⟩ := pred_root (-b) hn' (sign _ hn' (by rw [ht_neg];omega))
    (fun i he => by have ht := congrArg ht he;rw [ht_neg,hd,hte] at ht;omega)
  have hi6 : i ≠ 6 := by intro h;subst i;simp [hj.1] at hi
  have hi7 : i ≠ 7 := by intro h;subst i;simp [hj.2] at hi
  have hij : InJ (e i) := by simp [InJ,e,hi6,hi7,Ne.symm hi6,Ne.symm hi7]
  rw [show -b-e i= -(e i+b) by abel,Dneg] at ha
  obtain ⟨q,hq,eq⟩ := track_raise h3 hij (by omega : 1<h) hd ha hn
  have hx : Cpt (rt (e i) ((1:K k)*s k ^ H (e i) l)) :=
    .single (root_e i) ⟨hij,integral_one.mul (integral_power (hl i hij))⟩
  have hy : Cpt (rt (e i) (1:K k)) := .single (root_e i) ⟨hij,integral_one⟩
  have hm : Reach g l q := by
    apply hr.shift hx (cpt_inv hy)
    rw [← mul_assoc,← T_rt,mul_assoc _ _ n,eq,← mul_assoc,mul_inv_cancel_right]
  have hz := peak_all h3 hp hl hm (by omega : 0<h-1) ha (hij.plus hj)
    (by rw [heights,hte,hd];omega) hq
  unfold eps at hz
  split at hz
  · simpa using hz
  simpa using hz.neg
termination_by h.toNat
decreasing_by omega
end LiuAOutside.Outside
end

/- Erase -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n q : G (K k)} {l : R} {h : ℤ}
set_option maxHeartbeats 1200000 in
def Trim (h : ℤ) (ls : List R) (b : R) := low h b ∧ (ht b = -h → b ∈ ls)
set_option maxHeartbeats 1200000 in
def HasInt (P : G (K k) → Prop) := ∀ m, P m → ∀ d : ℤ, 0<d → ∀ a : R,
  D a a=1 → InJ a → ht a= -d → ∀ x, Track (low d) a m x → integral x
set_option maxHeartbeats 1200000 in
theorem trim_layer (h3 : (3:K k)=0) (P : G (K k) → Prop) (hi : HasInt P)
    (hc : ∀ m y, P m → Cpt y → P (m*y)) (hh : 0<h) (ls : List R)
    (hn : gen (Trim h ls) n) (hp : P n) : ∃ m, P m ∧ gen (low (h+1)) m := by
  induction ls generalizing n with
  | nil =>
    refine ⟨n,hp,hn.mono ?_⟩
    intro a _ _ ha
    have hne : ht a ≠ -h := fun e => by simpa using ha.2 e
    exact ⟨ha.1.1,by have := ha.1.2;omega⟩
  | cons b ls ih =>
    by_cases hgood : D b b=1 ∧ InJ b ∧ ht b= -h
    · obtain ⟨hb,hj,hd⟩ := hgood
      obtain ⟨x,hx⟩ := track_some hn b
      obtain ⟨m,hm,he⟩ := hx.split_right h3 hh (fun _ ha => ha.1)
        (fun _ ha => ⟨⟨ha.1,by have := ha.2;omega⟩,fun e => by have := ha.2;omega⟩) hb hj hd
      have hy := hi _ hp h hh b hb hj hd x (hx.mono (fun _ ha => ha.1))
      have hn' := hc _ _ hp (cpt_inv (.single hb ⟨hj,hy⟩))
      rw [he,mul_inv_cancel_right] at hn'
      apply ih _ hn'
      apply hm.mono
      intro a _ _ ha
      exact ⟨ha.1.1,fun e => (List.mem_cons.mp (ha.1.2 e)).resolve_left ha.2⟩
    apply ih _ hp
    apply hn.mono
    intro a _ ha hls
    refine ⟨hls.1,fun e => (List.mem_cons.mp (hls.2 e)).resolve_left ?_⟩
    intro hab;subst a;exact hgood ⟨ha,hls.1.1,e⟩
set_option maxHeartbeats 1200000 in
theorem erase_all {h : ℤ} {n : G (K k)} (h3 : (3:K k)=0) (P : G (K k) → Prop) (hi : HasInt P)
    (hc : ∀ m y, P m → Cpt y → P (m*y)) (hh : 0<h)
    (hn : gen (low h) n) (hp : P n) : P 1 := by
  by_cases he : 30 ≤ h
  · have e : n=1 := by
      induction hn with
      | one => rfl
      | more _ a z ha hz _ =>
        have := hz.2
        exact False.elim (gt29 (-a) (by rw [Dneg,ha]) (-ht a-30).toNat (by rw [ht_neg];omega))
    rwa [← e]
  obtain ⟨m,hm,hm'⟩ := trim_layer h3 P hi hc hh roots
    (hn.mono (fun a _ ha hz => ⟨hz,fun _ => mem_roots a ha⟩)) hp
  exact erase_all h3 P hi hc (by omega : 0<h+1) hm' hm
termination_by (30-h).toNat
decreasing_by omega
end LiuAOutside.Outside
end

/- Scale -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {m d : ℤ} {v : V k}
set_option maxHeartbeats 1200000 in
def Scaled (m : ℤ) (v : V k) :=
  (∀ i, integral (s k ^ m * v.1 i)) ∧ ∀ b, D b b=1 → integral (s k ^ m * v.2 b)
set_option maxHeartbeats 1200000 in
theorem integral_int (z : ℤ) : integral (z:K k) := ⟨z,by simp⟩
set_option maxHeartbeats 1200000 in
theorem integral_sum (f : Fin 8 → K k) (h : ∀ i, integral (f i)) :
    integral (∑ i, f i) := by
  choose a ha using h
  exact ⟨∑ i,a i,by rw [map_sum];simp [ha]⟩
set_option maxHeartbeats 1200000 in
theorem denominator (z : K k) : ∃ d : ℤ, 0≤d ∧ integral (s k ^ d * z) := by
  by_cases hz : z=0
  · exact ⟨0,le_rfl,by rw [hz,mul_zero];exact integral_zero⟩
  obtain ⟨t,ht⟩ := ord_exists hz
  exact ⟨max 0 (-t),le_max_left _ _,((ord_power _).mul ht).int_iff.mpr (by omega)⟩
set_option maxHeartbeats 1200000 in
theorem Scaled.step_int (hv : Scaled m v) (a : R) (ha : D a a=1)
    (z : K k) (hd : 0≤d) (hz : integral (s k ^ d * z)) :
    Scaled (m+(d+d)) (step v (a,z)) := by
  have hs : integral (s k ^ d) := integral_power hd
  have fac : s k ^ (m+(d+d))=s k ^ m*(s k ^ d*s k ^ d) := by rw [zpow_add₀ s_ne,zpow_add₀ s_ne]
  have c (x : K k) (hx : integral (s k ^ m * x)) :
      integral (s k ^ (m+(d+d))*x) := by
    rw [fac,mul_comm _ (s k ^ d * _),mul_assoc];exact (hs.mul hs).mul hx
  have l (x : K k) (hx : integral (s k ^ m * x)) :
      integral (s k ^ (m+(d+d))*(z*x)) := by
    rw [fac,show s k ^ m * (s k ^ d * s k ^ d)*(z*x)=s k ^ d*(s k ^ d*z)*(s k ^ m*x) by ring]
    exact (hs.mul hz).mul hx
  have hn := hv.2 (-a) (by rw [Dneg,ha])
  constructor
  · intro i
    simp only [step,mul_sub]
    apply (c _ (hv.1 i)).sub
    rw [← mul_assoc];exact (l _ hn).mul (integral_int _)
  intro b hb
  simp only [step,hb,ite_true,mul_add]
  apply integral.add
  · apply (c _ (hv.2 b hb)).add
    split
    · rw [mul_sub]
      apply integral.sub
      · rw [fac,show s k ^ m * (s k ^ d * s k ^ d)*(z^2*v.2 (-a))=(s k ^ d*z)*(s k ^ d*z)*(s k ^ m*v.2 (-a)) by ring]
        exact (hz.mul hz).mul hn
      · apply l
        rw [Finset.mul_sum]
        apply integral_sum;intro i
        rw [mul_left_comm];exact (integral_int _).mul (hv.1 i)
    rw [mul_zero];exact integral_zero
  split
  next h =>
    split
    · exact l _ (hv.2 _ h)
    rw [neg_mul,mul_neg];exact (l _ (hv.2 _ h)).neg
  rw [mul_zero];exact integral_zero
variable {g : G (K k)}
set_option maxHeartbeats 1200000 in
theorem scaled_cpt (hg : Cpt g) (v : ValidV (K k)) (hv : Scaled m v.val) :
    Scaled m (g v).val := by
  induction hg with
  | one => exact hv
  | more _ a z ha hz ih =>
    rw [prod_apply,rt_apply _ ha]
    simpa using ih.step_int a ha z (le_refl (0:ℤ)) (by simpa using hz.2)
set_option maxHeartbeats 1200000 in
def Bounded (g : G (K k)) :=
  ∃ m, ∀ v : ValidV (K k), Scaled 0 v.val → Scaled m (g v).val
set_option maxHeartbeats 1200000 in
theorem bounded_neg {P : R → Prop} (hg : gen P g) : Bounded g := by
  induction hg with
  | one => exact ⟨0,fun _ h => h⟩
  | more _ a z ha hz ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨d,hd,he⟩ := denominator z
    refine ⟨m+(d+d),fun v hv => ?_⟩
    rw [prod_apply,rt_apply _ ha]
    exact (hm v hv).step_int a ha z hd he
set_option maxHeartbeats 1200000 in
theorem list_lower (f : R → ℤ) (ls : List R) :
    ∃ d : ℤ, 0≤d ∧ ∀ b ∈ ls, 0≤d+f b := by
  induction ls with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a ls ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨max d (-(f a)),by omega,?_⟩
    intro b hb;rcases List.mem_cons.mp hb with e|h
    · subst b;omega
    have := he b h;omega
set_option maxHeartbeats 1200000 in
theorem bounded_T (hg : Bounded g) (l : R) : Bounded (T k l*g) := by
  obtain ⟨m,hm⟩ := hg
  obtain ⟨d,hd,he⟩ := list_lower (H l) roots
  refine ⟨d+m,fun v hv => ?_⟩
  have hw := hm v hv
  rw [prod_apply,T,twist_apply]
  constructor
  · intro i
    rw [zpow_add₀ s_ne,mul_assoc]
    exact (integral_power hd).mul (hw.1 i)
  intro b hb
  simp only [diagAct,su_val]
  rw [zpow_add₀ s_ne,mul_mul_mul_comm,← zpow_add₀ s_ne]
  exact (integral_power (he b (mem_roots _ hb))).mul (hw.2 b hb)
set_option maxHeartbeats 1200000 in
theorem bounded_reach (hg : Bounded g) :
    ∃ m, ∀ l n, Reach g l n → ∀ v : ValidV (K k), Scaled 0 v.val → Scaled m ((T k l*n) v).val := by
  obtain ⟨m,hm⟩ := hg
  refine ⟨m,?_⟩
  rintro l n ⟨x,y,hx,hy,h⟩ v hv
  rw [h,prod_apply,prod_apply]
  exact scaled_cpt hx _ (hm _ (scaled_cpt hy _ hv))
end LiuAOutside.Outside
end

/- Max -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n : G (K k)} {l : R}
set_option maxHeartbeats 1800000 in
theorem ht_bound (l : R) (m : ℤ) (h : ∀ i, H (e i) l ≤ m) : ht l ≤ 620*m := by
  have eq : ht l = 135*H (e 0) l + 68*H (e 1) l + 91*H (e 2) l + 46*H (e 3) l +
      110*H (e 4) l + 84*H (e 5) l + 57*H (e 6) l + 29*H (e 7) l := by
    simp +decide [ht,Fin.sum_univ_eight,H,D,e];ring
  rw [eq]
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7]
set_option maxHeartbeats 1800000 in
theorem max_bound (hg : Bounded g) : ∃ M, ∀ l n, gen (low 1) n → Reach g l n → ht l ≤ M := by
  obtain ⟨m,hm⟩ := bounded_reach hg
  refine ⟨620*m,?_⟩
  intro l n hn hr
  let v : ValidV (K k) := ⟨(0,datum 0),datum_support _⟩
  have hv : Scaled 0 v.val := by
    constructor
    · intro i;simpa [v] using (integral_zero (k:=k))
    intro b _
    simp [v,datum]
    split
    · exact integral_one
    exact integral_zero
  have neg : Negative (n v).val := by
    clear hr
    induction hn with
    | one => exact neg_initial
    | more _ a z ha hz ih =>
      rw [prod_apply,rt_apply _ ha]
      exact neg_step _ ih a (by have := hz.2;omega) z
  apply ht_bound;intro i
  have hi := (hm l n hr v hv).2 _ (root_neg_i i)
  rw [prod_apply,T,twist_apply] at hi
  simp only [diagAct,su_val,neg.2.2,mul_one,Hneg,Hsymm l (e i)] at hi
  rw [← zpow_add₀ s_ne] at hi
  have := (ord_power _).int_iff.mp hi
  omega
set_option maxHeartbeats 1800000 in
theorem max_exists (hg : Bounded g) (hn : gen (low 1) n) (hr : Reach g l n) :
    ∃ m q, gen (low 1) q ∧ Reach g m q ∧ Peak g m := by
  classical
  obtain ⟨M,hM⟩ := max_bound hg
  let P (t : ℕ) := ∃ m q, gen (low 1) q ∧ Reach g m q ∧ (M-ht m).toNat=t
  have he : ∃ t, P t := ⟨_,l,n,hn,hr,rfl⟩
  obtain ⟨m,q,hq,hp,eq⟩ := Nat.find_spec he
  refine ⟨m,q,hq,hp,?_⟩
  intro a b hb ha
  have hle := Nat.find_min' he (show P (M-ht a).toNat from ⟨a,b,hb,ha,rfl⟩)
  have := hM a b hb ha
  omega
set_option maxHeartbeats 1800000 in
theorem cartan (h3 : (3:K k)=0) (l : R) (hn : gen (low 1) n) :
    ∃ m, Domin m ∧ Reach (T k l*n) m 1 := by
  obtain ⟨m,q,hq,hr,hp⟩ := max_exists (bounded_T (bounded_neg hn) l) hn
    (show Reach (T k l*n) l n from ⟨1,1,.one,.one,by simp⟩)
  have hd := dominant h3 hp hr hq
  refine ⟨m,hd,erase_all h3 (Reach (T k l*n) m) ?_ ?_ (by decide : (0:ℤ)<1) hq hr⟩
  · intro r hh d dh a ha hj he x hx
    exact peak_all h3 hp hd hh dh ha hj he hx
  intro r y hh hy
  apply hh.shift (Built.one : Cpt (1:G (K k))) hy
  rw [one_mul,mul_assoc]
end LiuAOutside.Outside
end

/- Anti -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {g n : G (K k)} {l : R}
set_option maxHeartbeats 1300000 in
theorem min_bound (hg : Bounded g) : ∃ M, ∀ l, Reach g l 1 → -ht l ≤ M := by
  obtain ⟨m,hm⟩ := bounded_reach hg
  refine ⟨620*m,?_⟩
  intro l hr
  rw [← ht_neg]
  apply ht_bound;intro i
  let v : ValidV (K k) := ⟨rootVec (K k) (e i),fun b hb => by
    have hne : b ≠ e i := by intro he;subst b;exact hb (root_e i)
    simp [rootVec,hne]⟩
  have hv : Scaled 0 v.val := by
    constructor
    · intro j;simpa [v,rootVec] using (integral_zero (k:=k))
    intro b _
    simp only [v,rootVec,zpow_zero,one_mul]
    split
    · exact integral_one
    exact integral_zero
  have hi := (hm l 1 hr v hv).2 _ (root_e i)
  rw [mul_one,T,twist_apply] at hi
  simp only [diagAct,su_val,v,rootVec,ite_true,mul_one,Hsymm l (e i)] at hi
  rw [← zpow_add₀ s_ne] at hi
  have := (ord_power _).int_iff.mp hi
  rw [Hneg];omega
set_option maxHeartbeats 1300000 in
theorem anti_exists (hg : Bounded g) (hr : Reach g l 1) :
    ∃ m, Domin m ∧ Reach g (-m) 1 := by
  classical
  obtain ⟨M,hM⟩ := min_bound hg
  let P (t : ℕ) := ∃ m, Reach g m 1 ∧ (M+ht m).toNat=t
  have he : ∃ t, P t := ⟨_,l,hr,rfl⟩
  obtain ⟨m,hp,eq⟩ := Nat.find_spec he
  refine ⟨-m,?_,by rwa [neg_neg]⟩
  intro i hj
  have hn : Reach g (reflR (e i) m) 1 := by
    apply hp.shift (cpt_W k hj) (cpt_inv (cpt_W k hj))
    rw [mul_one,mul_one,W_twist _ _ (root_e i),mul_inv_cancel_right]
  have hle := Nat.find_min' he (show P (M+ht (reflR (e i) m)).toNat from ⟨_,hn,rfl⟩)
  have := hM _ hn
  rw [reflR,ht_sub,ht_mult] at hle this
  rw [Hneg];omega
set_option maxHeartbeats 1300000 in
theorem levi_cartan (h3 : (3:K k)=0) (l : R) (hn : gen (low 1) n) :
    ∃ m, Domin m ∧ Reach (T k l*n) (-m) 1 := by
  obtain ⟨_,_,hr⟩ := cartan h3 l hn
  exact anti_exists (bounded_T (bounded_neg hn) l) hr
end LiuAOutside.Outside
end

/- Levi -/
section
namespace LiuAOutside.Outside
variable {L M : Type} [CommRing L] [CommRing M]
set_option maxHeartbeats 1400000 in
def cone (v : Space L) := ∀ b, 0 < b 6 ∨ 0 < b 7 → v.2 b=0
set_option maxHeartbeats 1400000 in
def levWord (w : List (R × L)) := ∀ p ∈ w, InJ p.1
set_option maxHeartbeats 1400000 in
theorem cone_initial (c : L) : cone (0,datum c) := by
  intro b hb
  have hn : ¬ ∃ i, b= -e i := by
    rintro ⟨i,rfl⟩
    simp [e] at hb;split_ifs at hb <;> omega
  have ht : b ≠ θ := by intro e;subst b;revert hb;decide
  simp [datum,hn,ht]
set_option maxHeartbeats 1400000 in
theorem cone_step {v : Space L} (hv : cone v) (a : R) (ha : a 6 ≤ 0 ∧ a 7 ≤ 0) (z : L) :
    cone (step v (a,z)) := by
  intro b hb
  have hne : b ≠ a := by intro e;subst b;omega
  have hs : 0 < (b-a) 6 ∨ 0 < (b-a) 7 := by simp only [Pi.sub_apply];omega
  simp [step,hne,hv b hb,hv _ hs]
set_option maxHeartbeats 1400000 in
theorem cone_fold {v : Space L} (hv : cone v) {w : List (R × L)} (hw : levWord w) :
    cone (w.foldl step v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons p ps ih =>
    have h := hw p (by simp)
    exact ih (cone_step hv p.1 ⟨h.1.le,h.2.le⟩ p.2) (fun q hq => hw q (List.mem_cons_of_mem _ hq))
set_option maxHeartbeats 1400000 in
theorem trans_step (f : L →+* M) (v : Space L) (p : R × L) :
    transfer f (step v p) = step (transfer f v) (p.1,f p.2) := by
  apply Prod.ext
  · funext i;simp [transfer,step]
  funext b;simp [transfer,step,map_sum,apply_ite f]
set_option maxHeartbeats 1400000 in
def mword (f : L →+* M) (w : List (R × L)) := w.map fun p => (p.1,f p.2)
set_option maxHeartbeats 1400000 in
theorem trans_fold (f : L →+* M) (v : Space L) (w : List (R × L)) :
    transfer f (w.foldl step v) = (mword f w).foldl step (transfer f v) := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    change transfer f (ps.foldl step (step v p)) = (mword f ps).foldl step (step (transfer f v) (p.1,f p.2))
    rw [ih,trans_step]
set_option maxHeartbeats 1400000 in
theorem legal_map (f : L →+* M) {w : List (R × L)} (hw : legal w) : legal (mword f w) := by
  intro p hp;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp;exact hw r hr
variable {k : Type} [Field k] {g : G (K k)}
set_option maxHeartbeats 1400000 in
theorem cpt_word (hg : Cpt g) :
    ∃ w : SeriesWord k, validWord w ∧ levWord w ∧ g=wordG (mword (inc k) w) := by
  induction hg with
  | one => exact ⟨[],by simp [validWord],by simp [levWord],rfl⟩
  | more _ a z ha hz ih =>
    obtain ⟨w,hw,hj,e⟩ := ih
    obtain ⟨hi,u,rfl⟩ := hz
    refine ⟨w++[(a,u)],?_,?_,?_⟩
    · intro p hp;rcases List.mem_append.mp hp with h|h
      · exact hw p h
      rw [List.mem_singleton.mp h];exact ha
    · intro p hp;rcases List.mem_append.mp hp with h|h
      · exact hj p h
      rw [List.mem_singleton.mp h];exact hi
    rw [e];simp [wordG,mword,List.foldl_append]
end LiuAOutside.Outside
end

/- Proj -/
section
namespace LiuAOutside.Outside
variable {L : Type} [CommRing L]
set_option maxHeartbeats 1200000 in
def part (v : Space L) : Space L := (v.1, fun b => if b 6=0 ∧ b 7=0 then v.2 b else 0)
set_option maxHeartbeats 1200000 in
theorem part_step (v : Space L) (a : R) (ha : InJ a) (z : L) :
    part (step v (a,z)) = step (part v) (a,z) := by
  apply Prod.ext
  · funext i;simp [step,part,ha.1,ha.2]
  funext b
  by_cases h : b 6=0 ∧ b 7=0
  · simp [step,part,ha.1,ha.2,h.1,h.2]
  have hn : b ≠ a := by intro he;subst b;exact h ha
  simp [step,part,ha.1,ha.2,h,hn]
set_option maxHeartbeats 1200000 in
theorem part_out {v : Space L} (hv : cone v) (hs : Supported v) (a : R) (ha : a 6 ≤ 0 ∧ a 7 ≤ 0)
    (ho : ¬InJ a) (z : L) : part (step v (a,z)) = part v := by
  unfold InJ at ho
  have h := hv (-a) (by simp only [Pi.neg_apply];omega)
  apply Prod.ext
  · funext i;simp [part,step,h]
  funext b
  by_cases hj : b 6=0 ∧ b 7=0
  · have hh := hv (b-a) (by simp only [Pi.sub_apply];omega)
    have hn : b ≠ a := by intro e;subst b;exact ho hj
    by_cases hb : D b b=1
    · simp [part,step,hj,hn,hh,hb]
    simp [part,step,hj,hb,hs b hb]
  simp [part,hj]
variable {k : Type} [Field k] {v : V k} {g : G (K k)}
set_option maxHeartbeats 1200000 in
abbrev Jwhole (v : V k) := whole (part v)
set_option maxHeartbeats 1200000 in
theorem Jwhole.root (hv : Jwhole v) (b : R) (hb : D b b=1) (hj : InJ b) : integral (v.2 b) := by
  simpa [part,hj.1,hj.2] using hv.2 b hb
set_option maxHeartbeats 1200000 in
theorem whole_j (hv : whole v) : Jwhole v := by
  refine ⟨hv.1,fun b hb => ?_⟩
  simp only [part];split
  · exact hv.2 b hb
  exact integral_zero
set_option maxHeartbeats 1200000 in
theorem whole_scaled (v : V k) : Scaled 0 v ↔ whole v := by simp [Scaled,whole]
set_option maxHeartbeats 1200000 in
theorem cpt_j (hg : Cpt g) (v : ValidV (K k)) (hv : Jwhole v.val) : Jwhole (g v).val := by
  induction hg with
  | one => exact hv
  | more _ a z ha hz ih =>
    rw [prod_apply,rt_apply _ ha,Jwhole,part_step _ _ hz.1]
    have h := ((whole_scaled _).mpr ih).step_int a ha z (le_refl (0:ℤ)) (by simpa using hz.2)
    simpa only [add_zero,whole_scaled] using h
end LiuAOutside.Outside
end

/- Fits -/
section
namespace LiuAOutside.Outside
open PowerSeries
set_option maxHeartbeats 1900000 in
def label (m : R) (i : Fin 8) := (H (e i) m).toNat
set_option maxHeartbeats 1900000 in
theorem label_eq {m : R} (hm : Domin m) {b : R} (hj : InJ b) :
    wtZ (label m) b=H b m := by
  have hi (i : Fin 8) (h : InJ (e i)) : (label m i : ℤ)=H (e i) m := Int.toNat_of_nonneg (hm i h)
  simp only [wtZ,Fin.sum_univ_eight,hi 0 (by decide +kernel : e 0 6=0 ∧ e 0 7=0),
    hi 1 (by decide +kernel : e 1 6=0 ∧ e 1 7=0),hi 2 (by decide +kernel : e 2 6=0 ∧ e 2 7=0),
    hi 3 (by decide +kernel : e 3 6=0 ∧ e 3 7=0),hi 4 (by decide +kernel : e 4 6=0 ∧ e 4 7=0),
    hi 5 (by decide +kernel : e 5 6=0 ∧ e 5 7=0)]
  simp +decide [H,D,e,Fin.sum_univ_eight,hj.1,hj.2]
  ring
variable {k : Type} [Field k]
set_option maxHeartbeats 1900000 in
theorem int_div (z : O k) (r : ℤ) :
    integral (s k ^ (-r) * inc k z) ↔ X ^ r.toNat ∣ z := by
  by_cases hr : 0≤r
  · rw [zpow_neg]
    constructor
    · rintro ⟨p,hp⟩
      refine ⟨p,inc_inj ?_⟩
      rw [map_mul,map_pow,← hp,← zpow_natCast,Int.toNat_of_nonneg hr]
      exact (mul_inv_cancel_left₀ (zpow_ne_zero r s_ne) _).symm
    rintro ⟨p,rfl⟩
    refine ⟨p,?_⟩
    rw [map_mul,map_pow,← zpow_natCast,Int.toNat_of_nonneg hr]
    exact inv_mul_cancel_left₀ (zpow_ne_zero r s_ne) _
  rw [Int.toNat_of_nonpos (by omega : r≤0),pow_zero]
  exact iff_of_true ((integral_power (by omega)).mul (integral_inc z)) (one_dvd _)
set_option maxHeartbeats 1900000 in
theorem fits_j {m : R} (hm : Domin m) (v : Space (O k)) (hc : cone v)
    (hv : Jwhole (diagAct (-m) (su k) (transfer (inc k) v))) : Fits (label m) v := by
  intro b hb
  by_cases hj : InJ b
  · have hi := Jwhole.root hv b hb hj
    simp only [diagAct,su_val,Hsymm (-m),Hneg,transfer] at hi
    change X ^ (wtZ (label m) b).toNat ∣ v.2 b
    rw [label_eq hm hj]
    exact (int_div _ _).mp hi
  by_cases hp : 0<ht b
  · have hs := sign b hb hp
    rw [hc b (by have := hs 6;have := hs 7;unfold InJ at hj;omega)]
    exact dvd_zero _
  have hn := negative_weight (label m) b hb (by have := height_ne _ hb;omega)
  change X ^ (wtZ (label m) b).toNat ∣ v.2 b
  rw [Int.toNat_of_nonpos hn,pow_zero];exact one_dvd _
end LiuAOutside.Outside
end

/- Mini -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k] [CharP k 3] {m : R}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem theta_bound (c : O k) (hc : c.order=1) (hm : Domin m)
    (w : SeriesWord k) (hw : validWord w) (hj : levWord w)
    (hf : Fits (label m) (w.foldl step (0,datum c))) : H θ m ≤ 1 := by
  let v := w.foldl step (0,datum c)
  let u := (back w).foldl step v
  have hs : Supported v := sfold _ _ (datum_support c)
  have ht : Tang u (0,datum c) := tang_back w hw _ (datum_support c)
  obtain ⟨he,Y,hy,hjet⟩ := ht
  rw [red_initial c hc] at he hjet
  have hn : Negative (red u) := by rw [he]; exact neg_initial
  have hfit : Fits (label m) u := recover_fits _ w hw v hs hf hn
  have hd : functional (jets u 1) ≠ 0 := by
    rw [hjet,func_add,kill _ hy,add_zero]
    exact jet_nonzero c hc [] (by simp [Normalized])
  have hb : levWord (back w) := by
    intro p hp;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp;exact hj q (List.mem_reverse.mp hq)
  have hu : cone u := cone_fold (cone_fold (cone_initial c) hj) hb
  have hz (b : R) (h : 0 < b 6 ∨ 0 < b 7) : (jets u 1).2 b=0 := by simp [jets,hu b h]
  rw [functional,hz r21102221 (by decide),hz r21112211 (by decide),hz r21212111 (by decide),
    hz r21212210 (by decide),hz r31212110 (by decide)] at hd
  have he' : coeff 1 (u.2 θ) ≠ 0 := by
    change (jets u 1).2 r32212100 ≠ 0
    simpa only [mul_zero,sub_zero,add_zero,zero_add] using hd
  have h := small _ u hfit θ (by decide) he'
  change (wtZ (label m) θ).toNat ≤ 1 at h
  rw [label_eq hm (by unfold InJ;decide : InJ θ)] at h;omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem below_top : roots.all (fun b => decide ((b 6=0 ∧ b 7=0) → ∀ i, b i ≤ θ i)) = true := by
  decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem minuscule (hm : Domin m) (ht : H θ m ≤ 1) {b : R} (hb : D b b=1) (hj : InJ b) :
    H b m ≤ 1 := by
  have h := of_decide_eq_true (List.all_eq_true.mp below_top b (mem_roots _ hb))
  rw [← label_eq hm (by unfold InJ;decide : InJ θ)] at ht
  rw [← label_eq hm hj]
  apply le_trans _ ht
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h hj i) (Int.natCast_nonneg _))
end LiuAOutside.Outside
end

/- Par -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {x y : SeqV k} {κ : Fin 8 → ℕ} {n : ℕ}
set_option maxHeartbeats 1300000 in
theorem par_step (a : R) (ha : D a a=1) (hh : ht a<0) (z : k) (h : Par κ (x n)) :
    Par κ ((actS x a z) n) := by
  have hw := negative_weight κ a ha hh
  intro b hb hn
  have he : b ≠ a := by intro h; rw [h] at hn; omega
  simp only [actS,step,hb,ite_true,ite_eq_right he,h _ hb hn,zero_add]
  split
  next hr => rw [h _ hr (by rw [wtZ_sub]; omega),mul_zero]
  next => rfl
set_option maxHeartbeats 1300000 in
theorem par_path (h : NegPath x y) (hv : Par κ (x n)) : Par κ (y n) := by
  induction h with
  | start => exact hv
  | more _ a z ha hh _ ih => exact par_step a ha hh z ih
set_option maxHeartbeats 1300000 in
theorem par_pull (h : NegPath x y) (hx : Good x) (hy : Par κ (y n)) : Par κ (x n) := by
  induction h with
  | start => exact hy
  | @more v h a z ha hh _ ih =>
    have he : actS (actS v a z) a (-z) = v := by
      funext n;exact undo _ (h.good hx n) a ha z
    have ht := par_step a ha hh (-z) hy
    rw [he] at ht
    exact ih ht
set_option maxHeartbeats 1300000 in
theorem par_bruhat (h : Bruhat x y) (hx : Good x) (hn : Negative (x 0))
    (hy : Par κ (y 0)) (hu : Par κ (x n)) : Par κ (y n) := by
  obtain ⟨v,w,F,hv,f,ht⟩ := h
  have hpar := par_pull ht (good_lift f (hv.good hx)) hy
  have hneg := neg_path_zero hv hn
  have hd (i : Fin 8) : 0 ≤ wtZ κ (move w (e i)) := by
    by_contra! he
    have hz := hpar _ (by rw [move_norm,root_neg_i] : D (move w (-e i)) (move w (-e i)) = 1)
      (by rw [move_neg];simpa [wtZ] using he)
    obtain ⟨u,hu⟩ := f.coord _ (root_neg_i i) (v 0)
    rw [Function.comp_apply,hu,hneg.2.2,mul_one] at hz
    exact u.ne_zero hz
  have hs := stabilizes κ w hd
  apply par_path ht
  intro b hb hh
  let a := move w.reverse b
  have ha : D a a=1 := by rw [show a=move w.reverse b by rfl,move_norm,hb]
  have he : move w a=b := move_back _ _
  obtain ⟨u,heq⟩ := f.coord _ ha (v n)
  rw [he] at heq
  rw [Function.comp_apply,heq,par_path hv hu a ha (by rw [← hs a,he];exact hh),mul_zero]
set_option maxHeartbeats 1300000 in
theorem bru_fold (h3 : (3:k)=0) (hx : Good x) (w : List (R × k)) (hw : legal w)
    (h : Bruhat x y) : Bruhat x (fun n => w.foldl step (y n)) := by
  induction w generalizing y with
  | nil => exact h
  | cons p ps ih =>
    exact ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) (h.extend h3 hx p.1 (hw p (by simp)) p.2)
set_option maxHeartbeats 1300000 in
theorem par_word (h3 : (3:k)=0) (w : List (R × k)) (hw : legal w)
    (hy : Par κ (w.foldl step (0,datum (0:k)))) (u : Space k) (hs : Supported u)
    (hu : Par κ u) : Par κ (w.foldl step u) := by
  let x : SeqV k := fun n => if n=0 then (0,datum 0) else u
  have hx : Good x := by intro n;unfold x;split;exact datum_support _;exact hs
  exact par_bruhat (n:=1) (bru_fold h3 hx w hw (Bruhat.refl x)) hx neg_initial hy hu
end LiuAOutside.Outside
end

/- Test -/
section
namespace LiuAOutside.Outside
open PowerSeries
variable {k : Type} [Field k] {m : R} {g y : G (K k)}
set_option maxHeartbeats 1500000 in
noncomputable abbrev lifted (v : Space (O k)) (hs : Supported v) : ValidV (K k) :=
  ⟨transfer (inc k) v,transfer_supp _ _ hs⟩
set_option maxHeartbeats 1500000 in
noncomputable abbrev start (c : O k) := lifted (0,datum c) (datum_support _)
set_option maxHeartbeats 1500000 in
theorem lift_act (v : Space (O k)) (hs : Supported v) (w : SeriesWord k) (hw : validWord w) :
    (T k (-m) (wordG (mword (inc k) w) (lifted v hs))).val =
    diagAct (-m) (su k) (transfer (inc k) (w.foldl step v)) := by
  rw [T,twist_apply,wordG_apply _ (legal_map _ hw),trans_fold]
set_option maxHeartbeats 1500000 in
theorem j_of_par (hm : Domin m) (ht : H θ m≤1) (v : Space (O k))
    (hp : Par (label m) (red v)) :
    Jwhole (diagAct (-m) (su k) (transfer (inc k) v)) := by
  constructor
  · exact fun i => integral_inc _
  intro b hb
  by_cases hj : InJ b
  · have h : H b m ≤ 1 := minuscule hm ht hb hj
    have he : b 6=0 ∧ b 7=0 := hj
    simp only [part,he,diagAct,su_val,Hsymm (-m),Hneg,transfer]
    apply (int_div _ _).mpr
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hz : n=0 := by omega
    rw [hz,coeff_zero_eq_constantCoeff_apply]
    exact hp b hb (by rw [label_eq hm hj];omega)
  unfold InJ at hj
  simp only [part,ite_eq_right hj];exact integral_zero
set_option maxHeartbeats 1500000 in
def Probe (v : Space (O k)) := ∀ κ, Par κ (red v)
set_option maxHeartbeats 1500000 in
theorem levi_test [CharP k 3] (c : O k) (hc : c.order=1) (hm : Domin m)
    (hr : Reach g (-m) 1) (hg : Jwhole (g (start c)).val) (v : Space (O k))
    (hs : Supported v) (hv : Probe v) : Jwhole (g (lifted v hs)).val := by
  obtain ⟨x,y,hx,hy,he⟩ := hr
  rw [mul_one] at he
  obtain ⟨w,hw,hj,ew⟩ := cpt_word (cpt_inv hy)
  have eq : T k (-m) * wordG (mword (inc k) w) = x*g := by
    rw [← ew,he,mul_inv_cancel_right]
  have hf : Fits (label m) (w.foldl step (0,datum c)) := by
    apply fits_j hm _ (cone_fold (cone_initial c) hj)
    rw [← lift_act _ (datum_support c) _ hw,← prod_apply,eq,prod_apply]
    exact cpt_j hx _ hg
  have ht := theta_bound c hc hm w hw hj hf
  have h3 : (3:k)=0 := by simpa using CharP.cast_eq_zero k 3
  have hp : Par (label m) (red (w.foldl step v)) := by
    rw [red_fold]
    apply par_word h3 _ _ (par_fold _ c hc w hf) _ (red_supp _ hs) (hv _)
    intro p hp;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp;exact hw q hq
  have hi := j_of_par hm ht _ hp
  rw [← lift_act _ hs _ hw,← prod_apply,eq] at hi
  have hh := cpt_j (cpt_inv hx) _ hi
  rwa [← prod_apply,inv_mul_cancel_left] at hh
end LiuAOutside.Outside
end

/- Cart -/
section
namespace LiuAOutside.Outside
variable {L : Type} [CommRing L] {h : ℤ} {g : G L} {b : R} {z : L}
set_option maxHeartbeats 1350000 in
def Hvec (L : Type) [CommRing L] (b : R) : ValidV L := ⟨cartVec L b,support_cart b⟩
set_option maxHeartbeats 1350000 in
theorem cart_shape (hh : 0<h) (hg : gen (low h) g) (b : R) :
    (g (Hvec L b)).val.1=(cartVec L b).1 ∧
    ∀ a, -h < ht a → (g (Hvec L b)).val.2 a=0 := by
  induction hg with
  | one => exact ⟨rfl,fun _ _ => rfl⟩
  | more _ a x ha hj ih =>
    have ht := hj.2
    rw [prod_apply,rt_apply _ ha]
    have hn := ih.2 (-a) (by rw [ht_neg];omega)
    constructor
    · funext i;simp [step,hn,ih.1]
    intro c hc
    have he : c ≠ a := by intro e;subst c;omega
    have hs := ih.2 (c-a) (by rw [ht_sub];omega)
    simp [step,he,hs,ih.2 c hc]
set_option maxHeartbeats 1350000 in
theorem track_cart (hh : 0<h) (hb : D b b=1) (hd : ht b= -h) (hg : Track (low h) b g z) :
    (g (Hvec L b)).val.2 b= -(z*2) := by
  induction hg with
  | one => simp [Hvec,cartVec]
  | @more q u ht a x ha hj ih =>
    obtain ⟨hc,hv⟩ := cart_shape hh ht.generated b
    have hl := hj.2
    have hn := hv (-a) (by rw [ht_neg];omega)
    have hs := hv (b-a) (by rw [ht_sub];omega)
    rw [prod_apply,rt_apply _ ha]
    by_cases he : a=b
    · subst a
      have htor : tor b (q (Hvec L b)).val = 2 := by
        rw [show tor b (q (Hvec L b)).val=tor b (cartVec L b) by simp [tor,hc],tor_cart,H,hb]
        norm_num
      unfold tor H at htor
      simp only [step,hb,ite_true,ih,hn,hs,mul_zero,htor,ite_self]
      ring
    simp [step,hb,he,Ne.symm he,hs,ih]
set_option maxHeartbeats 1350000 in
theorem Track.mul {t : G L} {u : L} (hg : Track (low h) b g z) (ht : Track (low h) b t u) :
    Track (low h) b (g*t) (z+u) := by
  induction hg with
  | one => simpa
  | more _ a x ha hj ih => rw [mul_assoc,add_assoc];exact ih.more a x ha hj
set_option maxHeartbeats 1350000 in
theorem Track.inv (hg : Track (low h) b g z) : Track (low h) b g⁻¹ (-z) := by
  induction hg with
  | one => rw [inv_one,neg_zero];exact .one
  | more _ a x ha hj ih =>
    rw [mul_inv_rev,rt_inv,neg_add_rev]
    apply ih.mul
    have hh := (Track.one (P:=low h) (b:=b)).more a (-x) ha hj
    split <;> rename_i e <;> simpa [e] using hh
variable {k : Type} [Field k] {p : G (K k)}
set_option maxHeartbeats 1350000 in
theorem cart_cpt (h3 : (3:K k)=0) (hp : gen (low 1) p)
    (hv : ∀ b, Jwhole (p (Hvec (K k) b)).val) : Cpt p := by
  let P := fun q : G (K k) => Cpt (p*q)
  have hi : HasInt P := by
    intro m hm d hd a ha hj he x ht
    have hw := cpt_j (cpt_inv hm) _ (hv a)
    change Jwhole (((p*m)⁻¹) (p (Hvec (K k) a))).val at hw
    rw [← prod_apply,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at hw
    have hz := Jwhole.root hw a ha hj
    rw [track_cart hd ha he ht.inv,show -(-x*2)= -x by linear_combination x*h3] at hz
    simpa using hz.neg
  have hc : ∀ m y, P m → Cpt y → P (m*y) := by
    intro m y hm hy
    unfold P at *; rw [← mul_assoc];exact hm.mul hy
  have ho : P p⁻¹ := by unfold P;rw [mul_inv_cancel];exact .one
  have ht := erase_all h3 P hi hc (by decide : (0:ℤ)<1) (hp.inv (fun _ _ h => h)) ho
  simpa [P] using ht
end LiuAOutside.Outside
end

/- Normal -/
section
namespace LiuAOutside.Outside
variable {k : Type} [Field k] {p n : G (K k)} {l : R}
set_option maxHeartbeats 1400000 in
theorem move_torus {P : R → Prop} (hn : gen P n) (m : R) :
    ∃ q, gen P q ∧ T k m * n=q*T k m := by
  induction hn with
  | one => exact ⟨1,.one,by simp⟩
  | more _ a z ha hj ih =>
    obtain ⟨q,hq,he⟩ := ih
    rw [← mul_assoc,T_rt,mul_assoc,he,← mul_assoc]
    exact ⟨_,hq.more a _ ha hj,rfl⟩
set_option maxHeartbeats 1400000 in
theorem lifted_cart (b : R) :
    lifted (cartVec (O k) b) (support_cart b)=Hvec (K k) b := by
  apply Subtype.ext;apply Prod.ext
  · funext i;simp [Hvec,cartVec,transfer]
  funext a;simp [Hvec,cartVec,transfer]
set_option maxHeartbeats 1400000 in
theorem T_cart (b m : R) : T k m (Hvec (K k) b)=Hvec (K k) b := by
  apply Subtype.ext;rw [T,twist_apply]
  simp [Hvec,cartVec,diagAct];rfl
set_option maxHeartbeats 1400000 in
theorem levi_normal [CharP k 3] (h3 : (3:K k)=0) (c : O k) (hc : c.order=1)
    (hn : gen (low 1) n) (hg : Jwhole ((T k (-l)*n) (start c)).val) :
    Domin l ∧ H θ l ≤ 1 ∧ ∃ q, Cpt q ∧ T k (-l)*n=q*T k (-l) := by
  obtain ⟨m,hm,hr⟩ := levi_cartan h3 (-l) hn
  obtain ⟨q,hq,he⟩ := move_torus hn (-l)
  have hq' : Cpt q := by
    apply cart_cpt h3 hq
    intro b
    have ht := levi_test c hc hm hr hg (cartVec (O k) b) (support_cart b)
      (by intro κ a _ _;simp [red,cartVec])
    rwa [lifted_cart,he,prod_apply,T_cart] at ht
  have hl : Domin l := by
    have ht := levi_test c hc hm hr hg (0,datum (0:O k)) (datum_support _)
      (by
        intro κ b hb hh
        have hn : ¬ ∃ i, b= -e i := by
          rintro ⟨i,rfl⟩;exact (not_lt_of_ge (negative_weight κ _ hb (ht_neg_i i))) hh
        simp [red,datum,hn])
    rw [he,prod_apply] at ht
    have hu := cpt_j (cpt_inv hq') _ ht
    rw [← prod_apply,inv_mul_cancel] at hu
    change Jwhole (diagAct (-l) (su k) (transfer (inc k) (0,datum 0))) at hu
    intro i hi
    have hz := Jwhole.root hu _ (root_neg_i i) hi.minus
    rw [transfer_initial,map_zero] at hz
    simp only [diagAct,su_val,Hneg,Hsymm (-l) (e i),neg_neg,show datum (0:K k) (-e i) = 1 from neg_initial.2.2 i,mul_one] at hz
    exact (ord_power _).int_iff.mp hz
  have hv := cpt_j (cpt_inv hq') _ hg
  rw [he,← prod_apply,inv_mul_cancel_left] at hv
  have hf := fits_j hl _ (cone_initial c) hv
  exact ⟨hl,theta_bound c hc hl [] (by simp [validWord]) (by simp [levWord]) hf,q,hq',he⟩
end LiuAOutside.Outside
end
