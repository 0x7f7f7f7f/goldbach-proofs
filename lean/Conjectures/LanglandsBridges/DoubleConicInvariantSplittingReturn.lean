import Mathlib

section
noncomputable section
namespace Conic68
open scoped Classical
abbrev U := Fin 27
abbrev I := Fin 6
abbrev J := Fin 3
abbrev Z := Fin 4 → U
abbrev W (K : Type) := Z → K
abbrev Weight := U → I → ℤ

def root (i j : I) :=
  if i = j then (2 : ℤ)
  else if (i,j) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5)] : List (I × I)) ∨
    (j,i) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5)] : List (I × I)) then -1 else 0

def Valid (w : Weight) : Prop :=
  Function.Injective w ∧
  (∀ i j : U, (i < j ↔ ∃ a : I, w i a < w j a ∧ ∀ b : I, (b < a → w i b = w j b))) ∧
  (∃ i, ∀ j : I, w i j = if j = 3 then 1 else 0) ∧
  (∀ i, ∀ a : I, ∃ j, ∀ t, w j t = w i t - w i a * root a t)

abbrev edge (w : Weight) (i : I) (s : Bool) (x y : U) : Prop :=
  ∀ j, w x j = w y j + (if s then root i j else -root i j)

variable (K : Type) [Field K]

def C (i j k : U) : K :=
  let u := min i (min j k)
  let v := max i (max j k)
  let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
  if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : K)
  else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0

def m (w : Weight) (i : I) (s : Bool) (x y : U) : K :=
  if edge w i s x y then 1 else 0

variable {K}
def act (w : Weight) (i : I) (s : Bool) (f : W K) (z : Z) :=
  ∑ j : Fin 4, ∑ y : U, (if j.val < 2 then m K w i s (z j) y else -m K w i s y (z j)) *
    f (Function.update z j y)

def inv (w : Weight) (f : W K) : Prop := ∀ i s, act w i s f = 0

def lie (K : Type) [Field K] (w : Weight) : Submodule K (W K) :=
  Submodule.span K {f : W K | ∃ i s x, act w i s x = f}

def basisVec (K : Type) [Field K] (i : J) (z : Z) : K :=
  if i = 0 then (if z 0 = z 2 ∧ z 1 = z 3 then 1 else 0)
  else if i = 1 then (if z 0 = z 3 ∧ z 1 = z 2 then 1 else 0)
  else ∑ x, C K (z 0) (z 1) x * C K (z 2) (z 3) x

def form (i : J) (f : W K) : K := ∑ z : Z, f z * basisVec K i z

def invSpace (K : Type) [Field K] (w : Weight) : Submodule K (W K) := {
  carrier := {f | inv w f}
  zero_mem' := by intro i s; ext z; simp [act], add_mem' := by
    intro f g hf hg i s
    funext z
    simpa only [act,Pi.add_apply,mul_add,Finset.sum_add_distrib,Pi.zero_apply,zero_add] using
      congrArg₂ (· + ·) (congrFun (hf i s) z) (congrFun (hg i s) z)
  smul_mem' := by
    intro c f hf i s
    funext z
    simpa only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Pi.zero_apply,mul_zero,
      mul_left_comm] using congrArg (c * ·) (congrFun (hf i s) z)
}

end Conic68
end
end

section
namespace Conic68

abbrev H : U := 15

def rep : J → U := ![15,16,11]

def wt : Weight :=
  ![![-1,0,0,0,1,0],
   ![-1,0,1,0,0,1],
   ![-1,0,1,0,1,-1],
   ![-1,1,0,0,1,0],
   ![-1,1,0,1,0,0],
   ![-1,1,1,-1,0,0],
   ![0,-1,0,0,1,0],
   ![0,-1,0,1,0,0],
   ![0,-1,1,-1,0,0],
   ![0,0,-1,1,0,1],
   ![0,0,-1,1,1,-1],
   ![0,0,0,-1,0,1],
   ![0,0,0,-1,1,-1],
   ![0,0,0,0,-1,1],
   ![0,0,0,0,0,-1],
   ![0,0,0,1,0,0],
   ![0,0,1,-1,0,0],
   ![0,0,1,0,-1,0],
   ![0,1,-1,0,0,0],
   ![0,1,0,0,-1,1],
   ![0,1,0,0,0,-1],
   ![1,-1,-1,0,0,0],
   ![1,-1,0,0,-1,1],
   ![1,-1,0,0,0,-1],
   ![1,0,-1,0,0,0],
   ![1,0,-1,1,-1,0],
   ![1,0,0,-1,-1,0]]

def depth : U → ℕ :=
  ![14,6,7,3,10,11,4,11,12,7,8,8,9,15,16,0,1,8,12,4,5,13,5,6,2,9,10]

def reflWt : I → U → U :=
  ![![21,22,23,24,25,26,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5],
   ![0,1,2,6,7,8,3,4,5,9,10,11,12,13,14,15,16,17,21,22,23,18,19,20,24,25,26],
   ![0,9,10,3,4,18,6,7,21,1,2,11,12,13,14,15,24,25,5,19,20,8,22,23,16,17,26],
   ![0,1,2,3,5,4,6,8,7,11,12,9,10,13,14,16,15,17,18,19,20,21,22,23,24,26,25],
   ![13,1,17,19,4,5,22,7,8,9,25,11,26,0,14,15,16,2,18,3,20,21,6,23,24,10,12],
   ![0,2,1,3,4,5,6,7,8,10,9,12,11,14,13,15,16,17,18,20,19,21,23,22,24,25,26]]

def riseIdx : U → I :=
  ![0,0,0,0,0,0,1,1,1,2,2,3,5,4,5,0,3,4,2,4,5,1,1,1,2,2,4]

def riseTo : U → U :=
  ![21,22,23,24,25,26,3,4,5,1,2,9,11,0,13,15,15,2,5,3,19,18,19,20,16,17,12]

theorem H_wt : ∀ i : I, wt H i = if i = 3 then 1 else 0 := by decide +kernel

theorem wt_range : ∀ (x : U) (i : I), wt x i = -1 ∨ wt x i = 0 ∨ wt x i = 1 := by
  decide +kernel

theorem rise_check : ∀ x : U, x ≠ H →
    edge wt (riseIdx x) true (riseTo x) x ∧ depth (riseTo x) < depth x ∧
      (riseIdx x ≠ 3 ∨ x = rep 1 ∨ x = rep 2) := by
  decide +kernel

theorem wt_adj : ∀ i : Fin 26, ∃ a : I,
    wt i.castSucc a < wt i.succ a ∧ ∀ b : I, b < a → wt i.castSucc b = wt i.succ b := by
  decide +kernel

end Conic68
end

section
namespace Conic68

theorem up {x : U} (hx : x ≠ H) : ∃ i y, edge wt i true y x ∧ depth y < depth x :=
  ⟨_,_,(rise_check x hx).1,(rise_check x hx).2.1⟩

theorem levi_up (x : U) : (∃ j, x = rep j) ∨
    ∃ i y, i ≠ 3 ∧ edge wt i true y x ∧ depth y < depth x := by
  by_cases hx : x = H
  · exact .inl ⟨0,hx⟩
  obtain ⟨he,hd,h|h|h⟩ := rise_check x hx
  · exact .inr ⟨_,_,h,he,hd⟩
  · exact .inl ⟨1,h⟩
  · exact .inl ⟨2,h⟩

theorem edge_val {i : I} {x y : U} (h : edge wt i true x y) :
    wt x i = 1 ∧ wt y i = -1 := by
  have he := h i
  simp only [root,↓reduceIte] at he
  have hx := wt_range x i
  have hy := wt_range y i
  omega

theorem Valid.eq_wt {w : Weight} (h : Valid w) : w = wt := by
  have hfull (x : U) : ∃ y, w y = wt x := by
    induction x using (measure depth).wf.induction with
    | h x ih =>
      by_cases hx : x = H
      · obtain ⟨y,hy⟩ := h.2.2.1
        exact ⟨y,funext (fun i => (hy i).trans (hx.symm ▸ (H_wt i).symm))⟩
      obtain ⟨i,y,he,hd⟩ := up hx
      obtain ⟨z,hz⟩ := ih y hd
      obtain ⟨t,ht⟩ := h.2.2.2 z i
      refine ⟨t,funext fun j => ?_⟩
      have hv := (edge_val he).1
      rw [ht,hz,hv,one_mul,he j]
      simp
  choose f hf using hfull
  have hmono : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply (h.2.1 _ _).mpr
    rw [hf,hf]
    exact wt_adj i
  rw [hmono.eq_id] at hf
  exact funext hf

set_option maxHeartbeats 600000 in
theorem reflWt_spec : ∀ (i : I) (x : U) (j : I),
    wt (reflWt i x) j = wt x j - wt x i * root i j := by
  decide +kernel

theorem wt_down (x : U) (i : I) (hx : wt x i = 1) : ∃ y, edge wt i true x y := by
  refine ⟨reflWt i x,fun j => ?_⟩
  rw [reflWt_spec,hx]
  simp

theorem wt_up (x : U) (i : I) (hx : wt x i = -1) : ∃ y, edge wt i true y x := by
  refine ⟨reflWt i x,fun j => ?_⟩
  rw [reflWt_spec,hx]
  simp

set_option maxHeartbeats 600000 in
theorem wt_inj_levi : ∀ x y : U, (∀ i : I, i ≠ 3 → wt x i = wt y i) → x = y := by
  decide +kernel

theorem wt_injective : Function.Injective wt := fun x y h =>
  wt_inj_levi x y (fun i _ => congrFun h i)

end Conic68
end

section
namespace Conic68

theorem edge_refl_iff (i : I) (s : Bool) (x y : U) :
    edge wt i s x y ↔ wt x i = (if s then 1 else -1) ∧ y = reflWt i x := by
  constructor
  · intro h
    have he := h i
    have hx := wt_range x i
    have hy := wt_range y i
    have hv : wt x i = (if s then 1 else -1) := by
      cases s <;> simp only [root,↓reduceIte,Bool.false_eq_true] at he ⊢ <;> omega
    refine ⟨hv,wt_injective (funext fun j => ?_)⟩
    rw [reflWt_spec,hv,h j]
    cases s <;> simp
  rintro ⟨hx,rfl⟩ j
  rw [reflWt_spec,hx]
  cases s <;> simp

theorem m_sum {K : Type} [Field K] (i : I) (s : Bool) (x : U) (f : U → K) :
    (∑ y, m K wt i s x y * f y) =
      if wt x i = (if s then 1 else -1) then f (reflWt i x) else 0 := by
  by_cases hx : wt x i = (if s then 1 else -1)
  · simp [m,edge_refl_iff,hx]
  simp [m,edge_refl_iff,hx]

theorem m_flip {K : Type} [Field K] (i : I) (s : Bool) (x y : U) :
    m K wt i s y x = m K wt i (!s) x y := by
  have h : edge wt i s y x ↔ edge wt i (!s) x y := by
    unfold edge
    apply forall_congr'
    intro j
    cases s <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> omega
  simp [m,h]

end Conic68
end

section
noncomputable section
namespace Conic68
open scoped Classical
variable {K : Type} [Field K] {w : Weight} {f : W K} {i : I} {s : Bool} {x y : U}

def coord (f : W K) (c b d a : U) := f ![c,b,d,a]

private theorem coord_upd (z : Z) (k : Fin 4) (x : U) :
    Function.update z k x = ![if k=0 then x else z 0, if k=1 then x else z 1,
      if k=2 then x else z 2, if k=3 then x else z 3] := by
  funext t
  fin_cases k <;> fin_cases t <;> simp [Function.update]

theorem coord_act (hf : inv w f) (i : I) (s : Bool) (c b d a : U) :
    (∑ y, m K w i s c y * coord f y b d a) +
    (∑ y, m K w i s b y * coord f c y d a) =
    (∑ y, m K w i s y d * coord f c b y a) +
    (∑ y, m K w i s y a * coord f c b d y) := by
  have h := congrFun (hf i s) ![c,b,d,a]
  have h4 (F : Fin 4 → K) : ∑ i, F i = F 0 + F 1 + F 2 + F 3 := by simp [Fin.sum_univ_succ,add_assoc]
  simp [act,h4,coord_upd,neg_mul,Finset.sum_neg_distrib] at h
  unfold coord
  linear_combination h

theorem edge_opp (h : edge w i s x y) : edge w i (!s) y x := by
  intro j
  specialize h j
  cases s <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega

theorem sum_edge (hinj : Function.Injective w) (h : edge w i s x y) (F : U → K) :
    (∑ t, m K w i s x t * F t) = F y := by
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp [m,h]
  intro t _ ht
  have hn : ¬edge w i s x t := by
    intro he
    apply ht
    apply hinj
    funext j
    exact add_right_cancel ((he j).symm.trans (h j))
  simp [m,hn]

theorem sum_edge' (hinj : Function.Injective w) (h : edge w i s x y) (F : U → K) :
    (∑ t, m K w i s t y * F t) = F x := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [m,h]
  intro t _ ht
  have hn : ¬edge w i s t y := by
    intro he
    apply ht
    apply hinj
    funext j
    exact (he j).trans (h j).symm
  simp [m,hn]

theorem no_edge (h : ∀ t, ¬edge w i s x t) (F : U → K) :
    (∑ t, m K w i s x t * F t) = 0 :=
  Finset.sum_eq_zero fun t _ => by simp [m,h t]

theorem no_edge' (h : ∀ t, ¬edge w i s t y) (F : U → K) :
    (∑ t, m K w i s t y * F t) = 0 :=
  Finset.sum_eq_zero fun t _ => by simp [m,h t]

end Conic68
end
end

section
noncomputable section
namespace Conic68
variable {K : Type} [Field K] {f : W K} {i : I} {x y : U}

private theorem H_top (i : I) (t : U) : ¬edge wt i true t H := by
  intro h
  have hv := (edge_val h).2
  rw [H_wt] at hv
  split at hv <;> contradiction

private theorem levi (hf : inv wt f) (hi : i ≠ 3) (s : Bool) (c d : U) :
    (∑ t, m K wt i s c t * coord f t H d H) =
    (∑ t, m K wt i s t d * coord f c H t H) := by
  have hs (s : Bool) (t : U) : ¬ edge wt i s H t := by
    intro h
    cases s
    · exact H_top i t (edge_opp h)
    · have h1 := (edge_val h).1
      simp [H_wt,hi] at h1
  have ht (t : U) : ¬ edge wt i s t H := fun h => hs (!s) t (edge_opp h)
  have h := coord_act hf i s c H d H
  rw [no_edge (hs s),no_edge' ht,add_zero,add_zero] at h
  exact h

private theorem offdiag (hf : inv wt f) (c d : U) (h : coord f c H d H ≠ 0) : c = d := by
  apply wt_inj_levi
  intro i hi
  have h1 (s : Bool) (u : U) (he : edge wt i s u c) : ∃ v, edge wt i s v d := by
    by_contra! hh
    have ht := levi hf hi s u d
    rw [sum_edge wt_injective he,no_edge' hh] at ht
    exact h ht
  have h2 (s : Bool) (v : U) (he : edge wt i s d v) : ∃ u, edge wt i s c u := by
    by_contra! hh
    have ht := levi hf hi s c v
    rw [sum_edge' wt_injective he,no_edge hh] at ht
    exact h ht.symm
  rcases wt_range c i with hc|hc|hc
  · obtain ⟨u,hu⟩ := wt_up c i hc
    obtain ⟨v,hv⟩ := h1 true u hu
    exact hc.trans (edge_val hv).2.symm
  · rcases wt_range d i with hd|hd|hd
    · obtain ⟨v,hv⟩ := wt_up d i hd
      obtain ⟨u,hu⟩ := h2 false v (edge_opp hv)
      exact ((show wt c i = -1 from (edge_val (edge_opp hu)).2)).trans hd.symm
    · exact hc.trans hd.symm
    · obtain ⟨v,hv⟩ := wt_down d i hd
      obtain ⟨u,hu⟩ := h2 true v hv
      exact (edge_val hu).1.trans hd.symm
  · obtain ⟨u,hu⟩ := wt_down c i hc
    obtain ⟨v,hv⟩ := h1 false u (edge_opp hu)
    exact hc.trans (edge_val (edge_opp hv)).1.symm

private theorem diag_zero (hf : inv wt f)
    (hz : ∀ j, coord f (rep j) H (rep j) H = 0) (x : U) :
    coord f x H x H = 0 := by
  rcases levi_up x with ⟨j,rfl⟩ | ⟨i,y,hi,he,hy⟩
  · exact hz j
  have h := levi hf hi true y x
  rw [sum_edge wt_injective he,sum_edge' wt_injective he] at h
  exact h.trans (diag_zero hf hz y)
termination_by depth x

private theorem first_zero (hf : inv wt f)
    (hz : ∀ j, coord f (rep j) H (rep j) H = 0) (b : U) :
    ∀ c d, coord f c b d H = 0 := by
  by_cases hb : b = H
  · subst b
    intro c d
    by_contra h
    exact h (offdiag hf c d h ▸ diag_zero hf hz d)
  obtain ⟨i,y,he,hy⟩ := up hb
  have ih := first_zero hf hz y
  intro c d
  have h := coord_act hf i true c y d H
  rw [sum_edge wt_injective he,no_edge' (H_top i)] at h
  simpa only [ih,mul_zero,Finset.sum_const_zero,zero_add,add_zero] using h
termination_by depth b

private theorem all_zero (hf : inv wt f)
    (hz : ∀ j, coord f (rep j) H (rep j) H = 0) (a : U) :
    ∀ b c d, coord f c b d a = 0 := by
  by_cases ha : a = H
  · subst a; exact first_zero hf hz
  obtain ⟨i,y,he,hy⟩ := up ha
  have ih := all_zero hf hz y
  intro b c d
  have h := coord_act hf i false c b d y
  have he' : edge wt i false a y := edge_opp he
  rw [sum_edge' wt_injective he'] at h
  simpa only [ih,mul_zero,Finset.sum_const_zero,zero_add,add_zero] using h.symm
termination_by depth a

theorem inv_dim (K : Type) [Field K] (w : Weight) (hw : Valid w) :
    Module.finrank K (invSpace K w) ≤ 3 := by
  rw [hw.eq_wt]
  let E : invSpace K wt →ₗ[K] (J → K) :=
    { toFun := fun f j => coord f.val (rep j) H (rep j) H
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have hz := all_zero (show inv wt f.val from f.property) (fun j => congrFun hf j)
    apply Subtype.ext
    funext z
    have he : ![z 0,z 1,z 2,z 3] = z := by funext i; fin_cases i <;> rfl
    change f.val z = 0
    simpa only [coord,he] using hz (z 3) (z 1) (z 0) (z 2)
  simpa [J] using LinearMap.finrank_le_finrank_of_injective hinj

end Conic68
end
end

section
namespace Conic68
namespace Cubic

def pos : List ℕ := [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412]
def neg : List ℕ := [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114]

def code (i j k : U) : ℕ :=
  let u := min i (min j k)
  let v := max i (max j k)
  729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val

def sig (i j k : U) : ℤ :=
  if code i j k ∈ pos then 1 else if code i j k ∈ neg then -1 else 0

theorem cast (K : Type) [Field K] (i j k : U) : C K i j k = (sig i j k : K) := by
  change (if code i j k ∈ pos then (1:K) else if code i j k ∈ neg then -1 else 0) = _
  simp [sig,apply_ite (Int.cast : ℤ → K)]

theorem sig12 (a b c : U) : sig a b c = sig b a c := by
  have he : code a b c = code b a c := by
    simp only [code, min_left_comm a b c,max_left_comm a b c,add_comm a.val b.val]
  rw [sig,sig,he]

theorem sig23 (a b c : U) : sig a b c = sig a c b := by
  have he : code a b c = code a c b := by
    simp only [code, min_comm b c,max_comm b c,add_assoc,add_comm b.val c.val]
  rw [sig,sig,he]

def ok (i : I) (a b c : U) : Prop :=
  wt a i + wt b i + wt c i = 0 ∧
  (wt a i ≠ 0 ∨ wt b i ≠ 0 ∨ wt c i ≠ 0 →
    sig (reflWt i a) (reflWt i b) (reflWt i c) = -sig a b c)

instance (i : I) (a b c : U) : Decidable (ok i a b c) := by unfold ok; infer_instance

def check (z : ℕ) : Bool :=
  decide (∀ i : I, ok i ⟨(z/729) % 27,by omega⟩ ⟨(z/27) % 27,by omega⟩ ⟨z % 27,by omega⟩)

set_option maxHeartbeats 1500000 in
theorem check_all : (pos ++ neg).all check = true := by decide +kernel

theorem ok12 {i : I} {a b c : U} (h : ok i a b c) : ok i b a c := by
  refine ⟨by rw [add_comm (wt b i),h.1],fun hn => ?_⟩
  rw [sig12,sig12 b a c]
  exact h.2 (by tauto)

theorem ok23 {i : I} {a b c : U} (h : ok i a b c) : ok i a c b := by
  refine ⟨by have := h.1; omega,fun hn => ?_⟩
  rw [sig23,sig23 a c b]
  exact h.2 (by tauto)

theorem sorted (i : I) {a b c : U} (hab : a ≤ b) (hbc : b ≤ c) (hn : sig a b c ≠ 0) :
    ok i a b c := by
  have hz : code a b c ∈ pos ++ neg := by
    rw [List.mem_append]
    by_contra h
    exact hn (by simp [sig,not_or.mp h |>.1,not_or.mp h |>.2])
  have h := List.all_eq_true.mp check_all _ hz
  unfold check at h
  have hh := of_decide_eq_true h i
  have he : code a b c = 729*a.val + 27*b.val + c.val := by
    simp only [code,min_eq_left hbc,min_eq_left hab,max_eq_right hbc,max_eq_right (hab.trans hbc)]
    omega
  rw [he] at hh
  convert hh using 1 <;> apply Fin.ext <;> simp only <;> omega

theorem cert (i : I) {a b c : U} (hn : sig a b c ≠ 0) : ok i a b c := by
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · exact sorted i hab hbc hn
    rcases le_total a c with hac|hca
    · rw [sig23] at hn
      exact ok23 (sorted i hac hcb hn)
    rw [sig23,sig12] at hn
    exact ok23 (ok12 (sorted i hca hab hn))
  rw [sig12] at hn
  rcases le_total a c with hac|hca
  · exact ok12 (sorted i hba hac hn)
  rw [sig23] at hn
  rcases le_total b c with hbc|hcb
  · exact ok12 (ok23 (sorted i hbc hca hn))
  rw [sig12] at hn
  exact ok12 (ok23 (ok12 (sorted i hcb hba hn)))

end Cubic
end Conic68
end

section
namespace Conic68
namespace Cubic

variable (K : Type) [Field K]

theorem c12 (a b c : U) : C K a b c = C K b a c := by rw [cast,cast,sig12]

theorem c23 (a b c : U) : C K a b c = C K a c b := by rw [cast,cast,sig23]

theorem reflect (i : I) (a : U) : wt (reflWt i a) i = -wt a i := by
  rw [reflWt_spec]
  simp only [root,↓reduceIte]
  omega

theorem twice (i : I) (a : U) : reflWt i (reflWt i a) = a := by
  apply wt_injective
  funext j
  rw [reflWt_spec,reflect,reflWt_spec]
  ring

theorem fixed (i : I) (a : U) (ha : wt a i = 0) : reflWt i a = a := by
  apply wt_injective
  funext j
  rw [reflWt_spec,ha,zero_mul,sub_zero]

noncomputable def d (i : I) (s : Bool) (a b c : U) : K :=
  ∑ x, m K wt i s a x * C K x b c

theorem d_eq (i : I) (s : Bool) (a b c : U) :
    d K i s a b c =
      if wt a i = (if s then 1 else -1) then C K (reflWt i a) b c else 0 :=
  m_sum i s a (fun x => C K x b c)

theorem d23 (i : I) (s : Bool) (a b c : U) : d K i s a b c = d K i s a c b := by
  rw [d_eq,d_eq,c23]

theorem d_cancel (i : I) (s : Bool) (a b c : U) (hn : d K i s a b c ≠ 0) :
    d K i s a b c + d K i s b a c + d K i s c a b = 0 := by
  let e : ℤ := if s then 1 else -1
  have he : e = 1 ∨ e = -1 := by unfold e; split <;> simp
  have he' : (0:ℤ) ≠ e := by omega
  have ha : wt a i = e := by
    by_contra h
    exact hn ((d_eq K i s a b c).trans (ite_eq_right h))
  have hne : sig (reflWt i a) b c ≠ 0 := by
    intro h
    exact hn (by rw [d_eq,ite_eq_left ha,cast,h,Int.cast_zero])
  obtain ⟨hs,hr⟩ := cert i hne
  rw [reflect,ha] at hs
  have hh := hr (.inl (by rw [reflect]; omega))
  rw [twice] at hh
  have hb := wt_range b i
  have hc := wt_range c i
  have hbc : (wt b i = e ∧ wt c i = 0) ∨ (wt c i = e ∧ wt b i = 0) := by omega
  rw [d_eq,d_eq,d_eq,ite_eq_left ha]
  rcases hbc with ⟨hb,hc⟩|⟨hc,hb⟩
  · rw [ite_eq_left hb,ite_eq_right (hc ▸ he' : wt c i ≠ e),add_zero,c12 K (reflWt i b)]
    rw [fixed i c hc] at hh
    rw [cast,cast,hh,Int.cast_neg,add_neg_cancel]
  · rw [ite_eq_left hc,ite_eq_right (hb ▸ he' : wt b i ≠ e),add_zero,c12 K (reflWt i c),
      c23 K a (reflWt i c)]
    rw [fixed i b hb] at hh
    rw [cast,cast,hh,Int.cast_neg,add_neg_cancel]

theorem d_zero (i : I) (s : Bool) (a b c : U) :
    d K i s a b c + d K i s b a c + d K i s c a b = 0 := by
  by_cases ha : d K i s a b c = 0
  · by_cases hb : d K i s b a c = 0
    · by_cases hc : d K i s c a b = 0
      · rw [ha,hb,hc,zero_add,zero_add]
      have h := d_cancel K i s c a b hc
      rw [d23 K i s a c b,d23 K i s b c a] at h
      rw [add_comm _ (d K i s c a b),← add_assoc,h]
    have h := d_cancel K i s b a c hb
    rw [d23 K i s c b a,add_comm (d K i s b a c)] at h
    exact h
  exact d_cancel K i s a b c ha

theorem deriv (i : I) (s : Bool) (a b c : U) :
    (∑ x,m K wt i s a x * C K x b c) + (∑ x,m K wt i s b x * C K a x c) +
      (∑ x,m K wt i s c x * C K a b x) = 0 := by
  have h := d_zero K i s a b c
  unfold d at h
  simpa only [c12 K _ a c,c12 K _ a b,c23 K a _ b] using h

end Cubic
end Conic68
end

section
namespace Conic68
namespace Cubic
variable (K : Type) [Field K]

noncomputable def pairing (a b c d : U) := ∑ t,C K a b t * C K c d t

theorem pair_sym (a b c d : U) : pairing K a b c d = pairing K c d a b := by
  unfold pairing
  exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)

theorem distribute (A : U → K) (B : U → U → K) (D : U → K) :
    (∑ y, A y * ∑ t, B y t * D t) = ∑ t,(∑ y,A y * B y t) * D t := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem pair_left (i : I) (s : Bool) (a b c d : U) :
    (∑ y,m K wt i s a y * pairing K y b c d) +
      (∑ y,m K wt i s b y * pairing K a y c d) =
      -∑ t,(∑ y,m K wt i s t y * C K a b y) * C K c d t := by
  unfold pairing
  rw [distribute (K := K) (m K wt i s a) (fun y t => C K y b t) (C K c d),
    distribute (K := K) (m K wt i s b) (fun y t => C K a y t) (C K c d),
    ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← add_mul,eq_neg_of_add_eq_zero_left (deriv K i s a b t),neg_mul]

theorem pair_sum (i : I) (s : Bool) (a b c d : U) :
    (∑ y,m K wt i s a y * pairing K y b c d) +
      (∑ y,m K wt i s b y * pairing K a y c d) =
    (∑ y,m K wt i s y c * pairing K a b y d) +
      (∑ y,m K wt i s y d * pairing K a b c y) := by
  rw [pair_left]
  have h := pair_left K i (!s) c d a b
  rw [show (∑ y,m K wt i s y c * pairing K a b y d) =
        (∑ y,m K wt i (!s) c y * pairing K y d a b) from Finset.sum_congr rfl
        (fun y _ => by rw [m_flip i s c y,pair_sym]),
    show (∑ y,m K wt i s y d * pairing K a b c y) =
        (∑ y,m K wt i (!s) d y * pairing K c y a b) from Finset.sum_congr rfl
        (fun y _ => by rw [m_flip i s d y,pair_sym]),h]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
  rw [m_flip i s y t,mul_right_comm]

theorem inv0 (w : Weight) : inv w (basisVec K 0) := by
  intro i s
  funext z
  simp [act,basisVec,Fin.sum_univ_four,mul_ite,ite_and]
  split_ifs <;> ring

theorem inv1 (w : Weight) : inv w (basisVec K 1) := by
  intro i s
  funext z
  simp [act,basisVec,Fin.sum_univ_four,mul_ite,ite_and]
  split_ifs <;> ring

theorem inv2 : inv wt (basisVec K 2) := by
  intro i s
  funext z
  simp [act,basisVec,Fin.sum_univ_four,neg_mul,Finset.sum_neg_distrib]
  have h := pair_sum K i s (z 0) (z 1) (z 2) (z 3)
  unfold pairing at h
  rw [h]
  ring

end Cubic

theorem basis_inv (K : Type) [Field K] [CharZero K] (w : Weight) (hw : Valid w) (i : J) :
    inv w (basisVec K i) := by
  rw [hw.eq_wt]
  fin_cases i
  · exact Cubic.inv0 K _
  · exact Cubic.inv1 K _
  · exact Cubic.inv2 K

end Conic68
end

section
noncomputable section
namespace Conic68
open Matrix

private lemma C_zero (x : U) : C ℚ 0 1 x = 0 := by
  have hm : min (0:U) (min 1 x) = 0 := min_eq_left (Fin.zero_le _)
  have hv : x.val ≤ (max (0:U) (max 1 x)).val := show x ≤ max (0:U) (max 1 x) from le_trans (le_max_right _ _) (le_max_right _ _)
  have h : 729*(min (0:U) (min 1 x)).val +
      27*((0:U).val+(1:U).val+x.val-(min (0:U) (min 1 x)).val-(max (0:U) (max 1 x)).val)
      + (max (0:U) (max 1 x)).val < 431 := by
    rw [hm]
    simp only [Fin.val_zero, Fin.val_one]
    omega
  unfold C
  dsimp only
  generalize 729*(min (0:U) (min 1 x)).val +
      27*((0:U).val+(1:U).val+x.val-(min (0:U) (min 1 x)).val-(max (0:U) (max 1 x)).val)
      + (max (0:U) (max 1 x)).val = z at h ⊢
  have hn (n : ℕ) (hn : 431 ≤ n) : z ≠ n := (h.trans_le hn).ne
  simp (disch := decide) only [List.mem_cons,List.not_mem_nil,hn,or_false,ite_false]

private lemma C_one : C ℚ 0 15 26 = 1 := by
  unfold C
  dsimp only
  rw [ite_eq_left (by decide)]

private lemma B_nonzero : basisVec ℚ 2 ![0,15,0,15] ≠ 0 := by
  have h : basisVec ℚ 2 ![0,15,0,15] = ∑ x : U, C ℚ 0 15 x * C ℚ 0 15 x := by
    simp [basisVec]
  rw [h]
  intro he
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (C ℚ 0 15 i))).mp he 26 (Finset.mem_univ _)
  rw [C_one,one_mul] at h'
  exact one_ne_zero h'

private def BV : Matrix Z J ℚ := Matrix.of fun z j => basisVec ℚ j z

private lemma lin (v : J → ℚ) (h : BV *ᵥ v = 0) : v = 0 := by
  have hv (z : Z) : basisVec ℚ 0 z * v 0 + basisVec ℚ 1 z * v 1 + basisVec ℚ 2 z * v 2 = 0 := by
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.zero_apply,BV,Matrix.of_apply]
      using congrFun h z
  have h0 : v 0 = 0 := by simpa [basisVec,C_zero] using hv ![0,1,0,1]
  have h1 : v 1 = 0 := by simpa [basisVec,C_zero] using hv ![0,1,1,0]
  have h2 := hv ![0,15,0,15]
  rw [h0,h1,mul_zero,mul_zero,zero_add,zero_add] at h2
  have h2' := (mul_eq_zero.mp h2).resolve_left B_nonzero
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2'

private lemma gram_rat : (Matrix.of (fun i j : J => form i (basisVec ℚ j))).det ≠ 0 := by
  have hm : Matrix.of (fun i j : J => form i (basisVec ℚ j)) = BVᵀ * BV := by
    ext i j
    simp only [Matrix.mul_apply,form,Matrix.of_apply,Matrix.transpose_apply,BV]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hm]
  intro h
  obtain ⟨v,hne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [← Matrix.mulVec_mulVec] at hv
  have hq : (BV *ᵥ v) ⬝ᵥ (BV *ᵥ v) = 0 := by
    rw [← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec]
    rw [Matrix.vecMul_transpose,hv,dotProduct_zero]
  apply hne
  apply lin
  funext z
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((BV *ᵥ v) i))).mp hq z
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp hz

variable (K : Type) [Field K] [CharZero K]
private lemma C_cast (i j k : U) : (Rat.castHom K) (C ℚ i j k) = C K i j k := by
  unfold C
  dsimp only
  split_ifs <;> simp

private lemma basis_cast (i : J) (z : Z) : (Rat.castHom K) (basisVec ℚ i z) = basisVec K i z := by
  unfold basisVec
  split_ifs <;> simp only [map_one,map_zero,map_sum,map_mul,C_cast]

theorem gram : IsUnit (Matrix.of (fun i j : J => form i (basisVec K j))) := by
  have hm : Matrix.of (fun i j : J => form i (basisVec K j)) =
      (Rat.castHom K).mapMatrix (Matrix.of (fun i j : J => form i (basisVec ℚ j))) := by
    ext i j
    change form i (basisVec K j) = (Rat.castHom K) (form i (basisVec ℚ j))
    simp only [form,map_sum,map_mul,basis_cast]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,hm,← RingHom.map_det]
  exact (map_ne_zero (Rat.castHom K)).mpr gram_rat

end Conic68
end
end

section
noncomputable section
namespace Conic68
open scoped Classical
variable {K : Type} [Field K]

private theorem lie_transpose (w : Weight) (i : I) (s : Bool) (x y : U) :
    m K w i s x y = m K w i (!s) y x := by
  have e : edge w i s x y ↔ edge w i (!s) y x := by
    cases s <;> simp only [edge,Bool.not_false,Bool.not_true,↓reduceIte,Bool.false_eq_true]
    all_goals constructor <;> intro h j <;> specialize h j <;> omega
  unfold m
  rw [if_congr e rfl rfl]

private theorem lie_swap (j : Fin 4) (f : Z → U → K) :
    ∑ z, ∑ y, f z y = ∑ z, ∑ y, f (Function.update z j y) (z j) := by
  let t := fun p : Z × U => (Function.update p.1 j p.2,p.1 j)
  have ht : Function.Involutive t := by
    rintro ⟨z,y⟩
    simp only [t,Function.update_idem,Function.update_self,Function.update_eq_self]
  have he := Equiv.sum_comp (ht.toPerm _) (fun p : Z × U => f p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  exact he.symm

theorem act_adjoint (w : Weight) (i : I) (s : Bool) (x y : W K) :
    act w i s x ⬝ᵥ y = x ⬝ᵥ act w i (!s) y := by
  simp only [act,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Z))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lie_swap j]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro v _
  simp only [Function.update_self,Function.update_idem,Function.update_eq_self,
    lie_transpose (K := K) w i s]
  ring

theorem lie_annihilator (K : Type) [Field K] [CharZero K] (w : Weight) (_hw : Valid w)
    (hs : ∀ x : W K, inv w x ↔ x ∈ Submodule.span K (Set.range (basisVec K))) :
    ∀ x : W K, x ∈ lie K w ↔ ∀ i, form i x = 0 := by
  intro x
  constructor
  · intro hx i
    have hi := (hs (basisVec K i)).mpr (Submodule.subset_span (Set.mem_range_self i))
    change x ⬝ᵥ basisVec K i = 0
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,s,t,rfl⟩ := hz
      rw [act_adjoint,hi a (!s),dotProduct_zero]
    | zero => exact zero_dotProduct _
    | add u v _ _ hu hv => rw [add_dotProduct,hu,hv,zero_add]
    | smul c u _ hu => rw [smul_dotProduct,hu,smul_zero]
  intro hx
  by_contra hn
  obtain ⟨f,hf,hfx⟩ := LinearMap.exists_extend_of_notMem (0 : lie K w →ₗ[K] K) hn 1
  let y : W K := fun z => f (Pi.single z 1)
  have he (v : W K) : v ⬝ᵥ y = f v := by
    have e := congrArg f ((Pi.basisFun K Z).sum_repr v)
    simpa only [dotProduct,y,map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] using e
  have hy : inv w y := by
    intro i s
    funext z
    have hm : act w i (!s) (Pi.single z 1 : W K) ∈ lie K w :=
      Submodule.subset_span ⟨i,!s,Pi.single z 1,rfl⟩
    have hz : f (act w i (!s) (Pi.single z 1)) = 0 :=
      DFunLike.congr_fun hf ⟨_,hm⟩
    rw [← he,act_adjoint,Bool.not_not,single_dotProduct,one_mul] at hz
    exact hz
  have hz' : ∀ u ∈ Submodule.span K (Set.range (basisVec K)), x ⬝ᵥ u = 0 := by
    intro u hm
    induction hm using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      exact hx i
    | zero => exact dotProduct_zero _
    | add u v _ _ hu hv => rw [dotProduct_add,hu,hv,zero_add]
    | smul c u _ hu => rw [dotProduct_smul,hu,smul_zero]
  have hz := hz' y ((hs y).mp hy)
  rw [he,hfx] at hz
  exact one_ne_zero hz

end Conic68
end
end

section
noncomputable section
namespace Conic68
open scoped Classical

theorem normalized (K : Type) [Field K] [CharZero K] (w : Weight) (hw : Valid w)
    (hin : ∀ i, inv w (basisVec K i)) :
    ∃ b : J → W K, LinearIndependent K b ∧
      (∀ x, inv w x ↔ x ∈ Submodule.span K (Set.range b)) ∧
      (∀ i j, form i (b j) = if i=j then 1 else 0) ∧
      (∀ x : W K, x ∈ lie K w ↔ ∀ i, form i x = 0) := by
  obtain ⟨u,hu⟩ := gram K
  let B : Matrix J J K := ↑u⁻¹
  let b : J → W K := fun j => ∑ i, B i j • basisVec K i
  let F (i : J) : W K →ₗ[K] K :=
    { toFun x := form i x
      map_add' x y := add_dotProduct x y (basisVec K i)
      map_smul' c x := smul_dotProduct c x (basisVec K i) }
  have hb (i j : J) : F i (b j) = if i=j then 1 else 0 := by
    have hm : Matrix.of (fun i j : J => form i (basisVec K j)) * B = 1 := by
      rw [← hu]
      exact u.val_inv
    have he := congrArg (fun M : Matrix J J K => M i j) hm
    simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply] at he
    unfold b
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm (B _ _)]
    exact he
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have he := congrArg (F i) hf
    rw [map_sum,map_zero] at he
    simpa only [map_smul,hb,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] using he
  have h1 : Submodule.span K (Set.range b) ≤ Submodule.span K (Set.range (basisVec K)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  have h2 : Submodule.span K (Set.range (basisVec K)) ≤ invSpace K w := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hin j
  have h3 := Submodule.eq_of_le_of_finrank_le (h1.trans h2) (by
    rw [finrank_span_eq_card hli]
    simpa [J] using inv_dim K w hw)
  have h4 : Submodule.span K (Set.range (basisVec K)) = invSpace K w :=
    le_antisymm h2 (h3 ▸ h1)
  refine ⟨b,hli,fun x => ?_,hb,lie_annihilator K w hw (fun x => ?_)⟩
  · rw [h3]; rfl
  · rw [h4]; rfl

end Conic68
end
end

section
namespace Conic68

theorem ghost_lift (K : Type) [Field K] [CharZero K] (R M : Type) [Ring R] [Algebra K R]
    [AddCommGroup M] [Module K M] (g : M →ₗ[K] W K →ₗ[K] R) (post : R → M → M)
    (t : J → M) (ghost : Set R) (hpost : ∀ a x f, g (post a x) f = a * g x f)
    (hunit : ∀ A : Matrix J J R, (∀ i j, A i j - (1 : Matrix J J R) i j ∈ ghost) → IsUnit A)
    (ht : ∀ i f, g (t i) f - algebraMap K R (form i f) ∈ ghost)
    (b : J → W K) (hb : ∀ i j, form i (b j) = if i=j then 1 else 0) :
    ∃ p : J → M, ∀ i j, g (p i) (b j) = if i=j then 1 else 0 := by
  let A : Matrix J J R := Matrix.of (fun i j => g (t i) (b j))
  have hu : IsUnit A := by
    apply hunit
    intro i j
    simpa only [A,Matrix.of_apply,Matrix.one_apply,hb,apply_ite (algebraMap K R),map_zero,map_one]
      using ht i (b j)
  obtain ⟨u,hu⟩ := hu
  let B := (↑u⁻¹ : Matrix J J R)
  have hBA : B * A = 1 := by rw [← hu]; exact u.inv_val
  refine ⟨fun i => ∑ l, post (B i l) (t l),fun i j => ?_⟩
  rw [map_sum,LinearMap.sum_apply]
  simp only [hpost]
  change (B*A) i j = _
  rw [hBA,Matrix.one_apply]

end Conic68
end

section
noncomputable section
namespace Conic68
open scoped Classical

private def formLin (K : Type) [Field K] (i : J) : W K →ₗ[K] K where
  toFun x := form i x
  map_add' x y := add_dotProduct x y (basisVec K i)
  map_smul' c x := smul_dotProduct c x (basisVec K i)

theorem second (K : Type) [Field K] [CharZero K] (w : Weight)
    (R M : Type) [Ring R] [Algebra K R] [AddCommGroup M] [Module K M]
    (g : M →ₗ[K] W K →ₗ[K] R) (b : J → W K) (p : J → M)
    (hb : ∀ i j, form i (b j) = if i=j then 1 else 0)
    (hp : ∀ i j, g (p i) (b j) = if i=j then 1 else 0)
    (hl : ∀ x : W K, x ∈ lie K w ↔ ∀ i, form i x = 0) :
    ∀ (h : ℕ) (T : Type) [AddCommGroup T] [Module K T]
      (F : W K →ₗ[K] (Fin h → K) →ₗ[K] T)
      (G : M → T →ₗ[K] (Fin h → K))
      (ρ : R →ₐ[K] Module.End K (Fin h → K)),
      (∀ x ∈ lie K w, F x = 0) →
      (∀ x y v, G x (F y v) = ρ (g x y) v) →
      ∀ X : Fin h → W K,
        ((∑ j, F (X j) (Pi.single j 1)) = 0 ↔ ∀ j, X j ∈ lie K w) := by
  intro h T _ _ F G ρ hF hG X
  have decomp (x : W K) : F x = F (∑ i, form i x • b i) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hF
    rw [hl]
    intro i
    change formLin K i (x - _) = 0
    rw [map_sub,map_sum]
    simp only [map_smul]
    simp only [show ∀ u, formLin K i u = form i u from fun u => rfl,hb]
    simp
  have detect (i : J) (x : W K) (v : Fin h → K) :
      G (p i) (F x v) = form i x • v := by
    rw [decomp x,hG,map_sum]
    simp only [map_smul,hp,smul_ite,smul_zero]
    simp
  constructor
  · intro he j
    rw [hl]
    intro i
    have e := congrArg (G (p i)) he
    rw [map_sum,map_zero] at e
    simp only [detect] at e
    have hj := congrFun e j
    simpa [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite] using hj
  intro hx
  exact Finset.sum_eq_zero (fun j _ => by rw [hF _ (hx j)]; rfl)

end Conic68
end
end

section
noncomputable section
namespace Conic68
open Polynomial

theorem point_count (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (n : ℕ)
    (hn : 0 < n) (b : Bool) :
    let q : ℕ := 2 ^ n
    let S := {z : k × k | z.1 ^ q = z.1 ∧ z.2 ^ q = z.2 ∧ (z.1 ≠ 0 ↔ b = true)}
    S.Finite ∧ Nat.card ↥S = q * (if b then q - 1 else 1) := by
  classical
  intro q S
  have hq : 1 < q := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne'
  have hq0 : (q : k) = 0 := by
    rw [show q = 2^n from rfl,Nat.cast_pow,CharP.cast_eq_zero k 2,zero_pow hn.ne']
  let P := (X : k[X]) ^ q - X
  have hp : P.Separable := by
    rw [separable_def]
    have hd : derivative P = -1 := by
      rw [show P = X ^ q - X from rfl,map_sub,derivative_X_pow,derivative_X,hq0]
      simp
    exact ⟨0,-1,by simp [hd]⟩
  let A := P.roots.toFinset
  have ha (x : k) : x ∈ A ↔ x ^ q = x := by
    simp [A,P,mem_roots (X_pow_sub_X_ne_zero hq),IsRoot.def,sub_eq_zero]
  have hc : A.card = q := by
    rw [show A = P.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots hp),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_X hq
  have hz : (0 : k) ∈ A := (ha _).mpr (zero_pow (by omega))
  let B : Finset k := if b then A.erase 0 else {0}
  have hb : B.card = if b then q-1 else 1 := by
    cases b <;> simp [B,Finset.card_erase_of_mem hz,hc]
  have he : S = (B : Set k) ×ˢ (A : Set k) := by
    ext ⟨x,y⟩
    cases b <;> simp [S,B,Set.mem_prod,←ha]
    all_goals aesop
  rw [he,Nat.card_congr (Equiv.Set.prod _ _),Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    Set.ncard_coe_finset,Set.ncard_coe_finset,hc,hb,mul_comm]
  exact ⟨B.finite_toSet.prod A.finite_toSet,rfl⟩

end Conic68
end
end

section
noncomputable section
namespace Conic68
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}
def slotMap (v : Z → Fin n → K) : W K →ₗ[K] (Fin n → K) where
  toFun f := ∑ z, f z • v z
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum,mul_smul]

def formMap (K : Type) [Field K] (i : J) : W K →ₗ[K] K where
  toFun f := form i f
  map_add' f g := by simp [form,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by simp [form,Finset.mul_sum,mul_assoc]

theorem slot_decomp (w : Weight) (hl : ∀ x : W K, x ∈ lie K w ↔ ∀ i, form i x = 0)
    (b : J → W K) (hb : ∀ i j, form i (b j) = if i = j then 1 else 0)
    (D : Fin 78 → W K → W K) (aux : Fin 78 → Matrix U U K)
    (ha : ∀ i s, ∃ c : Fin 78 → K, ∀ f : W K, act w i s f = ∑ l, c l • D l f)
    (hi : LinearIndependent K aux)
    (v : Z → Fin n → K)
    (hv : ∀ (f : W K) (u t : U), (∑ l, aux l u t • ∑ z, D l f z • v z) = 0)
    (f : W K) :
    (∑ z, f z • v z) = ∑ j, form j f • (∑ z, b j z • v z) := by
  have hz (g : W K) (l : Fin 78) : slotMap v (D l g) = 0 := by
    funext i
    apply (Fintype.linearIndependent_iff.mp hi (fun l => slotMap v (D l g) i) _ l)
    ext u t
    have h := congrFun (hv g u t) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul,slotMap,
      LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply]
    simpa only [mul_comm] using h
  have hk : lie K w ≤ LinearMap.ker (slotMap v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,s,g,rfl⟩
    obtain ⟨c,hc⟩ := ha i s
    rw [SetLike.mem_coe,LinearMap.mem_ker,hc,map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul,hz,smul_zero]
  have hm : f - ∑ j, form j f • b j ∈ lie K w := by
    apply (hl _).mpr
    intro i
    change formMap K i _ = 0
    have ht (j) : formMap K i (b j) = if i = j then 1 else 0 := hb i j
    rw [map_sub,map_sum]
    simp only [map_smul,smul_eq_mul,ht,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    exact sub_self _
  have he := LinearMap.mem_ker.mp (hk hm)
  rw [map_sub,map_sum,sub_eq_zero] at he
  simp only [map_smul] at he
  exact he

end Conic68
end
end

section
noncomputable section
namespace Conic68
open scoped Classical

variable {K L : Type} [Field K] [Fintype L] [DecidableEq L] {n : ℕ}

def contract (v : (L → Z) → Fin n → K) (H : L → W K) : Fin n → K :=
  ∑ y : L → Z, (∏ i, H i (y i)) • v y

theorem raw_slot (v : (L → Z) → Fin n → K) (H : L → W K) (a : L)
    (b : J → W K) (hs : ∀ (y : L → Z) (f : W K),
      (∑ z, f z • v (Function.update y a z)) =
        ∑ j, form j f • (∑ z, b j z • v (Function.update y a z))) :
    contract v H = ∑ j, form j (H a) • contract v (Function.update H a (b j)) := by
  let e := Equiv.funSplitAt a Z
  let Y := {i : L // i ≠ a} → Z
  let base (y : Y) : L → Z := e.symm (fun _ => 0,y)
  have he (z : Z) (y : Y) : e.symm (z,y) = Function.update (base y) a z := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change z = Function.update (base y) a z a
      rw [Function.update_self]
    funext j
    change y j = Function.update (base y) a z j
    rw [Function.update_of_ne j.property]
    exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (fun _ => 0,y))) j).symm
  let Wt (y : Y) := ∏ i ∈ Finset.univ.erase a, H i (base y i)
  have hd (H' : L → W K) (hh : ∀ i, i ≠ a → H' i = H i) :
      contract v H' = ∑ y : Y, Wt y • ∑ z, H' a z • v (Function.update (base y) a z) := by
    rw [contract,← e.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [he,←Finset.prod_erase_mul _ _ (Finset.mem_univ a),Function.update_self,smul_smul]
    have ht : (∏ i ∈ Finset.univ.erase a, H' i (Function.update (base y) a z i)) = Wt y := by
      apply Finset.prod_congr rfl
      intro i hi
      have h := (Finset.mem_erase.mp hi).1
      rw [hh i h, Function.update_of_ne h]
    rw [ht]
  have hd' (j) := hd (Function.update H a (b j)) (fun _ h => Function.update_of_ne h _ _)
  rw [hd H (fun _ _ => rfl)]
  simp_rw [hd',Function.update_self,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  apply Finset.sum_congr rfl
  intro y _
  rw [←Finset.smul_sum,hs (base y),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm]
  simp only [Finset.smul_sum]

theorem raw_span (v : (L → Z) → Fin n → K) (b : J → W K)
    (hs : ∀ (a : L) (y : L → Z) (f : W K),
      (∑ z, f z • v (Function.update y a z)) =
        ∑ j, form j f • (∑ z, b j z • v (Function.update y a z)))
    (S : Submodule K (Fin n → K))
    (hv : ∀ x : L → J, contract v (fun i => b (x i)) ∈ S)
    (y : L → Z) : v y ∈ S := by
  have hall (t : Finset L) (H : L → W K) (h : ∀ i ∉ t, ∃ j, H i = b j) : contract v H ∈ S := by
    induction t using Finset.induction_on generalizing H with
    | empty =>
      choose x hx using (fun i => h i (Finset.notMem_empty _))
      rw [show H = (fun i => b (x i)) from funext hx]
      exact hv _
    | insert a t ha ih =>
      rw [raw_slot v H a b (hs a)]
      apply S.sum_mem
      intro j _
      apply S.smul_mem
      apply ih
      intro i hi
      by_cases he : i = a
      · subst i
        exact ⟨j,Function.update_self _ _ _⟩
      rw [Function.update_of_ne he]
      exact h i (by simp [hi,he])
  let H : L → W K := fun i z => if z = y i then 1 else 0
  have h : contract v H = v y := by
    rw [contract,Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
    · simp [H]
    intro z _ hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [H,hi]),zero_smul]
  rw [←h]
  exact hall Finset.univ H (fun i hi => (hi (Finset.mem_univ i)).elim)

end Conic68
end
end

section
noncomputable section
namespace Conic68
open scoped Classical

theorem fixed_card {A : Type} [Fintype A] (d : A → ℕ)
    (τ : ∀ a, Equiv.Perm (Fin (d a))) (hd : ∀ a, 0 < d a)
    (ht : ∀ a, ∀ i j : Fin (d a), ∃ h : ℕ, (τ a ^ h) i = j) :
    let L := Σ a : A, Fin (d a)
    let move := fun (x : L → J) (i : L) => x ⟨i.1, τ i.1 i.2⟩
    Fintype.card {x : L → J // move x = x} = 3 ^ Fintype.card A := by
  intro L move
  have hconst (x : L → J) (hx : move x = x) (a : A) (i j : Fin (d a)) :
      x ⟨a,j⟩ = x ⟨a,i⟩ := by
    obtain ⟨h,rfl⟩ := ht a i j
    induction h with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact (congrFun hx ⟨a,(τ a ^ n) i⟩).trans ih
  let e : {x : L → J // move x = x} ≃ (A → J) := {
    toFun := fun x a => x.val ⟨a,⟨0,hd a⟩⟩
    invFun := fun y => ⟨fun i => y i.1,rfl⟩
    left_inv := fun x => Subtype.ext (funext fun i => hconst _ x.property i.1 i.2 _)
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]

theorem return_trace {K X : Type} [Field K] [Fintype X] [DecidableEq X] {h n : ℕ}
    (T : Matrix (Fin h) (Fin h) K) (B : Module.End K (Fin n → K))
    (move : X → X) (v : Fin h → X → (Fin n → K))
    (hi : LinearIndependent K (fun i : Fin h × X => v i.1 i.2))
    (he : ∀ i x, B (v i x) = ∑ j, T j i • v j (move x))
    (S : Submodule K (Fin n → K))
    (hs : S = Submodule.span K (Set.range (fun i : Fin h × X => v i.1 i.2))) :
    ∃ F : Module.End K ↥S, (∀ x : S, (F x).val = B x.val) ∧
      LinearMap.trace K ↥S F = T.trace * Fintype.card {x // move x = x} := by
  subst S
  let e := Module.Basis.span hi
  have hm := fun i x => Submodule.subset_span (R := K)
    (show v i x ∈ Set.range (fun p : Fin h × X => v p.1 p.2) from ⟨(i,x),rfl⟩)
  have hb : ∀ z ∈ Submodule.span K (Set.range (fun i : Fin h × X => v i.1 i.2)),
      B z ∈ Submodule.span K (Set.range (fun i : Fin h × X => v i.1 i.2)) := by
    intro z hz
    refine (show Submodule.span K (Set.range (fun i : Fin h × X => v i.1 i.2)) ≤
      Submodule.comap B (Submodule.span K (Set.range (fun i : Fin h × X => v i.1 i.2))) from ?_) hz
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,x⟩,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,he]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hm _ _))
  let F := B.restrict hb
  have he' (i x) : F (e (i,x)) = ∑ j, T j i • e (j,move x) := by
    apply Subtype.ext
    simp [F,e,Module.Basis.span_apply,he]
  refine ⟨F,fun _ => rfl,?_⟩
  have ha (i x) : (LinearMap.toMatrix e e F) (i,x) (i,x) =
      if move x = x then T i i else 0 := by
    rw [LinearMap.toMatrix_apply,he',map_sum,Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [Module.Basis.repr_self,Finsupp.single_apply]
    intro j _ hj
    simp [Module.Basis.repr_self,hj]
  rw [LinearMap.trace_eq_matrix_trace K e,Matrix.trace,Fintype.sum_prod_type,
    Matrix.trace,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,ha,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [Fintype.card_subtype,mul_comm]

end Conic68
end
end

section
noncomputable section
namespace Conic68
open scoped Classical

set_option maxRecDepth 4096 in
theorem last_conj (K : Type) [Field K] [CharZero K] (w : Weight) (_hw : Valid w)
    (hl : ∀ x : W K, x ∈ lie K w ↔ ∀ i, form i x = 0) :
  ∀ (A k : Type) [Fintype A] [Nonempty A]
    [Field k] [IsAlgClosed k] [CharP k 2] (f : ℕ)
    (d : A → ℕ) (nz : A → Bool) (τ : ∀ a, Equiv.Perm (Fin (d a))),
    0 < f → (∀ a, 0 < d a) →
    (∀ a, ∀ i j : Fin (d a), ∃ h : ℕ, (τ a ^ h) i = j) →
    let Q : A → ℕ := fun a => 2 ^ (f*d a)
    let L := Σ a : A, Fin (d a)
    let X := L → J
    let Y := L → Z
    let move := fun (x : X) (i : L) => x ⟨i.1, τ i.1 i.2⟩
    let pts := fun a : A => {z : k × k |
      z.1 ^ Q a = z.1 ∧ z.2 ^ Q a = z.2 ∧ (z.1 ≠ 0 ↔ nz a = true)}
    ∀ (h n : ℕ) (T : Matrix (Fin h) (Fin h) K) (t₀ : K)
      (B : Module.End K (Fin n → K)) (col : Fin h → Y → (Fin n → K))
      (b : J → W K) (D : Fin 78 → W K → W K)
      (aux : Fin 78 → Matrix U U K),
      let ivCol := fun (i : Fin h) (x : X) =>
        ∑ y : Y, (∏ a : L, b (x a) (y a)) • col i y
      let raw := Submodule.span K (Set.range (fun z : Fin h × Y => col z.1 z.2))
      (∀ j, inv w (b j)) →
      (∀ i j, form i (b j) = if i = j then 1 else 0) →
      (∀ i s, ∃ c : Fin 78 → K,
        ∀ f : W K, act w i s f = ∑ l, c l • D l f) →
      LinearIndependent K aux →
      (∀ (i : Fin h) (y : Y) (a : L) (f : W K) (u v : U),
        (∑ l, aux l u v • ∑ z : Z, D l f z • col i (Function.update y a z)) = 0) →
      LinearIndependent K (fun p : Fin h × X => ivCol p.1 p.2) →
      T.trace = t₀ * (((∏ a, Nat.card ↥(pts a)) : ℕ) : K) →
      (∀ i x, B (ivCol i x) = ∑ j, T j i • ivCol j (move x)) →
      (∀ a, (pts a).Finite ∧ Nat.card ↥(pts a) =
        Q a * (if nz a then Q a - 1 else 1)) ∧
      raw = Submodule.span K (Set.range (fun p : Fin h × X => ivCol p.1 p.2)) ∧
      ∃ F : Module.End K ↥raw,
        (∀ x : raw, (F x).val = B x.val) ∧
        LinearMap.trace K ↥raw F =
          t₀ * ∏ a, (3 : K) * Q a * (if nz a then (Q a : K)-1 else 1) ∧
        (t₀ ≠ 0 → LinearMap.trace K ↥raw F ≠ 0) := by
  intro A k _ _ _ _ _ f d nz τ hf hd ht Q L X Y move pts h n T t₀ B col b D aux
    ivCol raw _hb hb ha hi hv hiv htr he
  have hp (a : A) : (pts a).Finite ∧ Nat.card ↥(pts a) =
      Q a * (if nz a then Q a - 1 else 1) :=
    point_count k (f*d a) (Nat.mul_pos hf (hd a)) (nz a)
  have hs : raw = Submodule.span K (Set.range (fun p : Fin h × X => ivCol p.1 p.2)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,y⟩,rfl⟩
      exact raw_span (col i) b
        (fun a z => slot_decomp w hl b hb D aux ha hi _ (hv i z a))
        (Submodule.span K (Set.range (fun p : Fin h × X => ivCol p.1 p.2)))
        (fun x => Submodule.subset_span (show ivCol i x ∈ Set.range (fun p : Fin h × X => ivCol p.1 p.2) from ⟨(i,x),rfl⟩)) y
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,x⟩,rfl⟩
    exact raw.sum_mem (fun y _ => raw.smul_mem _ (Submodule.subset_span ⟨(i,y),rfl⟩))
  obtain ⟨F,hF,htrace⟩ := return_trace T B move ivCol hiv he raw hs
  refine ⟨hp,hs,F,hF,?_⟩
  have hq (a : A) : 1 < Q a := one_lt_pow₀ (by decide : 1 < (2 : ℕ))
    (Nat.mul_pos hf (hd a)).ne'
  have hcast (a : A) : (Nat.card ↥(pts a) : K) =
      (Q a : K) * (if nz a then (Q a : K) - 1 else 1) := by
    rw [(hp a).2,Nat.cast_mul]
    cases nz a <;> simp [Nat.cast_sub (hq a).le]
  have ht' : Fintype.card {x : X // move x = x} = 3 ^ Fintype.card A :=
    fixed_card d τ hd ht
  rw [htrace,htr,ht',Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat,mul_assoc,mul_comm _ ((3 : K)^_),
    ← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  constructor
  · congr 1
    apply Finset.prod_congr rfl
    intro a _
    rw [hcast,mul_assoc]
  intro h0
  apply mul_ne_zero h0
  apply Finset.prod_ne_zero_iff.mpr
  intro a _
  have hqa : (Q a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq a; omega)
  rw [hcast]
  refine mul_ne_zero (by norm_num) (mul_ne_zero hqa ?_)
  split
  · apply sub_ne_zero.mpr
    exact_mod_cast (hq a).ne'
  exact one_ne_zero

end Conic68
end
end

theorem Conjectures.LanglandsBridges.DoubleConicInvariantSplittingReturn : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K],
      let U := Fin 27
      let I := Fin 6
      let J := Fin 3
      let Z := Fin 4 → U
      let W := Z → K
      let root := fun i j : I =>
        if i = j then (2 : ℤ)
        else if (i,j) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5)] : List (I × I)) ∨
          (j,i) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5)] : List (I × I)) then -1 else 0
      let C := fun i j k : U =>
        let u := min i (min j k)
        let v := max i (max j k)
        let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
        if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
          3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : K)
        else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
          3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0
      ∀ w : U → I → ℤ, Function.Injective w →
      (∀ i j : U, (i < j ↔ ∃ a : I, w i a < w j a ∧ ∀ b : I, (b < a → w i b = w j b))) →
      (∃ i, ∀ j : I, w i j = if j = 3 then 1 else 0) →
      (∀ i, ∀ a : I, ∃ j, ∀ t, w j t = w i t - w i a * root a t) →
      let m := fun (i : I) (s : Bool) (x y : U) =>
        if ∀ j, w x j = w y j + (if s then root i j else -root i j) then (1 : K) else 0
      let act := fun (i : I) (s : Bool) (f : W) (z : Z) =>
        ∑ j : Fin 4, ∑ y : U, (if j.val < 2 then m i s (z j) y else -m i s y (z j)) *
          f (Function.update z j y)
      let inv := fun f : W => ∀ i s, act i s f = 0
      let lie := Submodule.span K {f : W | ∃ i s x, act i s x = f}
      let form := fun (i : J) (f : W) => ∑ z : Z, f z *
        (if i = 0 then (if z 0 = z 2 ∧ z 1 = z 3 then 1 else 0)
         else if i = 1 then (if z 0 = z 3 ∧ z 1 = z 2 then 1 else 0)
         else ∑ x, C (z 0) (z 1) x * C (z 2) (z 3) x)
      ∀ (R M : Type) [Ring R] [Algebra K R] [AddCommGroup M] [Module K M]
        (g : M →ₗ[K] W →ₗ[K] R) (post : R → M → M) (t : J → M)
        (ghost : Set R),
        (∀ a x f, g (post a x) f = a * g x f) →
        (∀ A : Matrix J J R, (∀ i j, A i j - (1 : Matrix J J R) i j ∈ ghost) → IsUnit A) →
        (∀ i f, g (t i) f - algebraMap K R (form i f) ∈ ghost) →
        (∃ (b : J → W) (p : J → M),
          LinearIndependent K b ∧ (∀ x, (inv x ↔ x ∈ Submodule.span K (Set.range b))) ∧
          (∀ i j, form i (b j) = if i = j then 1 else 0) ∧
          (∀ i j, g (p i) (b j) = if i = j then 1 else 0) ∧
          (∀ x, (x ∈ lie ↔ ∀ i, form i x = 0))) ∧
        (∀ (h : ℕ) (T : Type) [AddCommGroup T] [Module K T]
          (F : W →ₗ[K] (Fin h → K) →ₗ[K] T)
          (G : M → T →ₗ[K] (Fin h → K))
          (ρ : R →ₐ[K] Module.End K (Fin h → K)),
          (∀ x ∈ lie, F x = 0) →
          (∀ x y v, G x (F y v) = ρ (g x y) v) →
          ∀ X : Fin h → W,
            ((∑ j, F (X j) (Pi.single j 1)) = 0 ↔ ∀ j, X j ∈ lie)) ∧
        ∀ (A k : Type) [Fintype A] [Nonempty A]
          [Field k] [IsAlgClosed k] [CharP k 2] (f : ℕ)
          (d : A → ℕ) (nz : A → Bool) (τ : ∀ a, Equiv.Perm (Fin (d a))),
          0 < f → (∀ a, 0 < d a) →
          (∀ a, ∀ i j : Fin (d a), ∃ h : ℕ, (τ a ^ h) i = j) →
          let Q : A → ℕ := fun a => 2 ^ (f*d a)
          let L := Σ a : A, Fin (d a)
          let X := L → J
          let Y := L → Z
          let move := fun (x : X) (i : L) => x ⟨i.1, τ i.1 i.2⟩
          let pts := fun a : A => {z : k × k |
            z.1 ^ Q a = z.1 ∧ z.2 ^ Q a = z.2 ∧ (z.1 ≠ 0 ↔ nz a = true)}
          ∀ (h n : ℕ) (T : Matrix (Fin h) (Fin h) K) (t₀ : K)
            (B : Module.End K (Fin n → K)) (col : Fin h → Y → (Fin n → K))
            (b : J → W) (D : Fin 78 → W → W)
            (aux : Fin 78 → Matrix U U K),
            let ivCol := fun (i : Fin h) (x : X) =>
              ∑ y : Y, (∏ a : L, b (x a) (y a)) • col i y
            let raw := Submodule.span K (Set.range (fun z : Fin h × Y => col z.1 z.2))
            (∀ j, inv (b j)) →
            (∀ i j, form i (b j) = if i = j then 1 else 0) →
            (∀ i s, ∃ c : Fin 78 → K,
              ∀ f : W, act i s f = ∑ l, c l • D l f) →
            LinearIndependent K aux →
            (∀ (i : Fin h) (y : Y) (a : L) (f : W) (u v : U),
              (∑ l, aux l u v • ∑ z : Z, D l f z • col i (Function.update y a z)) = 0) →
            LinearIndependent K (fun p : Fin h × X => ivCol p.1 p.2) →
            T.trace = t₀ * (((∏ a, Nat.card ↥(pts a)) : ℕ) : K) →
            (∀ i x, B (ivCol i x) = ∑ j, T j i • ivCol j (move x)) →
            (∀ a, (pts a).Finite ∧ Nat.card ↥(pts a) =
              Q a * (if nz a then Q a - 1 else 1)) ∧
            raw = Submodule.span K (Set.range (fun p : Fin h × X => ivCol p.1 p.2)) ∧
            ∃ F : Module.End K ↥raw,
              (∀ x : raw, (F x).val = B x.val) ∧
              LinearMap.trace K ↥raw F =
                t₀ * ∏ a, (3 : K) * Q a * (if nz a then (Q a : K)-1 else 1) ∧
              (t₀ ≠ 0 → LinearMap.trace K ↥raw F ≠ 0)) := by
  classical
  intro K _ _ U I J Z W root C w hinj hsort hH hrefl m act inv lie form
    R M _ _ _ _ g post t ghost hpost hunit ht
  have hw : Conic68.Valid w := ⟨hinj,hsort,hH,hrefl⟩
  obtain ⟨b,hli,hspan,hdual,hl⟩ :=
    Conic68.normalized K w hw (Conic68.basis_inv K w hw)
  obtain ⟨p,hp⟩ := Conic68.ghost_lift K R M g post t ghost hpost hunit ht b hdual
  exact ⟨⟨b,p,hli,hspan,hdual,hp,hl⟩,
    Conic68.second K w R M g b p hdual hp hl,Conic68.last_conj K w hw hl⟩
