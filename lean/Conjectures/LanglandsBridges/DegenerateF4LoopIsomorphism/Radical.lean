import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Actions

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

def Ψ (r : K) (v : M K) : K :=
  cf (e 1) v + cf (e 0) v + cf (e 2) v + cf (e 3) v + r * cf (-ρ) v

def rad (w : W K) : Prop := ∀ p ∈ w, root p.1 ∧ p.1 1 < 0

def eq (g h : M K → M K) : Prop := ∀ v, Mirror v v → g v = h v
def centre (r : K) (g : M K → M K) : Prop := ∀ v, Mirror v v → Ψ r (g v) = Ψ r v

def H (r x : K) : W K := [(-(a 0),r*x), (-(a 9),x), (-(a 10),x)]
def N (r y : K) : W K := [(-(a 3),r*y), (-(a 4),r*y), (-(a 13),y)]
def C (r x z : K) : M K →ₗ[K] M K := act (H r x ++ [(-θ,z)])
def P (r x y u z : K) : W K := H r x ++ N r y ++ [(-(a 8),u),(-θ,z)]

variable {k : Type} [Field k]

def ok (r : F k) (g : M (F k) → M (F k)) : Prop :=
  ∀ v ∈ base k, pole k 0 (Ψ r (g v))

def G (r : F k) (m : ℕ) (x y z : F k) : M (F k) →ₗ[F k] M (F k) :=
  (act (P r x y (if m = 1 then r⁻¹ else 0) z)).comp (tor (t k) m)

def scaled (k : Type) [Field k] (j : ℕ) : M (F k) :=
  (t k)^(-(j : ℤ)) • E (-θ)

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K]

def L (r : K) (f : Fin 14 → K) : Fin 14 → K :=
  ![r*f 8, f 0+r*f 10, f 1, f 2+r*f 12, f 2, f 3+r*f 13, f 3+f 4, f 5,
    f 6, f 7, f 7+f 8, f 9+f 10, f 11, f 12]

def Q (r : K) (f : Fin 14 → K) : K :=
  f 13 + f 6*f 5 + f 6^2 + f 7*(f 3+f 4) + f 8*(f 3+r*f 13) +
    f 2*(f 9+f 10) + f 11*f 1 + r*f 11^2 + f 12*(f 0+r*f 10)

def nf (f : Fin 14 → K) : W K := List.ofFn (fun i => (-(a i),f i))

def pick (s : D) (i : Fin 14) : Prop := s = -a i ∨ flip s = -a i
instance (s : D) (i : Fin 14) : Decidable (pick s i) :=
  inferInstanceAs (Decidable (s = -a i ∨ flip s = -a i))

def wt (w : W K) (i : Fin 14) : K :=
  (w.map fun p => if pick p.1 i then p.2 else 0).sum

lemma wt_append (u v : W K) : wt (u++v) = wt u + wt v := by
  funext i
  simp [wt]

lemma wt_cons (s : D) (x : K) (w : W K) (i : Fin 14) :
    wt ((s,x)::w) i = (if pick s i then x else 0) + wt w i := by
  simp [wt]

lemma wt_nil : wt ([] : W K) = 0 := by funext i; simp [wt]

lemma pick_a (i j : Fin 14) : pick (-a j) i ↔ j=i := by
  revert i j
  decide +kernel

lemma pick_theta (i : Fin 14) : ¬pick (-θ) i := by
  revert i
  decide +kernel

lemma root_a (i : Fin 14) : root (a i) := by
  revert i
  decide +kernel

lemma root_neg_a (i : Fin 14) : root (-a i) := (root_neg_iff _).mpr (root_a i)

lemma grade_a (i : Fin 14) : a i 1 = 1 := by
  revert i
  decide +kernel

omit [Field K] in
lemma rad.valid {w : W K} (hw : rad w) : valid w := fun p hp => (hw p hp).1

omit [Field K] in
lemma rad_append {u v : W K} (hu : rad u) (hv : rad v) : rad (u++v) :=
  fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)

omit [Field K] in
lemma rad_nf (f : Fin 14 → K) : rad (nf f) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨root_neg_a i, by simp [grade_a]⟩

lemma rad_P (r x y u z : K) : rad (P r x y u z) := by
  simp [P,H,N,rad,grade_a,root_neg_iff,root_a,root_theta,show θ 1 = 2 from rfl]

lemma valid_P (r x y u z : K) : valid (P r x y u z) := (rad_P r x y u z).valid

lemma wt_nf (f : Fin 14 → K) : wt (nf f) = f := by
  funext i
  simp only [nf,wt,List.map_ofFn,List.sum_ofFn,Function.comp_apply,pick_a]
  simp

lemma wt_P (r x y u z : K) :
    wt (P r x y u z) = ![r*x,0,0,r*y,r*y,0,0,0,u,x,x,0,0,y] := by
  funext i
  simp only [P,H,N,List.cons_append,List.nil_append,wt_cons,pick_a,pick_theta,wt_nil,Pi.zero_apply]
  fin_cases i <;> simp

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K] [CharP K 2]

private def negSupport (X : M K) : Prop :=
  X.1 = (QME.H θ : M K).1 ∧ ∀ s : D, 0 ≤ s 1 → cf s X = 0

omit [CharP K 2] in
lemma cf_step_other {s t : D} (hs : root s) (ht : root t) (hn : t ≠ s)
    (z : K) (X : M K) :
    cf t (T s z X) = cf t X + z * cf (t-s) X := by
  rw [T_apply,map_add,map_add,map_smul,map_smul,cf_E _ _ ht,
    cf_br_E _ _ ht hs,ite_eq_right hn,ite_eq_right hn,add_zero,smul_zero,add_zero,smul_eq_mul]

private lemma negSupport.step {X : M K} (hX : negSupport X) (s : D)
    (hs : root s) (hd : s 1 < 0) (z : K) :
    negSupport (T s z X) ∧ ∀ i : Fin 14,
      cf (-a i) (T s z X) = (if s = -a i then z else 0) + cf (-a i) X := by
  have hneg := hX.2 (-s) (by simp;omega)
  constructor
  · constructor
    · simp only [T_apply,Prod.fst_add,Prod.smul_fst,fst_br_E s hs,hneg,zero_smul,
        smul_zero,mul_zero,add_zero,hX.1]
    intro t ht
    by_cases hrt : root t
    · have hn : t ≠ s := fun he => (not_le_of_gt hd) (he ▸ ht)
      rw [cf_step_other hs hrt hn,hX.2 t ht,hX.2 (t-s) (by simp;omega),mul_zero,zero_add]
    · exact cf_nonroot _ hrt _
  intro i
  have ht := root_neg_a i
  have hz := hX.2 (-a i - s) (by simp only [Pi.sub_apply,Pi.neg_apply,grade_a];omega)
  by_cases he : s = -a i
  · have hp : pair s X = 1 := by
      rw [pair_apply,hX.1,← pair_apply,pair_H,b_symm,b_theta,he,Pi.neg_apply,grade_a,
        Int.cast_neg,Int.cast_one, CharTwo.neg_eq]
    rw [T_apply,map_add,map_add,map_smul,map_smul,hneg,mul_zero,zero_smul,add_zero,
      cf_br_E _ _ ht hs,ite_eq_left he.symm,hz,hp,zero_add,smul_eq_mul,mul_one,
      ite_eq_left he,add_comm]
  · rw [cf_step_other hs ht (Ne.symm he),hz,mul_zero,add_zero,ite_eq_right he,zero_add]

lemma wt_cf {w : W K} (hw : rad w) (i : Fin 14) :
    wt w i = cf (-a i) (act w (QME.H θ)) := by
  suffices negSupport (act w (QME.H θ)) ∧ wt w i = cf (-a i) (act w (QME.H θ)) from
    this.2
  induction w with
  | nil =>
    rw [wt_nil,act_nil,cf_H]
    exact ⟨⟨rfl,fun _ _ => cf_H _ _⟩,rfl⟩
  | cons p w ih =>
    rcases p with ⟨s,z⟩
    obtain ⟨⟨hs,hd⟩,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hx,he⟩ := ih hw
    obtain ⟨hx',he'⟩ := hx.step s hs hd z
    rw [wt_cons,act_cons,folded]
    split
    · rename_i hflip
      refine ⟨hx',?_⟩
      rw [he',he]
      simp [pick,hflip]
    · rename_i hflip
      obtain ⟨hy,hy'⟩ := hx'.step (flip s) ((pFlipRoot s).mpr hs) hd z
      refine ⟨hy,?_⟩
      rw [hy',he',he]
      by_cases hn : s = -a i
      · have hn' : flip s ≠ -a i := fun h => hflip (h.trans hn.symm)
        rw [ite_eq_left (show pick s i from Or.inl hn),ite_eq_right hn',ite_eq_left hn,zero_add]
      · simp [pick,hn]

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
lemma T_zero (r : D) (V : M K) : T r 0 V = V := by
  simp [T_apply]

omit [CharP K 2] in
lemma folded_zero (r : D) (V : M K) : folded r 0 V = V := by
  simp [folded,T_zero]

lemma T_add {r : D} (hr : root r) (x y : K) (V : M K) :
    T r x (T r y V) = T r (x+y) V := by
  have hc : cf (-r) (T r y V) = cf (-r) V := by
    rw [T_apply,map_add,map_add,map_smul,map_smul,br_kill _ hr,cf_E_neg hr,
      smul_zero,smul_zero,add_zero,add_zero]
  have hb : br (E r) (T r y V) = br (E r) V := by
    rw [T_apply,map_add,map_add,map_smul,map_smul,br_sq _ hr,br_E_same hr,
      smul_zero,smul_zero,add_zero,add_zero]
  rw [T_apply r x,hc,hb,T_apply,T_apply,add_sq,CharTwo.two_eq_zero (R := K)]
  module

lemma T_commute {r s : D} (hr : root r) (hs : root s)
    (hn : s ≠ -r) (hns : ¬root (r+s)) (x y : K) (V : M K) :
    T r x (T s y V) = T s y (T r x V) := by
  have he : T r x (E s) = E s := by
    rw [T_apply,br_EE _ _ hr hs,ite_eq_right hn,E_nonroot _ hns,
      cf_E _ _ ((root_neg_iff r).mpr hr),ite_eq_right (Ne.symm hn)]
    simp
  have hc : cf (-s) (T r x V) = cf (-s) V := by
    have hn' : -s ≠ r := fun h => hn (neg_eq_iff_eq_neg.mp h)
    rw [cf_step_other hr ((root_neg_iff s).mpr hs) hn',show -s-r = -(r+s) by abel,
      cf_nonroot _ (mt (root_neg_iff _).mp hns),mul_zero,add_zero]
  rw [T_apply s,T_apply s,map_add,map_add,map_smul,map_smul,T_preserves hr,
    he,hc]

lemma folded_add {r : D} (hr : root r) (x y : K) (V : M K) :
    folded r x (folded r y V) = folded r (x+y) V := by
  unfold folded
  split
  · exact T_add hr x y V
  · have hh := pFlipOrth r hr
    have hs := (pFlipRoot r).mpr hr
    rw [T_commute hr hs hh.1 hh.2,T_add hs,T_add hr]

lemma folded_flip {r : D} (hr : root r) (x : K) (V : M K) :
    folded (flip r) x V = folded r x V := by
  by_cases h : flip r = r
  · rw [h]
  · simp only [folded,pFlipInv,ite_eq_right h,ite_eq_right (Ne.symm h),pFoldComm _ hr]

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


def inRad (r : D) : Prop := r = -θ ∨ ∃ i : Fin 14, pick r i

instance (r : D) : Decidable (inRad r) :=
  inferInstanceAs (Decidable (r = -θ ∨ ∃ i : Fin 14, pick r i))

set_option maxHeartbeats 2000000 in
lemma rad_case {r : D} (hr : root r) (hd : r 1 < 0) : inRad r := by
  by_cases h : ∃ i, root (r - e i)
  · obtain ⟨i,hi⟩ := h
    have hg : (r-e i) 1 < 0 := by
      simp only [Pi.sub_apply,e]
      split <;> omega
    have hs : ∀ s : D, inRad s → ∀ j, root (s+e j) → (s+e j) 1 < 0 → inRad (s+e j) := by
      have h1 : ∀ j, root (-θ+e j) → (-θ+e j) 1 < 0 → inRad (-θ+e j) := by decide +kernel
      have h2 : ∀ i j, root (-a i+e j) → (-a i+e j) 1 < 0 → inRad (-a i+e j) := by
        decide +kernel
      have h3 : ∀ i j, root (flip (-a i)+e j) → (flip (-a i)+e j) 1 < 0 →
          inRad (flip (-a i)+e j) := by decide +kernel
      rintro s (rfl | ⟨k, hk | hk⟩)
      · exact h1
      · rw [hk]
        exact h2 k
      · rw [← pFlipInv s,hk]
        exact h3 k
    simpa only [sub_add_cancel] using
      hs _ (rad_case hi hg) i (by rw [sub_add_cancel];exact hr) (by rw [sub_add_cancel];exact hd)
  push Not at h
  have hn : ∀ i, r ≠ e i := by
    intro i he
    rw [he,e] at hd
    split at hd <;> omega
  exact Or.inl (root_minimal hr h hn)
termination_by (11 + ht r).toNat
decreasing_by
  have hx := ht_le ((root_neg_iff _).mpr hi)
  rw [ht_neg,ht_sub,ht_e] at hx
  rw [ht_sub,ht_e]
  omega

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K]

def radRt (r : D) : Prop := root r ∧ r 1 < 0
lemma radRt.flip {r : D} (hr : radRt r) : radRt (QME.flip r) := ⟨(pFlipRoot _).mpr hr.1,hr.2⟩
lemma neg_a (i : Fin 14) : radRt (-a i) := ⟨root_neg_a i,by simp [grade_a]⟩
lemma neg_theta : radRt (-θ) := ⟨(root_neg_iff _).mpr root_theta,by decide +kernel⟩

lemma radRt.not_opp {r s : D} (hr : radRt r) (hs : radRt s) : s ≠ -r := by
  intro he
  have h := hs.2
  rw [he,Pi.neg_apply] at h
  exact (neg_pos.mpr hr.2).not_ge h.le

lemma radRt.sum {r s : D} (hr : radRt r) (hs : radRt s) (hh : root (r+s)) :
    r+s = -θ := by
  have h := hr.2
  have h' := hs.2
  rcases rad_case hh (by simp only [Pi.add_apply];omega) with hθ|⟨i,hi|hi⟩
  · exact hθ
  · have he := congrFun hi 1
    rw [Pi.add_apply,Pi.neg_apply,grade_a] at he
    omega
  · have he := congrFun hi 1
    change r 1 + s 1 = - (a i 1) at he
    rw [grade_a] at he
    omega

def Z (z : K) := T (-θ) z
def U (i : Fin 14) (x : K) (V : M K) := folded (-a i) x V

lemma Z_zero (V : M K) : Z 0 V = V := T_zero _ _
lemma U_zero (i : Fin 14) (V : M K) : U i 0 V = V := folded_zero _ _
lemma folded_Z (z : K) (V : M K) : folded (-θ) z V = Z z V := by
  rw [folded,ite_eq_left (show flip (-θ) = -θ by decide +kernel)]
  rfl

lemma Z_apply (z : K) (V : M K) : act [(-θ,z)] V = Z z V := by
  rw [act_cons,act_nil,folded_Z]

lemma U_apply (i : Fin 14) (x : K) (V : M K) : act [(-a i,x)] V = U i x V := by
  rw [act_cons,act_nil]
  rfl

variable [CharP K 2]

lemma Z_add (x y : K) (V : M K) : Z x (Z y V) = Z (x+y) V :=
  T_add neg_theta.1 x y V

lemma U_add (i : Fin 14) (x y : K) (V : M K) : U i x (U i y V) = U i (x+y) V :=
  folded_add (root_neg_a i) x y V

lemma Z_T {r : D} (hr : radRt r) (z x : K) (V : M K) :
    Z z (T r x V) = T r x (Z z V) := by
  have hn : ¬root (-θ+r) := by
    intro hh
    have he := neg_theta.sum hr hh
    exact root_ne_zero hr.1 ((add_left_cancel (he.trans (add_zero _).symm)))
  exact T_commute neg_theta.1 hr.1 (neg_theta.not_opp hr) hn z x V

lemma Z_fold {r : D} (hr : radRt r) (z x : K) (V : M K) :
    Z z (folded r x V) = folded r x (Z z V) := by
  unfold folded
  split
  · exact Z_T hr _ _ _
  · rw [Z_T hr.flip, Z_T hr]

lemma Z_U (i : Fin 14) (z x : K) (V : M K) :
    Z z (U i x V) = U i x (Z z V) := Z_fold (neg_a i) z x V

lemma Z_act {w : W K} (hw : rad w) (z : K) (V : M K) :
    Z z (act w V) = act w (Z z V) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    rw [act_cons,act_cons,Z_fold (show radRt p.1 from hp),ih hw]

lemma folded_pick {s : D} {i : Fin 14} (hs : root s) (hi : pick s i)
    (x : K) (V : M K) : folded s x V = U i x V := by
  rcases hi with hi|hi
  · rw [hi]; rfl
  · rw [← folded_flip hs,hi]; rfl

def commTerm (r s : D) (x y : K) : K := if r+s = -θ then x*y else 0
def halfTerm (r s : D) (x y : K) : K :=
  commTerm r s x y + if flip s = s then 0 else commTerm r (flip s) x y
def commFold (r s : D) (x y : K) : K :=
  halfTerm r s x y + if flip r = r then 0 else halfTerm (flip r) s x y

omit [CharP K 2] in
lemma commTerm_flip (r s : D) (x y : K) :
    commTerm (flip r) (flip s) x y = commTerm r s x y := by
  have he : flip r + flip s = flip (r+s) := by funext i;fin_cases i <;> rfl
  have hθ : flip (-θ) = -θ := by decide +kernel
  have hh : flip (r+s) = -θ ↔ r+s = -θ :=
    (congrArg (fun t => flip (r+s) = t) hθ).symm.to_iff.trans
      (Function.LeftInverse.injective pFlipInv).eq_iff
  simp only [commTerm,he,hh]

omit [CharP K 2] in
lemma halfTerm_flip (r s : D) (x y : K) :
    halfTerm (flip r) s x y = halfTerm r s x y := by
  have h : commTerm (flip r) s x y = commTerm r (flip s) x y := by
    simpa only [pFlipInv] using commTerm_flip r (flip s) x y
  rw [halfTerm,halfTerm,h,commTerm_flip]
  split
  · rename_i e
    rw [e]
  · rw [add_comm]

lemma commFold_eq (r s : D) (x y : K) :
    commFold r s x y =
    if flip r = r ∧ flip s = s ∧ r+s = -θ then x*y else 0 := by
  rw [commFold,halfTerm_flip]
  by_cases hr : flip r = r
  · have ht : commTerm r (flip s) x y = commTerm r s x y := by
      simpa only [hr] using commTerm_flip r s x y
    by_cases hs : flip s = s
    · simp [hr,hs,halfTerm,commTerm]
    · simp [hr,hs,halfTerm,ht,CharTwo.add_self_eq_zero]
  · simp [hr,CharTwo.add_self_eq_zero]

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


def opp : Fin 14 → Fin 14 := ![13,12,11,10,9,8,7,6,5,4,3,2,1,0]

lemma pick_opp (s : D) (i : Fin 14) :
    pick s (opp i) ↔ s = a i-θ ∨ flip s = a i-θ := by
  have he : ∀ i : Fin 14, -a (opp i) = a i-θ ∨ -a (opp i) = flip (a i-θ) := by
    decide +kernel
  rcases he i with he|he
  · simp only [pick,he]
  · have hinj := Function.LeftInverse.injective pFlipInv
    have ht : (s = flip (a i-θ)) ↔ flip s = a i-θ := by
      rw [← hinj.eq_iff (a := s),pFlipInv]
    rw [pick,he,ht,hinj.eq_iff,or_comm]

variable {K : Type} [Field K]

lemma cf_θ_step {s : D} (hs : radRt s) (x : K) (V : M K) :
    cf θ (T s x V) = cf θ V := by
  have hd := hs.2
  have hθ : θ 1 = 2 := rfl
  have hn : θ ≠ s := fun h => by rw [← h,hθ] at hd;omega
  have hh : ¬root (θ-s) := by
    intro h
    have he := (root_bound h 1).2
    rw [Pi.sub_apply] at he
    omega
  rw [cf_step_other hs.1 root_theta hn,cf_nonroot _ hh,mul_zero,add_zero]

lemma cf_a_step {s : D} (hs : radRt s) (i : Fin 14) (x : K) (V : M K) :
    cf (a i) (T s x V) = cf (a i) V + (if s = a i-θ then x else 0)*cf θ V := by
  have hd := hs.2
  have hn : a i ≠ s := fun h => by rw [← h,grade_a] at hd;omega
  rw [cf_step_other hs.1 (root_a i) hn]
  split
  · rename_i h
    rw [h,sub_sub_cancel]
  · rename_i h
    have hh : ¬root (a i-s) := by
      intro hr
      have hne : a i-s ≠ θ := fun e => h (by rw [← e,sub_sub_cancel])
      have he := b_le_one hr root_theta hne
      rw [b_theta,Pi.sub_apply,grade_a] at he
      omega
    rw [cf_nonroot _ hh,mul_zero,zero_mul]

lemma cf_a_fold {s : D} (hs : radRt s) (i : Fin 14) (x : K) (V : M K) :
    cf (a i) (folded s x V) = cf (a i) V + (if pick s (opp i) then x else 0)*cf θ V := by
  simp only [pick_opp,folded]
  split
  · rename_i he
    rw [cf_a_step hs]
    simp only [he,or_self]
  · rename_i he
    rw [cf_a_step hs.flip,cf_θ_step hs,cf_a_step hs]
    by_cases hi : s = a i-θ
    · have hn : flip s ≠ a i-θ := fun h => he (h.trans hi.symm)
      rw [ite_eq_left (Or.inl hi : s = a i-θ ∨ flip s = a i-θ),ite_eq_left hi,
        ite_eq_right hn,zero_mul,add_zero]
    · simp [hi]

lemma cf_θ_act {w : W K} (hw : rad w) (V : M K) :
    cf θ (act w V) = cf θ V := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    have hs : radRt p.1 := hp
    rw [act_cons,folded]
    split
    · rw [cf_θ_step hs,ih hw]
    · rw [cf_θ_step hs.flip,cf_θ_step hs,ih hw]

lemma cf_a_act {w : W K} (hw : rad w) (i : Fin 14) (V : M K) :
    cf (a i) (act w V) = cf (a i) V + wt w (opp i)*cf θ V := by
  induction w with
  | nil => rw [act_nil,wt_nil,Pi.zero_apply,zero_mul,add_zero]
  | cons p w ih =>
    rcases p with ⟨s,x⟩
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    rw [act_cons,cf_a_fold (show radRt s from hp),cf_θ_act hw,ih hw,wt_cons]
    ring

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K]

lemma sum14 (f : Fin 14 → K) : (∑ i, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  simp [Fin.sum_univ_succ,add_assoc]

lemma L_add (r : K) (f g : Fin 14 → K) :
    L r (f + g) = L r f + L r g := by
  funext i
  fin_cases i <;> simp [L,mul_add] <;> ring

lemma L_zero (r : K) : L r 0 = 0 := by
  funext i
  fin_cases i <;> simp [L]

lemma Q_zero (r : K) : Q r 0 = 0 := by simp [Q]

lemma Q_add [CharP K 2] (r : K) (f g : Fin 14 → K) :
    Q r (f + g) = Q r f + Q r g + ∑ i, L r f i * g (opp i) := by
  rw [sum14]
  change Q r (f+g) = Q r f + Q r g +
    (r*f 8*g 13 + (f 0+r*f 10)*g 12 + f 1*g 11 + (f 2+r*f 12)*g 10 + f 2*g 9 + (f 3+r*f 13)*g 8 + (f 3+f 4)*g 7 + f 5*g 6 + f 6*g 5 + f 7*g 4 + (f 7+f 8)*g 3 + (f 9+f 10)*g 2 + f 11*g 1 + f 12*g 0)
  simp only [Q,Pi.add_apply]
  linear_combination (f 6*g 6+r*f 11*g 11)*(CharTwo.two_eq_zero (R := K))

def lump (i : Fin 14) (x : K) : Fin 14 → K := fun j => if i=j then x else 0

lemma wt_head {s : D} {i : Fin 14} (hi : pick s i) (x : K) (w : W K) :
    wt ((s,x)::w) = lump i x + wt w := by
  funext j
  have hh : pick s j ↔ i=j := by
    constructor
    · intro h
      rcases hi with hi|hi
      · rw [hi] at h
        exact (pick_a j i).mp h
      · have e : pick (flip s) j := by rw [pick,pFlipInv,or_comm];exact h
        rw [hi] at e
        exact (pick_a j i).mp e
    · rintro rfl
      exact hi
  simp only [wt_cons,lump,Pi.add_apply,hh]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

variable {K : Type} [Field K]

lemma coeff_down_stay (s t : D)
    (h : root s ∧ root t ∧ t ≠ s ∧ ¬root (t-s)) (x : K) (V : M K) :
    cf t (T s x V) = cf t V := by
  rw [cf_step_other h.1 h.2.1 h.2.2.1,cf_nonroot _ h.2.2.2,mul_zero,add_zero]

lemma coeff_down_hit (s t u : D)
    (h : root s ∧ root t ∧ t ≠ s ∧ t-s=u) (x : K) (V : M K) :
    cf t (T s x V) = cf t V + x*cf u V := by
  rw [cf_step_other h.1 h.2.1 h.2.2.1,h.2.2.2]

def deltaΨ (r x : K) (V : M K) : Fin 14 → K :=
  ![x * cf (a 1) V,
    x * cf (a 2) V,
    x * (cf (a 3) V+cf (a 4) V),
    x * (cf (a 5) V+cf (a 6) V),
    x * cf (a 6) V,
    x * cf (a 7) V,
    x * cf (a 8) V+x^2*cf θ V,
    x*(cf (a 9) V+cf (a 10) V),
    r*x*cf (a 0) V+x*cf (a 10) V,
    x*cf (a 11) V,
    r*x*cf (a 1) V+x*cf (a 11) V,
    x*cf (a 12) V+r*x^2*cf θ V,
    r*x*cf (a 3) V+x*cf (a 13) V,
    r*x*cf (a 5) V+x*cf θ V]

variable [CharP K 2]

omit [CharP K 2] in
private lemma delta0 (r x : K) (V : M K)  :
    Ψ r (U 0 x V) = Ψ r V + deltaΨ r x V 0 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 0) = -a 0 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 0) (e 1) (by decide +kernel),
    coeff_down_hit (-a 0) (e 0) (a 1) (by decide +kernel),
    coeff_down_stay (-a 0) (e 2) (by decide +kernel),
    coeff_down_stay (-a 0) (e 3) (by decide +kernel),
    coeff_down_stay (-a 0) (-ρ) (by decide +kernel),
    show deltaΨ r x V 0 = x * cf (a 1) V from rfl]
  ring

omit [CharP K 2] in
private lemma delta1 (r x : K) (V : M K)  :
    Ψ r (U 1 x V) = Ψ r V + deltaΨ r x V 1 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 1) = -a 1 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 1) (e 1) (by decide +kernel),
    coeff_down_stay (-a 1) (e 0) (by decide +kernel),
    coeff_down_hit (-a 1) (e 2) (a 2) (by decide +kernel),
    coeff_down_stay (-a 1) (e 3) (by decide +kernel),
    coeff_down_stay (-a 1) (-ρ) (by decide +kernel),
    show deltaΨ r x V 1 = x * cf (a 2) V from rfl]
  ring

omit [CharP K 2] in
private lemma delta2 (r x : K) (V : M K)  :
    Ψ r (U 2 x V) = Ψ r V + deltaΨ r x V 2 := by
  rw [U,
    folded,
    ite_eq_right (show flip (-a 2) ≠ -a 2 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (flip (-a 2)) (e 1) (by decide +kernel),
    coeff_down_stay (flip (-a 2)) (e 0) (by decide +kernel),
    coeff_down_hit (flip (-a 2)) (e 2) (a 3) (by decide +kernel),
    coeff_down_stay (flip (-a 2)) (e 3) (by decide +kernel),
    coeff_down_stay (flip (-a 2)) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 2) (e 1) (by decide +kernel),
    coeff_down_stay (-a 2) (e 0) (by decide +kernel),
    coeff_down_stay (-a 2) (e 2) (by decide +kernel),
    coeff_down_hit (-a 2) (e 3) (a 4) (by decide +kernel),
    coeff_down_stay (-a 2) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 2) (a 3) (by decide +kernel),
    show deltaΨ r x V 2 = x * (cf (a 3) V+cf (a 4) V) from rfl]
  ring

omit [CharP K 2] in
private lemma delta3 (r x : K) (V : M K)  :
    Ψ r (U 3 x V) = Ψ r V + deltaΨ r x V 3 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 3) = -a 3 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 3) (e 1) (by decide +kernel),
    coeff_down_hit (-a 3) (e 0) (a 5) (by decide +kernel),
    coeff_down_stay (-a 3) (e 2) (by decide +kernel),
    coeff_down_hit (-a 3) (e 3) (a 6) (by decide +kernel),
    coeff_down_stay (-a 3) (-ρ) (by decide +kernel),
    show deltaΨ r x V 3 = x * (cf (a 5) V+cf (a 6) V) from rfl]
  ring

omit [CharP K 2] in
private lemma delta4 (r x : K) (V : M K) (hv : Mirror V V) :
    Ψ r (U 4 x V) = Ψ r V + deltaΨ r x V 4 := by
  rw [U,
    folded,
    ite_eq_right (show flip (-a 4) ≠ -a 4 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (flip (-a 4)) (e 1) (by decide +kernel),
    coeff_down_stay (flip (-a 4)) (e 0) (by decide +kernel),
    coeff_down_hit (flip (-a 4)) (e 2) (flip (a 6)) (by decide +kernel),
    coeff_down_stay (flip (-a 4)) (e 3) (by decide +kernel),
    coeff_down_stay (flip (-a 4)) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 4) (e 1) (by decide +kernel),
    coeff_down_stay (-a 4) (e 0) (by decide +kernel),
    coeff_down_stay (-a 4) (e 2) (by decide +kernel),
    coeff_down_stay (-a 4) (e 3) (by decide +kernel),
    coeff_down_stay (-a 4) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 4) (flip (a 6)) (by decide +kernel),
    hv.2.2.2.2.2.2 (a 6),
    show deltaΨ r x V 4 = x * cf (a 6) V from rfl]
  ring

omit [CharP K 2] in
private lemma delta5 (r x : K) (V : M K)  :
    Ψ r (U 5 x V) = Ψ r V + deltaΨ r x V 5 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 5) = -a 5 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 5) (e 1) (by decide +kernel),
    coeff_down_stay (-a 5) (e 0) (by decide +kernel),
    coeff_down_stay (-a 5) (e 2) (by decide +kernel),
    coeff_down_hit (-a 5) (e 3) (a 7) (by decide +kernel),
    coeff_down_stay (-a 5) (-ρ) (by decide +kernel),
    show deltaΨ r x V 5 = x * cf (a 7) V from rfl]
  ring

private lemma delta6 (r x : K) (V : M K) (hv : Mirror V V) :
    Ψ r (U 6 x V) = Ψ r V + deltaΨ r x V 6 := by
  rw [U,
    folded,
    ite_eq_right (show flip (-a 6) ≠ -a 6 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (flip (-a 6)) (e 1) (by decide +kernel),
    coeff_down_hit (flip (-a 6)) (e 0) (flip (a 7)) (by decide +kernel),
    coeff_down_stay (flip (-a 6)) (e 2) (by decide +kernel),
    coeff_down_hit (flip (-a 6)) (e 3) (a 8) (by decide +kernel),
    coeff_down_stay (flip (-a 6)) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 6) (e 1) (by decide +kernel),
    coeff_down_hit (-a 6) (e 0) (a 7) (by decide +kernel),
    coeff_down_stay (-a 6) (e 2) (by decide +kernel),
    coeff_down_stay (-a 6) (e 3) (by decide +kernel),
    coeff_down_stay (-a 6) (-ρ) (by decide +kernel),
    coeff_down_hit (-a 6) (flip (a 7)) θ (by decide +kernel),
    coeff_down_stay (-a 6) (a 8) (by decide +kernel),
    hv.2.2.2.2.2.2 (a 7),
    show deltaΨ r x V 6 = x * cf (a 8) V+x^2*cf θ V from rfl]
  linear_combination x*cf (a 7) V*(CharTwo.two_eq_zero (R := K))

omit [CharP K 2] in
private lemma delta7 (r x : K) (V : M K)  :
    Ψ r (U 7 x V) = Ψ r V + deltaΨ r x V 7 := by
  rw [U,
    folded,
    ite_eq_right (show flip (-a 7) ≠ -a 7 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (flip (-a 7)) (e 1) (by decide +kernel),
    coeff_down_stay (flip (-a 7)) (e 0) (by decide +kernel),
    coeff_down_stay (flip (-a 7)) (e 2) (by decide +kernel),
    coeff_down_hit (flip (-a 7)) (e 3) (a 10) (by decide +kernel),
    coeff_down_stay (flip (-a 7)) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 7) (e 1) (by decide +kernel),
    coeff_down_stay (-a 7) (e 0) (by decide +kernel),
    coeff_down_hit (-a 7) (e 2) (a 9) (by decide +kernel),
    coeff_down_stay (-a 7) (e 3) (by decide +kernel),
    coeff_down_stay (-a 7) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 7) (a 10) (by decide +kernel),
    show deltaΨ r x V 7 = x*(cf (a 9) V+cf (a 10) V) from rfl]
  ring

omit [CharP K 2] in
private lemma delta8 (r x : K) (V : M K)  :
    Ψ r (U 8 x V) = Ψ r V + deltaΨ r x V 8 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 8) = -a 8 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 8) (e 1) (by decide +kernel),
    coeff_down_hit (-a 8) (e 0) (a 10) (by decide +kernel),
    coeff_down_stay (-a 8) (e 2) (by decide +kernel),
    coeff_down_stay (-a 8) (e 3) (by decide +kernel),
    coeff_down_hit (-a 8) (-ρ) (a 0) (by decide +kernel),
    show deltaΨ r x V 8 = r*x*cf (a 0) V+x*cf (a 10) V from rfl]
  ring

omit [CharP K 2] in
private lemma delta9 (r x : K) (V : M K) (hv : Mirror V V) :
    Ψ r (U 9 x V) = Ψ r V + deltaΨ r x V 9 := by
  rw [U,
    folded,
    ite_eq_right (show flip (-a 9) ≠ -a 9 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (flip (-a 9)) (e 1) (by decide +kernel),
    coeff_down_stay (flip (-a 9)) (e 0) (by decide +kernel),
    coeff_down_stay (flip (-a 9)) (e 2) (by decide +kernel),
    coeff_down_hit (flip (-a 9)) (e 3) (flip (a 11)) (by decide +kernel),
    coeff_down_stay (flip (-a 9)) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 9) (e 1) (by decide +kernel),
    coeff_down_stay (-a 9) (e 0) (by decide +kernel),
    coeff_down_stay (-a 9) (e 2) (by decide +kernel),
    coeff_down_stay (-a 9) (e 3) (by decide +kernel),
    coeff_down_stay (-a 9) (-ρ) (by decide +kernel),
    coeff_down_stay (-a 9) (flip (a 11)) (by decide +kernel),
    hv.2.2.2.2.2.2 (a 11),
    show deltaΨ r x V 9 = x*cf (a 11) V from rfl]
  ring

omit [CharP K 2] in
private lemma delta10 (r x : K) (V : M K)  :
    Ψ r (U 10 x V) = Ψ r V + deltaΨ r x V 10 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 10) = -a 10 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 10) (e 1) (by decide +kernel),
    coeff_down_stay (-a 10) (e 0) (by decide +kernel),
    coeff_down_hit (-a 10) (e 2) (a 11) (by decide +kernel),
    coeff_down_stay (-a 10) (e 3) (by decide +kernel),
    coeff_down_hit (-a 10) (-ρ) (a 1) (by decide +kernel),
    show deltaΨ r x V 10 = r*x*cf (a 1) V+x*cf (a 11) V from rfl]
  ring

private lemma delta11 (r x : K) (V : M K) (hv : Mirror V V) :
    Ψ r (U 11 x V) = Ψ r V + deltaΨ r x V 11 := by
  rw [U,
    folded,
    ite_eq_right (show flip (-a 11) ≠ -a 11 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (flip (-a 11)) (e 1) (by decide +kernel),
    coeff_down_stay (flip (-a 11)) (e 0) (by decide +kernel),
    coeff_down_hit (flip (-a 11)) (e 2) (a 12) (by decide +kernel),
    coeff_down_stay (flip (-a 11)) (e 3) (by decide +kernel),
    coeff_down_hit (flip (-a 11)) (-ρ) (flip (a 2)) (by decide +kernel),
    coeff_down_stay (-a 11) (e 1) (by decide +kernel),
    coeff_down_stay (-a 11) (e 0) (by decide +kernel),
    coeff_down_stay (-a 11) (e 2) (by decide +kernel),
    coeff_down_stay (-a 11) (e 3) (by decide +kernel),
    coeff_down_hit (-a 11) (-ρ) (a 2) (by decide +kernel),
    coeff_down_stay (-a 11) (a 12) (by decide +kernel),
    coeff_down_hit (-a 11) (flip (a 2)) θ (by decide +kernel),
    hv.2.2.2.2.2.2 (a 2),
    show deltaΨ r x V 11 = x*cf (a 12) V+r*x^2*cf θ V from rfl]
  linear_combination r*x*cf (a 2) V*(CharTwo.two_eq_zero (R := K))

omit [CharP K 2] in
private lemma delta12 (r x : K) (V : M K)  :
    Ψ r (U 12 x V) = Ψ r V + deltaΨ r x V 12 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 12) = -a 12 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_stay (-a 12) (e 1) (by decide +kernel),
    coeff_down_hit (-a 12) (e 0) (a 13) (by decide +kernel),
    coeff_down_stay (-a 12) (e 2) (by decide +kernel),
    coeff_down_stay (-a 12) (e 3) (by decide +kernel),
    coeff_down_hit (-a 12) (-ρ) (a 3) (by decide +kernel),
    show deltaΨ r x V 12 = r*x*cf (a 3) V+x*cf (a 13) V from rfl]
  ring

omit [CharP K 2] in
private lemma delta13 (r x : K) (V : M K)  :
    Ψ r (U 13 x V) = Ψ r V + deltaΨ r x V 13 := by
  rw [U,
    folded,
    ite_eq_left (show flip (-a 13) = -a 13 by decide +kernel),
    Ψ,
    Ψ,
    coeff_down_hit (-a 13) (e 1) θ (by decide +kernel),
    coeff_down_stay (-a 13) (e 0) (by decide +kernel),
    coeff_down_stay (-a 13) (e 2) (by decide +kernel),
    coeff_down_stay (-a 13) (e 3) (by decide +kernel),
    coeff_down_hit (-a 13) (-ρ) (a 5) (by decide +kernel),
    show deltaΨ r x V 13 = r*x*cf (a 5) V+x*cf θ V from rfl]
  ring

lemma delta_U (r : K) (i : Fin 14) (x : K) (V : M K) (hv : Mirror V V) :
    Ψ r (U i x V) = Ψ r V + deltaΨ r x V i := by
  fin_cases i
  · exact delta0 r x V
  · exact delta1 r x V
  · exact delta2 r x V
  · exact delta3 r x V
  · exact delta4 r x V hv
  · exact delta5 r x V
  · exact delta6 r x V hv
  · exact delta7 r x V
  · exact delta8 r x V
  · exact delta9 r x V hv
  · exact delta10 r x V
  · exact delta11 r x V hv
  · exact delta12 r x V
  · exact delta13 r x V

omit [CharP K 2] in
lemma delta_Z (r x : K) (V : M K) :
    Ψ r (Z x V) = Ψ r V := by
  unfold Z
  rw [Ψ,Ψ,coeff_down_stay (-θ) (e 1) (by decide +kernel),
    coeff_down_stay (-θ) (e 0) (by decide +kernel),
    coeff_down_stay (-θ) (e 2) (by decide +kernel),
    coeff_down_stay (-θ) (e 3) (by decide +kernel),
    coeff_down_stay (-θ) (-ρ) (by decide +kernel)]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D}

omit [CharP K 2] in
lemma cf_neg_action (hr : root r) (hs : root s) (hn : s ≠ -r) (x : K) (V : M K) :
    cf (-s) (T r x V) = cf (-s) V + x * cf (-(r+s)) V := by
  have hm : -s ≠ r := fun he => hn (by rw [← he, neg_neg])
  have h := (root_neg_iff _).mpr hs
  rw [T_apply, map_add, map_add, map_smul, map_smul, cf_br_E _ _ h hr, cf_E _ _ h,
    ite_eq_right hm, ite_eq_right hm, add_zero, smul_zero, add_zero,
    show -s-r = -(r+s) by abel, smul_eq_mul]

omit [CharP K 2] in
lemma on_root (hr : root r) (hs : root s) (hn : s ≠ -r) (x : K) :
    T r x (E s) = E s + x • E (r+s) := by
  rw [T_apply,br_EE _ _ hr hs,ite_eq_right hn,cf_E _ _ ((root_neg_iff _).mpr hr),
    ite_eq_right (Ne.symm hn), mul_zero, zero_smul, add_zero]

lemma br_double (hr : root r) (hs : root s) (ht : root (r+s)) (V : M K) :
    br (E s) (br (E (r+s)) V) = cf (-(r+s)) V • E s + cf (-s) V • E (r+s) := by
  have hm : -(r+s) ≠ -r := by
    intro h
    exact root_ne_zero hs (add_left_cancel (a:=r) (by rw [add_zero]; exact neg_injective h))
  have he : br (E (r+s) : M K) (E (-r)) = E s := by
    rw [br_EE _ _ ht ((root_neg_iff _).mpr hr), ite_eq_right (Ne.symm hm),
      show r+s + -r = s by abel]
  have h := br_extremal (r+s) ht (E (-r)) V
  rw [he, cf_E _ _ ((root_neg_iff _).mpr ht), ite_eq_right hm, zero_smul, zero_add,
    cf_br_E _ _ ((root_neg_iff _).mpr ht) ((root_neg_iff _).mpr hr), ite_eq_right hm, add_zero,
    show -(r+s) - -r = -s by abel] at h
  exact h

omit [CharP K 2] in
lemma pair_comp (hr : root r) (hs : root s) (ht : root (r+s)) (x : K) (V : M K) :
    br (E s) (T (r+s) x V) =
      br (E s) V + x • br (E s) (br (E (r+s)) V) ∧
    cf (-s) (T (r+s) x V) = cf (-s) V := by
  have hb : b s (r+s) = 1 := by rw [add_comm r s]; exact one_pair hs hr (by rwa [add_comm])
  have hne := two_opposed hs hb
  have hn : ¬root (s+(r+s)) := by rw [root_add_iff hs ht, hb]; decide
  constructor
  · rw [T_apply, map_add, map_add, map_smul, map_smul, br_EE _ _ hs ht, ite_eq_right hne,
      E_nonroot _ hn, smul_zero, add_zero]
  · have hh : s ≠ -(r+s) := fun h => hne (by simpa only [neg_neg] using (congrArg Neg.neg h).symm)
    rw [cf_neg_action ht hs hh, add_comm (r+s) s,
      cf_nonroot _ (mt (root_neg_iff _).mp hn), mul_zero, add_zero]

set_option maxHeartbeats 1000000 in
lemma T_pair (hr : root r) (hs : root s) (ht : root (r+s)) (x y : K) (v : M K) :
    T r x (T s y v) = T s y (T (r+s) (x*y) (T r x v)) := by
  have hn : s ≠ -r := fun h => root_ne_zero ht (by rw [h, add_neg_cancel])
  have h := cf_neg_action hr hs hn x (T r x v)
  have hv : T r x (T r x v) = v := orbit_inv br_sq br_kill [(r,x)] (by simpa using hr) v
  rw [hv] at h
  obtain ⟨h1, h2⟩ := pair_comp hr hs ht (x*y) (T r x v)
  rw [T_apply s, T_apply s, map_add, map_add, map_smul, map_smul,
    T_preserves hr, on_root hr hs hn, h, h1, h2, br_double hr hs ht,
    T_apply (r+s), map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  module

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K] [CharP K 2]

lemma T_swap {r s : D} (hr : radRt r) (hs : radRt s) (x y : K) (V : M K) :
    T r x (T s y V) = Z (commTerm r s x y) (T s y (T r x V)) := by
  unfold commTerm
  split
  · rename_i he
    have ht : root (r+s) := he.symm ▸ neg_theta.1
    rw [T_pair hr.1 hs.1 ht,he,Z_T hs]
    rfl
  · rename_i he
    rw [Z_zero]
    exact T_commute hr.1 hs.1 (hr.not_opp hs) (mt (hr.sum hs) he) x y V

lemma T_fold_swap {r s : D} (hr : radRt r) (hs : radRt s) (x y : K) (V : M K) :
    T r x (folded s y V) = Z (halfTerm r s x y) (folded s y (T r x V)) := by
  unfold halfTerm folded
  split
  · rw [add_zero,T_swap hr hs]
  · rw [T_swap hr hs.flip,T_swap hr hs,← Z_T hs.flip,Z_add,add_comm]

lemma fold_swap {r s : D} (hr : radRt r) (hs : radRt s) (x y : K) (V : M K) :
    folded r x (folded s y V) = Z (commFold r s x y) (folded s y (folded r x V)) := by
  have hh (V : M K) : folded r x V = if flip r = r then T r x V else T (flip r) x (T r x V) := rfl
  rw [commFold,hh,hh]
  split
  · rw [add_zero,T_fold_swap hr hs]
  · rw [T_fold_swap hr hs,← Z_T hr.flip,T_fold_swap hr.flip hs,Z_add]

def contact (i j : Fin 14) : Prop :=
  flip (-a i) = -a i ∧ flip (-a j) = -a j ∧ -a i + -a j = -θ

instance (i j : Fin 14) : Decidable (contact i j) :=
  inferInstanceAs (Decidable (flip (-a i) = -a i ∧ flip (-a j) = -a j ∧ -a i + -a j = -θ))

lemma U_comm {i j : Fin 14} (h : ¬contact i j) (x y : K) (V : M K) :
    U i x (U j y V) = U j y (U i x V) := by
  unfold contact at h
  rw [U,U,fold_swap (neg_a i) (neg_a j),commFold_eq,ite_eq_right h,Z_zero]
  rfl

lemma U_cross {i j : Fin 14} (h : contact i j) (x y : K) (V : M K) :
    U i x (U j y V) = Z (x*y) (U j y (U i x V)) := by
  unfold contact at h
  rw [U,U,fold_swap (neg_a i) (neg_a j),commFold_eq,ite_eq_left h]
  rfl

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K]

lemma P_apply (r x y u z : K) (X : M K) :
    act (P r x y u z) X =
    U 0 (r*x) (U 9 x (U 10 x (U 3 (r*y) (U 4 (r*y) (U 13 y (U 8 u (Z z X))))))) := by
  simp only [P,H,N,List.cons_append,List.nil_append,act_cons,act_nil,folded_Z,U]

lemma P_zero (r : K) (X : M K) : act (P r 0 0 0 0) X = X := by
  simp only [P_apply,mul_zero,U_zero,Z_zero]

lemma C_eq (r x z : K) : C r x z = act (P r x 0 0 z) := by
  apply LinearMap.ext
  intro X
  rw [P_apply]
  simp only [mul_zero,folded_zero,C,H,List.cons_append,List.nil_append,act_cons,act_nil,folded_Z,U]

variable [CharP K 2]

set_option maxHeartbeats 2000000 in
lemma P_add (r x y u z x' y' u' z' : K) (X : M K) :
    act (P r x y u z) (act (P r x' y' u' z') X) =
    act (P r (x+x') (y+y') (u+u') (z+z')) X := by
  simp only [P_apply]
  rw [Z_U 0,
      U_comm (i := 8) (j := 0) (by decide +kernel),
      U_cross (i := 13) (j := 0) (by decide +kernel),
      Z_U 0,
      Z_U 13,
      Z_U 8,
      Z_add,
      U_comm (i := 4) (j := 0) (by decide +kernel),
      U_comm (i := 3) (j := 0) (by decide +kernel),
      U_comm (i := 10) (j := 0) (by decide +kernel),
      U_comm (i := 9) (j := 0) (by decide +kernel),
      U_add 0]
  rw [Z_U 9,
      U_comm (i := 8) (j := 9) (by decide +kernel),
      U_comm (i := 13) (j := 9) (by decide +kernel),
      U_comm (i := 4) (j := 9) (by decide +kernel),
      U_comm (i := 3) (j := 9) (by decide +kernel),
      U_comm (i := 10) (j := 9) (by decide +kernel),
      U_add 9]
  rw [Z_U 10,
      U_comm (i := 8) (j := 10) (by decide +kernel),
      U_comm (i := 13) (j := 10) (by decide +kernel),
      U_comm (i := 4) (j := 10) (by decide +kernel),
      U_cross (i := 3) (j := 10) (by decide +kernel),
      Z_U 10,
      Z_U 3,
      Z_U 4,
      Z_U 13,
      Z_U 8,
      Z_add,
      U_add 10]
  rw [Z_U 3,
      U_comm (i := 8) (j := 3) (by decide +kernel),
      U_comm (i := 13) (j := 3) (by decide +kernel),
      U_comm (i := 4) (j := 3) (by decide +kernel),
      U_add 3]
  rw [Z_U 4,
      U_comm (i := 8) (j := 4) (by decide +kernel),
      U_comm (i := 13) (j := 4) (by decide +kernel),
      U_add 4]
  rw [Z_U 13,
      U_comm (i := 8) (j := 13) (by decide +kernel),
      U_add 13]
  rw [Z_U 8,
      U_add 8]
  rw [Z_add,show r*y*x' + (y*(r*x') + z) + z' = z + z' by
    linear_combination r*y*x'*(CharTwo.two_eq_zero (R := K)),mul_add r,mul_add r]

lemma C_add (r x z x' z' : K) (X : M K) :
    C r x z (C r x' z' X) = C r (x+x') (z+z') X := by
  rw [C_eq,C_eq,C_eq,P_add,zero_add]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

variable {K : Type} [Field K]

structure ValidChi (χ : D → K) : Prop where
  one : χ 0 = 1
  add : ∀ x y : D, χ (x+y) = χ x * χ y
  symm : ∀ x, χ (flip x) = χ x

def scale (χ : D → K) : M K →ₗ[K] M K where
  toFun := fun X => (X.1, fun r => χ r.1 * X.2 r)
  map_add' := by intros; simp [mul_add, Pi.add_def]
  map_smul' := by
    intro z X
    refine Prod.ext rfl (funext fun r => ?_)
    change χ r.1 * (z * X.2 r) = z * (χ r.1 * X.2 r)
    ring

def negWord (w : W K) : Prop := ∀ p ∈ w, root p.1 ∧ p.1 ≤ 0
def away (i : Fin 6) (w : W K) : Prop :=
  ∀ p ∈ w, root p.1 ∧ p.1 ≤ 0 ∧ p.1 ≠ -e i ∧ p.1 ≠ -flip (e i)

def weyl (r : D) (z : K) : W K := [(r,z),(-r,z⁻¹),(r,z)]
def simple (i : Fin 6) (K : Type) [Field K] : W K := weyl (e i) (1 : K)
def refl (r s : D) : D := s - b r s • r
def reflect (r s : D) : D := if flip r = r then refl r s else refl (flip r) (refl r s)
def power (r s : D) : ℤ := if flip r = r then b r s else b r s + b (flip r) s

lemma ValidChi.nz {χ : D → K} (h : ValidChi χ) (r : D) : χ r ≠ 0 := by
  intro hz
  have he := h.add r (-r)
  rw [add_neg_cancel,h.one,hz,zero_mul] at he
  exact one_ne_zero he

lemma ValidChi.neg {χ : D → K} (h : ValidChi χ) (r : D) : χ (-r) = (χ r)⁻¹ := by
  apply mul_right_cancel₀ (h.nz r)
  rw [inv_mul_cancel₀ (h.nz r),← h.add,neg_add_cancel,h.one]

lemma scale_H (χ : D → K) (r : D) : scale χ (QME.H r) = QME.H r := by
  refine Prod.ext rfl ?_
  funext s
  exact mul_zero _

lemma scale_E (χ : D → K) (r : D) : scale χ (E r) = χ r • E r := by
  apply Prod.ext
  · simp [scale,E]
  funext s
  change χ s.1 * (if s.1 = r then (1 : K) else 0) = χ r * (if s.1 = r then 1 else 0)
  split
  · rename_i h; rw [h]
  · simp

lemma cf_scale (χ : D → K) (r : D) (x : M K) :
    cf r (scale χ x) = χ r * cf r x := by
  by_cases hr : root r
  · rw [cf_apply _ hr,cf_apply _ hr]; rfl
  · rw [cf_nonroot _ hr,cf_nonroot _ hr,mul_zero]

end Residual
end

namespace Residual
open RankOne QME

lemma wi_flip_pair (r s : D) : b (flip r) (flip s) = b r s := by
  simp [b, QME.C, QME.flip, Fin.sum_univ_six]
  ring

lemma wi_flip_ht (r : D) : ht (flip r) = ht r := by
  simp [ht,QME.flip,Fin.sum_univ_six]
  ring

lemma wi_ht_smul (n : ℤ) (r : D) : ht (n • r) = n * ht r := by
  simp [ht,Pi.smul_apply,Finset.mul_sum]

lemma wi_flip_smul (n : ℤ) (r : D) : flip (n • r) = n • flip r := by
  funext i
  fin_cases i <;> rfl

lemma wi_ortho {r : D} (hr : root r) (hne : flip r ≠ r) : b r (flip r) = 0 := by
  have hf := (pFlipRoot r).mpr hr
  have hi := pFlipOrth r hr
  have h1 := neg_one_le_b hr hf (fun h => hi.1 (neg_eq_iff_eq_neg.mp h.symm))
  have h2 := b_le_one hr hf (Ne.symm hne)
  have h3 := mt (root_add_iff hr hf).mpr hi.2
  have h4 := mt (root_sub_iff hr hf).mpr
    (ht_zero_nonroot (r:=r-flip r) (by rw [ht_sub,wi_flip_ht,sub_self]))
  omega

lemma wi_refl_root {r s : D} (hr : root r) (hs : root s) : root (refl r s) := by
  unfold root refl
  rw [b_sub_self,b_smul_right,b_smul_left,b_smul_right,b_symm s r,
    show b r r = 2 from hr,show b s s = 2 from hs]
  ring

lemma wi_refl_pair {r : D} (hr : root r) (s : D) : b r (refl r s) = -b r s := by
  rw [refl,b_sub_right,b_smul_right,show b r r = 2 from hr]
  ring

lemma wi_refl_inv {r : D} (hr : root r) (s : D) : refl r (refl r s) = s := by
  change refl r s - b r (refl r s) • r = s
  rw [wi_refl_pair hr,refl,neg_smul]
  abel

lemma wi_refl_comm {r t : D} (h : b r t = 0) (s : D) :
    refl r (refl t s) = refl t (refl r s) := by
  unfold refl
  rw [b_sub_right,b_sub_right,b_smul_right,b_smul_right,h,b_symm t r,h,mul_zero,
    mul_zero,sub_zero,sub_zero]
  abel

lemma wi_refl_neg (r s : D) : refl r (-s) = -refl r s := by
  rw [refl,refl,b_neg_right,neg_smul]
  abel

lemma wi_refl_fl (r s : D) : flip (refl r s) = refl (flip r) (flip s) := by
  rw [refl,refl,pFlipSub,wi_flip_smul,wi_flip_pair]

lemma wi_reflect_inv {r : D} (hr : root r) (s : D) :
    reflect r (reflect r s) = s := by
  unfold reflect
  split
  · exact wi_refl_inv hr s
  · rename_i h
    rw [wi_refl_comm (wi_ortho hr h),wi_refl_inv hr,wi_refl_inv ((pFlipRoot _).mpr hr)]

lemma wi_reflect_root {r s : D} (hr : root r) (hs : root s) : root (reflect r s) := by
  unfold reflect; split
  · exact wi_refl_root hr hs
  · exact wi_refl_root ((pFlipRoot _).mpr hr) (wi_refl_root hr hs)

lemma wi_reflect_fl {r : D} (hr : root r) (s : D) :
    flip (reflect r s) = reflect r (flip s) := by
  unfold reflect
  split
  · rename_i h
    rw [wi_refl_fl,h]
  · rename_i h
    rw [wi_refl_fl,wi_refl_fl,pFlipInv,wi_refl_comm (wi_ortho hr h)]

lemma wi_reflect_neg (r s : D) : reflect r (-s) = -reflect r s := by
  unfold reflect; split <;> simp only [wi_refl_neg]

lemma wi_power_neg (r s : D) : power r (-s) = -power r s := by
  unfold power
  split <;> simp only [b_neg_right]; ring

lemma wi_power_add (r s t : D) : power r (s+t) = power r s + power r t := by
  unfold power
  split <;> simp only [b_add_right]; ring

lemma wi_power_flip (r s : D) : power r (flip s) = power r s := by
  unfold power
  split
  · rename_i h
    have := wi_flip_pair r s
    rwa [h] at this
  · rw [wi_flip_pair,show b r (flip s) = b (flip r) s by
      rw [← wi_flip_pair, pFlipInv]]
    exact add_comm _ _

lemma wi_refl_pair_fix {r t : D} (h : b r t = 0) (s : D) : b r (refl t s) = b r s := by
  rw [refl,b_sub_right,b_smul_right,h,mul_zero,sub_zero]

lemma wi_power_refl {r : D} (hr : root r) (s : D) :
    power r (reflect r s) = -power r s := by
  unfold power reflect
  split
  · exact wi_refl_pair hr s
  · rename_i h
    rw [wi_refl_pair ((pFlipRoot _).mpr hr),wi_refl_pair_fix (wi_ortho hr h),
      wi_refl_pair hr,wi_refl_pair_fix (show b (flip r) r = 0 by rw [b_symm,wi_ortho hr h])]
    ring

end Residual

namespace Residual
open RankOne QME

lemma wi_refl_add (r s t : D) : refl r (s+t) = refl r s + refl r t := by
  unfold refl
  rw [b_add_right,add_smul]
  abel

lemma wi_reflect_add (r s t : D) : reflect r (s+t) = reflect r s + reflect r t := by
  unfold reflect
  split <;> simp only [wi_refl_add]

lemma wi_refl_opp (r s : D) : refl (-r) s = refl r s := by
  rw [refl,refl,b_neg_left,neg_smul,smul_neg,neg_neg]

lemma wi_reflect_opp (r s : D) : reflect (-r) s = reflect r s := by
  simp only [reflect,pFlipNeg,neg_inj,wi_refl_opp]

lemma wi_power_opp (r s : D) : power (-r) s = -power r s := by
  simp only [power,pFlipNeg,neg_inj,b_neg_left]
  split
  · rfl
  · ring

lemma wi_refl_self {r : D} (hr : root r) : refl r r = -r := by
  rw [refl,show b r r = 2 from hr,two_zsmul]
  abel

lemma wi_refl_same {r t : D} (h : b r t = 0) : refl r t = t := by
  rw [refl,h,zero_smul,sub_zero]

lemma wi_reflect_self {r : D} (hr : root r) : reflect r r = -r := by
  unfold reflect
  split
  · exact wi_refl_self hr
  · rename_i h
    rw [wi_refl_self hr,wi_refl_neg,wi_refl_same (show b (flip r) r = 0 by
      rw [b_symm,wi_ortho hr h])]

lemma wi_reflect_ht (i : Fin 6) (s : D) :
    ht (reflect (e i) s) = ht s - power (e i) s := by
  unfold reflect power
  split
  · rw [refl,ht_sub,wi_ht_smul,ht_e,mul_one]
  · rename_i h
    have ho : b (flip (e i)) (e i) = 0 := by rw [b_symm,wi_ortho (root_e i) h]
    rw [refl,ht_sub,wi_ht_smul,wi_flip_ht,ht_e,wi_refl_pair_fix ho,
      refl,ht_sub,wi_ht_smul,ht_e]
    ring

lemma wi_can_lower {s : D} (hs : root s) (hp : 0 ≤ s) :
    ∃ i : Fin 6, 0 < power (e i) s := by
  by_contra! hn
  have hv : b s (s+flip s) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hp i)
    rw [← b_e_left,b_add_right,show b (e i) (flip s) = b (flip (e i)) s by
      rw [← wi_flip_pair,pFlipInv]]
    specialize hn i
    unfold power at hn
    split at hn
    · rename_i h
      rw [h]
      exact add_nonpos hn hn
    · exact hn
  rw [b_add_right,show b s s = 2 from hs] at hv
  by_cases h : flip s = s
  · rw [h,show b s s = 2 from hs] at hv
    omega
  · rw [wi_ortho hs h] at hv
    omega

lemma wi_ht_pos {s : D} (hs : root s) (hp : 0 ≤ s) : 0 < ht s := by
  exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hp i))
    (fun h => ht_zero_nonroot h.symm hs)

lemma wi_ht_neg {s : D} (hs : root s) (hp : s ≤ 0) : ht s < 0 :=
  lt_of_le_of_ne (Finset.sum_nonpos (fun i _ => hp i))
    (fun h => ht_zero_nonroot h hs)

lemma wi_refl_le {s r : D} (hr : root r) (ht : ht r = 1) (hs : root s)
    (hn : s ≤ 0) (h : s ≠ -r) : refl r s ≤ 0 := by
  have hl : -1 ≤ b r s := by rw [b_symm]; exact neg_one_le_b hs hr h
  have hm := wi_ht_neg hs hn
  rcases root_sign (wi_refl_root hr hs) with hneg|hpos
  · exact hneg
  · have hv := wi_ht_pos (wi_refl_root hr hs) hpos
    rw [refl,ht_sub,wi_ht_smul,ht,mul_one] at hv
    omega

lemma wi_reflect_le {s : D} (i : Fin 6) (hs : root s) (hn : s ≤ 0)
    (h : s ≠ -e i) (h' : s ≠ -flip (e i)) : reflect (e i) s ≤ 0 := by
  have hn' := wi_refl_le (root_e i) (ht_e i) hs hn h
  unfold reflect
  split
  · exact hn'
  · rename_i hf
    refine wi_refl_le ((pFlipRoot _).mpr (root_e i)) (by rw [wi_flip_ht,ht_e])
      (wi_refl_root (root_e i) hs) hn' ?_
    intro he
    apply h'
    rw [← wi_refl_inv (root_e i) s,he,wi_refl_neg,wi_refl_same (wi_ortho (root_e i) hf)]

end Residual

noncomputable section
namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D} {z : K}

def wr (r : D) (z : K) : M K →ₗ[K] M K :=
  (T r z).comp ((T (-r) z⁻¹).comp (T r z))

lemma wi_wr_inv (hr : root r) (z : K) (V : M K) : wr r z (wr r z V) = V := by
  simp only [wr,LinearMap.comp_apply,T_add hr,T_add ((root_neg_iff _).mpr hr),
    CharTwo.add_self_eq_zero,T_zero]

omit [CharP K 2] in
lemma wi_opposite (hr : root r) (z : K) :
    T r z (E (-r)) = E (-r) + z • QME.H r + z^2 • E r := by
  have hn := (root_neg_iff _).mpr hr
  rw [T_apply,br_EE _ _ hr hn,ite_eq_left rfl,cf_E _ _ hn,ite_eq_left rfl,mul_one]

lemma wi_turn_H (hr : root r) (z : K) :
    T r z (QME.H r) = QME.H r := by
  rw [T_apply,br_EH _ _ hr,show b r r = 2 from hr,Int.cast_ofNat,
    CharTwo.two_eq_zero,zero_smul,smul_zero,add_zero,cf_H,mul_zero,zero_smul,add_zero]

lemma wi_wr_self (hr : root r) (hz : z ≠ 0) :
    wr r z (E r) = (z⁻¹)^2 • E (-r) := by
  have he : T r z (E r) = E r :=
    turn_stay hr hr (by rw [show b r r = 2 from hr]; decide) z
  have hm := wi_opposite ((root_neg_iff _).mpr hr) z⁻¹
  rw [neg_neg,H_neg] at hm
  have h1 : (z⁻¹)^2*z = z⁻¹ := by field_simp
  have h2 : (z⁻¹)^2*z^2 = 1 := by field_simp
  simp only [wr,LinearMap.comp_apply,he,hm,map_add,map_smul,wi_turn_H hr,
    wi_opposite hr,smul_add,smul_smul,h1,h2,one_smul]
  calc
    _ = (E r + E r) + (z⁻¹ • QME.H r + z⁻¹ • QME.H r) + (z⁻¹)^2 • E (-r) := by abel
    _ = _ := by rw [double0,double0,zero_add,zero_add]

omit [CharP K 2] in
lemma wi_wr_zero (hr : root r) (hs : root s) (hb : b r s = 0) (z : K) :
    wr r z (E s) = E s := by
  simp only [wr,LinearMap.comp_apply,turn_stay hr hs hb.ge,
    turn_stay ((root_neg_iff _).mpr hr) hs (by rw [b_neg_left,hb,neg_zero])]

lemma wi_wr_one (hr : root r) (hs : root s) (hb : b r s = 1) (hz : z ≠ 0) :
    wr r z (E s) = z⁻¹ • E (s-r) := by
  have hsr := (root_sub_iff hs hr).mpr (by rw [b_symm,hb])
  have he := turn_stay hr hs (show 0 ≤ b r s by omega) z
  rw [wr,LinearMap.comp_apply,LinearMap.comp_apply,he,
    turn_shift ((root_neg_iff _).mpr hr) hs (show -r + s = s-r by abel) hsr,
    map_add,map_smul,he,turn_shift hr hsr (show r+(s-r)=s by abel) hs,
    smul_add,smul_smul,inv_mul_cancel₀ hz,one_smul,add_left_comm,double0,add_zero]

lemma wi_wr_nonneg (hr : root r) (hs : root s) (hb : 0 ≤ b r s) (hz : z ≠ 0) :
    wr r z (E s) = z ^ (-b r s) • E (refl r s) := by
  by_cases hh : r = s
  · subst s
    rw [wi_wr_self hr hz,wi_refl_self hr,show b r r = 2 from hr,zpow_neg,
      zpow_ofNat,inv_pow]
  have hl := b_le_one hr hs hh
  rcases show b r s = 0 ∨ b r s = 1 by omega with h|h
  · rw [wi_wr_zero hr hs h,wi_refl_same h,h,neg_zero,zpow_zero,one_smul]
  · rw [wi_wr_one hr hs h hz,refl,h,one_smul,zpow_neg,zpow_one]

lemma wi_wr_E (hr : root r) (hs : root s) (hz : z ≠ 0) :
    wr r z (E s) = z ^ (-b r s) • E (refl r s) := by
  rcases le_total 0 (b r s) with h|h
  · exact wi_wr_nonneg hr hs h hz
  have hm := wi_wr_nonneg hr (wi_refl_root hr hs)
    (by rw [wi_refl_pair hr]; omega) hz
  have ht := congrArg (wr r z) hm
  rw [wi_wr_inv hr,wi_refl_pair hr,neg_neg,wi_refl_inv hr,map_smul] at ht
  rw [ht,smul_smul,zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ hz),one_smul]


lemma wi_orth_turn (hr : root r) (hs : root s) (hb : b r s = 0)
    (x y : K) (V : M K) : T r x (T s y V) = T s y (T r x V) := by
  have hn : s ≠ -r := by
    intro h
    rw [h,b_neg_right,show b r r = 2 from hr] at hb
    omega
  exact T_commute hr hs hn (by rw [root_add_iff hr hs,hb]; decide) x y V

omit [CharP K 2] in
lemma valid_weyl (hr : root r) (z : K) : valid (weyl r z) := by
  simp [valid,weyl,root_neg_iff,hr]

omit [CharP K 2] in
lemma wi_wr_def (r : D) (z : K) (x : M K) : wr r z x = T r z (T (-r) z⁻¹ (T r z x)) := rfl

lemma wi_weyl_E (hr : root r) (hs : root s) (hz : z ≠ 0) :
    act (weyl r z) (E s) = z ^ (-power r s) • E (reflect r s) := by
  simp only [weyl,act_cons,act_nil,folded,pFlipNeg,neg_inj,power,reflect]
  split
  · exact wi_wr_E hr hs hz
  · rename_i h
    have hf := (pFlipRoot _).mpr hr
    have h0 := wi_ortho hr h
    rw [wi_orth_turn hr ((root_neg_iff _).mpr hf) (by rw [b_neg_right,h0,neg_zero]),
      wi_orth_turn ((root_neg_iff _).mpr hr) hf (by rw [b_neg_left,h0,neg_zero]),
      wi_orth_turn hr hf h0]
    rw [← wi_wr_def r,← wi_wr_def (flip r),wi_wr_E hr hs hz,map_smul,wi_wr_E hf (wi_refl_root hr hs) hz,
      wi_refl_pair_fix (show b (flip r) r = 0 by rw [b_symm,h0]),
      smul_smul,← zpow_add₀ hz,neg_add]

lemma wi_n_E (hr : root r) (hs : root s) :
    act (weyl r (1 : K)) (E s) = E (reflect r s) := by
  rw [wi_weyl_E hr hs one_ne_zero,one_zpow,one_smul]

lemma wi_weyl_inv (hr : root r) (z : K) (X : M K) :
    act (weyl r z) (act (weyl r z) X) = X := by
  simp only [weyl,act_cons,act_nil,folded_add hr,folded_add ((root_neg_iff _).mpr hr),
    CharTwo.add_self_eq_zero,folded_zero]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

variable {K : Type} [Field K] {χ ψ : D → K} {r s : D} {z : K}

lemma wi_ext {f g : M K →ₗ[K] M K} (hf : Preserves f) (hg : Preserves g)
    (h : ∀ v, root v → f (E v) = g (E v)) (X : M K) : f X = g X := by
  have hh (i : Fin 6) : f (QME.H (e i)) = g (QME.H (e i)) := by
    have h1 := root_e i
    have h2 := (root_neg_iff _).mpr h1
    have h3 : br (E (e i) : M K) (E (-e i)) = QME.H (e i) := by
      rw [br_EE _ _ h1 h2,ite_eq_left rfl]
    rw [← h3,hf,hg,h _ h1,h _ h2]
  rw [expandM X]
  simp only [map_add,map_sum,map_smul,hh,show ∀ v : R, f (E v.1) = g (E v.1) from
    fun v => h v.1 v.2]

lemma ValidChi.preserves (hχ : ValidChi χ) : Preserves (scale χ) := by
  apply testM (fun x => ∀ y, scale χ (br x y) = br (scale χ x) (scale χ y))
  · intro r
    apply testM
    · intro s
      simp only [br_HH,scale_H,map_zero]
    · intro s hs
      rw [br_HE _ _ hs,map_smul,scale_E,scale_H,map_smul,br_HE _ _ hs,smul_comm]
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro c x hx
      simp only [map_smul,hx]
  · intro r hr
    apply testM
    · intro s
      rw [br_EH _ _ hr,map_smul,scale_E,scale_H,map_smul,LinearMap.smul_apply,
        br_EH _ _ hr,smul_comm]
    · intro s hs
      rw [scale_E,scale_E,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm,
        ← hχ.add,br_EE _ _ hr hs]
      split
      · rename_i h
        rw [h,add_neg_cancel,hχ.one,one_smul,scale_H]
      · rw [scale_E]
    · intro x y hx hy
      simp only [map_add,hx,hy]
    · intro c x hx
      simp only [map_smul,hx]
  · intro x y hx hy z
    simp only [map_add,LinearMap.add_apply,hx,hy]
  · intro c x hx z
    simp only [map_smul,LinearMap.smul_apply,hx]

lemma ValidChi.mul (hχ : ValidChi χ) (hψ : ValidChi ψ) : ValidChi (χ*ψ) := by
  constructor
  · rw [Pi.mul_apply,hχ.one,hψ.one,mul_one]
  · intro r s
    simp only [Pi.mul_apply,hχ.add,hψ.add]
    ring
  · intro r
    simp only [Pi.mul_apply,hχ.symm,hψ.symm]

lemma scale_mul (χ ψ : D → K) (X : M K) :
    scale χ (scale ψ X) = scale (χ*ψ) X := by
  refine Prod.ext rfl (funext fun r => ?_)
  exact (mul_assoc _ _ _).symm

lemma ValidChi.refl (hχ : ValidChi χ) (hr : root r) : ValidChi (χ ∘ reflect r) := by
  constructor
  · have hz : reflect r 0 = 0 := by
      simp [reflect,Residual.refl,b_zero_right]
    rw [Function.comp_apply,hz,hχ.one]
  · intro s t
    simp only [Function.comp_apply,wi_reflect_add,hχ.add]
  · intro s
    simp only [Function.comp_apply,← wi_reflect_fl hr,hχ.symm]

lemma wi_power_chi (r : D) (hz : z ≠ 0) : ValidChi (fun s => z ^ power r s) := by
  constructor
  · simp [power,b_zero_right]
  · intro s t
    rw [wi_power_add,zpow_add₀ hz]
  · intro s
    rw [wi_power_flip]

lemma wi_scale_T (hχ : ValidChi χ) (r : D) (z : K) (X : M K) :
    scale χ (T r z X) = T r (χ r * z) (scale χ X) := by
  have h1 : (χ r * z)^2 * (χ (-r) * cf (-r) X) = z^2 * cf (-r) X * χ r := by
    rw [hχ.neg]
    field_simp [hχ.nz]
  rw [T_apply,T_apply,map_add,map_add,map_smul,map_smul,hχ.preserves,scale_E,
    cf_scale,h1,map_smul,LinearMap.smul_apply,smul_smul,smul_smul,mul_comm z]

lemma scale_folded (hχ : ValidChi χ) (r : D) (z : K) (X : M K) :
    scale χ (folded r z X) = folded r (χ r * z) (scale χ X) := by
  unfold folded
  split <;> simp only [wi_scale_T hχ,hχ.symm]

lemma folded_scale (hχ : ValidChi χ) (r : D) (z : K) (X : M K) :
    folded r z (scale χ X) = scale χ (folded r ((χ r)⁻¹*z) X) := by
  rw [scale_folded hχ,mul_inv_cancel_left₀ (hχ.nz _)]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {χ : D → K} {r s : D} {z : K}

lemma wi_reflect_inj (hr : root r) : Function.Injective (reflect r) :=
  Function.LeftInverse.injective (wi_reflect_inv hr)

lemma wi_n_T (hr : root r) (hs : root s) (z : K) (X : M K) :
    act (weyl r (1 : K)) (T s z X) = T (reflect r s) z (act (weyl r 1) X) := by
  have hp := act_preserves _ (valid_weyl hr (1 : K))
  have ht := wi_reflect_root hr hs
  refine wi_ext (hp.comp (T_preserves hs z)) ((T_preserves ht z).comp hp) ?_ X
  intro t h
  have hv : -reflect r s = reflect r t ↔ -s = t := by
    rw [← wi_reflect_neg,(wi_reflect_inj hr).eq_iff]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,T_apply,T_apply,map_add,map_add,
    map_smul,map_smul,hp,wi_n_E hr hs,wi_n_E hr h,
    cf_E _ _ ((root_neg_iff _).mpr hs),cf_E _ _ ((root_neg_iff _).mpr ht)]
  simp only [hv]

lemma wi_n_folded (hr : root r) (hs : root s) (z : K) (X : M K) :
    act (weyl r (1 : K)) (folded s z X) =
    folded (reflect r s) z (act (weyl r 1) X) := by
  simp only [folded,wi_reflect_fl hr,(wi_reflect_inj hr).eq_iff]
  split
  · exact wi_n_T hr hs z X
  · rw [wi_n_T hr ((pFlipRoot _).mpr hs),wi_n_T hr hs]

lemma wi_n_scale (hr : root r) (hχ : ValidChi χ) (X : M K) :
    act (weyl r (1 : K)) (scale χ X) =
    scale (χ ∘ reflect r) (act (weyl r 1) X) := by
  have hp := act_preserves _ (valid_weyl hr (1 : K))
  refine wi_ext (hp.comp hχ.preserves) ((hχ.refl hr).preserves.comp hp) ?_ X
  intro t ht
  rw [LinearMap.comp_apply,LinearMap.comp_apply,scale_E,map_smul,wi_n_E hr ht,scale_E,
    Function.comp_apply,wi_reflect_inv hr]

lemma wi_weighted (hr : root r) (hz : z ≠ 0) (X : M K) :
    act (weyl (-r) z⁻¹) X =
    scale (fun s => z ^ power r s) (act (weyl r (1 : K)) X) := by
  have hn := (root_neg_iff _).mpr hr
  have hp := act_preserves _ (valid_weyl hr (1 : K))
  refine wi_ext (act_preserves _ (valid_weyl hn z⁻¹))
    ((wi_power_chi r hz).preserves.comp hp) ?_ X
  intro t ht
  rw [LinearMap.comp_apply,wi_weyl_E hn ht (inv_ne_zero hz),wi_n_E hr ht,
    scale_E,wi_power_refl hr,wi_power_opp,wi_reflect_opp,neg_neg,inv_zpow,zpow_neg]

lemma wi_unfold (hr : root r) (z : K) (X : M K) :
    folded r z X = folded (-r) z⁻¹ (act (weyl (-r) z⁻¹) (folded (-r) z⁻¹ X)) := by
  simp only [weyl,act_cons,act_nil,neg_neg,inv_inv,folded_add ((root_neg_iff _).mpr hr),
    CharTwo.add_self_eq_zero,folded_zero]

lemma wi_rank (hr : root r) (hz : z ≠ 0) (X : M K) :
    act (weyl r (1 : K)) (folded (-r) z X) =
    folded (-r) z⁻¹ (scale (fun s => z ^ power r s) (folded r z⁻¹ X)) := by
  have hn := (root_neg_iff _).mpr hr
  rw [wi_n_folded hr hn,wi_reflect_neg,wi_reflect_self hr,neg_neg,
    wi_unfold hr z,wi_weighted hr hz,wi_n_folded hr hn,wi_reflect_neg,
    wi_reflect_self hr,neg_neg,wi_weyl_inv hr]

end Residual
end

noncomputable section
namespace Loop
open QME RankOne
open scoped Classical

variable {K : Type} [Field K]

def rootVec (a : D) : M K := if flip a = a then E a else E a + E (flip a)

def reflTor (a : D) (x : K) : W K := Residual.weyl a x ++ Residual.weyl a 1

def levi (r x y : K) : W K :=
  let h := x^2 + r*y^2
  let p := if x = 0 then y else x
  (if x = 0 then rev K else low (y/x)) ++ reflTor θ p ++ reflTor (e 1) (h/p^2) ++
    (if x = 0 then [] else lin (r*y/x))

def gen (r : K) (S : K → Prop) (w : W K) : Prop :=
  (∃ x y z : K, S x ∧ S y ∧ S z ∧ (w = upper r x y z ∨ w = sw K ++ upper r x y z ++ sw K)) ∨
  (∃ x y : K, S x ∧ S y ∧ x^2 + r*y^2 ≠ 0 ∧ S ((x^2+r*y^2)⁻¹) ∧ w = levi r x y)

def grp (r : K) (S : K → Prop) (w : W K) : Prop :=
  ∃ l : List (W K), l.flatten = w ∧ ∀ v ∈ l, gen r S v

def loop (r : K) (w : W K) : Prop := grp r (fun _ => True) w

def A (r : K) : M K := rootVec (a 0) + r • (rootVec (a 9) + rootVec (a 10))
def Y (r : K) : M K := rootVec (a 3) + rootVec (a 4) + r • rootVec (a 13)
def Z (r : K) : M K := rootVec (-rb) + rootVec (-rc) + r • (rootVec rb + rootVec rc)

def mid (r : K) : Submodule K (M K) :=
  Submodule.span K ({A r,Y r,act (sw K) (A r),act (sw K) (Y r),Z r,H θ} : Set (M K))

def π (w : W K) : Mat K :=
  !![cf θ (act w (E θ)),cf θ (act w (E (-θ)));
     cf (-θ) (act w (E θ)),cf (-θ) (act w (E (-θ)))]

def lg (der : K → K) (w : W K) : M K :=
  w.foldr (fun p v => der p.2 • rootVec p.1 + folded p.1 p.2 v) 0

variable {k : Type} [Field k]

def loop0 (r : F k) (w : W (F k)) : Prop := grp r (pole k 0) w

def test (r : F k) (w : W (F k)) : Prop := ∀ v ∈ base k, pole k 0 (ψ r (act w v))

end Loop
end
