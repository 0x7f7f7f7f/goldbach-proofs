import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Actions
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Integral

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
open QME RankOne


variable {K : Type} [Field K]

set_option maxHeartbeats 2000000 in
lemma delta_eq (r : K) (i : Fin 14) (x : K) (V : M K) :
    deltaΨ r x V i = (∑ j, L r (lump i x) j * cf (a j) V) + Q r (lump i x) * cf θ V := by
  rw [sum14]
  fin_cases i <;> norm_num [L,Q,lump,deltaΨ] <;> ring

variable [CharP K 2]

theorem rad_Ψ (r : K) {w : W K} (hw : rad w) (V : M K) (hv : Mirror V V) :
    Ψ r (act w V) = Ψ r V + (∑ i, L r (wt w) i * cf (a i) V) + Q r (wt w) * cf θ V := by
  induction w with
  | nil => simp [act_nil,wt_nil,L_zero,Q_zero]
  | cons p w ih =>
    rcases p with ⟨s,x⟩
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    have hr : rad w := hw
    rw [act_cons]
    rcases rad_case (r := s) hp.1 hp.2 with hθ|⟨i,hi⟩
    · subst s
      have he : wt ((-θ,x)::w) = wt w := by
        funext j
        rw [wt_cons,ite_eq_right (pick_theta j),zero_add]
      rw [folded_Z,delta_Z,he,ih hr]
    · rw [folded_pick hp.1 hi,wt_head hi,delta_U _ _ _ _ (act_mirror hr.valid hv),
        delta_eq,cf_θ_act hr,ih hr,L_add,Q_add]
      simp only [cf_a_act hr,mul_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,
        Finset.sum_mul,mul_assoc]
      ring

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
open QME RankOne


variable {K : Type} [Field K]

def withoutIndex (i : Fin 14) : W K → W K
  | [] => []
  | (s,x)::w => if pick s i then withoutIndex i w else (s,x)::withoutIndex i w

lemma pick_unique {s : D} {i j : Fin 14} (hi : pick s i) (hj : pick s j) : i=j := by
  rcases hi with hi|hi
  · rw [hi] at hj
    exact (pick_a j i).mp hj
  · have h : pick (flip s) j := by
      rw [pick,pFlipInv,or_comm]
      exact hj
    rw [hi] at h
    exact (pick_a j i).mp h

omit [Field K] in
lemma rad_reverse {w : W K} (h : rad w) : rad w.reverse :=
  fun p hp => h p (List.mem_reverse.mp hp)

omit [Field K] in
lemma rad_without {w : W K} (hw : rad w) (i : Fin 14) : rad (withoutIndex i w) := by
  induction w with
  | nil => exact hw
  | cons p w ih =>
    rcases p with ⟨s,x⟩
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    rw [withoutIndex]
    split
    · exact ih hw
    · exact List.forall_mem_cons.mpr ⟨hp,ih hw⟩

omit [Field K] in
lemma length_without (w : W K) (i : Fin 14) : (withoutIndex i w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons p w ih =>
    rcases p with ⟨s,x⟩
    rw [withoutIndex,List.length_cons]
    split
    · omega
    · simpa

lemma wt_without (w : W K) (i j : Fin 14) :
    wt (withoutIndex i w) j = if j=i then 0 else wt w j := by
  induction w with
  | nil => simp [withoutIndex,wt_nil]
  | cons p w ih =>
    rcases p with ⟨s,x⟩
    rw [withoutIndex,wt_cons]
    split
    · rename_i hsi
      by_cases hi : j=i
      · rw [ih,ite_eq_left hi,ite_eq_left hi]
      · have hsj : ¬pick s j := fun hs => hi (pick_unique hs hsi)
        rw [ih,ite_eq_right hi,ite_eq_right hsj,zero_add,ite_eq_right hi]
    · rename_i hsi
      rw [wt_cons,ih]
      by_cases hi : j=i
      · subst j
        simp [hsi]
      · simp [hi]

lemma wt_reverse (w : W K) : wt w.reverse = wt w := by
  funext i
  simp only [wt,List.map_reverse,List.sum_reverse]

variable [CharP K 2]

lemma rad_remove (i : Fin 14) {w : W K} (hw : rad w) :
    ∃ z : K, ∀ V : M K, act w V = Z z (U i (wt w i) (act (withoutIndex i w) V)) := by
  induction w with
  | nil =>
    refine ⟨0,fun V => ?_⟩
    rw [wt_nil,Pi.zero_apply,U_zero,Z_zero]
    rfl
  | cons p w ih =>
    rcases p with ⟨s,x⟩
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨z,hz⟩ := ih hw
    have hs : radRt s := hp
    by_cases hi : pick s i
    · refine ⟨z,fun V => ?_⟩
      rw [wt_cons,ite_eq_left hi,withoutIndex,ite_eq_left hi,act_cons,hz,
        ← Z_fold hs,folded_pick hs.1 hi,U_add]
    · refine ⟨z + commFold s (-a i) x (wt w i),fun V => ?_⟩
      rw [wt_cons,ite_eq_right hi,zero_add,withoutIndex,ite_eq_right hi,act_cons,act_cons,hz,
        ← Z_fold hs]
      unfold U
      rw [fold_swap hs (neg_a i),Z_add]

lemma rad_zero (w : W K) (hw : rad w) (hz : wt w = 0) :
    ∃ z : K, ∀ V : M K, act w V = Z z V := by
  cases w with
  | nil =>
    exact ⟨0,fun V => (Z_zero V).symm⟩
  | cons p w =>
    rcases p with ⟨s,x⟩
    obtain ⟨hs,hv⟩ := List.forall_mem_cons.mp hw
    rcases rad_case (r := s) hs.1 hs.2 with hθ|⟨i,hi⟩
    · subst s
      have he : wt w = 0 := by
        funext i
        have h := congrFun hz i
        rwa [wt_cons,ite_eq_right (pick_theta i),zero_add] at h
      obtain ⟨z,h⟩ := rad_zero w hv he
      exact ⟨x+z,fun V => by rw [act_cons,folded_Z,h,Z_add]⟩
    · have hw' := rad_without hw i
      have hz' : wt (withoutIndex i ((s,x)::w)) = 0 := by
        funext j
        simp [wt_without,hz]
      obtain ⟨z,hz1⟩ := rad_remove i hw
      obtain ⟨z',hz2⟩ := rad_zero (withoutIndex i ((s,x)::w)) hw' hz'
      exact ⟨z+z',fun V => by rw [hz1,hz,Pi.zero_apply,U_zero,hz2,Z_add]⟩
termination_by w.length
decreasing_by
  all_goals subst_vars
  · simp
  · rw [withoutIndex,ite_eq_left hi,List.length_cons]
    exact Nat.lt_succ_of_le (length_without w i)

lemma rad_equal {w w' : W K} (hw : rad w) (hw' : rad w') (he : wt w = wt w') :
    ∃ z : K, act w = act (w' ++ [(-θ,z)]) := by
  have hz : wt (w'.reverse ++ w) = 0 := by
    rw [wt_append,wt_reverse,he]
    funext i
    exact CharTwo.add_self_eq_zero _
  obtain ⟨z,h⟩ := rad_zero _ (rad_append (rad_reverse hw') hw) hz
  refine ⟨z,?_⟩
  apply LinearMap.ext
  intro V
  rw [act_append,Z_apply,← h,act_append]
  have hv := act_inv (rad_reverse hw').valid (act w V)
  rw [List.reverse_reverse] at hv
  exact hv.symm

lemma rad_equal_left {w w' : W K} (hw : rad w) (hw' : rad w') (he : wt w = wt w') :
    ∃ z : K, act w = act ((-θ,z)::w') := by
  obtain ⟨z,h⟩ := rad_equal hw hw' he
  refine ⟨z,?_⟩
  apply LinearMap.ext
  intro V
  rw [h,act_cons,act_append,Z_apply,folded_Z,Z_act hw']

end Residual
end

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K]

private def sectionVec (s : D) : M K := (0,fun p => if p.1 = s ∨ flip p.1 = s then 1 else 0)

private lemma section_cf {d : D} (hd : root d) (s : D) :
    cf d (sectionVec s : M K) = if d = s ∨ flip d = s then 1 else 0 := cf_apply d hd _

private lemma section_a (i j : Fin 14) :
    cf (a i) (sectionVec (a j) : M K) = if i = j then 1 else 0 := by
  have he := pick_a j i
  rw [pick,pFlipNeg,neg_inj,neg_inj] at he
  simp only [section_cf (root_a _),he]

private lemma section_θ : cf θ (sectionVec θ : M K) = 1 := by
  rw [section_cf root_theta,ite_eq_left (Or.inl rfl)]

private lemma section_away {d s : D} (hd : root d) (h : d 1 ≠ s 1) :
    cf d (sectionVec s : M K) = 0 := by
  rw [section_cf hd]
  exact ite_eq_right (fun H => h (H.elim (fun he => congrFun he 1) (fun he => congrFun he 1)))

private lemma section_mirror (s : D) : Mirror (sectionVec s : M K) (sectionVec s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun d => ?_⟩
  by_cases hd : root d
  · simp only [section_cf hd,section_cf ((pFlipRoot _).mpr hd),pFlipInv,or_comm]
  · rw [cf_nonroot _ (mt (pFlipRoot _).mp hd), cf_nonroot _ hd]

variable [CharP K 2]

lemma centre_iff (r : K) {w : W K} (hw : rad w) :
    centre r (act w) ↔ L r (wt w) = 0 ∧ Q r (wt w) = 0 := by
  constructor
  · intro h
    have hL : L r (wt w) = 0 := by
      funext j
      have hV : Mirror (sectionVec (a j) : M K) (sectionVec (a j)) := section_mirror _
      have he := h _ hV
      have hθ : θ 1 ≠ a j 1 := by rw [grade_a];decide
      rw [rad_Ψ r hw _ hV,section_away root_theta hθ] at he
      simpa [section_a] using he
    have hV : Mirror (sectionVec θ : M K) (sectionVec θ) := section_mirror _
    have he := h _ hV
    rw [rad_Ψ r hw _ hV,hL,section_θ] at he
    exact ⟨hL,by simpa using he⟩
  · rintro ⟨hL,hQ⟩ V hV
    rw [rad_Ψ r hw V hV,hL,hQ]
    simp

omit [CharP K 2] in
private lemma C_trivial (r z : K) (V : M K) : C r 0 z V = Z z V := by
  rw [C_eq,P_apply]
  simp only [mul_zero,U_zero]

omit [CharP K 2] in
private lemma mirror_H (s : D) (h₂ : s 2 = s 4) (h₃ : s 3 = s 5) :
    Mirror (QME.H s : M K) (QME.H s) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,fun d => ?_⟩
  · exact congrArg Int.cast h₂
  · exact congrArg Int.cast h₃
  · exact congrArg Int.cast h₂.symm
  · exact congrArg Int.cast h₃.symm
  · rw [cf_H,cf_H]

lemma C_centre (r x z : K) : centre r (C r x z) := by
  rw [C_eq,centre_iff r (rad_P _ _ _ _ _),wt_P]
  constructor
  · funext i
    fin_cases i <;> simp [L,CharTwo.add_self_eq_zero]
  · simp [Q,CharTwo.add_self_eq_zero]

lemma C_ker (r x z : K) (h : eq (C r x z) id) : x=0 ∧ z=0 := by
  have he := h _ (mirror_H θ (by decide) (by decide))
  rw [C_eq,id_eq] at he
  have hx := wt_cf (rad_P r x 0 0 z) 10
  rw [he,cf_H,wt_P] at hx
  have h0 : x=0 := hx
  subst x
  have hf := h _ (mirror_H (e 1) (by decide) (by decide))
  rw [C_trivial,id_eq] at hf
  have he' := congrArg (cf (-θ)) hf
  have ht := neg_theta.1
  rw [Z,T_apply,br_EH _ _ ht,b_neg_right,b_theta,show e 1 1 = 1 by decide,
    Int.cast_neg,Int.cast_one,CharTwo.neg_eq (1 : K),one_smul,cf_H,mul_zero,zero_smul,
    (add_zero),map_add,map_smul,cf_E _ _ ht,ite_eq_left rfl,cf_H,smul_eq_mul,
    mul_one,zero_add] at he'
  exact ⟨rfl,he'⟩

theorem C_laws (r x z : K) :
    centre r (C r x z) ∧ ∀ x' z' : K,
      eq (C r x z ∘ C r x' z') (C r (x+x') (z+z')) ∧
      (eq (C r x z) (C r x' z') ↔ x=x' ∧ z=z') := by
  refine ⟨C_centre _ _ _,fun x' z' => ⟨fun V _ => C_add _ _ _ _ _ V,?_⟩⟩
  constructor
  · intro h
    have hk : eq (C r (x+x') (z+z')) id := by
      intro V hV
      rw [← C_add,← h V hV,C_add,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,
        C_trivial,Z_zero]
      rfl
    obtain ⟨hx,hz⟩ := C_ker _ _ _ hk
    exact ⟨(eq_neg_of_add_eq_zero_left hx).trans (CharTwo.neg_eq _),
      (eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)⟩
  · rintro ⟨rfl,rfl⟩ _ _
    rfl

private lemma join_eq {a b : K} (h : a+b=0) : a=b :=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

lemma wt_centre (r : K) {w : W K} (hw : rad w) (hc : centre r (act w)) :
    wt w = wt (P r (wt w 10) 0 0 0) := by
  obtain ⟨hL,hQ⟩ := (centre_iff r hw).mp hc
  let f := wt w
  have h0 : f 0 = r*f 10 := join_eq (congrFun hL 1)
  have h1 : f 1 = 0 := congrFun hL 2
  have h2 : f 2 = 0 := congrFun hL 4
  have h3 : f 3 = r*f 13 := join_eq (congrFun hL 5)
  have h4 : f 4 = f 3 := (join_eq (congrFun hL 6)).symm
  have h5 : f 5 = 0 := congrFun hL 7
  have h6 : f 6 = 0 := congrFun hL 8
  have h7 : f 7 = 0 := congrFun hL 9
  have h8 : f 8 = f 7 := (join_eq (congrFun hL 10)).symm
  have h9 : f 9 = f 10 := join_eq (congrFun hL 11)
  have h11 : f 11 = 0 := congrFun hL 12
  have h12 : f 12 = 0 := congrFun hL 13
  have h13 : f 13 = 0 := by
    change Q r f = 0 at hQ
    simpa [Q,h6,h7,h8,h2,h11,h12] using hQ
  rw [wt_P]
  change f = ![r*f 10,0,0,r*0,r*0,0,0,0,0,f 10,f 10,0,0,0]
  funext i
  fin_cases i <;> simp [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h11,h12,h13]

theorem rad_centre (r : K) (w : W K) (hw : rad w) :
    centre r (act w) ↔ ∃ x z : K, eq (act w) (C r x z) := by
  constructor
  · intro hc
    obtain ⟨z,hz⟩ := rad_equal hw (rad_P _ _ _ _ _) (wt_centre r hw hc)
    refine ⟨wt w 10,z,fun V _ => ?_⟩
    rw [hz,act_append,Z_apply,← C_eq,← C_trivial r z V,C_add,add_zero,zero_add]
  · rintro ⟨x,z,h⟩ V hV
    rw [h V hV,C_centre _ _ _ V hV]

end Residual
end
