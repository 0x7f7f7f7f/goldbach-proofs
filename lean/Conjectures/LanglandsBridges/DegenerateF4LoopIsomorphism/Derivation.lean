import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Radical
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Actions
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Integral
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Cells
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Decomposition

noncomputable section
namespace Loop
open RankOne

variable {k : Type} [Field k]

def diff (f : O k) : O k :=
  PowerSeries.mk (fun i : ℕ => ((i : k) + 1) * PowerSeries.coeff (i+1) f)

def deriv (der : F k → F k) : Prop :=
  ∀ x y : O k, y ≠ 0 → der (ι k x / ι k y) * (ι k y)^2 =
    ι k (diff x) * ι k y - ι k x * ι k (diff y)

end Loop
end

noncomputable section
namespace Loop
open RankOne

variable {k : Type} [Field k] {der : F k → F k}

lemma diff_eq (x : O k) : diff x = PowerSeries.derivative x := by
  ext i
  rw [diff,PowerSeries.coeff_mk,PowerSeries.coeff_derivative,mul_comm]

lemma diff_add (x y : O k) : diff (x+y) = diff x + diff y := by
  rw [diff_eq,diff_eq,diff_eq,map_add]

lemma diff_mul (x y : O k) : diff (x*y) = x*diff y+y*diff x := by
  rw [diff_eq,diff_eq,diff_eq,Derivation.leibniz,smul_eq_mul,smul_eq_mul]

lemma deriv.div (hd : deriv der) (x y : O k) (hy : y ≠ 0) :
    der (ι k x / ι k y) =
      (ι k (diff x) * ι k y - ι k x * ι k (diff y)) / (ι k y)^2 := by
  exact (eq_div_iff (pow_ne_zero _ ((map_ne_zero_iff _ val_inj).mpr hy))).mpr (hd x y hy)

lemma deriv.image (hd : deriv der) (x : O k) : der (RankOne.ι k x) = RankOne.ι k (diff x) := by
  have h := hd x 1 one_ne_zero
  rw [map_one,div_one,one_pow,mul_one,mul_one,diff_eq 1,PowerSeries.derivative_one,
    map_zero,mul_zero,sub_zero] at h
  exact h

lemma deriv.zero (hd : deriv der) : der 0 = 0 := by
  simpa only [diff_eq,map_zero] using hd.image 0

lemma deriv.one (hd : deriv der) : der 1 = 0 := by
  simpa only [diff_eq,PowerSeries.derivative_one,map_one,map_zero] using hd.image 1

lemma deriv.int (hd : deriv der) (n : ℤ) : der (n : F k) = 0 := by
  have h := hd.image (n : O k)
  rw [map_intCast,diff_eq,Derivation.map_intCast,map_zero] at h
  exact h

lemma deriv.pole (hd : deriv der) {x : F k} (hx : pole k 0 x) : pole k 0 (der x) := by
  obtain ⟨p,hp⟩ := hx
  rw [pow_zero,one_mul] at hp
  rw [hp,hd.image]
  exact pole0_ι _

lemma deriv.add (hd : deriv der) (x y : F k) : der (x+y) = der x + der y := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (O k) x
  obtain ⟨s,u,hu,rfl⟩ := IsFractionRing.div_surjective (O k) y
  have hq' := nonZeroDivisors.ne_zero hq
  have hu' := nonZeroDivisors.ne_zero hu
  have hq0 : ι k q ≠ 0 := (map_ne_zero_iff _ val_inj).mpr hq'
  have hu0 : ι k u ≠ 0 := (map_ne_zero_iff _ val_inj).mpr hu'
  change der (ι k p / ι k q + ι k s / ι k u) = der (ι k p / ι k q) + der (ι k s / ι k u)
  have h : ι k p / ι k q + ι k s / ι k u = ι k (p*u+s*q) / ι k (q*u) := by
    simp only [map_mul,map_add]
    field_simp
  rw [h,hd.div _ _ (mul_ne_zero hq' hu'),hd.div _ _ hq',hd.div _ _ hu']
  simp only [diff_add,diff_mul,map_add,map_mul]
  field_simp
  ring

lemma deriv.mul (hd : deriv der) (x y : F k) : der (x*y) = der x * y + x * der y := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (O k) x
  obtain ⟨s,u,hu,rfl⟩ := IsFractionRing.div_surjective (O k) y
  have hq' := nonZeroDivisors.ne_zero hq
  have hu' := nonZeroDivisors.ne_zero hu
  have hq0 : ι k q ≠ 0 := (map_ne_zero_iff _ val_inj).mpr hq'
  have hu0 : ι k u ≠ 0 := (map_ne_zero_iff _ val_inj).mpr hu'
  have h : ι k p / ι k q * (ι k s / ι k u) = ι k (p*s) / ι k (q*u) := by
    rw [div_mul_div_comm,map_mul,map_mul]
  rw [h,hd.div _ _ (mul_ne_zero hq' hu'),hd.div _ _ hq',hd.div _ _ hu']
  simp only [diff_mul,map_add,map_mul]
  field_simp
  ring

lemma deriv.square [CharP k 2] (hd : deriv der) (x : F k) : der (x^2) = 0 := by
  rw [sq,hd.mul,mul_comm,CharTwo.add_self_eq_zero]

lemma deriv.sum (hd : deriv der) {α : Type} [Fintype α] (f : α → F k) :
    der (∑ i, f i) = ∑ i, der (f i) := by
  let h : F k →+ F k := {toFun := der, map_zero' := hd.zero, map_add' := hd.add}
  exact map_sum h f _

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

variable {k : Type} [Field k] {der : F k → F k}

def dVec (der : F k → F k) (X : M (F k)) : M (F k) :=
  (fun i => der (X.1 i), fun s => der (X.2 s))

lemma d_cf (hd : deriv der) (s : D) (X : M (F k)) :
    cf s (dVec der X) = der (cf s X) := by
  by_cases hs : root s
  · rw [cf_apply _ hs,cf_apply _ hs]; rfl
  · rw [cf_nonroot _ hs,cf_nonroot _ hs,hd.zero]

lemma d_pair (hd : deriv der) (s : D) (X : M (F k)) :
    pair s (dVec der X) = der (pair s X) := by
  rw [pair_apply,pair_apply,hd.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd.mul,hd.int,zero_mul,zero_add]; rfl

lemma d_add (hd : deriv der) (X Y : M (F k)) :
    dVec der (X+Y) = dVec der X + dVec der Y :=
  Prod.ext (funext fun _ => hd.add _ _) (funext fun _ => hd.add _ _)

lemma d_smul (hd : deriv der) (u : F k) (X : M (F k)) :
    dVec der (u • X) = der u • X + u • dVec der X :=
  Prod.ext (funext fun _ => hd.mul _ _) (funext fun _ => hd.mul _ _)

lemma d_E (hd : deriv der) (s : D) : dVec der (E s) = 0 := by
  apply M_ext
  · exact funext fun _ => hd.zero
  · intro r hr
    rw [d_cf hd,cf_E _ _ hr,map_zero]
    split
    · exact hd.one
    · exact hd.zero

lemma d_Ebr (hd : deriv der) (r : D) (hr : root r) (X : M (F k)) :
    dVec der (br (E r) X) = br (E r) (dVec der X) := by
  apply M_ext
  · funext i
    change der ((br (E r) X).1 i) = _
    rw [fst_br_E _ hr,fst_br_E _ hr,d_cf hd]
    change der (cf (-r) X * (r i : F k)) = der (cf (-r) X) * (r i : F k)
    rw [hd.mul,hd.int,mul_zero,add_zero]
  · intro s hs
    rw [d_cf hd,cf_br_E _ _ hs hr,cf_br_E _ _ hs hr,hd.add,d_cf hd,d_pair hd]
    split
    · rfl
    · rw [hd.zero]

lemma d_base (hd : deriv der) {X : M (F k)} (h : X ∈ base k) : dVec der X ∈ base k := by
  obtain ⟨⟨_,_,h2,h3,h4,h5,hc⟩,hT,hE⟩ := h
  refine ⟨⟨rfl,rfl,congrArg der h2,congrArg der h3,congrArg der h4,congrArg der h5,
      fun s => ?_⟩,fun i => hd.pole (hT i),fun s => ?_⟩
  · rw [d_cf hd,d_cf hd,hc]
  · rw [d_cf hd]; exact hd.pole (hE s)

variable [CharP k 2]

lemma d_T (hd : deriv der) (r : D) (hr : root r) (u : F k) (X : M (F k)) :
    dVec der (T r u X) = T r u (dVec der X) + br (der u • E r) (T r u X) := by
  have h : br (E r) (T r u X) = br (E r) X := by
    rw [T_apply,map_add,map_add,map_smul,map_smul,br_E_same hr,br_sq r hr]
    simp
  rw [map_smul,LinearMap.smul_apply,h,T_apply,T_apply,d_add hd,d_add hd,
    d_smul hd u,d_Ebr hd _ hr,d_smul hd,hd.mul,hd.square,zero_mul,zero_add,d_E hd,
    smul_zero,add_zero,d_cf hd]
  abel

omit [CharP k 2] in
lemma flip_fix_E (s : D) (hs : root s) (u : F k) :
    T (flip s) u (E s) = E s := by
  have hne : s ≠ -flip s := by
    intro he; exact (pFlipOrth _ hs).1 (neg_eq_iff_eq_neg.mp he.symm)
  rw [T_apply,br_EE _ _ ((pFlipRoot _).mpr hs) hs,
    ite_eq_right hne,add_comm (flip s) s,E_nonroot _ (pFlipOrth s hs).2,cf_E _ _
      ((root_neg_iff _).mpr ((pFlipRoot _).mpr hs)),ite_eq_right (Ne.symm hne)]
  simp

lemma d_folded (hd : deriv der) (r : D) (hr : root r) (u : F k) (X : M (F k)) :
    dVec der (folded r u X) =
      folded r u (dVec der X) + br (der u • rootVec r) (folded r u X) := by
  unfold folded rootVec
  split
  · exact d_T hd r hr u X
  · have hf := (pFlipRoot _).mpr hr
    rw [d_T hd _ hf,d_T hd _ hr,map_add,T_preserves hf u,map_smul,flip_fix_E _ hr,smul_add,
      map_add,LinearMap.add_apply,add_assoc]

lemma d_act (hd : deriv der) {w : W (F k)} (hw : valid w) (X : M (F k)) :
    dVec der (act w X) = act w (dVec der X) + br (lg der w) (act w X) := by
  induction w with
  | nil => simp [act_nil,lg]
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    have hf : folded p.1 p.2 (br (lg der w) (act w X)) =
        br (folded p.1 p.2 (lg der w)) (folded p.1 p.2 (act w X)) := by
      unfold folded
      split
      · exact T_preserves hp _ _ _
      · rw [T_preserves hp,T_preserves ((pFlipRoot _).mpr hp)]
    have ha (V W : M (F k)) :
        folded p.1 p.2 (V+W) = folded p.1 p.2 V + folded p.1 p.2 W := by
      unfold folded
      split <;> simp only [map_add]
    have hlg : lg der (p::w) = der p.2 • rootVec p.1 + folded p.1 p.2 (lg der w) := rfl
    rw [act_cons,act_cons,d_folded hd _ hp,ih hw,ha,hf,hlg,map_add,
      LinearMap.add_apply,add_assoc,add_comm (br (folded p.1 p.2 (lg der w)) _)]

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

variable {k : Type} [Field k] {der : F k → F k}

private lemma H_mem (s : D) (h2 : s 2 = s 4) (h3 : s 3 = s 5) :
    (H s : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,congrArg Int.cast h2,congrArg Int.cast h3,congrArg Int.cast h2.symm,
    congrArg Int.cast h3.symm,fun a => ?_⟩,fun i => pole0_int _,fun a => ?_⟩
  · rw [cf_H,cf_H]
  · rw [cf_H]; exact pole0_zero

variable [CharP k 2]

private lemma regular_bracket (hd : deriv der) {w : W (F k)} (hw : valid w)
    (he : act w '' base k = base k) (X : M (F k)) (hx : X ∈ base k) (s : D) :
    pole k 0 (cf s (br (lg der w) X)) := by
  obtain ⟨Y,hy,hz⟩ : X ∈ act w '' base k := by rwa [he]
  have ht : act w (dVec der Y) ∈ base k := by
    rw [←he]
    exact ⟨_,d_base hd hy,rfl⟩
  have ha := (d_base hd hx).2.2 s
  have hb := d_act hd hw Y
  rw [hz] at hb
  rw [hb,map_add] at ha
  have hc := pole0_add (ht.2.2 s) ha
  rwa [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at hc

private lemma regular_coefficient (hd : deriv der) {w : W (F k)} (hw : valid w)
    (he : act w '' base k = base k) (s a : D)
    (h : root s ∧ a 2 = a 4 ∧ a 3 = a 5 ∧ b a s = -1) :
    pole k 0 (cf s (lg der w)) := by
  have hc := regular_bracket hd hw he _ (H_mem a h.2.1 h.2.2.1) s
  rwa [br_comm,diag_br _ _ h.1,h.2.2.2,Int.cast_neg,Int.cast_one,CharTwo.neg_eq,one_mul] at hc

lemma regular_stabilizer (r : F k) (hr : pole k 0 r) (hd : deriv der) {w : W (F k)}
    (hw : valid w) (he : act w '' base k = base k) :
    pole k 0 (ψ r (lg der w)) := by
  refine pole0_add (pole0_add (pole0_add ?_ ?_) ?_) (pole0_mul hr ?_)
  · exact regular_coefficient hd hw he (e 0) (e 1) (by decide +kernel)
  · exact regular_coefficient hd hw he (e 2) (e 0) (by decide +kernel)
  · exact regular_coefficient hd hw he (e 3) (e 2+e 4) (by decide +kernel)
  · exact regular_coefficient hd hw he (-ρ) (-e 1) (by decide +kernel)

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

variable {K : Type} [Field K] {d : K → K}

lemma lg_cons (p : D × K) (w : W K) :
    lg d (p::w) = d p.2 • rootVec p.1 + folded p.1 p.2 (lg d w) := rfl

lemma lg_append (u w : W K) :
    lg d (u++w) = lg d u + act u (lg d w) := by
  induction u with
  | nil => simp [lg,act_nil]
  | cons p u ih =>
    rw [List.cons_append,lg_cons,ih,lg_cons,act_cons,add_assoc]
    unfold folded
    split <;> simp only [map_add]

private lemma mirror_rootVec (a : D) : Mirror (rootVec a : M K) (rootVec a) := by
  have he : (rootVec a : M K).1 = 0 := by
    unfold rootVec
    split <;> simp [E]
  simp only [Mirror,he,Pi.zero_apply,true_and]
  intro s
  by_cases hs : root s
  · have hf : flip s = a ↔ s = flip a := by
      rw [←(Function.LeftInverse.injective pFlipInv).eq_iff (a := s) (b := flip a),pFlipInv]
    have hg : flip s = flip a ↔ s = a := (Function.LeftInverse.injective pFlipInv).eq_iff
    unfold rootVec
    split
    · next h => simp only [cf_E _ _ hs,cf_E _ _ ((pFlipRoot _).mpr hs),hf,h]
    · simp only [map_add,cf_E _ _ hs,cf_E _ _ ((pFlipRoot _).mpr hs),hf,hg]
      exact add_comm _ _
  · rw [cf_nonroot _ (mt (pFlipRoot _).mp hs),cf_nonroot _ hs]

private lemma mirror_lg_step {X Y : M K} (hx : Mirror X X) (hy : Mirror Y Y) (z : K) :
    Mirror (z • X + Y) (z • X + Y) := by
  obtain ⟨_,_,x2,x3,x4,x5,h⟩ := hx
  obtain ⟨_,_,y2,y3,y4,y5,g⟩ := hy
  simp only [Mirror,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  exact ⟨trivial,trivial,congrArg₂ (· + ·) (congrArg _ x2) y2,
    congrArg₂ (· + ·) (congrArg _ x3) y3,congrArg₂ (· + ·) (congrArg _ x4) y4,
    congrArg₂ (· + ·) (congrArg _ x5) y5,
    fun s => congrArg₂ (· + ·) (congrArg _ (h s)) (g s)⟩

lemma mirror_lg [CharP K 2] {w : W K} (hw : valid w) : Mirror (lg d w) (lg d w) := by
  induction w with
  | nil => simp [lg,Mirror]
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    have h : valid [p] := by simpa [valid] using hp
    have hy := act_mirror h (ih hw)
    rw [act_cons,act_nil] at hy
    rw [lg_cons]
    exact mirror_lg_step (mirror_rootVec _) hy _

private def upSupport (V : M K) : Prop := ∀ s : D, s 1 ≤ 0 → cf s V = 0

private lemma cf_E_up {s r : D} (hs : s 1 ≤ 0) (hr : 0 < r 1) : cf s (E r : M K) = 0 := by
  by_cases h : root s
  · rw [cf_E _ _ h]
    exact ite_eq_right (fun he : s = r => (not_lt_of_ge hs) (he.symm ▸ hr))
  · exact cf_nonroot _ h _

private lemma up_T {r : D} (hr : root r) (hp : 0 < r 1) (z : K)
    {V : M K} (hv : upSupport V) : upSupport (T r z V) := by
  intro s hs
  by_cases h : root s
  · have hn : s ≠ r := fun he => (not_lt_of_ge hs) (he.symm ▸ hp)
    rw [T_apply,map_add,map_add,map_smul,map_smul,cf_br_E _ _ h hr,ite_eq_right hn,
      hv s hs,hv (s-r) (by rw [Pi.sub_apply]; omega),cf_E_up hs hp]
    simp
  · exact cf_nonroot _ h _

private lemma lg_up_support {w : W K} (hw : valid w) (hu : ∀ p ∈ w, 0 < p.1 1) :
    upSupport (lg d w) := by
  induction w with
  | nil => simp [lg,upSupport]
  | cons p w ih =>
    obtain ⟨hr,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hp,hu⟩ := List.forall_mem_cons.mp hu
    have hf : 0 < flip p.1 1 := hp
    have hfold : upSupport (folded p.1 p.2 (lg d w)) := by
      unfold folded
      split
      · exact up_T hr hp _ (ih hw hu)
      · exact up_T ((pFlipRoot _).mpr hr) hf _ (up_T hr hp _ (ih hw hu))
    intro s hs
    rw [lg_cons,map_add,map_smul,hfold s hs]
    unfold rootVec
    split <;> simp [cf_E_up hs hp,cf_E_up hs hf]

omit [Field K] in
lemma log_valid_rev {w : W K} (hw : valid w) : valid w.reverse :=
  fun p hp => hw p (List.mem_reverse.mp hp)

private lemma psi_rev_upper (r x y z : K) : ψ r (lg d (upper r x y z).reverse) = 0 := by
  have hu : ∀ p ∈ upper r x y z, 0 < p.1 1 := by
    simp only [upper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    decide +kernel
  have hl := lg_up_support (d := d) (log_valid_rev (valid_upper r x y z))
    (fun p hp => hu p (List.mem_reverse.mp hp))
  rw [ψ,hl (e 0) (by decide),hl (e 2) (by decide),hl (e 3) (by decide),hl (-ρ) (by decide)]
  simp

private lemma lg_sw (hd : d 1 = 0) : lg d (sw K) = 0 := by
  simp [lg,sw,hd,folded]

private lemma psi_rev_cell (hd : d 1 = 0) (r : K) (p : Cell K) :
    ψ r (lg d (cell r p).reverse) = 0 := by
  unfold cell
  dsimp only
  split
  · simp only [List.reverse_append,show (sw K).reverse = sw K by rfl,lg_append,lg_sw hd,
      zero_add,map_zero,add_zero,psi_sw]
    exact psi_rev_upper _ _ _ _
  · exact psi_rev_upper _ _ _ _

private lemma psi_sum (r : K) (X Y : M K) : ψ r (X+Y) = ψ r X + ψ r Y := by
  simp only [ψ,map_add]
  ring

lemma psi_lg_cells_rev [CharP K 2] (hd : d 1 = 0) (r : K) (v : List (Cell K))
    {w : W K} (hw : valid w) :
    ψ r (lg d ((v.flatMap (cell r)).reverse ++ w)) = ψ r (lg d w) := by
  induction v generalizing w with
  | nil => simp
  | cons p v ih =>
    rw [List.flatMap_cons,List.reverse_append,List.append_assoc,
      ih (valid_append (log_valid_rev (valid_cell _ _)) hw),lg_append,psi_sum,psi_rev_cell hd,
      zero_add]
    have hc := log_valid_rev (valid_cell r p)
    have hp := psi_cell r p _ (act_mirror hc (mirror_lg (d := d) hw))
    have hi := act_inv hc (lg d w)
    rw [List.reverse_reverse] at hi
    rw [hi] at hp
    exact hp.symm

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

variable {k : Type} [Field k] [CharP k 2]

private lemma stabilize_word {u w : W (F k)} (hu : valid u) (hs : same (act u) (act w)) :
    act (u.reverse ++ w) '' base k = base k := by
  have hf : (act (u.reverse ++ w) : M (F k) → M (F k)) = act u.reverse ∘ act w :=
    funext fun X => act_append _ _ X
  have hi : act u.reverse ∘ act u = id := funext fun X => act_inv hu X
  unfold same at hs
  rw [hf,Set.image_comp,←hs,←Set.image_comp,hi,Set.image_id]

theorem reg_log (r : F k) (hr : pole k 0 r) (s : Split r) (der : F k → F k)
    (hd : deriv der) (w : W (F k)) (hw : valid w)
    (ht : ∃ u, loop r u ∧ same (act u) (act w)) :
    pole k 0 (ψ r (lg der w)) := by
  obtain ⟨u,hu,hs⟩ := ht
  obtain ⟨v,hv⟩ := to_cells s hu
  rw [hv,G] at hs
  have hf := valid_g r v
  have he := stabilize_word hf hs
  have ha := regular_stabilizer r hr hd (valid_append (log_valid_rev hf) hw) he
  rwa [psi_lg_cells_rev hd.one r v hw] at ha

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

def goal (k : Type) [Field k] (r : F k) : Prop :=
  (∀ u : W (F k), loop r u →
    (∀ v ∈ mid r, act u v ∈ mid r) ∧ (π u).det = 1 ∧
    (∀ v : M (F k), Mirror v v → ψ r (act u v) = ψ r v) ∧
    ∀ w : W (F k), loop r w →
      π (u ++ w) = π u * π w ∧
      (π u = π w ↔ ∀ v : M (F k), Mirror v v → act u v = act w v) ∧
      (same (act u) (act w) ↔ ∃ m : Mat (F k), intMat m ∧ m.det = 1 ∧ π u * m = π w)) ∧
  (∀ m : Mat (F k), m.det = 1 → (∃ w, loop r w ∧ π w = m) ∧
    (intMat m ↔ ∃ w, loop0 r w ∧ π w = m)) ∧
  ∀ der : F k → F k, deriv der → ∀ w : W (F k), valid w →
    (test r w ↔ ∃ u, loop r u ∧ same (act u) (act w)) ∧
    (test r w → pole k 0 (ψ r (lg der w)))

end Loop
end

noncomputable section
namespace Loop
open QME RankOne

variable {K : Type} [Field K] [CharP K 2]

lemma lin_shift_psi (r α : K) (X : M K) (hx : Mirror X X) :
    ψ r (act (lin α) X) = ψ (r+α^2) X := by
  have h := lev_psi α X hx
  have hc : cf (-ρ) (act (lin α) X) = cf (-ρ) X := by
    rw [lin_exp,coeff_still (-ρ) rb (by decide +kernel),
      coeff_still (-ρ) rd (by decide +kernel),coeff_still (-ρ) rc (by decide +kernel)]
  unfold ψ at h ⊢
  rw [hc] at h ⊢
  linear_combination h - (α^2*cf (-ρ) X)*(CharTwo.two_eq_zero (R := K))

private lemma act_lin_rev (α : K) (X : M K) :
    act (lin α) (act (lin α).reverse X) = X := by
  have hv : valid (lin α).reverse := fun p hp => valid_lin α p (List.mem_reverse.mp hp)
  have hi := act_inv hv X
  rwa [List.reverse_reverse] at hi

variable {k : Type} [Field k] [CharP k 2]

private lemma test_displaced (r α : F k) (w : W (F k)) (hw : valid w) :
    test r w ↔ test (r+α^2) ((lin α).reverse ++ w) := by
  have hl : valid (lin α).reverse := fun p hp => valid_lin α p (List.mem_reverse.mp hp)
  unfold test
  apply forall_congr'
  intro X
  apply forall_congr'
  intro hX
  rw [act_append,←lin_shift_psi _ _ _ (act_mirror hl (act_mirror hw hX.1)),act_lin_rev]

private lemma same_displaced (r : F k) (s : Split r) (α : F k) (hα : pole k 0 α)
    (v u : List (Cell (F k))) (hp : proj r v = proj (r+α^2) u) (w : W (F k)) :
    same (G (r+α^2) u) (act ((lin α).reverse ++ w)) ↔ same (G r v) (act w) := by
  have hc : act (lin α) ∘ G (r+α^2) u = G r v ∘ act (lin α) :=
    by funext X; simp only [Function.comp_apply,g_conj s α v u hp]
  have ht : same (act (lin α) ∘ G (r+α^2) u) (G r v) := by
    rw [hc]; exact same.act_right _ (integral_lin hα)
  have hi : act (lin α) ∘ act ((lin α).reverse ++ w) = act w := by
    funext X
    rw [Function.comp_apply,act_append,act_lin_rev]
  constructor
  · intro h
    have hh := h.left (act (lin α))
    rw [hi] at hh
    exact ht.symm.trans hh
  · intro h
    have hh := (ht.trans h).left (act (lin α).reverse)
    have ha : act (lin α).reverse ∘ act (lin α) ∘ G (r+α^2) u = G (r+α^2) u :=
      by funext X; simp only [Function.comp_apply,act_inv (valid_lin α)]
    have hb : act (lin α).reverse ∘ act w = act ((lin α).reverse ++ w) :=
      by funext X; simp only [Function.comp_apply,act_append]
    rwa [ha,hb] at hh

lemma displace (r : F k) (s : Split r) (α : F k) (hα : pole k 0 α)
    (ht : ∀ w : W (F k), valid w →
      (test (r+α^2) w ↔ ∃ u, loop (r+α^2) u ∧ same (act u) (act w)))
    (w : W (F k)) (hw : valid w) :
    test r w ↔ ∃ u, loop r u ∧ same (act u) (act w) := by
  have hl : valid (lin α).reverse := fun p hp => valid_lin α p (List.mem_reverse.mp hp)
  rw [test_displaced r α w hw,ht _ (valid_append hl hw)]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨z,hz⟩ := to_cells (s.adjust α) hu
    obtain ⟨v,hv⟩ := cells_surj s (proj (r+α^2) z) (det_proj _ _)
    rw [hz] at he
    exact ⟨_,of_cells r v,(same_displaced _ s _ hα v z hv w).mp he⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨v,hv⟩ := to_cells s hu
    obtain ⟨z,hz⟩ := cells_surj (s.adjust α) (proj r v) (det_proj _ _)
    rw [hv] at he
    exact ⟨_,of_cells (r+α^2) z,(same_displaced _ s _ hα v z hz.symm w).mpr he⟩

lemma shift_order [IsAlgClosed k] (r₀ : O k) (hr : PowerSeries.coeff 1 r₀ ≠ 0) :
    ∃ α : F k, pole k 0 α ∧ ι k r₀ + α^2 ≠ 0 ∧ Residual.atOrder 1 (ι k r₀ + α^2) ∧
      pole k 0 ((ι k r₀ + α^2)/t k) ∧ pole k 0 (t k/(ι k r₀ + α^2)) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff r₀) zero_lt_two
  have he : (c k a)^2 = ct k r₀ := by rw [← map_pow,ha]; rfl
  obtain ⟨hn,hp,hq⟩ := pole_one r₀ hr
  refine ⟨c k a,pole0_c _,?_⟩
  rw [he]
  exact ⟨hn,⟨Residual.limit_r hp,Residual.limit_inv hq⟩,hp,hq⟩

end Loop
end
