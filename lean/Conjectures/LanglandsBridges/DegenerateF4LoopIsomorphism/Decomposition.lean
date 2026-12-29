import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Radical
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Integral

noncomputable section
namespace Residual
open RankOne QME

section
variable {K : Type} [Field K] [CharP K 2]

lemma wi_away (i : Fin 6) (w : W K) (hw : away i w) :
    ∃ u : W K, negWord u ∧ ∀ X, act (weyl (e i) (1 : K)) (act w X) =
      act u (act (weyl (e i) 1) X) := by
  induction w with
  | nil => exact ⟨[],by simp [negWord],fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨⟨hr,hn,h1,h2⟩,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨u,hu,h⟩ := ih hw
    refine ⟨(reflect (e i) p.1,p.2)::u,List.forall_mem_cons.mpr
      ⟨⟨wi_reflect_root (root_e i) hr,wi_reflect_le i hr hn h1 h2⟩,hu⟩,?_⟩
    intro X
    rw [act_cons,wi_n_folded (root_e i) hr,h,act_cons]

end

variable {k : Type} [Field k]
  {f g : M (F k) → M (F k)}

def WI (f : M (F k) → M (F k)) : Prop :=
  ∃ (u : W (F k)) (χ : D → F k), negWord u ∧ ValidChi χ ∧ same f (act u ∘ scale χ)

lemma wi_of_same (h : same f g) (hg : WI g) : WI f := by
  obtain ⟨u,χ,hu,hχ,hg⟩ := hg
  exact ⟨u,χ,hu,hχ,h.trans hg⟩

lemma wi_eq (h : ∀ X, f X = g X) (hg : WI g) : WI f :=
  (funext h : f = g).symm ▸ hg

lemma wi_id : WI (k := k) id := by
  have hχ : ValidChi (fun _ : D => (1 : F k)) := by
    constructor <;> intros <;> simp
  refine ⟨[], _, by simp [negWord], hχ, ?_⟩
  have he : id = (act [] ∘ scale (fun _ => (1 : F k))) := by
    funext X
    simp only [id_eq,Function.comp_apply,act_nil]
    refine Prod.ext rfl (funext fun r => ?_)
    exact (one_mul _).symm
  rw [he]
  exact same.refl _

lemma wi_neg_word {u : W (F k)} (hu : negWord u) (hf : WI f) : WI (act u ∘ f) := by
  obtain ⟨v,χ,hv,hχ,hf⟩ := hf
  refine ⟨u++v,χ,?_,hχ,(hf.left _).trans ?_⟩
  · exact fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)
  · have he : act u ∘ (act v ∘ scale χ) = act (u++v) ∘ scale χ := by
      funext X
      simp only [Function.comp_apply,act_append]
    rw [he]
    exact same.refl _

lemma wi_inv {x : F k} (hx : ¬ pole k 0 x) : pole k 0 x⁻¹ := by
  rcases ValuationRing.isInteger_or_isInteger (O k) x with ⟨p,hp⟩|⟨p,hp⟩
  · exact (hx ⟨p,by rw [pow_zero,one_mul]; exact hp.symm⟩).elim
  · exact ⟨p,by rw [pow_zero,one_mul]; exact hp.symm⟩

lemma wi_integral_single {r : D} (hr : root r) {x : F k} (hx : pole k 0 x) :
    integral [(r,x)] := by
  simp [integral,hr,hx]

variable [CharP k 2]

lemma wi_terminal {u w : W (F k)} {χ : D → F k} (hu : negWord u)
    (hχ : ValidChi χ) (hw : integral w)
    (he : ∀ X, f X = act u (scale χ (act w X))) : WI f := by
  refine ⟨u,χ,hu,hχ,?_⟩
  have h : f = (act u ∘ scale χ) ∘ act w := funext he
  rw [h]
  exact same.act_right _ hw

lemma wi_tail {r : D} (hr : root r) (hn : -r ≤ 0) {χ : D → F k} (hχ : ValidChi χ)
    (v : F k) : WI (scale χ ∘ act (weyl r 1) ∘ folded (-r) v) := by
  have hm := (root_neg_iff _).mpr hr
  by_cases hv : pole k 0 v
  · have hi : integral (weyl r (1 : F k)) := by
      simp [integral,weyl,hr,hm,pole0_one]
    refine wi_terminal (u := []) (by simp [negWord]) hχ
      (integral_append hi (wi_integral_single hm hv)) ?_
    intro X
    simp only [Function.comp_apply,act_nil,act_append,act_cons]
  · have h0 : v ≠ 0 := by rintro rfl; exact hv pole0_zero
    refine wi_terminal (u := [(-r,χ (-r) * v⁻¹)]) (by simp [negWord,hm,hn])
      (hχ.mul (wi_power_chi r h0)) (wi_integral_single hr (wi_inv hv)) ?_
    intro X
    simp only [Function.comp_apply,wi_rank hr h0,scale_folded hχ,scale_mul,act_cons,act_nil]

lemma wi_n_tail {r : D} (hr : root r) (hn : -r ≤ 0) {χ : D → F k}
    (hχ : ValidChi χ) (z : F k) :
    WI (act (weyl r 1) ∘ folded (-r) z ∘ scale χ) := by
  refine wi_eq ?_ (wi_tail hr hn (hχ.refl hr) ((χ (-r))⁻¹*z))
  intro X
  simp only [Function.comp_apply,folded_scale hχ,wi_n_scale hr hχ]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME
variable {k : Type} [Field k] [CharP k 2]
  (reorder : ∀ (i : Fin 6) (w : W (F k)), negWord w →
    ∃ (u : W (F k)) (z : F k), away i u ∧ ∀ X : M (F k), act w X = act u (folded (-e i) z X))
include reorder

lemma wi_simple {f : M (F k) → M (F k)} (i : Fin 6) (hf : WI f) :
    WI (act (weyl (e i) 1) ∘ f) := by
  obtain ⟨w,χ,hw,hχ,hf⟩ := hf
  obtain ⟨u,z,hu,hz⟩ := reorder i w hw
  obtain ⟨v,hv,hv'⟩ := wi_away i u hu
  have hn : -e i ≤ 0 := neg_nonpos.mpr (by
    intro j
    change (0 : ℤ) ≤ e i j
    unfold e
    split <;> norm_num)
  refine wi_of_same (hf.left _) (wi_eq ?_ (wi_neg_word hv (wi_n_tail (root_e i) hn hχ z)))
  intro X
  simp only [Function.comp_apply,hz,hv']

lemma wi_step (r : D) (hr : root r) (z : F k) {f : M (F k) → M (F k)} (hf : WI f) :
    WI (folded r z ∘ f) := by
  induction r using (measure (fun r => (ht r).toNat)).wf.induction generalizing f with
  | h r ih =>
    rcases root_sign hr with hn|hp
    · have hu : negWord [(r,z)] := by simp [negWord,hr,hn]
      refine wi_eq ?_ (wi_neg_word hu hf)
      intro X
      rw [Function.comp_apply,Function.comp_apply,act_cons,act_nil]
    · obtain ⟨i,hi⟩ := wi_can_lower hr hp
      have he := root_e i
      have ht : (ht (reflect (e i) r)).toNat < (ht r).toNat := by
        have hh := wi_ht_pos hr hp
        rw [wi_reflect_ht]
        omega
      refine wi_eq ?_ (wi_simple reorder i
        (ih (reflect (e i) r) ht (wi_reflect_root he hr) (wi_simple reorder i hf)))
      intro X
      simp only [Function.comp_apply,wi_n_folded he (wi_reflect_root he hr),
        wi_reflect_inv he,wi_weyl_inv he]

theorem iwasawa_aux (w : W (F k)) (hw : valid w) :
    ∃ (u : W (F k)) (χ : D → F k), negWord u ∧ ValidChi χ ∧ same (act w) (act u ∘ scale χ) := by
  change WI (act w)
  induction w with
  | nil => exact wi_id
  | cons p w ih =>
    obtain ⟨hr,hw⟩ := List.forall_mem_cons.mp hw
    exact wi_eq (act_cons p w) (wi_step reorder p.1 hr p.2 (ih hw))

end Residual
end

namespace Residual
open RankOne QME

def negRt (r : D) : Prop := root r ∧ r ≤ 0

structure ClosedNeg (P : D → Prop) : Prop where
  neg : ∀ {r}, P r → negRt r
  refl : ∀ {r}, P r → P (flip r)
  more : ∀ {r s}, negRt r → P s → root (r+s) → P (r+s)

variable {r s : D}

lemma flip_add (r s : D) : flip (r+s) = flip r + flip s := by
  funext i
  fin_cases i <;> rfl

lemma negRt.flip {r : D} (h : negRt r) : negRt (QME.flip r) := by
  refine ⟨(pFlipRoot _).mpr h.1, ?_⟩
  intro i
  fin_cases i <;> simp only [QME.flip, Pi.zero_apply] <;> exact h.2 _

lemma negRt.ht_neg' (h : negRt r) : ht r < 0 := by
  apply lt_of_le_of_ne
  · exact Finset.sum_nonpos fun i _ => h.2 i
  · exact fun e => ht_zero_nonroot e h.1

lemma negRt.opp (hr : negRt r) (hs : negRt s) : s ≠ -r := by
  intro he
  have hn := hs.ht_neg'
  have hm := hr.ht_neg'
  rw [he, ht_neg] at hn
  omega

lemma negRt.join (hr : negRt r) (hs : negRt s) (ht : root (r+s)) : negRt (r+s) :=
  ⟨ht, add_nonpos hr.2 hs.2⟩

lemma cross_pair (r s : D) : b (flip r) s = b r (flip s) := by
  rw [← wi_flip_pair r (flip s), pFlipInv]

lemma not_both (hr : negRt r) (hs : negRt s)
    (fr : flip r ≠ r) (fs : flip s ≠ s) (h : root (r+s)) : ¬root (r+flip s) := by
  intro h'
  have h1 := (root_add_iff hr.1 hs.1).mp h
  have h2 := (root_add_iff hr.1 hs.flip.1).mp h'
  have h3 := wi_ortho hr.1 fr
  have h4 := wi_ortho hs.1 fs
  have hh : r + flip r + (s + flip s) ≠ 0 := by
    intro he
    have hht := congrArg ht he
    have := hr.ht_neg'
    have := hs.ht_neg'
    simp only [ht_add, wi_flip_ht, show ht 0 = 0 by simp [ht]] at hht
    omega
  have hp := b_pos hh
  rw [b_add_self, b_add_self, b_add_self, b_add_left, b_add_right, b_add_right,
    wi_flip_pair r s, cross_pair r s] at hp
  have ha : b r r = 2 := hr.1
  have hb : b s s = 2 := hs.1
  have hc : b (flip r) (flip r) = 2 := hr.flip.1
  have hd : b (flip s) (flip s) = 2 := hs.flip.1
  omega

variable {K : Type} [Field K] [CharP K 2]
omit [CharP K 2] in
lemma as_one (fr : flip r = r) (x : K) (X : M K) : folded r x X = T r x X := by
  rw [folded, ite_eq_left fr]

lemma as_two (hr : root r) (fr : flip r ≠ r) (x : K) (X : M K) :
    folded r x X = T r x (T (flip r) x X) := by
  rw [folded, ite_eq_right fr, pFoldComm _ hr]

lemma quiet (hr : negRt r) (hs : negRt s) (h : ¬root (r+s)) (x y : K) (X : M K) :
    T r x (T s y X) = T s y (T r x X) := T_commute hr.1 hs.1 (hr.opp hs) h x y X

lemma quiet_b (hr : negRt r) (hs : negRt s) (h : 0 ≤ b r s) (x y : K) (X : M K) :
    T r x (T s y X) = T s y (T r x X) :=
  quiet hr hs (fun e => by have := (root_add_iff hr.1 hs.1).mp e; omega) x y X

lemma quiet_fold (hr : negRt r) (hs : negRt s)
    (h : ¬root (r+s)) (h' : ¬root (r+flip s)) (x y : K) (X : M K) :
    folded r x (folded s y X) = folded s y (folded r x X) := by
  have g : ¬root (flip r + flip s) := by rw [← flip_add, pFlipRoot]; exact h
  have g' : ¬root (flip r + s) := by
    rw [root_add_iff hr.flip.1 hs.1, cross_pair]
    exact (mt (root_add_iff hr.1 hs.flip.1).mpr h')
  unfold folded
  split_ifs <;> simp only [quiet hr hs h, quiet hr hs.flip h',
    quiet hr.flip hs g', quiet hr.flip hs.flip g]

end Residual

namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D} {P : D → Prop}

def inside (P : D → Prop) (w : W K) : Prop := ∀ p ∈ w, P p.1

omit [Field K] [CharP K 2] in
lemma inside.one (x : K) (hr : P r) : inside P [(r,x)] := by
  intro p hp; rw [List.mem_singleton] at hp; exact hp ▸ hr

omit [Field K] [CharP K 2] in
lemma inside.push {w : W K} (hr : P r) (x : K) (hw : inside P w) :
    inside P ((r,x)::w) := List.forall_mem_cons.mpr ⟨hr,hw⟩

omit [Field K] [CharP K 2] in
lemma inside.append {w v : W K} (hw : inside P w) (hv : inside P v) :
    inside P (w++v) := fun p hp => (List.mem_append.mp hp).elim (hw p) (hv p)

def through (P : D → Prop) (r s : D) (x y : K) : Prop :=
  ∃ w : W K, inside P w ∧ ∀ X, folded r x (folded s y X) = act w (folded r x X)

lemma through_fixed (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r = r) (fs : flip s = s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  refine ⟨[(s,y),(r+s,x*y)], inside.push hs _ (inside.one _ (hP.more hr hs ht)), ?_⟩
  have h : flip (r+s) = r+s := by rw [flip_add,fr,fs]
  intro X
  simp only [act_cons, act_nil, as_one fr, as_one fs, as_one h]
  exact T_pair hr.1 (hP.neg hs).1 ht _ _ _

lemma through_left (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r = r) (fs : flip s ≠ s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  have hs' := hP.neg hs
  have hst := hP.more hr hs ht
  have hf : flip (r+s) = r+flip s := by rw [flip_add, fr]
  have ht' : root (r+flip s) := hf ▸ (pFlipRoot _).mpr ht
  have hn : flip (r+s) ≠ r+s := by rw [hf]; exact fun he => fs (add_left_cancel he)
  have hu : root (r+s+flip s) := by
    rw [root_add_iff ht hs'.flip.1, b_add_left, wi_ortho hs'.1 fs, add_zero]
    exact (root_add_iff hr.1 hs'.flip.1).mp ht'
  have huf : flip (r+s+flip s) = r+s+flip s := by
    rw [flip_add, hf, pFlipInv]; abel
  have hp := hP.more (hP.neg hst) (hP.refl hs) hu
  refine ⟨[(s,y), (r+s+flip s,x*y*y), (r+s,x*y)],
    inside.push hs _ (inside.push hp _ (inside.one _ hst)), ?_⟩
  intro X
  simp only [act_cons, act_nil, as_one fr, as_two hs'.1 fs, as_one huf, as_two ht hn, hf]
  rw [T_pair hr.1 hs'.1 ht, T_pair hr.1 hs'.flip.1 ht']
  rw [T_pair ht hs'.flip.1 hu]

lemma through_right (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r ≠ r) (fs : flip s = s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  have hs' := hP.neg hs
  have hst := hP.more hr hs ht
  have hf : flip (r+s) = flip r+s := by rw [flip_add, fs]
  have ht' : root (flip r+s) := hf ▸ (pFlipRoot _).mpr ht
  have hn : flip (r+s) ≠ r+s := by rw [hf]; exact fun he => fr (add_right_cancel he)
  have hu : root (r+(flip r+s)) := by
    rw [root_add_iff hr.1 ht', b_add_right, wi_ortho hr.1 fr, zero_add]
    exact (root_add_iff hr.1 hs'.1).mp ht
  have huf : flip (r+(flip r+s)) = r+(flip r+s) := by
    rw [flip_add, flip_add, pFlipInv, fs]; abel
  have hp := hP.more hr (hP.more hr.flip hs ht') hu
  refine ⟨[(s,y), (r+s,x*y), (r+(flip r+s),x*(x*y))],
    inside.push hs _ (inside.push hst _ (inside.one _ hp)), ?_⟩
  intro X
  simp only [act_cons, act_nil, as_two hr.1 fr, as_one fs, as_one huf, as_two ht hn, hf]
  rw [T_pair hr.flip.1 hs'.1 ht', T_pair hr.1 hs'.1 ht, T_pair hr.1 ht' hu]

end Residual

namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2] {r s : D} {P : D → Prop}

lemma through_both (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (fr : flip r ≠ r) (fs : flip s ≠ s) (ht : root (r+s)) (x y : K) :
    through P r s x y := by
  have hs' := hP.neg hs
  have hp := hP.more hr hs ht
  have ht' : root (flip r+flip s) := by rw [← flip_add,pFlipRoot]; exact ht
  have hcr := not_both hr hs' fr fs ht
  have hnn : 0 ≤ b r (flip s) := by
    have h1 := neg_one_le_b hr.1 hs'.flip.1 (hs'.flip.opp hr)
    have h2 := mt (root_add_iff hr.1 hs'.flip.1).mpr hcr
    omega
  have hnn' : 0 ≤ b (flip r) s := by rw [cross_pair]; exact hnn
  have hb1 : 0 ≤ b r (flip r + flip s) := by
    rw [b_add_right,wi_ortho hr.1 fr]
    omega
  have hb2 : 0 ≤ b (r+s) (flip s) := by
    rw [b_add_left,wi_ortho hs'.1 fs]
    omega
  have move (X : M K) :
      folded r x (folded s y X) =
        folded s y (T (r+s) (x*y) (T (flip (r+s)) (x*y) (folded r x X))) := by
    simp only [as_two hr.1 fr, as_two hs'.1 fs, flip_add]
    rw [quiet_b hr.flip hs' hnn', T_pair hr.flip.1 hs'.flip.1 ht', T_pair hr.1 hs'.1 ht,
      quiet hr hs'.flip hcr, quiet_b hr (hr.flip.join hs'.flip ht') hb1,
      quiet_b (hr.join hs' ht) hs'.flip hb2]
  by_cases hf : flip (r+s) = r+s
  · refine ⟨[(s,y)], inside.one _ hs, ?_⟩
    intro X
    rw [move, hf, T_add ht, CharTwo.add_self_eq_zero, T_zero, act_cons, act_nil]
  · refine ⟨[(s,y),(r+s,x*y)], inside.push hs _ (inside.one _ hp), ?_⟩
    intro X
    rw [move, act_cons, act_cons, act_nil, as_two ht hf]

lemma through_hit (hP : ClosedNeg P) (hr : negRt r) (hs : P s)
    (ht : root (r+s)) (x y : K) : through P r s x y := by
  by_cases fr : flip r = r
  · by_cases fs : flip s = s
    · exact through_fixed hP hr hs fr fs ht x y
    · exact through_left hP hr hs fr fs ht x y
  · by_cases fs : flip s = s
    · exact through_right hP hr hs fr fs ht x y
    · exact through_both hP hr hs fr fs ht x y

lemma through_any (hP : ClosedNeg P) (hr : negRt r) (hs : P s) (x y : K) :
    through P r s x y := by
  by_cases h : root (r+s)
  · exact through_hit hP hr hs h x y
  by_cases h' : root (r+flip s)
  · obtain ⟨w,hw,he⟩ := through_hit hP hr (hP.refl hs) h' x y
    refine ⟨w,hw,?_⟩
    intro X
    simpa only [folded_flip (hP.neg hs).1] using he X
  · refine ⟨[(s,y)], inside.one _ hs, ?_⟩
    intro X
    rw [act_cons,act_nil,quiet_fold hr (hP.neg hs) h h']

lemma push_list (hP : ClosedNeg P) (hr : negRt r) (x : K) {w : W K}
    (hw : inside P w) : ∃ u, inside P u ∧ ∀ X, folded r x (act w X) = act u (folded r x X) := by
  induction w with
  | nil => exact ⟨[],hw,fun _ => rfl⟩
  | cons p w ih =>
    obtain ⟨s,y⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    obtain ⟨u,hu,eu⟩ := ih hb
    obtain ⟨v,hv,ev⟩ := through_any hP hr (s:=s) ha x y
    refine ⟨v++u,hv.append hu,?_⟩
    intro X
    rw [act_cons,ev,eu,act_append]

end Residual

namespace Residual
open RankOne QME
variable {K : Type} [Field K] [CharP K 2]

def awayRt (i : Fin 6) (r : D) : Prop :=
  root r ∧ r ≤ 0 ∧ r ≠ -e i ∧ r ≠ -flip (e i)

lemma away_closed (i : Fin 6) : ClosedNeg (awayRt i) := by
  refine ⟨fun {_} h => ⟨h.1,h.2.1⟩, ?_, ?_⟩
  · intro r h
    have hr := negRt.flip (r:=r) ⟨h.1,h.2.1⟩
    refine ⟨hr.1,hr.2,?_,?_⟩
    · intro e'
      apply h.2.2.2
      rw [← pFlipNeg, ← e', pFlipInv]
    · intro e'
      apply h.2.2.1
      rw [← pFlipNeg] at e'
      rw [← pFlipInv r, e', pFlipInv]
  · intro r s hr hs he
    have hs' : negRt s := ⟨hs.1,hs.2.1⟩
    have hn : ht (r+s) < -1 := by
      rw [ht_add]
      have := hr.ht_neg'
      have := hs'.ht_neg'
      omega
    refine ⟨he,add_nonpos hr.2 hs.2.1,?_,?_⟩
    · intro eq
      rw [eq,ht_neg,ht_e] at hn
      omega
    · intro eq
      rw [eq,ht_neg,wi_flip_ht,ht_e] at hn
      omega

theorem reorder (i : Fin 6) (w : W K) (hw : negWord w) :
    ∃ (u : W K) (z : K), away i u ∧ ∀ X : M K, act w X = act u (folded (-e i) z X) := by
  induction w with
  | nil =>
    refine ⟨[],0,by simp [away],?_⟩
    intro X
    rw [folded_zero]
  | cons p w ih =>
    obtain ⟨r,x⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    have hr : negRt r := ha
    obtain ⟨u,z,hu,eu⟩ := ih hb
    by_cases h : r = -e i ∨ r = -flip (e i)
    · obtain ⟨v,hv,ev⟩ := push_list (away_closed i) hr x (w:=u) hu
      have hs := (root_neg_iff _).mpr (root_e i)
      have et (X : M K) : folded r x X = folded (-e i) x X := by
        rcases h with h|h
        · rw [h]
        · rw [h,← pFlipNeg,folded_flip hs]
      refine ⟨v,x+z,hv,?_⟩
      intro X
      rw [act_cons,eu,ev,et,folded_add hs]
    · push Not at h
      refine ⟨(r,x)::u,z,List.forall_mem_cons.mpr ⟨⟨hr.1,hr.2,h⟩,hu⟩,?_⟩
      intro X
      rw [act_cons,eu,act_cons]

end Residual

namespace Residual
open RankOne QME

theorem iwasawa {k : Type} [Field k] [CharP k 2] (w : W (F k)) (hw : valid w) :
    ∃ (u : W (F k)) (χ : D → F k), negWord u ∧ ValidChi χ ∧ same (act w) (act u ∘ scale χ) :=
  iwasawa_aux reorder w hw

end Residual

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

private lemma negFixT {d : D} (hd : root d) (hn : d 1 < 0) (z : K) :
    T d z (E (-θ)) = E (-θ) := by
  have he : d ≠ θ := by
    rintro rfl
    exact (by decide : ¬θ 1 < 0) hn
  have hf : ¬ root (d + -θ) := by
    rw [← sub_eq_add_neg, root_sub_iff hd root_theta,b_theta]
    omega
  rw [T_apply,br_EE _ _ hd root_nTheta,ite_eq_right (mt neg_inj.mp he.symm),
    E_nonroot _ hf,cf_E _ _ ((root_neg_iff _).mpr hd),ite_eq_right (mt neg_inj.mp he)]
  simp

lemma rad_fix {w : W K} (hw : rad w) : act w (E (-θ)) = E (-θ) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨⟨hp,hn⟩,hw⟩ := List.forall_mem_cons.mp hw
    rw [act_cons,ih hw,folded]
    split
    · exact negFixT hp hn _
    · rw [negFixT hp hn,negFixT ((pFlipRoot _).mpr hp) (show flip p.1 1 < 0 from hn)]

lemma rad_normal (r x y u z : K) : rad (P r x y u z) := by
  simp only [P,H,N,List.cons_append,List.nil_append,rad,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private lemma tor_step {p : K} (hp : p ≠ 0) (m : ℕ) (r : D) (z : K) (X : M K) :
    T r z (tor p m X) = tor p m (T r (p ^ (-shift m r)*z) X) := by
  rw [T_apply,T_apply,map_add,map_add,map_smul,map_smul,tor_preserves hp,tor_E,cf_tor,
    shift_neg,map_smul,LinearMap.smul_apply,smul_smul,smul_smul]
  have ht := zpow_ne_zero (shift m r) hp
  rw [zpow_neg]
  rw [show (p ^ shift m r)⁻¹ * z * p ^ shift m r = z by field_simp,
    show ((p ^ shift m r)⁻¹ * z) ^ 2 * cf (-r) X * p ^ shift m r =
      z^2 * ((p ^ shift m r)⁻¹ * cf (-r) X) by field_simp]

private lemma tor_folded {p : K} (hp : p ≠ 0) (m : ℕ) (r : D) (z : K) (X : M K) :
    folded r z (tor p m X) = tor p m (folded r (p ^ (-shift m r)*z) X) := by
  unfold folded
  split
  · exact tor_step hp _ _ _ _
  · rw [tor_step hp,tor_step hp]
    rfl

def twisted (p : K) (m : ℕ) (w : W K) : W K :=
  w.map fun q => (q.1,p ^ (-shift m q.1)*q.2)

lemma act_tor {p : K} (hp : p ≠ 0) (m : ℕ) (w : W K) (X : M K) :
    act w (tor p m X) = tor p m (act (twisted p m w) X) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [act_cons,ih,tor_folded hp]
    unfold twisted
    rw [List.map_cons,act_cons]

lemma tor_inj {p : K} (hp : p ≠ 0) (m : ℕ) : Function.Injective (tor p m) := by
  intro X Y h
  have hf := congrArg Prod.fst h
  refine M_ext hf ?_
  intro r _
  have hc := congrArg (cf r) h
  rw [cf_tor,cf_tor] at hc
  exact mul_left_cancel₀ (zpow_ne_zero _ hp) hc

variable {k : Type} [Field k] [CharP k 2]

def fixes (m : ℕ) (w : W (F k)) : Prop :=
  same (act w ∘ tor (t k) m) (tor (t k) m)

lemma fixes_of_integral {m : ℕ} {w : W (F k)}
    (h : integral (twisted (t k) m w)) : fixes m w := by
  have he : act w ∘ tor (t k) m = tor (t k) m ∘ act (twisted (t k) m w) :=
    funext fun X => act_tor val_t_ne m w X
  rw [fixes,he]
  exact same.act_right _ h

omit [CharP k 2] in
lemma fixes_test {m : ℕ} {w : W (F k)} (h : fixes m w)
    {X : M (F k)} (hX : X ∈ base k) : act (twisted (t k) m w) X ∈ base k := by
  have he : act w (tor (t k) m X) ∈ tor (t k) m '' base k := by
    unfold fixes same at h
    rw [← h]
    exact ⟨X,hX,rfl⟩
  obtain ⟨Y,hY,hEq⟩ := he
  rw [act_tor val_t_ne] at hEq
  rwa [← tor_inj val_t_ne m hEq]

lemma scaled_mem_rad {w : W (F k)} (hw : rad w) (m j : ℕ) :
    scaled k j ∈ (act w ∘ tor (t k) m) '' base k ↔ j ≤ m := by
  have hv : valid w := fun p hp => (hw p hp).1
  have he : act w (scaled k j) = scaled k j := by
    rw [scaled,map_smul,rad_fix hw]
  constructor
  · rintro ⟨X,hX,h⟩
    rw [Function.comp_apply] at h
    have hy := congrArg (act w.reverse) (h.trans he.symm)
    rw [act_inv hv,act_inv hv] at hy
    have hc := congrArg (cf (-θ)) hy
    rw [cf_tor,shift_neg,shift_theta,scaled,map_smul,cf_E _ _ root_nTheta,ite_eq_left rfl,
      smul_eq_mul,mul_one,zpow_neg,zpow_natCast,zpow_neg,zpow_natCast] at hc
    apply pole_mono_inv (k := k) (m := j) m
    rw [pole_scale_iff,← hc,mul_inv_cancel_left₀ (pow_ne_zero _ val_t_ne)]
    exact hX.2.2 _
  · intro hj
    refine ⟨t k ^ (m-j) • E (-θ),
      base_smul (pole0_pow (pole0_ι _) _) (negTheta_mem_base k),?_⟩
    rw [Function.comp_apply]
    rw [map_smul,tor_E,shift_neg,shift_theta,smul_smul,← zpow_natCast,
      ← zpow_add₀ val_t_ne,show ((m-j : ℕ) : ℤ) + -(m:ℤ) = -(j:ℤ) by omega]
    exact he

lemma scaled_mem (r : F k) (m : ℕ) (x y z : F k) (j : ℕ) :
    scaled k j ∈ G r m x y z '' base k ↔ j ≤ m := by
  rw [G,LinearMap.coe_comp]
  have hw := rad_normal r x y (if m = 1 then r⁻¹ else 0) z
  generalize P r x y (if m = 1 then r⁻¹ else 0) z = w at hw ⊢
  exact scaled_mem_rad hw m j

end Residual
end

noncomputable section
namespace Residual
open QME RankOne
variable {k : Type} [Field k]

def limit (d : ℤ) (x : F k) := pole k 0 (t k ^ d * x)

def criteria (r : F k) (m : ℕ) (f : Fin 14 → F k) : Prop :=
  (∀ i, limit (shift m (a i)) ((if i = 0 then 1 else 0) + L r f i)) ∧ pole k m (Q r f)

def bounded (m : ℕ) (f : Fin 14 → F k) : Prop :=
  ∀ i, limit (shift m (a i)) (f i)

variable {d e : ℤ} {x y r : F k}

lemma limit_zero (d : ℤ) : limit (k := k) d 0 := by
  rw [limit,mul_zero]
  exact pole0_zero

lemma limit_nat (m : ℕ) (x : F k) : limit (m:ℤ) x ↔ pole k m x := by
  rw [limit,zpow_natCast,pole_scale_iff (m := m)]

lemma limit_zero_iff (x : F k) : limit 0 x ↔ pole k 0 x := by
  rw [limit,zpow_zero,one_mul]

lemma limit.add (hx : limit d x) (hy : limit d y) : limit d (x+y) := by
  rw [limit,mul_add]
  exact pole0_add hx hy

lemma limit.mul (hx : limit d x) (hy : limit e y) : limit (d+e) (x*y) := by
  rw [limit,zpow_add₀ val_t_ne,mul_mul_mul_comm]
  exact pole0_mul hx hy

lemma limit.reg_mul (hx : limit d x) (hy : pole k 0 y) : limit d (x*y) := by
  rw [limit,← mul_assoc]
  exact pole0_mul hx hy

lemma limit.mono (hx : limit d x) (he : d ≤ e) : limit e x := by
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr he)
  rw [limit,show e = (n:ℤ) + d by omega,zpow_add₀ val_t_ne,zpow_natCast,mul_assoc]
  exact pole0_mul (pole0_pow (pole0_ι _) n) hx

lemma limit_of_reg (hd : 0 ≤ d) (hx : pole k 0 x) : limit d x :=
  ((limit_zero_iff x).mpr hx).mono hd

lemma limit_t : limit (-1) (t k) := by
  rw [limit,zpow_neg_one,inv_mul_cancel₀ val_t_ne]
  exact pole0_one

lemma limit_r (hr1 : pole k 0 (r/t k)) : limit (-1) r := by
  rwa [limit,zpow_neg_one,mul_comm,← div_eq_mul_inv]

lemma limit_inv (hr2 : pole k 0 (t k/r)) : limit 1 r⁻¹ := by
  rwa [limit,zpow_one,← div_eq_mul_inv]

lemma limit.mul_r (hx : limit d x) (hr1 : pole k 0 (r/t k)) : limit (d-1) (r*x) := by
  rw [show d-1 = -1+d by omega]
  exact (limit_r hr1).mul hx

lemma limit.div_r (hx : limit d x) (hr2 : pole k 0 (t k/r)) : limit (d+1) (x/r) := by
  rw [div_eq_mul_inv]
  exact hx.mul (limit_inv hr2)

lemma limit.cancel_r (hx : limit d (r*x)) (hr : r ≠ 0) (hr2 : pole k 0 (t k/r)) :
    limit (d+1) x := by
  simpa only [mul_div_cancel_left₀ _ hr] using hx.div_r hr2

lemma limit.square (hx : limit d x) : limit (d+d) (x^2) := by rw [sq]; exact hx.mul hx

lemma pole_limit_inv (d : ℤ) : limit (k:=k) d 1 ↔ 0 ≤ d := by
  refine ⟨fun h => ?_,fun h => limit_of_reg h pole0_one⟩
  by_contra! hn
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
  have he : d = -(p:ℤ) := by omega
  rw [limit,he,zpow_neg,zpow_natCast,mul_one] at h
  have hb := pole_mono_inv 0 h
  omega

lemma degree_shift (m : ℕ) (i : Fin 14) :
    shift m (a i) = (m / 2 : ℕ) + (m % 2 : ℕ) * (a i 0 - 1) := by
  rw [shift,grade_a i,mul_one]
  split
  · next h => rw [h]; simp
  · next h => rw [show m % 2 = 1 by omega]; simp

lemma limit_twisted {m : ℕ} {s : D} :
    pole k 0 (t k ^ (-shift m (-s))*x) ↔ limit (shift m s) x := by
  rw [shift_neg,neg_neg]; rfl

lemma twist_nf {m : ℕ} {f : Fin 14 → F k} (hf : bounded m f) :
    integral (twisted (t k) m (nf f)) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact ⟨root_neg_a _,limit_twisted.mpr (hf _)⟩

lemma twist_P {m : ℕ} {z : F k} (h : bounded m (wt (P r x y 0 z))) (hz : pole k m z) :
    integral (twisted (t k) m (P r x y 0 z)) := by
  rw [wt_P] at h
  simp only [twisted,P,H,N,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    integral,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    root_neg_a,root_nTheta,limit_twisted,true_and]
  exact ⟨h 0,h 9,h 10,h 3,h 4,h 13,limit_zero _,by rwa [shift_theta,limit_nat]⟩

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable (k : Type) [Field k]

def probe (s : D) : M (F k) :=
  (0, fun r => if r.1 = s ∨ flip r.1 = s then 1 else 0)

lemma probe_cf (d s : D) (hd : root d) :
    cf d (probe k s) = if d = s ∨ flip d = s then 1 else 0 := cf_apply d hd _

lemma probe_base (s : D) : probe k s ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun d => ?_⟩,fun i => pole0_zero,fun d => ?_⟩
  · by_cases hd : root d
    · rw [probe_cf _ _ _ ((pFlipRoot _).mpr hd),probe_cf _ _ _ hd,pFlipInv]
      simp only [or_comm]
    · rw [cf_nonroot _ (mt (pFlipRoot _).mp hd),cf_nonroot _ hd]
  · by_cases hd : root d
    · rw [probe_cf _ _ _ hd]
      split
      · exact pole0_one
      · exact pole0_zero
    · rw [cf_nonroot _ hd]
      exact pole0_zero

lemma probe_zero (d s : D) (h : d 1 ≠ s 1) : cf d (probe k s) = 0 := by
  by_cases hd : root d
  · rw [probe_cf _ _ _ hd]
    exact ite_eq_right (fun H => h (H.elim (fun he => congrFun he 1) (fun he => congrFun he 1)))
  · exact cf_nonroot _ hd _

lemma probe_a (i j : Fin 14) : cf (a i) (probe k (a j)) = if i = j then 1 else 0 := by
  have he := pick_a j i
  rw [pick,pFlipNeg,neg_inj,neg_inj] at he
  rw [probe_cf _ _ _ (root_a _)]
  simp only [he]

lemma probe_theta : cf θ (probe k θ) = 1 := by
  rw [probe_cf _ _ _ root_theta,ite_eq_left (Or.inl rfl)]

end Residual
end

noncomputable section
namespace Residual
open RankOne QME

def βL : D := ![1,0,1,0,0,0]
def γL : D := ![1,0,1,1,1,0]
def αL : D := ![0,0,1,1,0,0]

variable {K : Type} [Field K]

def crossL (f u d h g i : K) : W K :=
  [(-ρ,i),(-γL,g),(-rb,h),(-rc,d),(-βL,u),(-e 0,f)]

def triL (x y z : K) : W K := [(-αL,z),(-e 2,y),(-e 3,x)]

def testL {k : Type} [Field k] (r : F k) (χ : D → F k) (w : W (F k)) (s : D) : F k :=
  Ψ r (act w (scale χ (probe k s)))

end Residual
end

namespace Residual
open RankOne QME

def leviAt : Fin 9 → D := ![-e 3, -e 2, -αL, -e 0, -βL, -rc, -rb, -γL, -ρ]

def lmark (s : D) (i : Fin 9) := s = leviAt i ∨ flip s = leviAt i

instance (s : D) (i : Fin 9) : Decidable (lmark s i) :=
  inferInstanceAs (Decidable (s = leviAt i ∨ flip s = leviAt i))

lemma lmark_flip (s : D) (i : Fin 9) : lmark (flip s) i ↔ lmark s i := by
  simp only [lmark,pFlipInv,or_comm]

lemma levi_root (i : Fin 9) : root (leviAt i) := by revert i; decide +kernel

set_option maxHeartbeats 2500000 in
lemma levi_class {s : D} (hs : negRt s) (h : s 1 = 0) : ∃ i, lmark s i := by
  by_cases he : ∃ i, -s = e i
  · obtain ⟨i,hi⟩ := he
    have hu : ∀ j, (-e j) 1 = 0 → ∃ l, lmark (-e j) l := by decide +kernel
    rw [neg_eq_iff_eq_neg.mp hi] at h ⊢
    exact hu i h
  push Not at he
  have hl : ∃ i, root (-s - e i) := by
    by_contra! hh
    have hz := neg_inj.mp (root_minimal ((root_neg_iff s).mpr hs.1) hh he)
    have hθ := theta_pos 1
    rw [hz] at h
    omega
  obtain ⟨j,hj⟩ := hl
  have hj' : root (s+e j) := by
    rw [← root_neg_iff,neg_add,← sub_eq_add_neg]
    exact hj
  have hn : negRt (s+e j) := by
    refine ⟨hj',?_⟩
    rcases root_sign hj' with hh|hh
    · exact hh
    · have ht : 0 ≤ ht (s+e j) := Finset.sum_nonneg fun i _ => hh i
      rw [ht_add,ht_e] at ht
      have := hs.ht_neg'
      exact (ht_zero_nonroot (by rw [ht_add,ht_e];omega) hj').elim
  have h' : (s+e j) 1 = 0 := by
    apply le_antisymm (hn.2 1)
    rw [Pi.add_apply,h]
    simp [e]
    split <;> omega
  have back : ∀ i j, root (leviAt i-e j) → (leviAt i-e j) 1 = 0 →
      ∃ l, lmark (leviAt i-e j) l := by decide +kernel
  have back' : ∀ i j, root (flip (leviAt i)-e j) → (flip (leviAt i)-e j) 1 = 0 →
      ∃ l, lmark (flip (leviAt i)-e j) l := by decide +kernel
  obtain ⟨i,hi⟩ := levi_class hn h'
  have h0 : root (s+e j-e j) := by simpa using hs.1
  have h1 : (s+e j-e j) 1 = 0 := by simpa using h
  suffices ∃ l, lmark (s+e j-e j) l by simpa using this
  rcases hi with hi|hi
  · rw [hi] at h0 h1 ⊢
    exact back i j h0 h1
  · have hi' : s+e j = flip (leviAt i) := by rw [← hi,pFlipInv]
    rw [hi'] at h0 h1 ⊢
    exact back' i j h0 h1
termination_by (-ht s).toNat
decreasing_by
  have := hs.ht_neg'
  rw [ht_add,ht_e]
  omega

set_option maxHeartbeats 2500000 in
lemma levi_deeper {r s : D} {i j : Fin 9} (hi : lmark r i) (hj : lmark s j)
    (ht : root (r+s)) : ∃ l, j < l ∧ lmark (r+s) l := by
  have step : ∀ a b, root (leviAt a+leviAt b) →
      ∃ l, b < l ∧ lmark (leviAt a+leviAt b) l := by decide +kernel
  have step' : ∀ a b, root (flip (leviAt a)+leviAt b) →
      ∃ l, b < l ∧ lmark (flip (leviAt a)+leviAt b) l := by decide +kernel
  have go {p q : D} (hp : lmark p i) (hq : q = leviAt j) (h : root (p+q)) :
      ∃ l, j < l ∧ lmark (p+q) l := by
    rw [hq] at h ⊢
    rcases hp with hp|hp
    · rw [hp] at h ⊢
      exact step i j h
    · have hf : p = flip (leviAt i) := by rw [← hp,pFlipInv]
      rw [hf] at h ⊢
      exact step' i j h
  rcases hj with hj|hj
  · exact go hi hj ht
  · have hh := go ((lmark_flip _ _).mpr hi) hj (by rw [← flip_add,pFlipRoot];exact ht)
    simpa only [← flip_add,lmark_flip] using hh

end Residual

namespace Residual
open RankOne QME

def restL (n : ℕ) (s : D) : Prop :=
  negRt s ∧ (s 1 < 0 ∨ ∃ i : Fin 9, n ≤ i.val ∧ lmark s i)

lemma rest_closed (n : ℕ) : ClosedNeg (restL n) := by
  refine ⟨fun {_} h => h.1, ?_, ?_⟩
  · rintro s ⟨hs,h|⟨i,hi,hj⟩⟩
    · exact ⟨hs.flip,Or.inl h⟩
    · exact ⟨hs.flip,Or.inr ⟨i,hi,(lmark_flip _ _).mpr hj⟩⟩
  · intro r s hr hs ht
    refine ⟨hr.join hs.1 ht,?_⟩
    have hr' : r 1 ≤ 0 := hr.2 1
    have hs' : s 1 ≤ 0 := hs.1.2 1
    by_cases h : (r+s) 1 < 0
    · exact Or.inl h
    rw [Pi.add_apply] at h
    obtain ⟨i,hi⟩ := levi_class hr (by omega)
    obtain h'|⟨j,hj,hj'⟩ := hs.2
    · omega
    obtain ⟨l,hl,hm⟩ := levi_deeper hi hj' ht
    exact Or.inr ⟨l,by omega,hm⟩

variable {K : Type} [Field K] [CharP K 2]

lemma levi_collect (i : Fin 9) (w : W K) (hw : inside (restL i.val) w) :
    ∃ (v : W K) (x : K), inside (restL (i.val+1)) v ∧
      ∀ X, act w X = act v (folded (leviAt i) x X) := by
  induction w with
  | nil =>
    refine ⟨[],0,by simp [inside],?_⟩
    intro X
    rw [folded_zero]
  | cons p w ih =>
    obtain ⟨s,y⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    have hs : restL i.val s := ha
    obtain ⟨v,x,hv,ev⟩ := ih hb
    by_cases h : lmark s i
    · obtain ⟨u,hu,eu⟩ := push_list (rest_closed _) hs.1 y hv
      have et (X : M K) : folded s y X = folded (leviAt i) y X := by
        rcases h with h|h
        · rw [h]
        · rw [← h, folded_flip hs.1.1]
      refine ⟨u,y+x,hu,?_⟩
      intro X
      rw [act_cons,ev,eu,et,folded_add (levi_root i)]
    · have hc : restL (i.val+1) s := by
        refine ⟨hs.1,?_⟩
        rcases hs.2 with hn|⟨j,hj,hm⟩
        · exact Or.inl hn
        · have hn : i ≠ j := fun he => h (he.symm ▸ hm)
          exact Or.inr ⟨j,by omega,hm⟩
      refine ⟨(s,y)::v,x,inside.push hc y hv,?_⟩
      intro X
      rw [act_cons,ev,act_cons]

theorem levi_sort (w : W K) (hw : negWord w) :
    ∃ (u : W K) (f b' d h g i x y z : K), rad u ∧ ∀ X,
      act w X = act u (act (crossL f b' d h g i ++ triL x y z) X) := by
  have h0 : inside (restL 0) w := by
    intro p hp
    have hr : negRt p.1 := hw p hp
    refine ⟨hr,?_⟩
    rcases lt_or_eq_of_le (show p.1 1 ≤ 0 from hr.2 1) with h|h
    · exact Or.inl h
    obtain ⟨j,hj⟩ := levi_class hr h
    exact Or.inr ⟨j,Nat.zero_le _,hj⟩
  obtain ⟨v1,x,h1,e1⟩ := levi_collect 0 w h0
  obtain ⟨v2,y,h2,e2⟩ := levi_collect 1 v1 h1
  obtain ⟨v3,z,h3,e3⟩ := levi_collect 2 v2 h2
  obtain ⟨v4,f,h4,e4⟩ := levi_collect 3 v3 h3
  obtain ⟨v5,b',h5,e5⟩ := levi_collect 4 v4 h4
  obtain ⟨v6,d,h6,e6⟩ := levi_collect 5 v5 h5
  obtain ⟨v7,h,h7,e7⟩ := levi_collect 6 v6 h6
  obtain ⟨v8,g,h8,e8⟩ := levi_collect 7 v7 h7
  obtain ⟨u,i,h9,e9⟩ := levi_collect 8 v8 h8
  refine ⟨u,f,b',d,h,g,i,x,y,z,?_,?_⟩
  · intro p hp
    have hs : restL 9 p.1 := h9 p hp
    refine ⟨hs.1.1,?_⟩
    rcases hs.2 with h'|⟨j,hj,_⟩
    · exact h'
    · omega
  · intro X
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9]
    simp only [act_append,crossL,triL,act_cons,act_nil]
    rfl

end Residual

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

variable {k : Type} [Field k]
variable {n m : ℤ} {x y : F k}

def atOrder (d : ℤ) (x : F k) : Prop := limit (-d) x ∧ limit d x⁻¹

lemma atOrder.mul (hx : atOrder n x) (hy : atOrder m y) : atOrder (n+m) (x*y) := by
  rw [atOrder,neg_add,mul_inv]
  exact ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩

lemma atOrder.inv (hx : atOrder n x) : atOrder (-n) x⁻¹ := by
  rw [atOrder,neg_neg,inv_inv]
  exact ⟨hx.2,hx.1⟩

lemma atOrder.div (hx : atOrder n x) (hy : atOrder m y) : atOrder (n-m) (x/y) := by
  rw [sub_eq_add_neg,div_eq_mul_inv]
  exact hx.mul hy.inv

lemma atOrder.zpow (hx : atOrder n x) (z : ℤ) : atOrder (n*z) (x^z) := by
  have hi : pole k 0 (t k ^ (-n)*x)⁻¹ := by
    rw [mul_inv,zpow_neg,inv_inv]
    exact hx.2
  have hu : pole k 0 (t k ^ n*x⁻¹)⁻¹ := by
    rw [mul_inv,inv_inv,←zpow_neg]
    exact hx.1
  have h1 := pole0_zpow hx.1 hi z
  have h2 := pole0_zpow hx.2 hu z
  simp only [mul_zpow,←zpow_mul,neg_mul,inv_zpow] at h1 h2
  exact ⟨h1,h2⟩

lemma atOrder.bound (h : atOrder n x) (hx : x ≠ 0) (hxy : pole k 0 (x*y)) :
    limit n y := by
  simpa only [inv_mul_cancel_left₀ hx] using h.2.reg_mul hxy

lemma atOrder.reg_iff (h : atOrder n x) (hx : x ≠ 0) : pole k 0 x ↔ 0 ≤ n := by
  constructor
  · intro hp
    exact (pole_limit_inv _).mp (h.bound hx (by rwa [mul_one]))
  · intro hn
    exact (limit_zero_iff _).mp (h.1.mono (by omega))

lemma atOrder_t : atOrder 1 (t k) := by
  refine ⟨limit_t,?_⟩
  rw [limit,zpow_one,mul_inv_cancel₀ val_t_ne]; exact pole0_one

lemma atOrder_ι {u : O k} (hu : u ≠ 0) : atOrder u.order.toNat (ι k u) := by
  have hreg : IsUnit u.divXPowOrder := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hu))
  have h0 : atOrder 0 (ι k u.divXPowOrder) := by
    rw [atOrder,neg_zero,limit_zero_iff,limit_zero_iff]
    obtain ⟨g,hg⟩ := hreg.exists_right_inv
    refine ⟨pole0_ι _,g,?_⟩
    rw [pow_zero,one_mul]
    apply mul_left_cancel₀ (hreg.map (ι k)).ne_zero
    rw [mul_inv_cancel₀ (hreg.map (ι k)).ne_zero,←map_mul,hg,map_one]
  have h := ((atOrder_t (k:=k)).zpow u.order.toNat).mul h0
  rw [one_mul,add_zero,zpow_natCast,t,←map_pow,←map_mul,PowerSeries.X_pow_order_mul_divXPowOrder] at h
  exact h

lemma atOrder_exists (h : x ≠ 0) : ∃ n, atOrder n x := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (O k) x
  have hp : p ≠ 0 := by intro he; rw [he,map_zero,zero_div] at h; exact h rfl
  exact ⟨_,(atOrder_ι hp).div (atOrder_ι (nonZeroDivisors.ne_zero hq))⟩

end Residual
end
