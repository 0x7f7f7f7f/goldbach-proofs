import Conjectures.Bsd.PortNeutralUnitary.A43

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Approx.Polarize.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
namespace Polarize
open Sheet Ob Arr Sheet.Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle]

structure Frame (X Y : C.Ob) (A B P : C.Cut) where
  a : A ≤ X.full
  b : B ≤ X.full
  h : P ≤ Y.full
  p : C.Arr
  i : C.Arr
  s : C.Arr
  dp : (Sheet.Arr.On p Y X)
  di : (Sheet.Arr.On i X Y)
  ds : (Sheet.Arr.On s X Y)
  mono : i.Mono
  pi : (Sheet.Arr.comp p i) = X.zero X
  ps : (Sheet.Arr.comp p s) = X.id
  ini : i.map A ≤ P
  outp : B ≤ p.map P
variable {X Y : C.Ob} {A B P : C.Cut}

def square (hA : A ≤ X.full) :
    Frame (X * X) (X * ((Sheet.HasPlus.plus X X))) (A * A) (A * X.full ⊔ X.full * A)
      (A * ((Sheet.HasPlus.plus X X)).full) := by
  let s := X.id * (X.inl X)
  let t := (Sheet.Arr.comp (X.id * (X.inr X)) (X.swap X))
  let q := X.id * X.fst X
  let p := q + ((Sheet.Arr.comp (X.swap X) (X.id * X.snd X)))
  have qs : (Sheet.Arr.comp q s) = (X*X).id := by
    unfold q s
    (focus (rewrite [← id_mul_comp, fst_inl, id_mul]; rotate_left; exact Eq.trans (tgt_inlP X X) (Eq.symm (src_fstP X X)); try with_reducible rfl))
  have qt : (Sheet.Arr.comp q t) = (X*X).zero (X*X) := by
    unfold q t
    (focus (rewrite [← comp_assoc, ← id_mul_comp, fst_inr]; rotate_left; exact Eq.trans (tgt_inrP X X) (Eq.symm (src_fstP X X)); try with_reducible rfl))
    simp
  have ps : (Sheet.Arr.comp p s) = (X*X).id := by
    unfold p
    (focus (rewrite [add_comp, qs, comp_assoc]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (X.fst X)) (Eq.trans (congrArg (fun x => x * (X.fst X).src) (src_id X)) (congrArg (fun x => X * x) (src_fstP X X)))) (Eq.symm (Eq.trans (src_comp (X.swap X) (X.id * X.snd X)) (Eq.trans (src_mul X.id (X.snd X)) (Eq.trans (congrArg (fun x => x * (X.snd X).src) (src_id X)) (congrArg (fun x => X * x) (src_sndP X X)))))), Eq.trans (Eq.trans (tgt_mul X.id (X.fst X)) (Eq.trans (congrArg (fun x => x * (X.fst X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_fst X X)))) (Eq.symm (Eq.trans (tgt_comp (X.swap X) (X.id * X.snd X)) (tgt_swap X X)))⟩; try with_reducible rfl))
    unfold s
    (focus (rewrite [← id_mul_comp, snd_inl]; rotate_left; exact Eq.trans (tgt_inlP X X) (Eq.symm (src_sndP X X)); try with_reducible rfl))
    simp [add_zero_arr]
  have pt : (Sheet.Arr.comp p t) = (X*X).id := by
    unfold p
    (focus (rewrite [add_comp, qt, comp_assoc]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (X.fst X)) (Eq.trans (congrArg (fun x => x * (X.fst X).src) (src_id X)) (congrArg (fun x => X * x) (src_fstP X X)))) (Eq.symm (Eq.trans (src_comp (X.swap X) (X.id * X.snd X)) (Eq.trans (src_mul X.id (X.snd X)) (Eq.trans (congrArg (fun x => x * (X.snd X).src) (src_id X)) (congrArg (fun x => X * x) (src_sndP X X)))))), Eq.trans (Eq.trans (tgt_mul X.id (X.fst X)) (Eq.trans (congrArg (fun x => x * (X.fst X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_fst X X)))) (Eq.symm (Eq.trans (tgt_comp (X.swap X) (X.id * X.snd X)) (tgt_swap X X)))⟩; try with_reducible rfl))
    unfold t
    (focus (rewrite [← comp_assoc (X.id * X.snd X), ← id_mul_comp, snd_inr, ← id_mul]; rotate_left; exact Eq.trans (tgt_inrP X X) (Eq.symm (src_sndP X X)); try with_reducible rfl))
    simp
    (focus (rewrite [add_comm_of, add_zero_arr]; rotate_left; exact par_iff.mpr ⟨Eq.trans (src_zero (X * X) (X * X)) (Eq.symm (src_id (X * X))), Eq.trans (tgt_zero (X * X) (X * X)) (Eq.symm (tgt_id (X * X)))⟩; try with_reducible rfl))
  have ms : s.map (A * X.full) ≤ A * ((Sheet.HasPlus.plus X X)).full := by
    unfold s
    (focus (rewrite [map_id_mul]; rotate_left; exact hA; exact Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_inl X X)) (le_refl X.full); try with_reducible rfl))
    exact mul_le_mul' le_rfl ((X.inl X).map_le_full _)
  have mt : t.map (X.full * A) ≤ A * ((Sheet.HasPlus.plus X X)).full := by
    unfold t
    (focus (rewrite [map_comp, map_swap_mul, map_id_mul]; rotate_left; exact hA; exact Eq.mpr (congrArg (fun x => X.full ≤ x.full) (src_inr X X)) (le_refl X.full); exact le_refl X.full; exact hA; try with_reducible rfl))
    exact mul_le_mul' le_rfl ((X.inr X).map_le_full _)
  refine ⟨by exact mul_le_full hA hA, by exact sup_le (mul_le_full hA (le_refl X.full)) (mul_le_full (le_refl X.full) hA), by exact mul_le_full hA (le_refl (HasPlus.plus X X).full), p, s + -t, s, by exact on_iff.mpr ⟨Eq.trans (src_add q ((X.swap X).comp (X.id * X.snd X))) (Eq.trans (src_mul X.id (X.fst X)) (Eq.trans (congrArg (fun x => x * (X.fst X).src) (src_id X)) (congrArg (fun x => X * x) (src_fstP X X)))), Eq.trans (tgt_add q ((X.swap X).comp (X.id * X.snd X))) (Eq.trans (tgt_mul X.id (X.fst X)) (Eq.trans (congrArg (fun x => x * (X.fst X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_fst X X))))⟩, by exact on_iff.mpr ⟨Eq.trans (src_add s (-t)) (Eq.trans (src_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).src) (src_id X)) (congrArg (fun x => X * x) (src_inl X X)))), Eq.trans (tgt_add s (-t)) (Eq.trans (tgt_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inlP X X))))⟩, by exact on_iff.mpr ⟨Eq.trans (src_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).src) (src_id X)) (congrArg (fun x => X * x) (src_inl X X))), Eq.trans (tgt_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inlP X X)))⟩, ?_, ?_, ps, ?_, sup_le ?_ ?_⟩
  · apply Mono.of_comp (g := q)
    (focus (rewrite [comp_add, qs, comp_neg, qt]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).src) (src_id X)) (congrArg (fun x => X * x) (src_inl X X)))) (Eq.symm (Eq.trans (src_neg t) (Eq.trans (src_comp (X.id * X.inr X) (X.swap X)) (src_swap X X)))), Eq.trans (Eq.trans (tgt_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inlP X X)))) (Eq.symm (Eq.trans (tgt_neg t) (Eq.trans (tgt_comp (X.id * X.inr X) (X.swap X)) (Eq.trans (tgt_mul X.id (X.inr X)) (Eq.trans (congrArg (fun x => x * (X.inr X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inrP X X)))))))⟩; try with_reducible rfl))
    rw [show -((X*X).zero (X*X)) = (X*X).zero (X*X) from ?_, add_zero_arr]
    · simp
    · exact Arr.ext rfl rfl fun _ => by simp
  · (focus (rewrite [comp_add, ps, comp_neg, pt, add_neg_arr]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).src) (src_id X)) (congrArg (fun x => X * x) (src_inl X X)))) (Eq.symm (Eq.trans (src_neg t) (Eq.trans (src_comp (X.id * X.inr X) (X.swap X)) (src_swap X X)))), Eq.trans (Eq.trans (tgt_mul X.id (X.inl X)) (Eq.trans (congrArg (fun x => x * (X.inl X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inlP X X)))) (Eq.symm (Eq.trans (tgt_neg t) (Eq.trans (tgt_comp (X.id * X.inr X) (X.swap X)) (Eq.trans (tgt_mul X.id (X.inr X)) (Eq.trans (congrArg (fun x => x * (X.inr X).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_inrP X X)))))))⟩; try with_reducible rfl))
    simp
  · refine (map_add_le ..).trans (sup_le ((s.map_mono (mul_le_mul' le_rfl hA)).trans ms) ?_)
    rw [map_neg_arr]
    exact (t.map_mono (mul_le_mul' hA le_rfl)).trans mt
  · have := p.map_mono ms
    rwa [← map_comp, ps, map_id, inf_eq_left.mpr (by exact mul_le_full hA (le_refl X.full))] at this
  · have := p.map_mono mt
    rwa [← map_comp, pt, map_id, inf_eq_left.mpr (by exact mul_le_full (le_refl X.full) hA)] at this

def Frame.mul [C.FlatRects] (F : Frame X Y A B P) (S : C.Ob) :
    Frame (X*S) (Y*S) (A*S.full) (B*S.full) (P*S.full) := by
  rcases F with ⟨_,_,_,p,i,s,_,_,_,m,hpi,hps,ini,outp⟩
  refine ⟨by (expose_names; exact mul_le_full h (le_refl S.full)), by (expose_names; exact mul_le_full b (le_refl S.full)), by (expose_names; exact mul_le_full h_1 (le_refl S.full)), p*S.id, i*S.id, s*S.id, by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_mul p S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (on_iff.mp dp).left) (congrArg (fun x => Y * x) (src_id S))), Eq.trans (tgt_mul p S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (on_iff.mp dp).right) (congrArg (fun x => X * x) (tgt_id S)))⟩), by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_mul i S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (on_iff.mp di).left) (congrArg (fun x => X * x) (src_id S))), Eq.trans (tgt_mul i S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (on_iff.mp di).right) (congrArg (fun x => Y * x) (tgt_id S)))⟩), by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_mul s S.id) (Eq.trans (congrArg (fun x => x * S.id.src) (on_iff.mp ds).left) (congrArg (fun x => X * x) (src_id S))), Eq.trans (tgt_mul s S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) (on_iff.mp ds).right) (congrArg (fun x => Y * x) (tgt_id S)))⟩), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Mono, ker_mul_id, m, bot_mul_cut]
  · (focus (rewrite [← comp_mul_id, hpi]; rotate_left; (expose_names; exact Eq.trans (on_iff.mp di).right (Eq.symm (on_iff.mp dp).left)); try with_reducible rfl))
    simp
  · (focus (rewrite [← comp_mul_id, hps, id_mul]; rotate_left; (expose_names; exact Eq.trans (on_iff.mp ds).right (Eq.symm (on_iff.mp dp).left)); try with_reducible rfl))
  · (focus (rewrite [map_mul_id]; rotate_left; (expose_names; exact le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (on_iff.mp di).left) (le_refl X.full))); exact le_refl S.full; try with_reducible rfl))
    exact mul_le_mul' ini le_rfl
  · (focus (rewrite [map_mul_id]; rotate_left; (expose_names; exact le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp dp).left) (le_refl Y.full))); exact le_refl S.full; try with_reducible rfl))
    exact mul_le_mul' outp le_rfl
variable [C.Length]

def err (X : C.Ob) (A U : C.Cut) :=
  X.rk + len A + len U - 2 * len (A ⊔ U)

omit [C.Tensor] [C.Rectangle] in
theorem Frame.combine (F : Frame X Y A B P)
    (par : Y.rk = 2 * X.rk) (sum : len P = len A + len B)
    {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full) :
    ∃ W, W ≤ Y.full ∧ err Y P W ≤ err X A U + err X B V := by
  rcases F with ⟨_,_,_,p,i,s,_,_,_,m,hpi,hps,ini,outp⟩
  let W := i.map U ⊔ s.map V
  have hw : W ≤ Y.full := by (expose_names; exact sup_le (le_trans (map_le_full i U) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) (on_iff.mp di).right) (le_refl Y.full))) (le_trans (map_le_full s V) (Eq.mpr (congrArg (fun x => x.full ≤ Y.full) (on_iff.mp ds).right) (le_refl Y.full))))
  refine ⟨W, hw, ?_⟩
  have low : i.map (A ⊔ U) ≤ (P ⊔ W) ⊓ p.ker := by
    apply le_inf
    · rw [map_sup]
      exact sup_le_sup ini le_sup_left
    · apply (map_le_iff_le_comap (by (expose_names; exact le_trans (map_le_full i (A ⊔ U)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ p.src.full) (on_iff.mp di).right) (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp dp).left)) (le_refl Y.full))))).mp
      rw [← map_comp, hpi]
      simp
  have high : B ⊔ V ≤ p.map (P ⊔ W) := by
    refine sup_le (outp.trans (p.map_mono le_sup_left)) ?_
    calc
      _ = p.map (s.map V) := by rw [← map_comp, hps, map_id, inf_eq_left.mpr hv]
      _ ≤ _ := p.map_mono ((show _ ≤ W from le_sup_right).trans le_sup_right)
  have l := len_mono low
  (focus (rewrite [m.len_map] at l; rotate_left; (expose_names; exact sup_le (le_trans h (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (on_iff.mp di).left) (le_refl X.full))) (le_trans hu (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (on_iff.mp di).left) (le_refl X.full)))); try with_reducible rfl))
  have w : len W ≤ len U + len V :=
    (len_sup_le ..).trans (add_le_add (len_map_le ..) (len_map_le ..))
  unfold err
  linarith only [par,sum,l,len_mono high,w,p.len_map_add (U := P ⊔ W) (by (expose_names; exact sup_le (le_trans h_1 (Eq.mpr (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp dp).left) (le_refl Y.full))) (sup_le (le_trans (map_le_full i U) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ p.src.full) (on_iff.mp di).right) (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp dp).left)) (le_refl Y.full))) (le_trans (map_le_full s V) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ p.src.full) (on_iff.mp ds).right) (congrArg (fun x => Y.full ≤ x.full) (on_iff.mp dp).left)) (le_refl Y.full))))))]

private def phi (x a : ℝ) := Real.sqrt (a * (x-a))

private theorem cs (s t u v x : ℝ) (h : 0 ≤ x)
    (e : s^2+t^2=x) (d : u^2+v^2=3*x) :
    s*u+t*v ≤ 2*(9/10)*x := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (s^2+t^2)*(u^2+v^2) := by nlinarith only [sq_nonneg (s*v-t*u)]
    _ ≤ _ := by rw [e,d]; nlinarith

private theorem drop {x a : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    phi (x*x) (a*a) + phi (x*x) (a*x+x*a-a*a) ≤ phi x a * (2*(9/10)*x) := by
  have x0 := ha.trans hx
  have b := sub_nonneg.mpr hx
  unfold phi
  rw [show a*a*_ = a*(x-a)*(a*(x+a)) by ring,
    show (a*x+x*a-a*a)*(x*x-_) = a*(x-a)*((x-a)*(x+(x-a))) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (mul_nonneg ha b), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.sqrt_mul ha, Real.sqrt_mul b]
  apply cs _ _ _ _ _ x0
  · rw [Real.sq_sqrt ha, Real.sq_sqrt b]
    ring
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
variable [C.ProductLength] [C.PureRects]
variable (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r)

include scale in
private theorem bound (n : ℕ) (X : C.Ob) (hx : 0 < X.rk) (r : ℝ) (hr : 0 < r) :
    ∃ S : C.Ob, S.rk = r ∧
      ∀ A ≤ X.full, ∃ W, W ≤ (X*S).full ∧ err (X*S) (A*S.full) W ≤
        (9/10)^n * phi X.rk (len A) * S.rk := by
  induction n generalizing X r with
  | zero =>
    obtain ⟨S,rfl⟩ := scale r hr
    refine ⟨S,rfl,fun A ha ↦ ?_⟩
    rw [pow_zero, one_mul]
    have a := A.len_nonneg
    have b : 0 ≤ X.rk - len A := sub_nonneg.mpr (len_mono ha)
    rcases le_total (len A) (X.rk - len A) with le|le
    · refine ⟨_,le_rfl,?_⟩
      rw [err, sup_eq_right.mpr (mul_le_full ha le_rfl), Cut.len_mul ha le_rfl, len_full, len_full]
      have h : len A ≤ phi X.rk (len A) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
      linarith only [mul_le_mul_of_nonneg_right h hr.le]
    · refine ⟨⊥,bot_le,?_⟩
      rw [err, sup_bot_eq, Cut.len_mul ha le_rfl, len_full, rk_mul, Cut.len_bot]
      have h : X.rk - len A ≤ phi X.rk (len A) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
      linarith only [mul_le_mul_of_nonneg_right h hr.le]
  | succ n ih =>
    obtain ⟨S,rs,h⟩ := ih (X*X) (by rw [rk_mul]; positivity) (r/(X.rk+X.rk)) (by positivity)
    refine ⟨((Sheet.HasPlus.plus X X))*S, ?_, fun A ha ↦ ?_⟩
    · rw [rk_mul,rk_plusP,rs,mul_div_cancel₀ _ (by positivity)]
    let F := square ha
    obtain ⟨U,hu,u⟩ := h _ F.a
    obtain ⟨V,hv,v⟩ := h _ F.b
    have b : len (A * X.full ⊔ X.full * A) = len A * X.rk + X.rk * len A - len A * len A := by
      have i := len_val (A * X.full) (X.full * A)
      rw [exchange ha ha, Cut.len_mul ha ha, Cut.len_mul ha le_rfl, Cut.len_mul le_rfl ha, len_full] at i
      linarith only [i]
    obtain ⟨W,hw,w⟩ := (F.mul S).combine (by simp only [rk_mul,rk_plusP]; ring)
      (by rw [Cut.len_mul F.h le_rfl, Cut.len_mul F.a le_rfl, Cut.len_mul F.b le_rfl, b,
        Cut.len_mul ha ha, Cut.len_mul ha le_rfl, len_full, rk_plusP]; ring)
      hu hv
    rw [← mul_assoc X, full_mul ((Sheet.HasPlus.plus X X)), ← mul_assoc A, rk_mul, rk_plusP]
    refine ⟨W,hw,w.trans ((add_le_add u v).trans ?_)⟩
    rw [rk_mul,b,Cut.len_mul ha ha,← add_mul,← mul_add,pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (drop A.len_nonneg (len_mono ha)) (by positivity)) S.rk_nonneg)
      (le_of_eq (by ring))

theorem split : SplitTask := by
  constructor
  intro C _ _ _ _ _ _ _ _ scale f epi hx ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (9/10 : ℝ) < 1)
  obtain ⟨S,s,h⟩ := bound scale n f.src hx 1 one_pos
  obtain ⟨W,hw,w⟩ := h _ f.ker_le_full
  refine ⟨S,s,W,hw,?_⟩
  have pp : phi f.src.rk (len f.ker) ≤ f.src.rk := by
    apply (Real.sqrt_le_iff).mpr
    rw [sq]
    exact ⟨hx.le, mul_le_mul (len_mono f.ker_le_full)
      (sub_le_self _ f.ker.len_nonneg) (sub_nonneg.mpr (len_mono f.ker_le_full)) hx.le⟩
  rw [← ker_mul_id, s, mul_one] at w
  replace w := w.trans (mul_le_mul hn.le pp (Real.sqrt_nonneg _) he.le)
  rw [err, rk_mul,s,mul_one,sup_comm] at w
  have rank := (f*S.id).len_add_ker
  rw [Arr.len_mul, epi.len_eq,len_id,src_mul,src_id,rk_mul,s,mul_one,mul_one] at rank
  rw [rk_mul,rk_mul,s,mul_one,mul_one]
  linarith only [rank,w,len_val W (f*S.id).ker,(f*S.id).len_map_add (U := W) (by exact le_trans hw (Eq.mpr (congrArg (fun x => (f.src * S).full ≤ x.full) (Eq.trans (src_mul f S.id) (congrArg (fun x => f.src * x) (src_id S)))) (le_refl (f.src * S).full)))]
end Polarize
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end

-- C08.Split.LabelDefs.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
  {X Y : C.Ob} {G : Type*} [MeasurableSpace G]

def lab (s : Slot X Y) (L : Label X.End G) : Label Y.End G := L.post s.op
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
end
end
end

-- C08.Split.Amplify.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

class AmplifyTask [UPTheory] : Prop where
  amplify
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    [Splitting C]
    (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (X S : D.Ob) (hX : 0 < X.rk) (hS : 0 < S.rk)
    (L : Label (X * X).End K) (hL : L.IsCocycle) :
    let J := (Slot.amp X S).lab L
    J.IsCocycle ∧ ((∃ M, J.Splits M) → ∃ M, L.Splits M)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Venue.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Arr Ob
open scoped Classical

structure Venue (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] (ι : Type) where
  obj : C.Ob
  pos : 0 < obj.rk
  w : C.Weave ι
  good : w.Good
  atSet (s) : Slot (w.obj s) obj
  join {s t} (d : Disjoint s t) :
    (atSet (s ∪ t)).comp ((Slot.ofIso _ (good.mul_on s t) (good.mul_iso d)).comp
      (Slot.right _ _)) = atSet s
namespace Venue
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {ι : Type}

structure Patch (V : Venue C ι) (X : C.Ob) where
  set : Finset ι
  a : C.Arr
  on : (Sheet.Arr.On a X (V.w.obj set))
  iso : a.Iso
namespace Patch
variable {V : Venue C ι} {X Y Z W : C.Ob}

theorem src_a (x : V.Patch X) : x.a.src = X := x.on.src

theorem tgt_a (x : V.Patch X) : x.a.tgt = V.w.obj x.set := x.on.tgt

def incl (x : V.Patch X) : Slot X V.obj :=
  (V.atSet x.set).comp (Slot.ofIso x.a x.on x.iso)

def Apart (x : V.Patch X) (y : V.Patch Y) : Prop :=
  Disjoint x.set y.set

theorem Apart.symm {x : V.Patch X} {y : V.Patch Y} (d : (Venue.Patch.Apart (x) (y))) : (Venue.Patch.Apart (y) (x)) :=
  Disjoint.symm d

theorem Apart.disjoint {x : V.Patch X} {y : V.Patch Y} (d : (Venue.Patch.Apart (x) (y))) : Disjoint x.set y.set := d

def join (x : V.Patch X) (y : V.Patch Y) (d : (Venue.Patch.Apart (x) (y))) : V.Patch (X * Y) where
  set := x.set ∪ y.set
  a := (Sheet.Arr.comp (V.w.mul x.set y.set) (x.a * y.a))
  on := (V.good.mul_on _ _).comp (x.on.mul y.on)
  iso := (V.good.mul_iso d).comp (by exact Iso.mul x.iso y.iso) ((x.on.mul y.on).tgt.trans
    (V.good.mul_on _ _).src.symm)

theorem apart_join_left {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z} (d : (Venue.Patch.Apart (x) (y))) :
    (Venue.Patch.Apart ((Venue.Patch.join (x) (y) (by exact d))) (z)) ↔ (Venue.Patch.Apart (x) (z)) ∧ (Venue.Patch.Apart (y) (z)) :=
  Finset.disjoint_union_left

theorem apart_join_right {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z} (d : (Venue.Patch.Apart (x) (y))) :
    (Venue.Patch.Apart (z) ((Venue.Patch.join (x) (y) (by exact d)))) ↔ (Venue.Patch.Apart (z) (x)) ∧ (Venue.Patch.Apart (z) (y)) :=
  Finset.disjoint_union_right

theorem right {x : V.Patch X} {y : V.Patch Y} (d : (Venue.Patch.Apart (x) (y))) :
    ((Venue.Patch.join (x) (y) (by exact d))).incl.comp (Slot.right X Y) = x.incl := by
  unfold incl
  let a := Slot.ofIso (x.a * y.a) (x.on.mul y.on) (by exact Iso.mul x.iso y.iso)
  let b := Slot.ofIso _ (V.good.mul_on x.set y.set) (V.good.mul_iso d)
  trans ((V.atSet (x.set ∪ y.set)).comp (b.comp a)).comp (Slot.right X Y)
  · unfold b a
    rw [Slot.comp_ofIso]
    rfl
  rw [Slot.comp_assoc, Slot.comp_assoc, Slot.right_iso x.on y.on x.iso y.iso,
    ← Slot.comp_assoc b, ← Slot.comp_assoc, V.join d]

structure Oriented (x : V.Patch X) (y : V.Patch Y) (f : C.Arr) : Prop where
  set : x.set = y.set
  on : (Sheet.Arr.On f X Y)
  iso : f.Iso
  comp : (Sheet.Arr.comp y.a f) = x.a
namespace Oriented
variable {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z} {w : V.Patch W} {f g : C.Arr}

theorem refl (x : V.Patch X) : x.Oriented x X.id :=
  ⟨rfl, by exact on_iff.mpr ⟨src_id X, tgt_id X⟩, by exact iso_id X, comp_id (by exact src_a x)⟩

theorem trans (h : x.Oriented y f) (k : y.Oriented z g) : x.Oriented z ((Sheet.Arr.comp g f)) where
  set := h.set.trans k.set
  on := k.on.comp h.on
  iso := k.iso.comp h.iso (h.on.tgt.trans k.on.src.symm)
  comp := by rw [← comp_assoc, k.comp, h.comp]

theorem prod (h : x.Oriented z f) (k : y.Oriented w g)
    (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (z) (w))) : ((Venue.Patch.join (x) (y) (by exact d))).Oriented ((Venue.Patch.join (z) (w) (by exact e))) (f * g) where
  set := show x.set ∪ y.set = z.set ∪ w.set by rw [h.set, k.set]
  on := h.on.mul k.on
  iso := h.iso.mul k.iso
  comp := by
    have := h.on
    have := k.on
    change (Sheet.Arr.comp (((Sheet.Arr.comp (V.w.mul z.set w.set) (z.a * w.a)))) (f * g)) = (Sheet.Arr.comp (V.w.mul x.set y.set) (x.a * y.a))
    (focus (rewrite [comp_assoc, ← comp_mul_comp, h.comp, k.comp, h.set, k.set]; rotate_left; (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (src_a z))); exact Eq.trans (on_iff.mp this).right (Eq.symm (src_a w)); try with_reducible rfl))

theorem swap (d : (Venue.Patch.Apart (x) (y))) : ((Venue.Patch.join (x) (y) (by exact d))).Oriented ((Venue.Patch.join (y) (x) (by exact Apart.symm d))) (X.swap Y) where
  set := Finset.union_comm x.set y.set
  on := by exact on_iff.mpr ⟨src_swap X Y, tgt_swap X Y⟩
  iso := by exact iso_swap X Y
  comp := by
    change (Sheet.Arr.comp (((Sheet.Arr.comp (V.w.mul y.set x.set) (y.a * x.a)))) _) = (Sheet.Arr.comp (V.w.mul x.set y.set) (x.a * y.a))
    rw [comp_assoc, ← swap_nat_on x.on y.on, ← comp_assoc, V.good.comm d]

private theorem assoc_a (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).a = ((Venue.Patch.join (x) (((Venue.Patch.join (y) (z) (by exact f)))) (by exact (apart_join_right f).mpr ⟨d, e⟩))).a := by
  have := V.good.mul_on x.set y.set
  have := V.good.mul_on y.set z.set
  change (Sheet.Arr.comp (V.w.mul (x.set ∪ y.set) z.set) (((Sheet.Arr.comp (V.w.mul x.set y.set) (x.a * y.a))) * z.a)) =
    (Sheet.Arr.comp (V.w.mul x.set (y.set ∪ z.set)) (x.a * ((Sheet.Arr.comp (V.w.mul y.set z.set) (y.a * z.a)))))
  (focus (rewrite [← id_comp z.on.tgt, comp_mul_comp, ← comp_assoc, V.good.assoc d e f, comp_assoc, id_comp, mul_assoc, ← comp_mul_comp, id_comp]; rotate_left; exact tgt_a x; exact Eq.trans (tgt_a x) (Eq.symm (src_id (V.w.obj x.set))); exact Eq.trans (Eq.trans (tgt_mul y.a z.a) (Eq.trans (congrArg (fun x => x * z.a.tgt) (tgt_a y)) (congrArg (fun x => V.w.obj y.set * x) (tgt_a z)))) (Eq.symm (on_iff.mp this).left); exact tgt_a z; (expose_names; exact Eq.trans (Eq.trans (tgt_mul x.a y.a) (Eq.trans (congrArg (fun x => x * y.a.tgt) (tgt_a x)) (congrArg (fun x_1 => V.w.obj x.set * x_1) (tgt_a y)))) (Eq.symm (on_iff.mp this_1).left)); exact Eq.trans (tgt_a z) (Eq.symm (src_id (V.w.obj z.set))); try with_reducible rfl))

theorem assoc (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).Oriented ((Venue.Patch.join (x) (((Venue.Patch.join (y) (z) (by exact f)))) (by exact (apart_join_right f).mpr ⟨d, e⟩))) (X * Y * Z).id where
  set := Finset.union_assoc x.set y.set z.set
  on := by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id (X * Y * Z)) (mul_assoc X Y Z)) (Eq.symm (mul_assoc X Y Z)), Eq.trans (tgt_id (X * Y * Z)) (mul_assoc X Y Z)⟩
  iso := by exact iso_id (X * Y * Z)
  comp := by (focus (rewrite [comp_id, assoc_a d e f]; rotate_left; exact Eq.trans (src_a (x.join (y.join z f) ((apart_join_right f).mpr ⟨d, e⟩))) (Eq.symm (mul_assoc X Y Z)); try with_reducible rfl))

theorem assoc' (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join (x) (((Venue.Patch.join (y) (z) (by exact f)))) (by exact (apart_join_right f).mpr ⟨d, e⟩))).Oriented ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))) (X * (Y * Z)).id where
  set := (Finset.union_assoc x.set y.set z.set).symm
  on := by exact on_iff.mpr ⟨src_id (X * (Y * Z)), Eq.trans (tgt_id (X * (Y * Z))) (Eq.symm (mul_assoc X Y Z))⟩
  iso := by exact iso_id (X * (Y * Z))
  comp := by (focus (rewrite [comp_id, assoc_a d e f]; rotate_left; exact Eq.trans (src_a ((x.join y d).join z ((apart_join_left d).mpr ⟨e, f⟩))) (mul_assoc X Y Z); try with_reducible rfl))

theorem incl (h : x.Oriented y f) :
    y.incl.comp (Slot.ofIso f h.on h.iso) = x.incl := by
  rw [Patch.incl, Patch.incl, Slot.comp_assoc, Slot.comp_ofIso]
  rcases x with ⟨xs, a, ha, ai⟩
  rcases y with ⟨ys, b, hb, bi⟩
  have : xs = ys := h.set
  subst ys
  have : (Sheet.Arr.comp b f) = a := h.comp
  subst a
  rfl
end Oriented
variable {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z}

theorem swap (d : (Venue.Patch.Apart (x) (y))) : ((Venue.Patch.join (y) (x) (by exact Apart.symm d))).incl.comp (Slot.swap X Y) = ((Venue.Patch.join (x) (y) (by exact d))).incl :=
  (Oriented.swap d).incl

theorem assoc (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join (x) (((Venue.Patch.join (y) (z) (by exact f)))) (by exact (apart_join_right f).mpr ⟨d, e⟩))).incl.comp (Slot.ofEq (mul_assoc ..)) = ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).incl :=
  (Oriented.assoc d e f).incl

theorem assoc' (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).incl.comp (Slot.ofEq (mul_assoc ..).symm) = ((Venue.Patch.join (x) (((Venue.Patch.join (y) (z) (by exact f)))) (by exact (apart_join_right f).mpr ⟨d, e⟩))).incl :=
  (Oriented.assoc' d e f).incl

theorem left (d : (Venue.Patch.Apart (x) (y))) :
    ((Venue.Patch.join (x) (y) (by exact d))).incl.comp (Slot.left X Y) = y.incl := by
  (focus (rewrite [Slot.left, ← Slot.comp_assoc, swap, right]; rotate_left; exact Apart.symm d; try with_reducible rfl))

theorem back_swap (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).incl.comp (Slot.ofIso (X.id * Z.swap Y) (by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).src) (src_id X)) (congrArg (fun x => X * x) (src_swap Z Y)))) (Eq.symm (mul_assoc X Z Y)), Eq.trans (Eq.trans (tgt_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_swap Z Y)))) (Eq.symm (mul_assoc X Y Z))⟩) (by exact Iso.mul (iso_id X) (iso_swap Z Y))) =
      ((Venue.Patch.join ((Venue.Patch.join (x) (z) (by exact e))) (y) (by exact (apart_join_left e).mpr ⟨d, Apart.symm f⟩))).incl := by
  have h := (Oriented.assoc e d f.symm).trans
    (((Oriented.refl x).prod (Oriented.swap f.symm) (by exact (apart_join_right (Apart.symm f)).mpr ⟨e, d⟩) (by exact (apart_join_right (Apart.symm (Apart.symm f))).mpr ⟨d, e⟩)).trans
      (Oriented.assoc' d e f))
  (focus (rewrite [id_comp, comp_id] at h; rotate_left; exact Eq.trans (Eq.trans (src_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).src) (src_id X)) (congrArg (fun x => X * x) (src_swap Z Y)))) (Eq.symm (mul_assoc X Z Y)); exact Eq.trans (tgt_mul X.id (Z.swap Y)) (Eq.trans (congrArg (fun x => x * (Z.swap Y).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_swap Z Y))); try with_reducible rfl))
  exact h.incl

theorem mid (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).incl.comp (Slot.mid X Y Z) = ((Venue.Patch.join (x) (z) (by exact e))).incl := by
  (focus (rewrite [Slot.mid, ← Slot.comp_assoc, back_swap, right]; rotate_left; exact e; exact f; try with_reducible rfl))

theorem amp {x' : V.Patch X} {y' : V.Patch Y}
    (d : (Venue.Patch.Apart (x) (y))) (d' : (Venue.Patch.Apart (x') (y'))) (e : (Venue.Patch.Apart ((Venue.Patch.join (x) (y) (by exact d))) ((Venue.Patch.join (x') (y') (by exact d'))))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (((Venue.Patch.join (x') (y') (by exact d')))) (by exact (apart_join_right d').mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right d').mp e).left).left, ((apart_join_left d).mp ((apart_join_right d').mp e).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right d').mp e).right).left, ((apart_join_left d).mp ((apart_join_right d').mp e).right).right⟩⟩))).incl.comp (Slot.amp X Y) = ((Venue.Patch.join (x) (x') (by exact ((apart_join_left d).mp ((apart_join_right d').mp e).left).left))).incl := by
  (focus (rewrite [Slot.amp, ← Slot.comp_assoc, assoc, ← Slot.comp_assoc, right, mid]; rotate_left; exact ((apart_join_left d).mp ((apart_join_right d').mp e).left).left; exact ((apart_join_left d).mp ((apart_join_right d').mp e).left).right; exact (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right d').mp e).left).left, ((apart_join_left d).mp ((apart_join_right d').mp e).left).right⟩; exact (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right d').mp e).right).left, ((apart_join_left d).mp ((apart_join_right d').mp e).right).right⟩; try with_reducible rfl))
end Patch
end Venue
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.VenueTask.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

def Tail (C : Sheet) [C.Tensor] [C.Length] : Prop :=
  ∀ E : ℕ → C.Ob, (∀ i, 0 < (E i).rk) →
  ∃ F : ℕ → C.Ob, 0 < (F 0).rk ∧ ∀ i, ∃ a : C.Arr,
    ((Sheet.Arr.On a (E i * F (i + 1)) (F i))) ∧ a.Iso

class VenueTask : Prop where
  finite {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      {ι : Type} [Finite ι] (X : ι → C.Ob) (h : ∀ i, 0 < (X i).rk) :
    ∃ V : Venue C ι, ∀ i, X i = V.w.obj {i}
  countable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      {ι : Type} [Countable ι] (X : ι → C.Ob) (h : ∀ i, 0 < (X i).rk) (c : Tail C) :
    ∃ V : Venue C ι, ∀ i, X i = V.w.obj {i}
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Label.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
open Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped ENNReal
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ranked]
  {X Y Z : C.Ob} {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  (s : Slot X Y) (L : Label X.End G)

@[simp] theorem event_lab (A : Set G) : (s.lab L).event A = s.op (L.event A) :=
  L.event_post s.continuous_op A

@[simp] theorem cut_lab (A : Set G) : (s.lab L).cut A = s.cut (L.cut A) := by
  rw [Label.cut, Label.proj, event_lab, ← cut_im]; rfl

theorem lab_inj (hY : 0 < Y.rk) : Function.Injective (s.lab (G := G)) :=
  Label.post_injective s.continuous_op (s.inj hY)

theorem lab_commutes {L : Label X.End G} {M : Label X.End H} (h : L.Commutes M) :
    (s.lab L).Commutes (s.lab M) := h.post s.continuous_op

theorem lab_commutes_iff (hY : 0 < Y.rk) {L : Label X.End G} {M : Label X.End H} :
    (s.lab L).Commutes (s.lab M) ↔ L.Commutes M := by
  refine ⟨fun h A B => s.inj hY ?_, s.lab_commutes⟩
  simpa only [Commute, SemiconjBy, map_mul, event_lab] using h A B

theorem commute_lab (M : Label Y.End H) :
    ((right X Y).lab L).Commutes ((left X Y).lab M) := by
  intro A B
  simpa using commute_op (L.event A) (M.event B)

theorem rr_op (f : X.End) : rr (s.op f) = (Y.rk / X.rk) * rr f := by
  rw [Hom.rr_eq, len_op, Hom.rr_eq, mul_comm]

theorem law_lab : (s.lab L).law = ENNReal.ofReal (Y.rk / X.rk) • L.law :=
  Label.law_smul_of_rr _ fun A => by rw [event_lab, rr_op]

theorem prob_lab (hY : 0 < Y.rk) : (s.lab L).prob = L.prob := by
  rw [Label.prob, Label.prob, Label.law_univ, Label.law_univ, law_lab, smul_smul]
  simp only [Hom.rr_one, ENNReal.ofReal_div_of_pos (s.pos hY)]
  rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hY).ne' ENNReal.ofReal_ne_top, one_mul]

theorem comp_lab (t : Slot Y Z) (s : Slot X Y) (L : Label X.End G) : (t.comp s).lab L = t.lab (s.lab L) := by
  apply Label.ext; intros; simp

theorem lab_map {g : G → H} (hg : Measurable g) :
    s.lab (L.map g) = (s.lab L).map g := L.post_map s.continuous_op hg

omit [C.ProductLength] in
@[simp] theorem lab_const (x : G) : s.lab (Label.const X.End x) = Label.const Y.End x :=
  Label.post_const ..

@[simp] theorem lab_id : (ofEq rfl).lab L = L := by
  apply Label.ext; intros
  rw [event_lab]
  exact Hom.ext (arr_ofEq_op ..)

theorem mem_op_of_proj (hY : 0 < Y.rk) {p : Y.End} (hp : p.arr.Proj Y)
    (hi : p.arr.im ∈ Set.range s.cut) (hk : p.arr.ker ∈ Set.range s.cut) :
    p ∈ Set.range s.op := by
  have := ProductLength.flatRects (C := C)
  have rg {A} (h : A ∈ Set.range s.cut) : ∃ B, B ≤ X.full ∧ s.cut B = A :=
    let ⟨B, hB⟩ := h
    ⟨_, inf_le_right, (s.cut_restrict B).trans hB⟩
  obtain ⟨U, hu, e⟩ := rg hi
  obtain ⟨V, hv, d⟩ := rg hk
  have hd : Disjoint U V := by
    apply disjoint_iff.mpr
    apply (s.cut_inj hY (by exact le_trans inf_le_left hu) (by exact Cut.wt_bot_le X.full)).mp
    rw [cut_inf, e, d, hp.disjoint.eq_bot, cut_bot]
  have hs : U ⊔ V = X.full := by
    apply (s.cut_inj hY (by exact sup_le hu hv) (by exact le_refl X.full)).mp
    rw [cut_sup, e, d, hp.sup, cut_full]
  let q : X.End := ⟨X.project U V, by exact on_iff.mpr ⟨src_project X U V, tgt_project X U V⟩⟩
  have hq : q.arr.ProjOn X U := projOn_project hd hs
  have kq : q.arr.ker = V := ker_project hd hs
  have idem : IsIdempotentElem q := Hom.ext (proj_iff.mp hq.toProj).2
  refine ⟨q, Hom.ext ((Hom.proj (idem.map s.op)).uniq hp ?_ ?_)⟩
  · rw [← cut_im, hq.im, e]
  · rw [← cut_ker, kq, d]

theorem exists_lab (hY : 0 < Y.rk) (M : Label Y.End G)
    (h : ∀ A, MeasurableSet A → M.cut A ∈ Set.range s.cut) :
    ∃ L, s.lab L = M := by
  suffices ∃ L : Label X.End G, ∀ A, s.op (L.event A) = M.event A from
    let ⟨L, hL⟩ := this
    ⟨L, Label.ext (fun A _ => (event_lab ..).trans (hL A))⟩
  refine M.exists_related (fun x y => s.op y = x) (map_one _)
    (by rintro _ _ _ _ rfl rfl; rw [map_sub])
    (by rintro _ _ _ _ rfl rfl; rw [map_mul]) ?_ ?_
  · refine Label.cont_related_of_rr (p := fun x y => s.op y = x) (Y.rk / X.rk)⁻¹ ?_
    rintro _ _ rfl
    rw [rr_op, inv_mul_cancel_left₀ (div_pos hY (s.pos hY)).ne']
  · intro A
    by_cases ha : MeasurableSet A
    · apply s.mem_op_of_proj hY (M.isProj A) (h A ha)
      rw [Label.arr_event, M.ker_proj ha]
      exact h _ ha.compl
    · exact ⟨0, by rw [M.event_nonmeas ha, map_zero]⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
end
end
end

-- C08.Split.LabelProd.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Ob Arr Label
namespace Slot
variable {C : Sheet} [C.Tensor] [C.Rectangle] {X Y Z : C.Ob}

def last (X Y Z : C.Ob) : Slot (Y * Z) (X * Y * Z) :=
  (ofEq (mul_assoc ..).symm).comp (left X _)
variable [C.Length] [C.ProductLength]
  {G : Type*} [MeasurableSpace G]
section
variable [C.Ranked]

theorem proj_lab (s : Slot X Y) (L : Label X.End G) (A : Set G) :
    (s.lab L).proj A = (s.op (L.event A)).arr := by rw [Label.proj, event_lab]
section
variable [Nonempty G]

theorem ofEq_lab (h : X = Y) (L : Label X.End G) :
    (ofEq h).lab L = L.rehost Y := by cases h; simp

theorem ofIso_lab (a : C.Arr) (h : (Sheet.Arr.On a X Y)) (i : a.Iso) (L : Label X.End G) :
    (ofIso a h i).lab L = L.push Y a := by
  refine ext_proj' fun A => ?_
  rw [proj_lab, arr_ofIso_op, arr_event, L.proj_push_iso h i]

theorem right_lab (L : Label X.End G) (Y : C.Ob) :
    (right X Y).lab L = L.tensorRight Y :=
  ext_proj' fun _ => by simp [proj_lab]

theorem left_lab (X : C.Ob) (L : Label Y.End G) :
    (left X Y).lab L = L.tensorLeft X :=
  ext_proj' fun _ => by simp [proj_lab]

theorem last_lab (X : C.Ob) (L : Label (Y * Z).End G) :
    (last X Y Z).lab L = (L.tensorLeft X).rehost _ := by
  rw [last, comp_lab, ofEq_lab, left_lab]

theorem mid_lab (Y : C.Ob) (L : Label (X * Z).End G) :
    (mid X Y Z).lab L = L.insertFactor Y := by
  rw [mid, comp_lab, ofIso_lab, right_lab]; rfl
end

theorem triangle [Group G] (L : Label (X * Y).End G) (M : Label (Y * Z).End G)
    (N : Label (X * Z).End G) :
    L.Triangle M N ↔
      IsProd ((right _ Z).lab L) ((last X Y Z).lab M) ((mid X Y Z).lab N) := by
  rw [right_lab, last_lab, mid_lab]; rfl

theorem splits [Group G] (L : Label (X * X).End G) (M : Label X.End G) :
    L.Splits M ↔ IsProd ((right X X).lab M) L ((left X X).lab M) := by
  rw [right_lab, left_lab]; rfl

theorem lab_fst {H : Type*} [MeasurableSpace H] (s : Slot X Y) (J : Label X.End (G × H)) :
    s.lab J.fst = (s.lab J).fst := s.lab_map _ measurable_fst

theorem lab_snd {H : Type*} [MeasurableSpace H] (s : Slot X Y) (J : Label X.End (G × H)) :
    s.lab J.snd = (s.lab J).snd := s.lab_map _ measurable_snd

theorem lab_inv [Inv G] [MeasurableInv G] (s : Slot X Y) (L : Label X.End G) :
    s.lab L.inv = (s.lab L).inv := s.lab_map _ measurable_inv

theorem lab_prod [Mul G] [MeasurableMul₂ G] (s : Slot X Y)
    {L M N : Label X.End G} (h : IsProd L M N) :
    IsProd (s.lab L) (s.lab M) (s.lab N) := h.post s.continuous_op
end
variable [C.Complete] [StandardBorelSpace G]

theorem lab_prod_iff [Mul G] [MeasurableMul₂ G] (s : Slot X Y) (hY : 0 < Y.rk)
    {L M N : Label X.End G} :
    IsProd (s.lab L) (s.lab M) (s.lab N) ↔ IsProd L M N :=
  ⟨fun h => IsProd.of_post h s.continuous_op (s.inj hY), s.lab_prod⟩

theorem lab_pair {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] (s : Slot X Y)
    {L : Label X.End G} {M : Label X.End H} (h : L.Commutes M) :
    s.lab (L.pair M) = (s.lab L).pair (s.lab M) := by
  symm
  apply pair_eq
  · rw [← lab_fst, fst_pair h]
  · rw [← lab_snd, snd_pair h]
end Slot
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- Cat.Weave.Assembly.lean
section
open Finset
open Finset
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.WeaveAux

structure Assembly (ι α : Type*) [DecidableEq ι] where
  good : Finset ι → α → Prop
  unit : α
  mul : Finset ι → Finset ι → α → α → α
  unit_good : good ∅ unit
  mul_good {s t x y} :
    Disjoint s t → good s x → good t y → good (s ∪ t) (mul s t x y)
  unit_mul {s x} : good s x → mul ∅ s unit x = x
  comm {s t x y} :
    Disjoint s t → good s x → good t y → mul s t x y = mul t s y x
  assoc {s t u x y z} :
    Disjoint s t → Disjoint s u → Disjoint t u →
    good s x → good t y → good u z →
    mul (s ∪ t) u (mul s t x y) z = mul s (t ∪ u) x (mul t u y z)
namespace Assembly
variable {ι α : Type*} [DecidableEq ι] (A : Assembly ι α)

inductive Packed (A : Assembly ι α)
| bad
| pack (s : Finset ι) (x : α) (h : A.good s x)
open Packed
open scoped Classical

instance : One A.Packed := ⟨pack _ _ A.unit_good⟩

instance : Mul A.Packed where
  mul
    | pack s _ hs, pack t _ ht =>
      if h : Disjoint s t then pack _ _ (A.mul_good h hs ht) else bad
    | _, _ => bad

lemma pack_mul_pack {s t x y} (hs : A.good s x) (ht : A.good t y) :
    pack _ _ hs * pack _ _ ht =
      if h : Disjoint s t then pack _ _ (A.mul_good h hs ht) else bad := rfl

lemma mul_bad (x : A.Packed) : x * bad = bad := by cases x <;> rfl

lemma bad_mul (x : A.Packed) : bad * x = bad := by cases x <;> rfl

lemma total_comm (x y : A.Packed) : x * y = y * x := by
  cases x <;> cases y <;> try rfl
  rename_i s x hx t y hy
  by_cases h : Disjoint s t
  · simp only [pack_mul_pack, dite_eq_left h, dite_eq_left h.symm, Packed.pack.injEq]
    exact ⟨union_comm _ _, A.comm h hx hy⟩
  · rw [pack_mul_pack, dite_eq_right h, pack_mul_pack, dite_eq_right (disjoint_comm.not.mp h)]

lemma total_unit_mul (x : A.Packed) : 1 * x = x := by
  cases x
  · rfl
  case pack s x hx =>
    change pack _ _ A.unit_good * _ = _
    simp only [pack_mul_pack, disjoint_empty_left, ↓reduceDIte, Packed.pack.injEq]
    exact ⟨empty_union _, A.unit_mul hx⟩

instance : CommMonoid A.Packed where
  mul_comm := A.total_comm
  one_mul := A.total_unit_mul
  mul_one x := (A.total_comm x 1).trans (A.total_unit_mul x)
  mul_assoc x y z := by
    cases x <;> try simp only [bad_mul]
    cases y <;> try simp only [mul_bad,bad_mul]
    cases z <;> try simp only [mul_bad]
    rename_i s x hx t y hy u z hz
    by_cases h : Disjoint s t <;> by_cases k : Disjoint t u
    · by_cases l : Disjoint s u
      · rw [pack_mul_pack, dite_eq_left h,
            pack_mul_pack, dite_eq_left (disjoint_union_left.mpr ⟨l,k⟩),
            pack_mul_pack, dite_eq_left k,
            pack_mul_pack, dite_eq_left (disjoint_union_right.mpr ⟨h,l⟩), Packed.pack.injEq]
        exact ⟨union_assoc .., A.assoc h l k hx hy hz⟩
      · simp [pack_mul_pack,h,k,l]
    · simp [pack_mul_pack,h,k,mul_bad]
    · simp [pack_mul_pack,h,k,bad_mul]
    · simp [pack_mul_pack,h,k,mul_bad,bad_mul]

theorem assemble (f : ι → α) (hf : ∀ i, A.good {i} (f i)) :
    ∃ F : Finset ι → α, (∀ s, A.good s (F s)) ∧
      F ∅ = A.unit ∧
      (∀ i, F {i} = f i) ∧
      (∀ {s t}, Disjoint s t → F (s ∪ t) = A.mul s t (F s) (F t)) := by
  have ex (s : Finset ι) :
      ∃ x, ∃ h : A.good s x, ∏ i ∈ s, pack _ _ (hf i) = pack s x h := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, A.unit_good, prod_empty⟩
    | @insert i s hi ih =>
      obtain ⟨x,h,e⟩ := ih
      let d := disjoint_singleton_left.mpr hi
      rw [prod_insert hi, e, pack_mul_pack, dite_eq_left d, ← singleton_union]
      exact ⟨_, A.mul_good d (hf i) h, rfl⟩
  choose F h p using ex
  refine ⟨F, h, ?_, ?_, ?_⟩
  · have e := (p ∅).symm.trans prod_empty
    exact (Packed.pack.inj e).2
  · intro i
    exact (Packed.pack.inj ((p {i}).symm.trans (prod_singleton _ _))).2
  · intro s t d
    have e := p (s ∪ t)
    rw [prod_union d, p s, p t, pack_mul_pack, dite_eq_left d] at e
    exact (Packed.pack.inj e.symm).2
end Assembly
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.WeaveAux
end
end

-- Cat.Weave.Zip.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Finset Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
open Finset
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*} [C.Tensor]
variable {S T U : C.Weave ι}
noncomputable section

private def joinArr (S T : C.Weave ι) (s t : Finset ι) (a b : C.Arr) : C.Arr :=
  (Sheet.Arr.comp (T.mul s t) ((Sheet.Arr.comp (a * b) ((S.mul s t).inv))))

private theorem joinArr_on (hs : S.Good) (ht : T.Good) [DecidableEq ι]
    (s t : Finset ι) (a b : C.Arr) :
    ((Sheet.Arr.On (joinArr S T s t a b) (S.obj (s ∪ t)) (T.obj (s ∪ t)))) := by
  unfold joinArr
  exact on_iff.mpr ⟨Eq.trans (src_comp (T.mul s t) ((a * b).comp (S.mul s t).inv)) (Eq.trans (src_comp (a * b) (S.mul s t).inv) (Eq.trans (src_inv (S.mul s t)) (Good.tgt_mul hs s t))), Eq.trans (tgt_comp (T.mul s t) ((a * b).comp (S.mul s t).inv)) (Good.tgt_mul ht s t)⟩

private theorem joinArr_mul (hs : S.Good)
    {s t} (d : Disjoint s t)
    {a b : C.Arr} (ha : (Sheet.Arr.On a (S.obj s) (T.obj s))) (hb : (Sheet.Arr.On b (S.obj t) (T.obj t))) :
    (Sheet.Arr.comp (joinArr S T s t a b) (S.mul s t)) = (Sheet.Arr.comp (T.mul s t) (a*b)) := by
  unfold joinArr
  (focus (rewrite [comp_assoc, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Eq.trans (src_mul a b) (Eq.trans (congrArg (fun x => x * b.src) (on_iff.mp ha).left) (congrArg (fun x => S.obj s * x) (on_iff.mp hb).left))) (Eq.symm (Good.src_mul hs s t)); exact hs.mul_iso d; try with_reducible rfl))

private theorem joinArr_assoc (hs : S.Good) (ht : T.Good)
    {s t u} {a b c : C.Arr}
    (d : Disjoint s t) (e : Disjoint s u) (p : Disjoint t u)
    (ha : (Sheet.Arr.On a (S.obj s) (T.obj s)))
    (hb : (Sheet.Arr.On b (S.obj t) (T.obj t)))
    (hc : (Sheet.Arr.On c (S.obj u) (T.obj u))) :
    joinArr S T (s ∪ t) u (joinArr S T s t a b) c =
      joinArr S T s (t ∪ u) a (joinArr S T t u b c) := by
  have d' := disjoint_union_left.mpr ⟨e, p⟩
  have e' := disjoint_union_right.mpr ⟨d, e⟩
  have := joinArr_on hs ht
  have := union_assoc s t u
  have ep : ((Sheet.Arr.comp (S.mul (s ∪ t) u) (S.mul s t * (S.obj u).id))).Epi := by exact Epi.comp (Iso.epi (hs.mul_iso d')) (Iso.epi (Iso.mul (hs.mul_iso d) (iso_id (S.obj u)))) (Eq.trans (Eq.trans (tgt_mul (S.mul s t) (S.obj u).id) (Eq.trans (congrArg (fun x => x * (S.obj u).id.tgt) (Good.tgt_mul hs s t)) (congrArg (fun x => S.obj (s ∪ t) * x) (tgt_id (S.obj u))))) (Eq.symm (Good.src_mul hs (s ∪ t) u)))
  apply ep.cancel (by (expose_names; exact Eq.trans (Eq.trans (tgt_comp (S.mul (s ∪ t) u) (S.mul s t * (S.obj u).id)) (Eq.trans (Good.tgt_mul hs (s ∪ t) u) (congrArg (fun x => S.1 x) this))) (Eq.symm (Eq.trans ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) (s ∪ t) u (S.joinArr T s t a b) c) (congrArg (fun x => S.1 x) this))))) (by (expose_names; exact Eq.trans (Eq.trans (tgt_comp (S.mul (s ∪ t) u) (S.mul s t * (S.obj u).id)) (Eq.trans (Good.tgt_mul hs (s ∪ t) u) (congrArg (fun x => S.1 x) this))) (Eq.symm ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) s (t ∪ u) a (S.joinArr T t u b c)))))
  (focus (rewrite [← comp_assoc, joinArr_mul hs d', comp_assoc, ← comp_mul_comp, joinArr_mul hs d, comp_id]; rotate_left; exact (on_iff.mp hc).left; exact on_iff.mpr ⟨(on_iff.mp ha).left, (on_iff.mp ha).right⟩; exact on_iff.mpr ⟨(on_iff.mp hb).left, (on_iff.mp hb).right⟩; (expose_names; exact Eq.trans (Good.tgt_mul hs s t) (Eq.symm ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) s t a b))); exact Eq.trans (tgt_id (S.obj u)) (Eq.symm (on_iff.mp hc).left); (expose_names; exact on_iff.mpr ⟨(fun s t a b => (on_iff.mp (this_1 s t a b)).left) s t a b, (fun s t a b => (on_iff.mp (this_1 s t a b)).right) s t a b⟩); exact on_iff.mpr ⟨(on_iff.mp hc).left, (on_iff.mp hc).right⟩; try with_reducible rfl))
  have lhs : ((Sheet.Arr.comp (T.mul s t) (a * b))) * c =
      (Sheet.Arr.comp (T.mul s t * (T.obj u).id) (a*b*c)) := by (focus (rewrite [← comp_mul_comp, id_comp]; rotate_left; exact (on_iff.mp hc).right; exact Eq.trans (Eq.trans (tgt_mul a b) (Eq.trans (congrArg (fun x => x * b.tgt) (on_iff.mp ha).right) (congrArg (fun x => T.obj s * x) (on_iff.mp hb).right))) (Eq.symm (Good.src_mul ht s t)); exact Eq.trans (on_iff.mp hc).right (Eq.symm (src_id (T.obj u))); try with_reducible rfl))
  rw [lhs, ← comp_assoc, ht.assoc d e p]
  symm
  (focus (rewrite [hs.assoc d e p, ← comp_assoc, joinArr_mul hs e', comp_assoc, ← comp_mul_comp, joinArr_mul hs p, comp_id]; rotate_left; exact (on_iff.mp ha).left; exact on_iff.mpr ⟨(on_iff.mp hb).left, (on_iff.mp hb).right⟩; exact on_iff.mpr ⟨(on_iff.mp hc).left, (on_iff.mp hc).right⟩; exact Eq.trans (tgt_id (S.obj s)) (Eq.symm (on_iff.mp ha).left); (expose_names; exact Eq.trans (Good.tgt_mul hs t u) (Eq.symm ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) t u b c))); exact on_iff.mpr ⟨(on_iff.mp ha).left, (on_iff.mp ha).right⟩; (expose_names; exact on_iff.mpr ⟨(fun s t a b => (on_iff.mp (this_1 s t a b)).left) t u b c, (fun s t a b => (on_iff.mp (this_1 s t a b)).right) t u b c⟩); try with_reducible rfl))
  symm
  (focus (rewrite [comp_assoc, mul_assoc a, ← comp_mul_comp, id_comp]; rotate_left; exact (on_iff.mp ha).right; exact Eq.trans (on_iff.mp ha).right (Eq.symm (src_id (T.obj s))); exact Eq.trans (Eq.trans (tgt_mul b c) (Eq.trans (congrArg (fun x => x * c.tgt) (on_iff.mp hb).right) (congrArg (fun x => T.obj t * x) (on_iff.mp hc).right))) (Eq.symm (Good.src_mul ht t u)); try with_reducible rfl))

private def arrAssembly (hs : S.Good) (ht : T.Good) : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.WeaveAux.Assembly ι C.Arr where
  good s a := (Sheet.Arr.On a (S.obj s) (T.obj s))
  unit := (Sheet.Arr.comp T.unit S.unit.inv)
  mul := joinArr S T
  unit_good := by exact on_iff.mpr ⟨Eq.trans (src_comp T.unit S.unit.inv) (Eq.trans (src_inv S.unit) (Good.tgt_unit hs)), Eq.trans (tgt_comp T.unit S.unit.inv) (Good.tgt_unit ht)⟩
  mul_good _ _ _ := joinArr_on hs ht ..
  assoc := joinArr_assoc hs ht
  comm {s t a b} d ha hb := by
    have := joinArr_on hs ht
    have := union_comm s t
    apply (hs.mul_iso d).epi.cancel (by (expose_names; exact Eq.trans (Eq.trans (Good.tgt_mul hs s t) (congrArg (fun x => S.1 x) this)) (Eq.symm (Eq.trans ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) s t a b) (congrArg (fun x => S.1 x) this))))) (by (expose_names; exact Eq.trans (Eq.trans (Good.tgt_mul hs s t) (congrArg (fun x => S.1 x) this)) (Eq.symm ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) t s b a))))
    (focus (rewrite [joinArr_mul hs d, ← ht.comm d, comp_assoc, swap_nat_on ha hb, ← comp_assoc, ← joinArr_mul hs d.symm, comp_assoc, hs.comm d]; rotate_left; exact on_iff.mpr ⟨(on_iff.mp hb).left, (on_iff.mp hb).right⟩; exact on_iff.mpr ⟨(on_iff.mp ha).left, (on_iff.mp ha).right⟩; exact on_iff.mpr ⟨(on_iff.mp ha).left, (on_iff.mp ha).right⟩; exact on_iff.mpr ⟨(on_iff.mp hb).left, (on_iff.mp hb).right⟩; try with_reducible rfl))
  unit_mul {s a} ha := by
    have := joinArr_on hs ht
    have := empty_union s
    have ha' : T.unit * a = (Sheet.Arr.comp (T.unit * (T.obj s).id) a) := by
      have h := comp_mul_comp (g := 1) (f := T.unit) (h := (T.obj s).id) (k := a)
        (by exact Eq.trans tgt_one (Eq.symm (Good.src_unit ht))) (by exact Eq.trans (on_iff.mp ha).right (Eq.symm (src_id (T.obj s))))
      (focus (rewrite [comp_one, id_comp, one_mul] at h; rotate_left; exact (on_iff.mp ha).right; exact Good.src_unit ht; try with_reducible rfl))
      exact h
    (focus (rewrite [← comp_id (X := S.obj s) (f := joinArr ..), ← hs.unit_mul, ← comp_assoc, joinArr_mul hs (disjoint_empty_left s), comp_assoc, ← comp_mul_comp, comp_id, comp_assoc, Iso.inv_comp, comp_id, ha', ← comp_assoc, ht.unit_mul, id_comp]; rotate_left; exact (on_iff.mp ha).right; exact Eq.trans (Good.src_unit ht) (Eq.symm (Good.src_unit hs)); exact hs.unit_iso; exact (on_iff.mp ha).left; exact Eq.trans (Good.tgt_unit hs) (Eq.symm (Eq.trans (src_comp T.unit S.unit.inv) (Eq.trans (src_inv S.unit) (Good.tgt_unit hs)))); exact Eq.trans (tgt_id (S.obj s)) (Eq.symm (on_iff.mp ha).left); exact on_iff.mpr ⟨Eq.trans (src_comp T.unit S.unit.inv) (Eq.trans (src_inv S.unit) (Good.tgt_unit hs)), Eq.trans (tgt_comp T.unit S.unit.inv) (Good.tgt_unit ht)⟩; exact on_iff.mpr ⟨(on_iff.mp ha).left, (on_iff.mp ha).right⟩; (expose_names; exact Eq.trans ((fun s t a b => (on_iff.mp (this_1 s t a b)).left) ∅ s (T.unit.comp S.unit.inv) a) (congrArg (fun x => S.1 x) this)); try with_reducible rfl))

private theorem exists_hom (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) :
    ∃ F, S.Hom T F ∧ ∀ i, ((Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i}))) → F {i} = f i := by
  obtain ⟨F, h, u, s, m⟩ := (arrAssembly hs ht).assemble
    (fun i => (Sheet.Arr.comp ((T.obj {i}).id) ((Sheet.Arr.comp (f i) ((S.obj {i}).id)))))
    (fun i => show ((Sheet.Arr.On _ (S.obj {i}) (T.obj {i}))) by exact on_iff.mpr ⟨Eq.trans (src_comp (T.obj {i}).id ((f i).comp (S.obj {i}).id)) (Eq.trans (src_comp (f i) (S.obj {i}).id) (src_id (S.obj {i}))), Eq.trans (tgt_comp (T.obj {i}).id ((f i).comp (S.obj {i}).id)) (tgt_id (T.obj {i}))⟩)
  refine ⟨F,⟨h,?_,?_⟩,?_⟩
  · change F ∅ = (Sheet.Arr.comp T.unit S.unit.inv) at u
    (focus (rewrite [u, comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (Good.src_unit ht) (Eq.symm (Good.src_unit hs)); exact hs.unit_iso; try with_reducible rfl))
  · intro dec
    cases Subsingleton.elim (Classical.typeDecidableEq ι) dec
    intro a b d
    refine (congrArg ((Sheet.Arr.comp · (S.mul a b))) (m d)).trans ?_
    exact joinArr_mul hs d (h a) (h b)
  · intro i hi
    (focus (rewrite [s, comp_id, id_comp]; rotate_left; exact (on_iff.mp hi).right; exact (on_iff.mp hi).left; try with_reducible rfl))
end
section
namespace Good

theorem hom_zip (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) :
    S.Hom T (S.zip T f) := by
  rw [zip, dite_eq_left (exists_hom hs ht f)]
  exact (exists_hom hs ht f).choose_spec.1

theorem zip_on (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) (s) :
    (Sheet.Arr.On (S.zip T f s) (S.obj s) (T.obj s)) :=
  (hs.hom_zip ht f).typed s

theorem src_zip (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) (s) :
    (S.zip T f s).src = S.obj s :=
  (hs.zip_on ht f s).src

theorem tgt_zip (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) (s) :
    (S.zip T f s).tgt = T.obj s :=
  (hs.zip_on ht f s).tgt

theorem zip_singleton (hs : S.Good) (ht : T.Good) (f : ι → C.Arr) {i : ι}
    (hi : (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i}))) : S.zip T f {i} = f i := by
  rw [zip, dite_eq_left (exists_hom hs ht f)]
  exact (exists_hom hs ht f).choose_spec.2 i hi
end Good

theorem Hom.eq_zip {F : Finset ι → C.Arr} (h : S.Hom T F)
    (hs : S.Good) (ht : T.Good) {f : ι → C.Arr} {s : Finset ι}
    (e : ∀ i ∈ s, F {i} = f i) :
    F s = S.zip T f s := by
  apply h.eq (hs.hom_zip ht f) hs
  intro i hi
  rw [hs.zip_singleton ht f (by rw [← e i hi]; exact h.typed _), e i hi]
namespace Good
variable {f g : ι → C.Arr} {s : Finset ι}

theorem zip_congr (hs : S.Good) (ht : T.Good)
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (e : ∀ i ∈ s, f i = g i) :
    S.zip T f s = S.zip T g s :=
  (hs.hom_zip ht f).eq_zip hs ht fun i hi =>
    (hs.zip_singleton ht f (hf i hi)).trans (e i hi)

theorem zip_id (hs : S.Good) (s) :
    S.zip S (fun i => (S.obj {i}).id) s = (S.obj s).id :=
  (hs.hom_id.eq_zip hs hs (fun _ _ => rfl)).symm

theorem zip_id_of (hs : S.Good) (hf : ∀ i ∈ s, f i = (S.obj {i}).id) :
    S.zip S f s = (S.obj s).id :=
  (hs.hom_id.eq_zip hs hs (fun i hi => (hf i hi).symm)).symm

theorem zip_comp (hs : S.Good) (ht : T.Good) (hu : U.Good)
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (hg : ∀ i ∈ s, (Sheet.Arr.On (g i) (T.obj {i}) (U.obj {i}))) :
    S.zip U (fun i => (Sheet.Arr.comp (g i) (f i))) s = (Sheet.Arr.comp (T.zip U g s) (S.zip T f s)) := by
  symm
  apply ((ht.hom_zip hu g).comp (hs.hom_zip ht f)).eq_zip hs hu
  intro i hi
  rw [hs.zip_singleton ht f (hf i hi), ht.zip_singleton hu g (hg i hi)]

theorem zip_iso (hs : S.Good) (ht : T.Good)
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (h : ∀ i ∈ s, (f i).Iso) :
    (S.zip T f s).Iso := by
  apply (hs.hom_zip ht f).iso hs ht
  intro i hi
  rw [hs.zip_singleton ht f (hf i hi)]
  exact h i hi

theorem zip_inv (hs : S.Good) (ht : T.Good)
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (h : ∀ i ∈ s, (f i).Iso) :
    T.zip S (fun i => (f i).inv) s = (S.zip T f s).inv := by
  symm
  apply (hs.zip_iso ht hf h).inv_eq_of_left (by exact Eq.trans (tgt_zip hs ht f s) (Eq.symm (src_zip ht hs (fun i => (f i).inv) s)))
  rw [← hs.zip_comp ht hs hf (fun i hi => by have := hf i hi; exact on_iff.mpr ⟨Eq.trans (src_inv (f i)) (on_iff.mp this).right, Eq.trans (tgt_inv (f i)) (on_iff.mp this).left⟩), hs.src_zip ht]
  apply hs.zip_id_of
  intro i hi
  rw [(h i hi).inv_comp, (hf i hi).src]
open scoped Function

theorem zip_group (hs : S.Good) (ht : T.Good) [DecidableEq ι]
    {p : κ → Finset ι} (hp : Pairwise (Disjoint on p))
    (f : ι → C.Arr) (t : Finset κ) :
    (S.group p).zip (T.group p) (fun i => S.zip T f (p i)) t =
      S.zip T f (t.biUnion p) := by
  symm
  apply ((hs.hom_zip ht f).group hp).eq_zip (hs.group hp) (ht.group hp)
  intro i _
  rw [singleton_biUnion]
end Good
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
end

-- C08.Split.Reindex.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
open Sheet Arr Ob
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {ι : Type}
section
variable (V : Venue C ι) {X : C.Ob}

def ofSet (s : Finset ι) (h : X = V.w.obj s) : V.Patch X :=
  ⟨s, X.id, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id X) h) (Eq.symm h), Eq.trans (tgt_id X) h⟩, by exact iso_id X⟩

@[simp] theorem set_ofSet (s : Finset ι) (h : X = V.w.obj s) :
    (V.ofSet s h).set = s := rfl

def atOne (i : ι) (h : X = V.w.obj {i}) : V.Patch X := V.ofSet {i} h

@[simp] theorem set_atOne (i : ι) (h : X = V.w.obj {i}) :
    (V.atOne i h).set = {i} := rfl
end
variable {V : Venue C ι} {X Y Z : C.Ob}

theorem Patch.ext {x y : V.Patch X} (h : x.set = y.set) (g : x.a = y.a) :
    x = y := by cases x; cases y; cases h; cases g; rfl

theorem apart_atOne {i j : ι} {h : X = V.w.obj {i}} {k : Y = V.w.obj {j}}
    (e : i ≠ j) : (Venue.Patch.Apart (V.atOne i h) (V.atOne j k)) := by
  simpa [Patch.Apart]

theorem Patch.exists_oriented {x : V.Patch X} {y : V.Patch Y} (h : x.set = y.set) :
    ∃ a, x.Oriented y a := by
  refine ⟨(Sheet.Arr.comp y.a.inv x.a), h, by exact on_iff.mpr ⟨Eq.trans (src_comp y.a.inv x.a) (src_a x), Eq.trans (tgt_comp y.a.inv x.a) (Eq.trans (tgt_inv y.a) (src_a y))⟩, by exact Iso.comp (Iso.inv y.iso) x.iso (Eq.trans (Eq.trans (tgt_a x) (congrArg (fun x => V.w.1 x) h)) (Eq.symm (Eq.trans (src_inv y.a) (tgt_a y)))), ?_⟩
  (focus (rewrite [← comp_assoc, y.iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_a x) (congrArg (fun x => V.w.1 x) h)) (Eq.symm (tgt_a y)); try with_reducible rfl))

theorem Patch.complement {x : V.Patch X} {z : V.Patch Z} (h : x.set ⊆ z.set) :
    ∃ (Y : C.Ob) (y : V.Patch Y) (_ : (Venue.Patch.Apart (x) (y))), ∃ a, ((Venue.Patch.join (x) (y) (by (expose_names; exact h_1)))).Oriented z a :=
  ⟨_, V.ofSet (z.set \ x.set) rfl, Finset.disjoint_sdiff,
   exists_oriented (Finset.union_sdiff_of_subset h)⟩

theorem Patch.Oriented.incl_factor {x : V.Patch X} {y : V.Patch Y} {d : (Venue.Patch.Apart (x) (y))}
    {z : V.Patch Z} {a : C.Arr} (h : (x.join y d).Oriented z a) :
    z.incl.comp (Slot.byFactor Y a h.on h.iso) = x.incl := by
  rw [Slot.byFactor, ← Slot.comp_assoc, h.incl, right]

structure Shift (V : Venue C ι) where
  f : ι ↪ ι
  keep (i) : V.w.obj {i} = V.w.obj {f i}
namespace Shift
variable (r : Shift V)

def w : C.Weave ι := V.w.group (fun i => {r.f i})

theorem good : r.w.Good := by
  apply V.good.group
  exact fun _ _ e => Finset.disjoint_singleton.mpr (fun h => e (r.f.injective h))

private theorem eqn (s : Finset ι) : s.biUnion (fun i => {r.f i}) = s.map r.f := by
  ext i
  simp [eq_comm]

theorem w_obj (s : Finset ι) : r.w.obj s = V.w.obj (s.map r.f) := by
  rw [w, Weave.group_obj, eqn]

theorem w_mul (s t : Finset ι) : r.w.mul s t = V.w.mul (s.map r.f) (t.map r.f) := by
  rw [w, Weave.group_mul, eqn, eqn]

def zip (s : Finset ι) : C.Arr :=
  V.w.zip r.w (fun i => (V.w.obj {i}).id) s

theorem hom : V.w.Hom r.w r.zip := V.good.hom_zip r.good _

theorem zip_on (s) : (Sheet.Arr.On (r.zip s) (V.w.obj s) (V.w.obj (s.map r.f))) := by
  rw [← r.w_obj]; exact r.hom.typed s

theorem zip_singleton (i) : r.zip {i} = (V.w.obj {i}).id := by
  apply V.good.zip_singleton r.good
  rw [w_obj, Finset.map_singleton, ← r.keep]
  exact on_iff.mpr ⟨src_id (V.w.obj {i}), tgt_id (V.w.obj {i})⟩

theorem zip_iso (s) : (r.zip s).Iso := by
  apply r.hom.iso V.good r.good
  intro i _
  rw [zip_singleton]; exact iso_id (V.w.obj {i})

def move (x : V.Patch X) : V.Patch X where
  set := x.set.map r.f
  a := (Sheet.Arr.comp (r.zip x.set) x.a)
  on := (r.zip_on _).comp x.on
  iso := (r.zip_iso _).comp x.iso (x.on.tgt.trans (r.zip_on _).src.symm)

@[simp] theorem set_move (x : V.Patch X) : (r.move x).set = x.set.map r.f := rfl

theorem move_atOne (i : ι) (e : X = V.w.obj {i}) :
    r.move (V.atOne i e) = V.atOne (r.f i) (e.trans (r.keep i)) := by
  apply Patch.ext
  · simp
  · change (Sheet.Arr.comp (r.zip {i}) X.id) = X.id
    (focus (rewrite [zip_singleton, id_comp]; rotate_left; exact Eq.trans (tgt_id X) e; try with_reducible rfl))

theorem apart {x : V.Patch X} {y : V.Patch Y} (d : (Venue.Patch.Apart (x) (y))) :
    (Venue.Patch.Apart (r.move x) (r.move y)) :=
  (Finset.disjoint_map _).mpr d

theorem move_join {x : V.Patch X} {y : V.Patch Y} (d : (Venue.Patch.Apart (x) (y))) :
    r.move ((Venue.Patch.join (x) (y) (by exact d))) = (r.move x).join (r.move y) (r.apart d) := by
  apply Patch.ext
  · exact Finset.map_union (f := r.f) x.set y.set
  · have := r.zip_on x.set
    have := r.zip_on y.set
    change (Sheet.Arr.comp (r.zip (x.set ∪ y.set)) ((Sheet.Arr.comp (V.w.mul x.set y.set) (x.a * y.a)))) =
      (Sheet.Arr.comp (V.w.mul (x.set.map r.f) (y.set.map r.f)) (((Sheet.Arr.comp (r.zip x.set) x.a)) * ((Sheet.Arr.comp (r.zip y.set) y.a))))
    (focus (rewrite [← comp_assoc, r.hom.mul d, r.w_mul, comp_assoc, comp_mul_comp]; rotate_left; (expose_names; exact Eq.trans (Patch.tgt_a x) (Eq.symm (on_iff.mp this_1).left)); exact Eq.trans (Patch.tgt_a y) (Eq.symm (on_iff.mp this).left); try with_reducible rfl))

theorem oriented {x : V.Patch X} {y : V.Patch Y} {a : C.Arr}
    (h : x.Oriented y a) : (r.move x).Oriented (r.move y) a where
  set := by simp [h.set]
  on := h.on
  iso := h.iso
  comp := by
    change (Sheet.Arr.comp (((Sheet.Arr.comp (r.zip y.set) y.a))) a) = (Sheet.Arr.comp (r.zip x.set) x.a)
    rw [comp_assoc, h.comp, h.set]

theorem compatible {x : V.Patch X} {z : V.Patch Z} (h : x.set ⊆ z.set) :
    ∃ s : Slot X Z, z.incl.comp s = x.incl ∧
      (r.move z).incl.comp s = (r.move x).incl := by
  obtain ⟨Y, y, d, a, ha⟩ := Patch.complement h
  have k := r.oriented ha
  rw [move_join] at k
  exact ⟨_, ha.incl_factor, k.incl_factor⟩
end Shift
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue
end
end
end

-- C08.Split.PatchLabel.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Venue Label
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {ι : Type} {V : Venue C ι} {X Y Z : C.Ob}

theorem twoColors [C.ProductLength] [VenueTask] {p q : ℕ}
    (hx : 0 < X.rk) (hy : 0 < Y.rk) :
    ∃ (V : Venue C (Fin p ⊕ Fin q)) (x : Fin p → V.Patch X) (y : Fin q → V.Patch Y),
      (∀ i j, (Venue.Patch.Apart (x i) (y j))) ∧ (∀ i j, i ≠ j → (Venue.Patch.Apart (x i) (x j))) ∧ (∀ i j, i ≠ j → (Venue.Patch.Apart (y i) (y j))) := by
  obtain ⟨V, e⟩ := VenueTask.finite
    (Sum.elim (fun _ : Fin p => X) (fun _ : Fin q => Y))
    (by rintro (i|j); exact hx; exact hy)
  refine ⟨V, fun i => V.atOne _ (e (.inl i)), fun j => V.atOne _ (e (.inr j)),
    fun _ _ => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
  all_goals apply apart_atOne; simp [*]
namespace Venue.Patch
variable {x : V.Patch X} {y : V.Patch Y} {z : V.Patch Z}

theorem last (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).incl.comp (Slot.last X Y Z) = ((Venue.Patch.join (y) (z) (by exact f))).incl := by
  (focus (rewrite [Slot.last, ← Slot.comp_assoc, assoc', left]; rotate_left; exact e; exact f; try with_reducible rfl))
variable [C.ProductLength] [C.Complete]
  {K : Type*} [MeasurableSpace K]

theorem commutes {K' : Type*} [MeasurableSpace K']
    (d : (Venue.Patch.Apart (x) (y))) (L : Label X.End K) (M : Label Y.End K') :
    (x.incl.lab L).Commutes (y.incl.lab M) := by
  rw [← right d, ← left d, Slot.comp_lab, Slot.comp_lab]
  exact Slot.lab_commutes _ (Slot.commute_lab L M)
variable [Group K] [MeasurableMul₂ K] [StandardBorelSpace K]

theorem triangle (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (x) (z))) (f : (Venue.Patch.Apart (y) (z)))
    {L : Label (X * Y).End K} {M : Label (Y * Z).End K} {N : Label (X * Z).End K} :
    L.Triangle M N ↔
      IsProd (((Venue.Patch.join (x) (y) (by exact d))).incl.lab L) (((Venue.Patch.join (y) (z) (by exact f))).incl.lab M) (((Venue.Patch.join (x) (z) (by exact e))).incl.lab N) := by
  (focus (rewrite [Slot.triangle, ← ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (z) (by exact (apart_join_left d).mpr ⟨e, f⟩))).incl.lab_prod_iff V.pos, ← Slot.comp_lab, ← Slot.comp_lab, ← Slot.comp_lab, right, last, mid]; rotate_left; exact e; exact f; exact e; exact f; try with_reducible rfl))

theorem splits {y : V.Patch X} (d : (Venue.Patch.Apart (x) (y)))
    {L : Label (X * X).End K} {M : Label X.End K} :
    L.Splits M ↔ IsProd (x.incl.lab M) (((Venue.Patch.join (x) (y) (by exact d))).incl.lab L) (y.incl.lab M) := by
  rw [Slot.splits, ← ((Venue.Patch.join (x) (y) (by exact d))).incl.lab_prod_iff V.pos,
    ← Slot.comp_lab, ← Slot.comp_lab, right, left]
end Venue.Patch

theorem fin3 : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide
variable [C.ProductLength] [C.Complete] [VenueTask]
  {K : Type*} [MeasurableSpace K] [Group K] [MeasurableMul₂ K] [StandardBorelSpace K]

theorem amp_cocycle (hx : 0 < X.rk) (hy : 0 < Y.rk)
    {L : Label (X * X).End K} (h : L.IsCocycle) :
    ((Slot.amp X Y).lab L).IsCocycle := by
  obtain ⟨V, x, y, d⟩ := twoColors (p := 3) (q := 3) hx hy
  have := fin3
  (focus (rewrite [IsCocycle, Patch.triangle (x := (Venue.Patch.join (x 0) (y 0) (by exact (fun i j => d.left i j) 0 0))) (y := (Venue.Patch.join (x 1) (y 1) (by exact (fun i j => d.left i j) 1 1))) (z := (Venue.Patch.join (x 2) (y 2) (by exact (fun i j => d.left i j) 2 2))), ← Slot.comp_lab, ← Slot.comp_lab, ← Slot.comp_lab, Patch.amp, Patch.amp, Patch.amp, ← Patch.triangle]; rotate_left; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, Patch.Apart.symm ((fun i j => d.left i j) 2 0)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 2, (fun i j a => d.right.right i j a) 0 2 this.right.left⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 1 1)).mpr ⟨(fun i j a => d.right.left i j a) 1 2 this.right.right, Patch.Apart.symm ((fun i j => d.left i j) 2 1)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 1 1)).mpr ⟨(fun i j => d.left i j) 1 2, (fun i j a => d.right.right i j a) 1 2 this.right.right⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 1 1)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j a => d.right.left i j a) 0 1 this.left, Patch.Apart.symm ((fun i j => d.left i j) 1 0)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j a => d.right.right i j a) 0 1 this.left⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 1 1)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j a => d.right.left i j a) 0 1 this.left, Patch.Apart.symm ((fun i j => d.left i j) 1 0)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j a => d.right.right i j a) 0 1 this.left⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, Patch.Apart.symm ((fun i j => d.left i j) 2 0)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 2, (fun i j a => d.right.right i j a) 0 2 this.right.left⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 1 1)).mpr ⟨(fun i j a => d.right.left i j a) 1 2 this.right.right, Patch.Apart.symm ((fun i j => d.left i j) 2 1)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 1 1)).mpr ⟨(fun i j => d.left i j) 1 2, (fun i j a => d.right.right i j a) 1 2 this.right.right⟩⟩; try with_reducible rfl))
  exact h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Descends.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Venue Label

def Descends (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] : Prop :=
  ∀ (X S : C.Ob), 0 < X.rk → 0 < S.rk → ∀ A : C.Cut, A ≤ (X * S).full →
    (Slot.right (X * S) S).cut A = (Slot.mid X S S).cut A →
    A ∈ Set.range (Slot.right X S).cut
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Complete] [VenueTask] {X S : C.Ob}
  {K : Type*} [MeasurableSpace K] [StandardBorelSpace K] [Group K]
  [MeasurableMul₂ K] [MeasurableInv K]

theorem descend_split (desc : Descends C) (hx : 0 < X.rk) (hs : 0 < S.rk)
    {L : Label (X * X).End K} {M : Label (X * S).End K}
    (h : ((Slot.amp X S).lab L).Splits M) :
    ∃ U : Label X.End K, L.Splits U := by
  obtain ⟨V, x, y, d⟩ := twoColors (p := 3) (q := 3) hx hs
  have := fin3
  have h₀ := h
  have h₁ := h
  (focus (rewrite [Patch.splits (x := (Venue.Patch.join (x 0) (y 0) (by exact (fun i j => d.left i j) 0 0))) (y := (Venue.Patch.join (x 2) (y 2) (by exact (fun i j => d.left i j) 2 2))), ← Slot.comp_lab, Patch.amp] at h₀; rotate_left; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, Patch.Apart.symm ((fun i j => d.left i j) 2 0)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 2, (fun i j a => d.right.right i j a) 0 2 this.right.left⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, Patch.Apart.symm ((fun i j => d.left i j) 2 0)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 2, (fun i j a => d.right.right i j a) 0 2 this.right.left⟩⟩; try with_reducible rfl))
  (focus (rewrite [Patch.splits (x := (Venue.Patch.join (x 0) (y 1) (by exact (fun i j => d.left i j) 0 1))) (y := (Venue.Patch.join (x 2) (y 2) (by exact (fun i j => d.left i j) 2 2))), ← Slot.comp_lab, Patch.amp] at h₁; rotate_left; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 1)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, Patch.Apart.symm ((fun i j => d.left i j) 2 1)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 1)).mpr ⟨(fun i j => d.left i j) 0 2, (fun i j a => d.right.right i j a) 1 2 this.right.right⟩⟩; exact (Patch.apart_join_right ((fun i j => d.left i j) 2 2)).mpr ⟨(Patch.apart_join_left ((fun i j => d.left i j) 0 1)).mpr ⟨(fun i j a => d.right.left i j a) 0 2 this.right.left, Patch.Apart.symm ((fun i j => d.left i j) 2 1)⟩, (Patch.apart_join_left ((fun i j => d.left i j) 0 1)).mpr ⟨(fun i j => d.left i j) 0 2, (fun i j a => d.right.right i j a) 1 2 this.right.right⟩⟩; try with_reducible rfl))
  have e : (Slot.right (X * S) S).lab M = (Slot.mid X S S).lab M := by
    apply ((Venue.Patch.join ((Venue.Patch.join (x 0) (y 0) (by exact (fun i j => d.left i j) 0 0))) (y 1) (by exact (Patch.apart_join_left ((fun i j => d.left i j) 0 0)).mpr ⟨(fun i j => d.left i j) 0 1, (fun i j a => d.right.right i j a) 0 1 this.left⟩))).incl.lab_inj V.pos
    (focus (rewrite [← Slot.comp_lab, ← Slot.comp_lab, Patch.right, Patch.mid]; rotate_left; exact (fun i j => d.left i j) 0 1; exact (fun i j a => d.right.right i j a) 0 1 this.left; try with_reducible rfl))
    obtain ⟨J, e, f, g⟩ := h₀.inv_right
    exact g.symm.trans (h₁.inv_right.map_eq e f)
  obtain ⟨U, rfl⟩ := (Slot.right X S).exists_lab (by rw [Ob.rk_mul]; exact mul_pos hx hs) M
    (fun A _ => desc X S hx hs _ (M.cut_le_full A)
      (by rw [← Slot.cut_lab, ← Slot.cut_lab, e]))
  rw [← Slot.comp_lab, ← Slot.comp_lab, Patch.right, Patch.right,
    ← Patch.splits] at h₀
  exact ⟨U, h₀⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Placed.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Filter
variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {C : Sheet} [C.Length] {D : Sheet}
  {F : (UP U (fun _ => C)).Map D}

def Tracks (x : F.UPLink) (f : ∀ i, (x.src i).End) (d : x.tgt.End) : Prop :=
  x.Arr x (fun i => (f i).arr) d.arr
namespace Tracks
variable {x : F.UPLink} {f g : ∀ i, (x.src i).End} {d e : x.tgt.End}

theorem arr (h : Tracks x f d) : x.Arr x (fun i => (f i).arr) d.arr := h

theorem exists_op (x : F.UPLink) (f : ∀ i, (x.src i).End) : ∃ d, Tracks x f d :=
  ⟨⟨x.arr x (fun i => (f i).arr), ⟨by simp, by simp⟩⟩,
    x.arr_self x (.of_forall fun i => (f i).on)⟩

theorem one (x : F.UPLink) : Tracks x (fun _ => 1) 1 := Map.UPLink.Arr.id x

theorem zero (x : F.UPLink) : Tracks x (fun _ => 0) 0 := Map.UPLink.Arr.zero x x

theorem add (h : Tracks x f d) (k : Tracks x g e) :
    Tracks x (fun i => f i + g i) (d + e) := h.arr.add k.arr

theorem sub (h : Tracks x f d) (k : Tracks x g e) :
    Tracks x (fun i => f i - g i) (d - e) := h.arr.sub k.arr

theorem mul (h : Tracks x f d) (k : Tracks x g e) :
    Tracks x (fun i => f i * g i) (d * e) := h.arr.comp k.arr

theorem natCast (x : F.UPLink) (n : ℕ) : Tracks x (fun _ => ↑n) ↑n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact zero _
  | succ n ih => simp only [Nat.cast_succ]; exact ih.add (one _)

theorem sum {α : Type*} {p : α → ∀ i, (x.src i).End} {q : α → x.tgt.End}
    (s : Finset α) (h : ∀ j, Tracks x (p j) (q j)) :
    Tracks x (fun i => ∑ j ∈ s, p j i) (∑ j ∈ s, q j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | insert j _ hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih
end Tracks
variable [C.Tensor] [C.Rectangle] [D.Tensor] [D.Rectangle] [F.PP]

structure Placed (x y : F.UPLink)
    (s : ∀ i, Slot (x.src i) (y.src i)) (t : Slot x.tgt y.tgt) : Prop where
  op {f d} : Tracks x f d → Tracks y (fun i => (s i).op (f i)) (t.op d)
  cut {A a} : x.Cut A a → y.Cut (fun i => (s i).cut (A i)) (t.cut a)
namespace Placed

theorem comp {x y z : F.UPLink} {r s t u}
    (h : Placed y z s u) (k : Placed x y r t) :
    Placed x z (fun i => (s i).comp (r i)) (u.comp t) where
  op hf := h.op (k.op hf)
  cut ha := h.cut (k.cut ha)

theorem ofIso {x y : F.UPLink} {a b}
    (h : x.Arr y a b) (ha : ∀ i, (Sheet.Arr.On (a i) (x.src i) (y.src i)))
    (hi : ∀ i, (a i).Iso) :
    Placed x y (fun i => Slot.ofIso (a i) (ha i) (hi i))
      (Slot.ofIso b h.on (h.iso (.of_forall hi))) where
  op hf := h.comp (hf.arr.comp (h.inv (.of_forall hi)))
  cut hu := h.map hu

theorem ofEq {x y : F.UPLink} (h : x = y) :
    Placed x y (fun _ => Slot.ofEq (by rw [h])) (Slot.ofEq (by rw [h])) := by
  cases h
  exact ofIso (Map.UPLink.Arr.id x) (fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_id (x.src x_1), Ob.tgt_id (x.src x_1)⟩)) (fun _ => by (expose_names; exact Ob.iso_id (x.src x_1)))
variable [C.ProductLength] [C.Reg] [F.Sym]

theorem swap (x y : F.UPLink) :
    Placed (x * y) (y * x) (fun i => Slot.swap (x.src i) (y.src i))
      (Slot.swap x.tgt y.tgt) :=
  ofIso (Map.UPLink.Arr.swap x y) (fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_swap (x.src x_1) (y.src x_1)) (Eq.symm (congrFun (Map.UPLink.src_mul x y) x_1)), Eq.trans (Ob.tgt_swap (x.src x_1) (y.src x_1)) (Eq.symm (congrFun (Map.UPLink.src_mul y x) x_1))⟩)) (fun _ => by (expose_names; exact Ob.iso_swap (x.src x_1) (y.src x_1)))

theorem revTest (x y : F.UPLink) :
    Placed (x * x * y) (x * x * y) (fun i => Slot.revTest (x.src i) (y.src i))
      (Slot.revTest x.tgt y.tgt) :=
  ofIso ((Map.UPLink.Arr.swap x x).mul (.id y)) (fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul ((x.src x_1).swap (x.src x_1)) (y.src x_1).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (y.src x_1).id.src) (Ob.src_swap (x.src x_1) (x.src x_1))) (congrArg (fun x_2 => x.src x_1 * x.src x_1 * x_2) (Ob.src_id (y.src x_1)))) (mul_assoc (x.src x_1) (x.src x_1) (y.src x_1)))) (Eq.symm (Eq.trans (congrFun (Map.UPLink.src_mul (x * x) y) x_1) (Eq.trans (congrArg (fun x => x x_1 * y.src x_1) (Map.UPLink.src_mul x x)) (mul_assoc (x.src x_1) (x.src x_1) (y.src x_1))))), Eq.trans (Eq.trans (Arr.tgt_mul ((x.src x_1).swap (x.src x_1)) (y.src x_1).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (y.src x_1).id.tgt) (Ob.tgt_swap (x.src x_1) (x.src x_1))) (congrArg (fun x_2 => x.src x_1 * x.src x_1 * x_2) (Ob.tgt_id (y.src x_1)))) (mul_assoc (x.src x_1) (x.src x_1) (y.src x_1)))) (Eq.symm (Eq.trans (congrFun (Map.UPLink.src_mul (x * x) y) x_1) (Eq.trans (congrArg (fun x => x x_1 * y.src x_1) (Map.UPLink.src_mul x x)) (mul_assoc (x.src x_1) (x.src x_1) (y.src x_1)))))⟩)) (fun _ => by (expose_names; exact Arr.Iso.mul (Ob.iso_swap (x.src x_1) (x.src x_1)) (Ob.iso_id (y.src x_1))))
variable [F.Total]

theorem right (x y : F.UPLink) :
    Placed x (x * y) (fun i => Slot.right (x.src i) (y.src i))
      (Slot.right x.tgt y.tgt) where
  op hf := hf.arr.mul (.id y)
  cut ha := (ha.inf (.full x)).mul (.full y)

theorem left (x y : F.UPLink) :
    Placed y (x * y) (fun i => Slot.left (x.src i) (y.src i))
      (Slot.left x.tgt y.tgt) :=
  (swap y x).comp (right y x)

theorem mid (x y z : F.UPLink) :
    Placed (x * z) (x * y * z) (fun i => Slot.mid (x.src i) (y.src i) (z.src i))
      (Slot.mid x.tgt y.tgt z.tgt) := by
  have h : (x * z * y).Arr (x * y * z) (fun i => (x.src i).id * (z.src i).swap (y.src i))
      (x.tgt.id * z.tgt.swap y.tgt) := by
    rw [mul_assoc, mul_assoc]
    exact (Map.UPLink.Arr.id x).mul (.swap z y)
  exact (ofIso h (fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul (x.src x_1).id ((z.src x_1).swap (y.src x_1))) (Eq.trans (congrArg (fun x => x * ((z.src x_1).swap (y.src x_1)).src) (Ob.src_id (x.src x_1))) (congrArg (fun x_2 => x.src x_1 * x_2) (Ob.src_swap (z.src x_1) (y.src x_1))))) (Eq.symm (Eq.trans (congrFun (Map.UPLink.src_mul (x * z) y) x_1) (Eq.trans (congrArg (fun x => x x_1 * y.src x_1) (Map.UPLink.src_mul x z)) (mul_assoc (x.src x_1) (z.src x_1) (y.src x_1))))), Eq.trans (Eq.trans (Arr.tgt_mul (x.src x_1).id ((z.src x_1).swap (y.src x_1))) (Eq.trans (congrArg (fun x => x * ((z.src x_1).swap (y.src x_1)).tgt) (Ob.tgt_id (x.src x_1))) (congrArg (fun x_2 => x.src x_1 * x_2) (Ob.tgt_swap (z.src x_1) (y.src x_1))))) (Eq.symm (Eq.trans (congrFun (Map.UPLink.src_mul (x * y) z) x_1) (Eq.trans (congrArg (fun x => x x_1 * z.src x_1) (Map.UPLink.src_mul x y)) (mul_assoc (x.src x_1) (y.src x_1) (z.src x_1)))))⟩)) (fun _ => by (expose_names; exact Arr.Iso.mul (Ob.iso_id (x.src x_1)) (Ob.iso_swap (z.src x_1) (y.src x_1))))).comp (right (x * z) y)

theorem amp (x y : F.UPLink) :
    Placed (x * x) (x * y * (x * y)) (fun i => Slot.amp (x.src i) (y.src i))
      (Slot.amp x.tgt y.tgt) :=
  (ofEq (mul_assoc (x * y) x y)).comp ((right (x * y * x) y).comp (mid x y x))

theorem ampTest (x y z : F.UPLink) :
    Placed (x * x) (x * y * (x * y) * z)
      (fun i => Slot.ampTest (x.src i) (y.src i) (z.src i))
      (Slot.ampTest x.tgt y.tgt z.tgt) :=
  (right (x * y * (x * y)) z).comp (amp x y)

theorem test₁ (x y : F.UPLink) :
    Placed (x * x * y) (x * x * (x * (y * y)))
      (fun i => Slot.test₁ (x.src i) (y.src i))
      (Slot.test₁ x.tgt y.tgt) :=
  (mid x x (x * (y * y))).comp <|
    (ofEq (mul_assoc x x (y * y))).comp <|
    (ofEq (mul_assoc (x * x) y y)).comp <| right (x * x * y) y

theorem test₂ (x y : F.UPLink) :
    Placed (x * x * y) (x * x * (x * (y * y)))
      (fun i => Slot.test₂ (x.src i) (y.src i))
      (Slot.test₂ x.tgt y.tgt) :=
  (ofEq (mul_assoc x x (x * (y * y))).symm).comp <|
    (left x _).comp <|
    (ofEq (mul_assoc x x (y * y))).comp <|
    (ofEq (mul_assoc (x * x) y y)).comp <| mid (x * x) y y
end Placed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.AmplifyBuild.lean
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Filter
open scoped Topology

private theorem spl_descent {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [Splitting C]
    {X Y : C.Ob} {A : C.Cut} (ha : A ≤ (X * Y).full) :
    ∃ B, B ≤ X.full ∧ dist A ((Slot.right X Y).cut B) * Y.rk ≤
      dist ((Slot.right (X * Y) Y).cut A) ((Slot.mid X Y Y).cut A) := by
  obtain ⟨B, hb, d⟩ := Splitting.descent ha
  refine ⟨B, hb, ?_⟩
  rwa [Slot.right_cut _ hb, Slot.mid, Slot.comp_cut, Slot.right_cut _ ha]

private theorem pass
    [UPTheory]
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    [Splitting C] :
    Descends D := by
  intro X Y hx hy a ha e
  obtain ⟨x, rfl⟩ := Map.UPLink.tgt_surjective (F := F) X
  obtain ⟨y, rfl⟩ := Map.UPLink.tgt_surjective (F := F) Y
  obtain ⟨A, all, hA⟩ := (x * y).cut_surj_all ha
  choose B typed d using fun i =>
    spl_descent (X := x.src i) (Y := y.src i) (all i)
  have hB := x.cut_self (.of_forall typed)
  have le := le_of_tendsto_of_tendsto'
    ((hA.dist ((Placed.right x y).cut hB)).mul y.rk)
    (((Placed.right (x * y) y).cut hA).dist ((Placed.mid x y y).cut hA)) d
  change _ ≤ dist ((Slot.right (x.tgt * y.tgt) y.tgt).cut a) _ at le
  rw [e, dist_self] at le
  exact ⟨x.cut B, (dist_le_zero.mp (nonpos_of_mul_nonpos_left le hy)).symm⟩

theorem amplifyTask [UPTheory] [VenueTask] : AmplifyTask where
  amplify := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ _ _
      K _ _ _ _ _ _ X S hx hs L h
    exact ⟨amp_cocycle hx hs h, fun ⟨_, hm⟩ => descend_split (pass C U D F) hx hs hm⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C08.Split.Test.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

structure Bi (K : Type*) [MetricSpace K] [Group K] : Prop where
  left (a b c : K) : dist (a * b) (a * c) = dist b c
  right (a b c : K) : dist (a * c) (b * c) = dist a b
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
  {B H : C.Ob} {K : Type*} [MeasurableSpace K]

def TestCol (T : Label (B * B * H).End K) : Prop :=
  ((Slot.test₁ B H).lab T).Commutes ((Slot.test₂ B H).lab T)

structure Test (T : Label (B * B * H).End K) : Prop where
  col : TestCol T
  row : TestCol ((Slot.revTest B H).lab T)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.Correct.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet MeasureTheory
section
variable {C : Sheet} [C.Tensor] {B H X : C.Ob}

abbrev colHost (B H : C.Ob) := B * (H * H)
variable [C.Rectangle] [C.Length] [C.Ranked]
  {K : Type*} [MetricSpace K] [Group K] [MeasurableSpace K]

def link (T : Label (B * B * H).End K) : Label (pairHost B H).End K :=
  (((Slot.test₁ B H).lab T).pair ((Slot.test₂ B H).lab T)).map fun x => x.1 * x.2⁻¹

def meanDist (L M : Label X.End K) : ℝ :=
  ∫ x, dist x.1 x.2 ∂(L.pair M).prob

def rectComm (L : Label (pairHost B H).End K) : Prop :=
  ((Slot.right _ (colHost B H)).lab L).Commutes
    ((Slot.mid (B * B) (colHost B H) _).lab L)

def defect (L : Label (pairHost B H).End K) : ℝ :=
  meanDist ((Slot.right _ (colHost B H)).lab L)
    ((Slot.mid (B * B) (colHost B H) _).lab L)

def Corrected (ε : ℝ) (L : Label (pairHost B H).End K) : Prop :=
  ∃ Z : Label (B * B).End K, ((Slot.right (B * B) (colHost B H)).lab Z).Commutes L ∧
    meanDist ((Slot.right (B * B) (colHost B H)).lab Z) L ≤ ε ∧
    ∃ (D : C.Ob) (f : C.Arr) (Y : Label (D * D).End K),
      ((Sheet.Arr.On f D B)) ∧ f.Mono ∧ (1 - ε) * B.rk ≤ D.rk ∧
      Y.Intertwines Z (f * f) ∧ Y.IsCocycle
end

class CorrectTask : Prop where
  correct (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [Splitting C] (tail : Tail C)
    (K : Type) [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (align : Exchange.Alignable K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {B H : C.Ob}, 0 < B.rk → 0 < H.rk →
    ∀ T : Label (B * B * H).End K, Test T →
    rectComm (link T) ∧ (defect (link T) ≤ δ → Corrected ε (link T))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C08.Split.PairVenue.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue.Patch
open Sheet
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {ι : Type} {V : Venue C ι}
variable {B H : C.Ob} {x y z : V.Patch B} {u v : V.Patch H}

theorem revTest (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart ((Venue.Patch.join (x) (y) (by exact d))) (u))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (u) (by exact (apart_join_left d).mpr ⟨((apart_join_left d).mp e).left, ((apart_join_left d).mp e).right⟩))).incl.comp (Slot.revTest B H) = ((Venue.Patch.join ((Venue.Patch.join (y) (x) (by exact Apart.symm d))) (u) (by exact (apart_join_left (Apart.symm d)).mpr ⟨((apart_join_left d).mp e).right, ((apart_join_left d).mp e).left⟩))).incl :=
  ((Oriented.swap d.symm).prod (Oriented.refl u) (by exact (apart_join_left (Apart.symm d)).mpr ⟨((apart_join_left d).mp e).right, ((apart_join_left d).mp e).left⟩) (by exact (apart_join_left (Apart.symm (Apart.symm d))).mpr ⟨((apart_join_left d).mp e).left, ((apart_join_left d).mp e).right⟩)).incl

theorem test₁ (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (u) (v))) (f : (Venue.Patch.Apart (z) ((Venue.Patch.join (u) (v) (by exact e))))) (g : (Venue.Patch.Apart ((Venue.Patch.join (x) (y) (by exact d))) ((Venue.Patch.join (z) (((Venue.Patch.join (u) (v) (by exact e)))) (by exact (apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩))))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (((Venue.Patch.join (z) (((Venue.Patch.join (u) (v) (by exact e)))) (by exact (apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)))) (by exact (apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left, ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right⟩, (apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right⟩⟩⟩))).incl.comp (Slot.test₁ B H) = ((Venue.Patch.join ((Venue.Patch.join (x) (z) (by exact ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left))) (u) (by exact (apart_join_left ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_right e).mp f).left⟩))).incl := by
  (focus (rewrite [Slot.test₁, ← Slot.comp_assoc, mid, ← Slot.comp_assoc, assoc, ← Slot.comp_assoc, assoc, right]; rotate_left; (expose_names; exact (apart_join_left ?_).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_right e).mp f).left⟩); (expose_names; exact (apart_join_left ?_).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).left, ((apart_join_right e).mp f).right⟩); exact ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left; exact (apart_join_right e).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).left⟩; exact (apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mpr ⟨((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left, (apart_join_right e).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).left⟩⟩; exact (apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mpr ⟨((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right, (apart_join_right e).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).right, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right⟩⟩; try with_reducible rfl))

theorem test₂ (d : (Venue.Patch.Apart (x) (y))) (e : (Venue.Patch.Apart (u) (v))) (f : (Venue.Patch.Apart (z) ((Venue.Patch.join (u) (v) (by exact e))))) (g : (Venue.Patch.Apart ((Venue.Patch.join (x) (y) (by exact d))) ((Venue.Patch.join (z) (((Venue.Patch.join (u) (v) (by exact e)))) (by exact (apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩))))) :
    ((Venue.Patch.join ((Venue.Patch.join (x) (y) (by exact d))) (((Venue.Patch.join (z) (((Venue.Patch.join (u) (v) (by exact e)))) (by exact (apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)))) (by exact (apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left, ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right⟩, (apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right⟩⟩⟩))).incl.comp (Slot.test₂ B H) = ((Venue.Patch.join ((Venue.Patch.join (y) (z) (by exact ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right))) (v) (by exact (apart_join_left ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right, ((apart_join_right e).mp f).right⟩))).incl := by
  (focus (rewrite [Slot.test₂, ← Slot.comp_assoc, assoc', ← Slot.comp_assoc, left, ← Slot.comp_assoc, assoc, ← Slot.comp_assoc, assoc, mid]; rotate_left; (expose_names; exact (apart_join_left ?_).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right, ((apart_join_right e).mp f).right⟩); exact e; (expose_names; exact (apart_join_left ?_).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).right, ((apart_join_right e).mp f).left⟩); (expose_names; exact (apart_join_left ?_).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right, ((apart_join_right e).mp f).right⟩); exact ((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right; exact (apart_join_right e).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).right, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right⟩; exact (apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mpr ⟨((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).left, (apart_join_right e).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).left, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).left⟩⟩; exact (apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mpr ⟨((apart_join_left d).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).left).right, (apart_join_right e).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).left).right, ((apart_join_left d).mp ((apart_join_right e).mp ((apart_join_right ((apart_join_right e).mpr ⟨((apart_join_right e).mp f).left, ((apart_join_right e).mp f).right⟩)).mp g).right).right).right⟩⟩; try with_reducible rfl))

theorem ampTest {X S : C.Ob} {x y : V.Patch X} {p q : V.Patch S}
    (d : (Venue.Patch.Apart (x) (p))) (e : (Venue.Patch.Apart (y) (q))) (f : (Venue.Patch.Apart ((Venue.Patch.join (x) (p) (by exact d))) ((Venue.Patch.join (y) (q) (by exact e))))) (g : (Venue.Patch.Apart ((Venue.Patch.join ((Venue.Patch.join (x) (p) (by exact d))) (((Venue.Patch.join (y) (q) (by exact e)))) (by exact (apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩))) (u))) :
    ((Venue.Patch.join ((Venue.Patch.join ((Venue.Patch.join (x) (p) (by exact d))) (((Venue.Patch.join (y) (q) (by exact e)))) (by exact (apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩))) (u) (by exact (apart_join_left ((apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩)).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_left ((apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩)).mp g).left).left, ((apart_join_left d).mp ((apart_join_left ((apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩)).mp g).left).right⟩, (apart_join_left e).mpr ⟨((apart_join_left e).mp ((apart_join_left ((apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩)).mp g).right).left, ((apart_join_left e).mp ((apart_join_left ((apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩)).mp g).right).right⟩⟩))).incl.comp (Slot.ampTest X S H) = ((Venue.Patch.join (x) (y) (by exact ((apart_join_left d).mp ((apart_join_right e).mp f).left).left))).incl := by
  (focus (rewrite [Slot.ampTest, ← Slot.comp_assoc, right, amp]; rotate_left; exact (apart_join_right e).mpr ⟨(apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).left).left, ((apart_join_left d).mp ((apart_join_right e).mp f).left).right⟩, (apart_join_left d).mpr ⟨((apart_join_left d).mp ((apart_join_right e).mp f).right).left, ((apart_join_left d).mp ((apart_join_right e).mp f).right).right⟩⟩; try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Venue.Patch
end
end
end
