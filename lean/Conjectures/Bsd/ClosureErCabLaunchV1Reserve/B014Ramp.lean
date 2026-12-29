import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B013
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdGet.{u} {I: Obj.{u}} (x: I) (j: Stage) (a: Sample → Type u)
    (h: Rep j I a:= by solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read,Rep.reidx]) :
    ∃ r: Reidx j,∃ y: ∀ i,a (r i),Rep r.stage x y:= h.exists_rep x
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdHave {q: Prop} (h: q) (j: Stage) (a: Sample → Prop)
    (t: Tr j q a:= by solve_by_elim (maxDepth:= 32) [tr_readProp,tr_nonempty,rep_readType,models_push,models_empty,rep_read,rep_std,Rep.reidx]) :
    ∃ r: Reidx j,∀ i,a (r i) := by
  obtain ⟨r,_,g⟩ := reindex_of_eventually (t.mp h)
  exact ⟨r,g⟩
-- OAI.NumberTheory.RankCircuits.Leaf.Tree
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
inductive Tree
  | nil
  | cons (w: Set.Icc (0:ℝ) 1) (tail: Tree)
namespace Tree
def depth: Tree → ℕ
  | nil => 0
  | cons _ t => t.depth + 1
def size (t: Tree) : ℕ:= 2 ^ t.depth
@[simp] theorem size_nil: size nil = 1:= rfl
@[simp] theorem size_cons (w t) : size (cons w t) = 2 * t.size:= pow_succ' ..
def fold {α: Type*} (seg: α → α → ℝ → α) :
    Tree → (ℕ → α) → α
  | nil,f => f 0
  | cons w t,f =>
    seg (fold seg t (fun i => f (2*i)))
      (fold seg t (fun i => f (2*i+1))) w
def avg (t: Tree) (f: ℕ → ℝ) : ℝ :=
  t.fold (fun a b w => (1-w)*a+w*b) f
@[simp] theorem avg_nil (f) : nil.avg f = f 0:= rfl
theorem avg_cons (w t f) :
    (cons w t).avg f =
      (1-w.1)*t.avg (fun i => f (2*i)) + w.1*t.avg (fun i => f (2*i+1)) := rfl
theorem avg_mono {t: Tree} {f g: ℕ → ℝ}
    (h: ∀ i < t.size,f i ≤ g i) : t.avg f ≤ t.avg g:= by
  induction t generalizing f g with
  | nil => exact h 0 (by simp)
  | cons w t ih =>
    rw [size_cons] at h
    rw [avg_cons,avg_cons]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun i hi => h (2*i) (by omega))
        (sub_nonneg.mpr w.property.2))
      (mul_le_mul_of_nonneg_left (ih fun i hi => h (2*i+1) (by omega))
        w.property.1)
theorem avg_congr {t: Tree} {f g: ℕ → ℝ}
    (h: ∀ i < t.size,f i = g i) : t.avg f = t.avg g :=
  le_antisymm (avg_mono fun i hi => (h i hi).le) (avg_mono fun i hi => (h i hi).ge)
@[simp] theorem avg_const (t: Tree) (c: ℝ) : t.avg (fun _ => c) = c:= by
  induction t with
  | nil => rfl
  | cons w t ih => rw [avg_cons,ih]; ring
theorem avg_le {t: Tree} {f: ℕ → ℝ} {c: ℝ}
    (h: ∀ i < t.size,f i ≤ c) : t.avg f ≤ c :=
  (avg_mono h).trans (avg_const _ _).le
theorem le_avg {t: Tree} {f: ℕ → ℝ} {c: ℝ}
    (h: ∀ i < t.size,c ≤ f i) : c ≤ t.avg f :=
  (avg_const _ _).symm.le.trans (avg_mono h)
def append: Tree → Tree → Tree
  | nil,s => s
  | cons w t,s => cons w (append t s)
theorem fold_append {α: Type*} (seg: α → α → ℝ → α)
    (t s: Tree) (f: ℕ → α) :
    (t.append s).fold seg f =
    t.fold seg (fun i => s.fold seg (fun j => f (i+t.size*j))) := by
  induction t generalizing f with
  | nil => simp [append,fold]
  | cons w t ih =>
    simp only [append,fold,ih,size_cons]
    congr 1
    · simp only [mul_add,mul_assoc]
    · simp only [mul_add,mul_assoc,add_right_comm _ _ 1]
theorem avg_append (t s: Tree) (f: ℕ → ℝ) :
    (t.append s).avg f =
    t.avg (fun i => s.avg (fun j => f (i+t.size*j))) :=
  fold_append ..
def replicate (w: Set.Icc (0:ℝ) 1) : ℕ → Tree
  | 0 => nil
  | n+1 => cons w (replicate w n)
def half: Set.Icc (0:ℝ) 1:= ⟨1/2,by constructor <;> norm_num⟩
def uniform: ℕ → Tree:= replicate half
@[simp] theorem depth_replicate (w n) : (replicate w n).depth = n:= by
  induction n <;> simp [replicate,depth, *]
@[simp] theorem depth_uniform (n) : (uniform n).depth = n:= depth_replicate _ _
theorem avg_uniform (n) (f: ℕ → ℝ) :
    (uniform n).avg f = (∑ i ∈ Finset.range (2^n),f i) / 2^n:= by
  have split (f: ℕ → ℝ) (k: ℕ) :
      ∑ i ∈ Finset.range (2*k),f i =
      (∑ i ∈ Finset.range k,f (2*i)) + ∑ i ∈ Finset.range k,f (2*i+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      simp only [Finset.sum_range_succ]
      rw [ih]; ring
  induction n generalizing f with
  | zero => simp [uniform,replicate]
  | succ n ih =>
    change (cons half (uniform n)).avg f = _
    rw [avg_cons,ih,ih,pow_succ',split,pow_succ']
    simp only [half,div_eq_mul_inv,mul_inv]
    ring
end Tree
end OAI.NumberTheory.RankCircuits.Leaf
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Scale
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous NSA.Pin35
def bits: (fixed ℕ) := Qbits 800
def mesh: (fixed ℝ) := W / Q 800
def gain: (fixed ℝ) := U ^ 512
def span: (fixed ℝ) := U ^ 944
def blend: (fixed ℝ) := mesh / span
def cutoff: (fixed ℝ) := U ^ 952
def steps: (fixed ℕ) := hnfloor (cutoff / mesh)
private lemma wpos14:0<W:=pow_pos (Q_pos 0) _
private lemma mlt14:mesh<1:=(div_lt_one (Q_pos 800)).mpr
  (K36.cap (K36.pow (K36.same U) 1024) (Q_gap (by decide:0<800)) (Q_pos _))
private lemma spos14:0<span:=pow_pos (Q_pos 0) _
private lemma two14:2≤U:=by
  simpa only [abs_of_pos (Q_pos 0),abs_of_pos (zero_lt_two:(0:Hy ℝ)<2)] using
    (Grow.trans_much B35.twice (Q_large 0).2).abs_lt.le
theorem mesh_pos:0< mesh:=div_pos wpos14 (Q_pos _)
theorem gain_pos:0<gain:=pow_pos (Q_pos 0) _
theorem gain_sq: gain ^ 2 = W:= (pow_mul ..).symm
theorem blend_pos:0<blend:=div_pos mesh_pos spos14
theorem blend_lt:blend<1:=(div_lt_one spos14).mpr (mlt14.trans_le (one_le_pow₀ (one_le_two.trans two14)))
theorem mix_span: blend * span = mesh :=
  div_mul_cancel₀ _ spos14.ne'
theorem bits_size: (2:(fixed ℝ)) ^ bits = Q 800 :=
  (Q_pow_two 800).symm
theorem mesh_exact: (2:(fixed ℝ)) ^ bits * mesh = W:= by
  rw [bits_size,mul_comm]
  exact div_mul_cancel₀ _ (Q_pos _).ne'
open ShelfModel
private lemma biasM14 {j:Stage} {x:Sample→ℝ} (h:Rep j blend x)
    (a:∀i,0<x i) (b:∀i,x i<1):
    Models j (assumeProof _ (fun η=>η.1.2<1) _ (assumeProof _ (fun η=>0<η.2) _
      (push _ (fun _=>ℝ) _ empty blend) blend_pos) blend_lt) (fun i=>⟨⟨⟨(),x i⟩,a i⟩,b i⟩):=
  by apply models_assumeProof;apply models_assumeProof;exact Pin27.model h
def bias:Hy (Set.Icc (0:ℝ) 1):=
  (read _ (fun _ => Set.Icc (0:ℝ) 1) (fun η => ⟨η.1.1.2,η.1.2.le,η.2.le⟩) (assumeProof _ (fun η => η.1.2 < 1) _ (assumeProof _ (fun η => 0 < η.2) _ (push _ (fun _ => ℝ) _ empty blend) blend_pos) blend_lt) _ (by
    obtain ⟨j,u,h⟩:=exists_rep_hy blend
    obtain ⟨r,_,e⟩:=reindex_of_eventually (((plt (pz j) h).mp blend_pos).and ((plt h (po j)).mp blend_lt))
    exact fits _ _ _ _ _ _ (biasM14 (h.reidx r) (fun i=>(e i).1) (fun i=>(e i).2)) (rep_std _ (↥(Set.Icc (0:ℝ) 1)))))
set_option maxHeartbeats 700000 in
theorem bias_val: (Pin27.map (fun b => b.val) bias) = blend:= by
  obtain ⟨j,u,h⟩:=exists_rep_hy blend
  obtain ⟨r,_,e⟩:=reindex_of_eventually (((plt (pz j) h).mp blend_pos).and ((plt h (po j)).mp blend_lt))
  have k:=h.reidx r
  have g:=biasM14 k (fun i=>(e i).1) (fun i=>(e i).2)
  have c:Rep r.stage bias (fun i=>(⟨u (r i),(e i).1.le,(e i).2.le⟩:Set.Icc (0:ℝ) 1)):=by
    unfold bias
    exact rep_read {t:{v:Σ _:Unit,ℝ // 0<v.2} // t.1.2<1} (fun _=>↥(Set.Icc (0:ℝ) 1))
      (fun η=>⟨η.1.1.2,η.1.2.le,η.2.le⟩) _ _ _ _ g
  exact (Pin27.mapRep (fun z:Set.Icc (0:ℝ) 1=>z.val) c).unique k
theorem bits_bound: (bits:(fixed ℝ)) < U:= by
  have v:=logQ_large 800
  have g:=Grow.mul (Grow.weaken (g:=hlog (Q 800)) B35.twice) (K36.same (hlog (Q 800)))
  rw [mul_one] at g
  exact (Qbits_cmp 800).2.trans_lt (K36.cap g v.2.2 (Q_pos 0))
theorem steps_time :
    (steps: (fixed ℝ)) * mesh ≤ cutoff ∧ cutoff < steps * mesh + mesh:= by
  have a:= mesh_pos
  have b:0≤cutoff:=(pow_pos (Q_pos 0) 952).le
  unfold steps
  obtain ⟨j,x,y,m,n⟩:=pair_rep_hy mesh cutoff
  have f:Rep j (hnfloor (cutoff/mesh)) (fun i=>⌊y i/x i⌋₊):=by
    unfold hnfloor
    exact rep_read (Σ _:PUnit.{1},ℝ) (fun _=>ℕ) (fun t=>⌊t.2⌋₊) _ _ _ _
      (models_push PUnit.{1} (fun _=>ℝ) (fixed ℝ) _ _ _ _ models_empty (pd n m))
  have k:=pm (phnat (α:=ℝ) f) m
  constructor
  · apply (ple k n).mpr
    filter_upwards [(plt (pz j) m).mp a,(ple (pz j) n).mp b] with i u v
    exact (le_div_iff₀ u).mp (Nat.floor_le (div_nonneg v u.le))
  apply (plt n (pa k m)).mpr
  filter_upwards [(plt (pz j) m).mp a] with i u
  simpa only [add_mul,one_mul] using (div_lt_iff₀ u).mp (Nat.lt_floor_add_one (y i/x i))
theorem steps_pos: 0 < steps:= by
  have u:1≤cutoff:=one_le_pow₀ (one_le_two.trans two14)
  have v:(0:Hy ℝ)<steps:=pos_of_mul_pos_left (by linarith only [steps_time.2,u,mlt14]) mesh_pos.le
  exact (hnatCast_lt (α:=ℝ)).mp (by rw [hnatCast_zero];exact v)
theorem attenuation :
    Much (Q 1000) ((1-blend) ^ (steps-1)) (1) := by
  have p:= blend_lt
  have v: 0 ≤ (1-blend) ^ (steps-1) := by
    revert p;refine (ask (ad (ad start blend) steps) _).use ?_;rintro ⟨⟨_,b⟩,n⟩ p;exact pow_nonneg (sub_nonneg.mpr p.le) _
  have e: U ^ 4 ≤ ((steps-1: (fixed ℕ)):(fixed ℝ)) * blend:= by
    have h:=steps_pos
    have w:((steps-1:(fixed ℕ)):(fixed ℝ))=steps-1:=by
      revert h;refine (ask (ad start steps) _).use ?_;rintro ⟨_,n⟩ h
      dsimp at h ⊢;rw [Nat.cast_sub (show 1≤n from h),Nat.cast_one]
    apply le_of_mul_le_mul_right _ spos14
    rw [mul_assoc,mix_span,w,sub_mul,one_mul]
    have t:U^4*span=U^948:=(pow_add U 4 944).symm
    have c:cutoff=U^948*U^4:=pow_add U 948 4
    have d:4≤U^4:=le_trans (by norm_num:(4:Hy ℝ)≤2^4) (pow_le_pow_left₀ zero_le_two two14 4)
    rw [t]
    linarith only [steps_time.2,mlt14,c,one_le_pow₀ (one_le_two.trans two14) (n:=948),
      mul_le_mul_of_nonneg_left d (pow_pos (Q_pos 0) 948).le]
  have k: (1-blend) ^ (steps-1) ≤ (expU 3)⁻¹:= by
    change _ ≤ (hexp (U ^ 4))⁻¹
    revert p e
    refine (ask (ad (ad (ad start blend) steps) (U^4)) _).use ?_
    rintro ⟨⟨⟨_,b⟩,n⟩,u⟩ p e
    dsimp at *
    rw [sub_eq_neg_add]
    refine (pow_le_pow_left₀ ?_ (Real.add_one_le_exp _) _).trans ?_
    · linarith
    · rw [← Real.exp_nat_mul,← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
  exact (K36.rise v k).trans_much (K36.inv (Q_expU_gap 1000 3).2)
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.Window.Growth
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Window
open Filter Real
open scoped Topology
def PowGrowth (f: ℝ → ℝ) : Prop :=
  ∃ n: ℕ,∀ᶠ x in atTop,|f x| ≤ x^n
namespace PowGrowth
variable {f g: ℝ → ℝ}
lemma const (c: ℝ) : PowGrowth (fun _ => c) :=
  ⟨1,by simpa only [pow_one] using eventually_ge_atTop |c|⟩
lemma self: PowGrowth (fun x => x) := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_nonneg hx,pow_one]
lemma mono (hf: PowGrowth f) (h: ∀ᶠ x in atTop,|g x| ≤ |f x|) :
    PowGrowth g:= by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n,(h.and hn).mono fun _ hp => hp.1.trans hp.2⟩
lemma add (hf: PowGrowth f) (hg: PowGrowth g) :
    PowGrowth (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨max m n + 1,?_⟩
  filter_upwards [hm,hn,eventually_ge_atTop 2] with x hf hg hx
  have h1: 1 ≤ x:= by linarith
  have h0:= zero_le_one.trans h1
  calc
    _ ≤ x ^ m + x ^ n:= (abs_add_le ..).trans (add_le_add hf hg)
    _ ≤ x ^ max m n + x ^ max m n:= by
      gcongr <;> simp
    _ ≤ _:= by rw [pow_succ,← mul_two]; gcongr
lemma mul (hf: PowGrowth f) (hg: PowGrowth g) :
    PowGrowth (fun x => f x * g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n,?_⟩
  filter_upwards [hm,hn] with x hf hg
  rw [abs_mul,pow_add]
  exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)
lemma pow (hf: PowGrowth f) (n: ℕ) :
    PowGrowth (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
lemma div_const (hf: PowGrowth f) (c: ℝ) :
    PowGrowth (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)
lemma decay_linear (hf: PowGrowth f) {b: ℝ} (hb: 0 < b) :
    Tendsto (fun x => f x * exp (-b * x)) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := hf
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb)
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),rpow_natCast]
  gcongr
lemma decay (hf: PowGrowth f) :
    Tendsto (fun x => f x * exp (-x)) atTop (𝓝 0) := by
  simpa using decay_linear hf zero_lt_one
end PowGrowth
end OAI.NumberTheory.RankCircuits.Window
end
end
-- OAI.NumberTheory.RankCircuits.Leaf.Descent
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Pin35
variable {g: Scale}
set_option maxHeartbeats 490000 in
theorem NSA.rankDescent {I: Obj} [Testable I]
    {p: I → Prop} (lp: Legal p)
    {r: I → (fixed ℝ)} (lr: Legal r) (rm: ∀ i,p i → g.Mod (r i))
    {f: I → g.R} (lf: Legal f)
    {b: g.R}
    (step: ∀ i,p i → b < f i → ∃ j,p j ∧ g.res (r j) < g.res (r i) ∧ f i ≤ f j) :
    ∀ i,p i → f i ≤ b:= by
  classical
  intro k pk
  by_contra! hi
  let: Nonempty I:= ⟨k⟩
  let m i:= if p i then i else k
  have lm:Legal m:=legal_fun fun J _ u=>plot_ite (lp.map u) u (legal_auto k J)
  have pm i: p (m i) := by unfold m; split <;> assumption
  let d i:= g.res (r (m i))
  have ld: Legal d:= by
    exact Scale.legal_res_of_mod (legal_fun fun _ _ u=>lr.map (lm.map u)) (fun i=>rm _ (pm i))
  obtain ⟨z,hz⟩ := ld.exists_min
  let a:= (f k - b) / (d k - d z + 1)
  have pos:0<d k-d z+1:=by linarith [hz k]
  have ap:0<a:=div_pos (sub_pos.mpr hi) pos
  have eq:a*(d k-d z+1)=f k-b:=div_mul_cancel₀ _ pos.ne' 
  have ls:Legal (fun i=>f (m i)-a*d i):=
    legal_fun fun J _ u=>(Scale.legal_sub.map (lf.map (lm.map u))).app
      ((Scale.legal_mul.map (legal_auto a J)).app (ld.map u))
  obtain ⟨i,h⟩ := ls.exists_max
  have vk:= h k
  rw [show m k = k from ite_eq_left pk] at vk
  have bad:b<f (m i):=by linarith only [eq,vk,ap,mul_le_mul_of_nonneg_left (hz i) ap.le]
  obtain ⟨j,pj,jd,jf⟩ := step _ (pm i) bad
  have e: m j = j:= ite_eq_left pj
  have dj: d j < d i:= by unfold d; rwa [e]
  have vj:= h j
  rw [e] at vj
  linarith only [vj,jf,mul_lt_mul_of_pos_left dj ap]
namespace Leaf
abbrev HTree:= Hy Tree
abbrev HWeight:= Hy (Set.Icc (0:ℝ) 1)
def HWeight.val (w: HWeight) : (fixed ℝ) := (hmap (fun w => w.val) w)
def HWeight.res (w: HWeight) (g: Scale) : g.R:= g.res w.val
theorem HWeight.bounds (w: HWeight) : 0 ≤ w.val ∧ w.val ≤ 1:= by
  refine (ask (ad start w) _).use ?_;rintro ⟨_,w⟩;exact w.property
theorem HWeight.res_bounds (w: HWeight) (g: Scale) :
    0 ≤ w.res g ∧ w.res g ≤ 1:= by
  have m:=g.mod_one.of_between w.bounds.1 w.bounds.2
  exact ⟨B35.nonneg m w.bounds.1,by simpa [HWeight.res] using B35.res m g.mod_one w.bounds.2⟩
theorem HWeight.legal_res: Legal (fun w: HWeight => w.res g) := by
  exact Scale.legal_res_of_mod (f:=val) (legal_fun fun _ _ x=>Lift.plot_map Subtype.val x)
    (fun w=>g.mod_one.of_between (HWeight.bounds w).1 (HWeight.bounds w).2)
namespace HTree
def nil: HTree:= std .nil
def cons (w: HWeight) (t: HTree) : HTree:= (hmap₂ (fun w t => t.cons w) w t)
def ht (t: HTree) : (fixed ℕ) := (hmap (fun t => t.depth) t)
def size (t: HTree) : (fixed ℕ) := (hmap (fun t => t.size) t)
def append (s t: HTree) : HTree:= (hmap₂ (fun s t => s.append t) s t)
def uniform (n: (fixed ℕ)) : HTree:= (hmap (fun n => Tree.uniform n) n)
@[simp] theorem ht_nil: nil.ht = 0:=by
  refine (ask start _).use ?_
  rintro _;rfl
@[simp] theorem ht_cons (w t) : (cons w t).ht = t.ht + 1:=by
  refine (ask (ad (ad start w) t) _).use ?_
  rintro ⟨⟨_,w⟩,t⟩;rfl
@[simp] theorem ht_uniform (n) : (uniform n).ht = n:=by
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩;exact Tree.depth_uniform _
@[simp] theorem ht_append (s t) : (append s t).ht = s.ht + t.ht:= by
  refine (ask (ad (ad start s) t) _).use ?_;rintro ⟨⟨_,s⟩,t⟩;dsimp
  induction s with
  | nil => simp [Tree.append,Tree.depth]
  | cons _ _ ih => simp [Tree.append,Tree.depth,ih]; omega
@[simp] theorem size_nil: nil.size = 1:=by
  refine (ask start _).use ?_
  rintro _;rfl
@[simp] theorem size_cons (w t) : (cons w t).size = 2 * t.size:=by
  refine (ask (ad (ad start w) t) _).use ?_
  rintro ⟨⟨_,w⟩,t⟩;exact Tree.size_cons _ _
theorem size_pos (t: HTree) : 0 < t.size:=by
  refine (ask (ad start t) _).use ?_
  rintro ⟨_,t⟩;exact pow_pos (by decide:0<(2:ℕ)) _
@[simp] theorem size_append (s t) : (append s t).size = s.size * t.size:= by
  have h:= ht_append s t
  revert h;refine (ask (ad (ad start s) t) _).use ?_;rintro ⟨⟨_,s⟩,t⟩ h;dsimp at h ⊢
  rw [Tree.size,h,pow_add]; rfl
theorem casesTree (t: HTree) : t = nil ∨ ∃ w s,t = cons w s:= by
  refine (ask (ad start t) _).use ?_;rintro ⟨_,t⟩;dsimp
  cases t <;> simp
abbrev Map:=Arr (fixed ℕ) (fixed ℕ)
def left (k: Map) : Map:= (ipack (fun i => k (2*i)))
def right (k: Map) : Map:= (ipack (fun i => k (2*i+1)))
@[simp] theorem left_apply (k: Map) (i: (fixed ℕ)) : left k i = k (2*i) :=by
  have h:∃m:Map,∀i,m i=2*i:=by
    refine (ask start _).use ?_;intro
    exact ⟨fun i=>2*i,fun _=>rfl⟩
  obtain ⟨m,t⟩:=h
  exact ipack_apply_of_internal ((isInternal_arr k).comp (g:=fun i=>2*i) ⟨m,(funext t).symm⟩) i
@[simp] theorem right_apply (k: Map) (i: (fixed ℕ)) : right k i = k (2*i+1) :=by
  have h:∃m:Map,∀i,m i=2*i+1:=by
    refine (ask start _).use ?_;intro
    exact ⟨fun i=>2*i+1,fun _=>rfl⟩
  obtain ⟨m,t⟩:=h
  exact ipack_apply_of_internal ((isInternal_arr k).comp (g:=fun i=>2*i+1) ⟨m,(funext t).symm⟩) i
end HTree
end Leaf
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Design
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open Leaf
namespace Design
structure Schedule where
  targets: ℕ
  bias: ℕ
namespace Schedule
variable (q: Schedule)
def R: ℕ:= 2 ^ q.bias
def length:= q.targets + q.R ^ 10
def rounds:= q.targets * q.length
structure Tap where
  r: ℕ
  b: ℕ
def tap (t: ℕ) : Tap :=
  let k:= q.targets - (t / q.length + 1)
  let j:= t % q.length
  if j < q.targets then
    ⟨if j ≤ k then 2 ^ (k - j) else 0,1⟩
  else
    ⟨2 ^ k,q.bias⟩
namespace Tap
variable (u: Tap)
def depth:= u.b + 1
def offset (i: ℕ) :=
  if i % 2 ^ u.b ≠ 0 then u.r
  else if i / 2 ^ u.b = 0 then 0
  else 2 * u.r
end Tap
def deep: ℕ → ℕ
  | 0 => 0
  | t+1 => (q.tap t).depth + deep t
def depth:= q.deep q.rounds
def offsets: ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,i =>
    let n:= 2 ^ (q.tap t).depth
    (q.tap t).offset (i % n) + offsets t (i / n)
end Schedule
def tree (k: ℕ) (b: Schedule) (_m: ℕ) : Tree :=
  (Tree.uniform b.depth).append (Tree.uniform k)
def delay (b: Schedule) (m i: ℕ) := min m (b.offsets b.rounds i)
theorem delay_le (b: Schedule) (m i) : delay b m i ≤ m:= min_le_left ..
def stamp (k: ℕ) (b: Schedule) (m i: ℕ) :=
  delay b m (i % 2 ^ b.depth) + min (i / 2 ^ b.depth) (2 ^ k)
theorem stamp_le k b m i: stamp k b m i ≤ m + 2^k :=
  Nat.add_le_add (delay_le ..) (min_le_right ..)
theorem avg_stamp k b m (f: ℕ → ℝ) :
    (tree k b m).avg (fun i => f (stamp k b m i)) =
    (Tree.uniform b.depth).avg (fun i =>
      (Tree.uniform k).avg (fun j => f (delay b m i + j))) := by
  rw [tree,Tree.avg_append]
  apply Tree.avg_congr; intro i hi
  apply Tree.avg_congr; intro j hj
  simp only [stamp,Tree.size,Tree.depth_uniform] at hi hj ⊢
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hi,
    zero_add,min_eq_left hj.le]
end Design
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Profile
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous NSA.Pin35
structure Profile where
  speed2: (fixed ℝ)
  sq: Arr (fixed ℝ) (fixed ℝ)
  normalized: Much 2 (speed2 - 1/2) 1
  nonneg (z) : 0 ≤ sq z
  upper (z) : sq z ≤ speed2*z^2
  lower (z) : speed2*z^2 - 10000*z^4/span^2 ≤ sq z
  even (z) : sq (-z) = sq z
namespace Profile
variable (p: Profile)
@[simp] theorem sq_zero: p.sq 0 = 0:= by linarith [p.nonneg 0,p.upper 0]
private lemma norm14 {s:Hy ℝ} (h:Much 2 (s-1/2) 1):0≤ s∧s ≤ 1:=by
  have v:|s-1/2|<1/2:=by
    by_contra! t
    apply h
    refine ⟨1,?_⟩
    rw [pow_one,abs_one]
    exact le_trans (by linarith:1≤2*|s-1/2|) (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
  exact ⟨by linarith [(abs_lt.mp v).1],by linarith [(abs_lt.mp v).2]⟩
theorem speed_bound: 0 ≤ p.speed2 ∧ p.speed2 ≤ 1:= by
  exact norm14 p.normalized
theorem le_sq (z) : p.sq z ≤ z^2:=
  (p.upper z).trans (mul_le_of_le_one_left (sq_nonneg z) p.speed_bound.2)
private def clip (s: (fixed ℝ)) (f: Arr (fixed ℝ) (fixed ℝ)) : Arr (fixed ℝ) (fixed ℝ) :=
  (ipack (fun z => max (max 0 (s*z^2 - 10000*z^4/span^2)) (min (s*z^2) (f |z|))))
set_option maxHeartbeats 730000 in
private theorem clip_eq (s: (fixed ℝ)) (f: Arr (fixed ℝ) (fixed ℝ)) (z) :
    clip s f z = max (max 0 (s*z^2 - 10000*z^4/span^2)) (min (s*z^2) (f |z|)) := by
  have x:IsInternal (fun z:Hy ℝ=>z):=IsInternal.id
  have c (r:Hy ℝ):IsInternal (fun _:Hy ℝ=>r):=isInternal_const _ r
  have y:IsInternal (fun z:Hy ℝ=>s*z^2):=RichMeta.internal_map₂ (·*·) (c s) (RichMeta.internal_map (fun z:ℝ=>z^2) x)
  have u:IsInternal (fun z:Hy ℝ=>10000*z^4/span^2):=RichMeta.internal_map₂ (·/·) (RichMeta.internal_map₂ (·*·) (c 10000)
    (RichMeta.internal_map (fun z:ℝ=>z^4) x)) (c (span^2))
  have e:IsInternal (fun z:Hy ℝ=>|z|):=by
    simp only [abs_eq_max_neg]
    exact RichMeta.internal_map₂ max x (RichMeta.internal_map (fun z:ℝ=>-z) x)
  have v:IsInternal (fun z:Hy ℝ=>f |z|):=(isInternal_arr f).comp e
  exact ipack_apply_of_internal (RichMeta.internal_map₂ max
    (RichMeta.internal_map₂ max (c 0) (RichMeta.internal_map₂ (·-·) y u))
    (RichMeta.internal_map₂ min y v)) z
variable (s: (fixed ℝ)) (h: Much 2 (s - 1/2) 1) (f: Arr (fixed ℝ) (fixed ℝ))
def fromClip: Profile where
  speed2:= s
  sq:= clip s f
  normalized:= h
  nonneg z:= by rw [clip_eq];exact (le_max_left ..).trans (le_max_left ..)
  upper z:= by
    have u:0≤ s:=(norm14 h).1
    rw [clip_eq]
    exact max_le (max_le (mul_nonneg u (sq_nonneg _)) (sub_le_self _ (by positivity))) (min_le_left ..)
  lower z:= by rw [clip_eq]; exact (le_max_right ..).trans (le_max_left ..)
  even z:= by rw [clip_eq,clip_eq,abs_neg,neg_sq,show (-z)^4=z^4 by ring]
theorem fromClip_sq (z) :
    (fromClip s h f).sq z = max (max 0 (s*z^2 - 10000*z^4/span^2)) (min (s*z^2) (f |z|)) :=
  clip_eq ..
end Profile
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Distribution
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open Leaf
namespace Design
theorem avg_add_const (t: Tree) (f: ℕ → ℝ) (c: ℝ) :
    t.avg (fun i => f i + c) = t.avg f + c:= by
  induction t generalizing f with
  | nil => rfl
  | cons b t ih =>
    rw [Tree.avg_cons,Tree.avg_cons,ih (fun i => f (2*i)),ih (fun i => f (2*i+1))]
    ring
def count (n: ℕ) (x: ℝ) : ℝ :=
  ∑ i ∈ Finset.range n,if (i:ℝ) ≤ x then 1 else 0
theorem count_est (n: ℕ) (x: ℝ) :
    min (n:ℝ) (max x 0) ≤ count n x ∧ count n x ≤ min (n:ℝ) (max (x+1) 0) := by
  unfold count
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hn: (0:ℝ) ≤ n:= by positivity
    rcases le_or_gt (n:ℝ) x with h|h
    · rw [ite_eq_left h]
      have e:= ih.1
      rw [min_eq_left (h.trans (le_max_left _ _))] at e
      constructor
      · exact (min_le_left _ _).trans (by linarith)
      · exact le_min (by linarith [(le_min_iff.mp ih.2).1])
          ((show _ ≤ x + 1 by linarith [(le_min_iff.mp ih.2).1]).trans (le_max_left _ _))
    · rw [ite_eq_right (not_le.mpr h),add_zero]
      have hn' : max x 0 ≤ (n:ℝ) := max_le h.le hn
      exact ⟨(min_le_right _ _).trans ((min_eq_right hn') ▸ ih.1),
        ih.2.trans (min_le_min (le_add_of_nonneg_right zero_le_one) le_rfl)⟩
theorem count_upper (n: ℕ) {x y: ℝ} (h: x ≤ y) :
    count n y ≤ count n x + (y-x+1) := by
  have a:= (count_est n x).1
  have b:= le_min_iff.mp (count_est n y).2
  rcases min_choice (n:ℝ) (max x 0) with t|t <;> rw [t] at a
  · linarith [b.1]
  · rcases max_choice (y+1) 0 with s|s <;>
      linarith [b.2,le_max_left x 0,le_max_right x 0]
theorem count_lower (n: ℕ) {x y: ℝ} (hx: 0 ≤ x) (hy: y ≤ n) :
    count n x ≤ count n y + (x-y+1) := by
  have a:= (le_min_iff.mp (count_est n x).2).2
  rw [max_eq_left (by linarith)] at a
  have b:= (le_min hy (le_max_left _ _)).trans (count_est n y).1
  linarith
variable (k: ℕ) (b: Schedule) (m: ℕ)
def cdf (x: ℝ) : ℝ :=
  (tree k b m).avg (fun i => if (stamp k b m i: ℝ) ≤ x then 1 else 0)
theorem cdf_eq (x: ℝ) :
    cdf k b m x = (Tree.uniform b.depth).avg
      (fun i => count (2^k) (x - delay b m i) / 2^k) := by
  rw [cdf,avg_stamp k b m (fun i => if (i:ℝ) ≤ x then 1 else 0)]
  apply Tree.avg_congr; intro i _
  rw [count,Tree.avg_uniform]
  simp only [Nat.cast_add,le_sub_iff_add_le']
theorem cdf_upper {x y: ℝ} (h: x ≤ y) :
    cdf k b m y ≤ cdf k b m x + (y-x+1)/2^k:= by
  rw [cdf_eq,cdf_eq,← avg_add_const]
  apply Tree.avg_mono; intro i _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [count_upper (2^k) (sub_le_sub_right h (delay b m i))]
theorem cdf_lower {x y: ℝ} (hx: m ≤ x) (hy: y ≤ 2^k) :
    cdf k b m x ≤ cdf k b m y + (x-y+1)/2^k:= by
  rw [cdf_eq,cdf_eq,← avg_add_const]
  apply Tree.avg_mono; intro i _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd: (delay b m i: ℝ) ≤ m:= by exact_mod_cast delay_le b m i
  have hn: 0 ≤ (delay b m i: ℝ) := by positivity
  linarith only [count_lower (2^k) (x:=x-delay b m i) (y:=y-delay b m i)
    (by linarith) (by push_cast; linarith)]
theorem cdf_mono {x y: ℝ} (h: x ≤ y) :
    cdf k b m x ≤ cdf k b m y:= by
  apply Tree.avg_mono; intro i _
  split <;> split <;> linarith
theorem cdf_bounds (x: ℝ) : 0 ≤ cdf k b m x ∧ cdf k b m x ≤ 1 :=
  ⟨Tree.le_avg (by intros; split <;> norm_num),Tree.avg_le (by intros; split <;> norm_num)⟩
theorem cdf_zero {x: ℝ} (h: x < 0) : cdf k b m x = 0:= by
  apply le_antisymm _ (cdf_bounds ..).1
  apply Tree.avg_le; intro i _
  rw [ite_eq_right (not_le.mpr (h.trans_le (by positivity)))]
theorem cdf_one {x: ℝ} (h: m + 2^k ≤ x) : cdf k b m x = 1:= by
  apply le_antisymm (cdf_bounds ..).2
  apply Tree.le_avg; intro i _
  rw [ite_eq_left ((show (stamp k b m i: ℝ) ≤ m + 2^k by exact_mod_cast stamp_le k b m i).trans h)]
end Design
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Sum
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous NSA.Pin21
namespace Profile
variable {I: Obj} [HIdx I] (p: Profile)
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
private abbrev ctx14 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩)
  (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
set_option maxRecDepth 2800 in
def sum (x: Arr I (fixed ℝ)) : (fixed ℝ) := (read _ (fun _ => ℝ) (fun η => (@Finset.univ _ η.1.2).sum (fun i=>η.1.1.1.2 (η.1.1.2 i))) (push _ (fun η => DecidableEq η.1.1.1.2) _ (push _ (fun η => Fintype η.1.1.2) _ (push _ (fun η => η.1.2 → ℝ) _ (push _ (fun _ => ℝ → ℝ) _ (push _ (fun _ => Type) _ empty I) p.sq) x) (idxFin (I:=I))) (idxDec (I:=I))) _ (by obtain ⟨r0,u0,h0⟩ := wdGet I .first (fun _ => Type) (rep_std _ Type); obtain ⟨r1,u1,h1⟩ := wdGet p.sq r0.stage (fun _ => ℝ → ℝ) (rep_arr (rep_std _ ℝ) (rep_std _ ℝ)); obtain ⟨r2,u2,h2⟩ := wdGet x r1.stage (fun i => (u0 (r1 i)) → ℝ) (rep_arr (h0.reidx r1) (rep_std _ ℝ)); obtain ⟨r3,u3,h3⟩ := wdGet (idxFin (I:=I)) r2.stage (fun i => Fintype (u0 (r1 (r2 i)))) (rep_FintObj ((h0.reidx r1).reidx r2)); obtain ⟨r4,u4,h4⟩ := wdGet (idxDec (I:=I)) r3.stage (fun i => DecidableEq (u0 (r1 (r2 (r3 i))))) (rep_DecEqObj (((h0.reidx r1).reidx r2).reidx r3)); refine fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ((models_push _ _ _ _ _ _ _ ((models_push _ _ _ _ _ _ _ ((models_push _ _ _ _ _ _ _ ((models_push _ _ _ _ _ _ _ (models_empty.reidx r0) h0).reidx r1) h1).reidx r2) h2).reidx r3) h3).reidx r4) h4) (rep_std _ ℝ)))
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
theorem sum_nonneg (x: Arr I (fixed ℝ)) : 0 ≤ p.sum x:= by
  have h:= p.nonneg
  revert h;refine (askM (ad (ad (ctx14 I) x (HMatrix.vecImage ℝ here2)) p.sq (HMatrix.vecImage ℝ constV)) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,x⟩,s⟩ h;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  exact Finset.sum_nonneg (fun _ _ => h _)
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
@[simp] theorem sum_zero: p.sum (0: Arr I (fixed ℝ)) = 0:= by
  have h:= p.sq_zero
  revert h;refine (askM (ad (ctx14 I) p.sq (HMatrix.vecImage ℝ constV)) _).use ?_
  rintro ⟨⟨⟨⟨_,I⟩,f⟩,d⟩,s⟩ h;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  simp [h]
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
@[simp] theorem sum_neg (x: Arr I (fixed ℝ)) : p.sum (-x) = p.sum x:= by
  have h (i:I):p.sq ((-x) i)=p.sq (x i):=by simpa only [Arr.neg_apply] using p.even (x i)
  generalize -x=w at h ⊢
  revert h;refine (askM (ad (ad (ad (ctx14 I) x (HMatrix.vecImage ℝ here2)) w (HMatrix.vecImage ℝ (prev here2))) p.sq (HMatrix.vecImage ℝ constV)) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,x⟩,w⟩,s⟩ h;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  exact Finset.sum_congr rfl fun i _=>h i
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
theorem sum_add {x y: Arr I (fixed ℝ)} (h: ∀ i,x i = 0 ∨ y i = 0) :
    p.sum (x+y) = p.sum x + p.sum y:= by
  have k (i:I):p.sq ((x+y) i)=p.sq (x i)+p.sq (y i):=by
    rcases h i with e|e <;> simp [e,p.sq_zero]
  generalize x+y=w at k ⊢
  revert k;refine (askM (ad (ad (ad (ad (ctx14 I) x (HMatrix.vecImage ℝ here2)) y (HMatrix.vecImage ℝ (prev here2))) w (HMatrix.vecImage ℝ (prev (prev here2)))) p.sq (HMatrix.vecImage ℝ constV)) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,x⟩,y⟩,w⟩,s⟩ k;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact k i
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
theorem sum_single (i: I) (z: (fixed ℝ)) : p.sum (hsingle i z) = p.sq z:= by
  have k:= p.sq_zero
  revert k;refine (askM (ad (ad (ad (ctx14 I) i ⟨_,here2⟩) z ⟨_,constV⟩) p.sq (HMatrix.vecImage ℝ constV)) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,i⟩,z⟩,s⟩ k;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h,k]
  · simp
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
theorem sum_upper (x: Arr I (fixed ℝ)) : p.sum x ≤ p.speed2 * hvnorm x ^ 2:= by
  rw [hvnorm_sq]
  have h:= p.upper
  revert h;refine (askM (ad (ad (ad (ctx14 I) x (HMatrix.vecImage ℝ here2)) p.sq (HMatrix.vecImage ℝ constV)) p.speed2 ⟨_,constV⟩) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,x⟩,s⟩,v⟩ h;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  rw [dotProduct,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by simpa only [pow_two] using h (x i))
set_option maxHeartbeats 540000 in
set_option maxRecDepth 2800 in
theorem sum_lower {x: Arr I (fixed ℝ)} {m: (fixed ℝ)} (h: ∀ i,|x i| ≤ m) :
    (p.speed2 - 10000*m^2/span^2) * hvnorm x ^ 2 ≤ p.sum x:= by
  have k (i) : (p.speed2 - 10000*m^2/span^2) * (x i * x i) ≤ p.sq (x i) := by
    refine le_trans ?_ (p.lower _)
    have v:=mul_self_le_mul_self (abs_nonneg _) (h i)
    rw [abs_mul_abs_self] at v
    have u:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num:(0:Hy ℝ)≤10000)) (sq_nonneg (x i)))
      (sq_nonneg span)
    rw [sub_mul,div_mul_eq_mul_div,←pow_two]
    apply sub_le_sub
    · exact le_rfl
    · convert u using 1 <;> ring
  rw [hvnorm_sq]
  generalize (p.speed2 - 10000*m^2/span^2)=c at k ⊢
  revert k;refine (askM (ad (ad (ad (ctx14 I) x (HMatrix.vecImage ℝ here2)) p.sq (HMatrix.vecImage ℝ constV)) c ⟨_,constV⟩) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,f⟩,d⟩,x⟩,s⟩,c⟩ k;letI:Fintype I:=f;letI:DecidableEq I:=d;dsimp at *
  rw [dotProduct,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => k i)
theorem sum_quartic (x: Arr I (fixed ℝ)) :
    p.speed2 * hvnorm x ^ 2 - 10000*hvnorm x ^ 4/span^2 ≤ p.sum x:= by
  refine le_trans ?_ (p.sum_lower (entry_le_hvnorm x));exact le_of_eq (by ring)
theorem sum_le_sq (x: Arr I (fixed ℝ)) : p.sum x ≤ hvnorm x ^ 2:= by
  exact (p.sum_upper x).trans (mul_le_of_le_one_left (sq_nonneg _) p.speed_bound.2)
end Profile
end OAI.NumberTheory.RankCircuits.Ramp
end
end
-- OAI.NumberTheory.RankCircuits.Ramp.Clock
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous NSA.Pin35
def startSteps: (fixed ℕ) := bits - Qbits 0 * 77
def schedule: Hy Design.Schedule :=
  (hmap₂ (fun t v => ⟨t,Nat.clog 2 v⟩) startSteps (Qbits 810))
def trees: Arr (fixed ℕ) (fixed Leaf.Tree) :=
  (ipack (fun i => hmap₂ (fun u i => Design.tree u.1 u.2 i) (hpair bits schedule) i))
def tree: Hy Leaf.Tree:= trees steps
def stamp: Arr (fixed ℕ) (fixed ℝ) :=
  (ipack (fun i => hmap₂ (fun u i => (Design.stamp u.1.1 u.1.2 u.2 i:ℝ)) (hpair (hpair bits schedule) steps) i * mesh))
def temp: Arr (fixed ℝ) (fixed ℝ) :=
  (ipack (fun x => gain * hmap₂ (fun u t => Design.cdf u.1.1 u.1.2 u.2 t) (hpair (hpair bits schedule) steps) (x/mesh)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
private lemma te14 (x:Hy ℝ):temp x=gain*hmap₂ (fun u t=>Design.cdf u.1.1 u.1.2 u.2 t)
    (hpair (hpair bits schedule) steps) (x/mesh):=by
  have l:IsInternal (fun z:Hy ℝ=>z):=IsInternal.id
  exact ipack_apply_of_internal (RichMeta.internal_map₂ (·*·) (isInternal_const _ gain)
    (RichMeta.internal_map₂ (fun u t=>Design.cdf u.1.1 u.1.2 u.2 t)
      (isInternal_const _ (hpair (hpair bits schedule) steps))
      (RichMeta.internal_map₂ (·/·) l (isInternal_const _ mesh)))) x
private lemma packSM {α:Type} (u:Hy α) (f:α→ℕ→ℝ) (m:Hy ℝ) (i:Hy ℕ):
    ipack (fun k=>hmap₂ f u k*m) i=hmap₂ f u i*m:=by
  have l:IsInternal (fun z:Hy ℕ=>z):=IsInternal.id
  have h:IsInternal (fun z:Hy ℕ=>hmap₂ f u z):=RichMeta.internal_map₂ f (isInternal_const _ u) l
  exact ipack_apply_of_internal (RichMeta.internal_map₂ (·*·) h (isInternal_const _ m)) i
private lemma se14 (i:Hy ℕ):stamp i=hmap₂ (fun u i=>(Design.stamp u.1.1 u.1.2 u.2 i:ℝ))
    (hpair (hpair bits schedule) steps) i*mesh:=packSM _ _ _ _
private lemma packTR {α β:Type} (u:Hy α) (f:α→ℕ→β) (i:Hy ℕ):
    ipack (fun k=>hmap₂ f u k) i=hmap₂ f u i:=by
  have l:IsInternal (fun z:Hy ℕ=>z):=IsInternal.id
  exact ipack_apply_of_internal (RichMeta.internal_map₂ f (isInternal_const _ u) l) i
private lemma tr14:tree=hmap₂ (fun u i=>Design.tree u.1 u.2 i) (hpair bits schedule) steps:=packTR _ _ _
set_option maxHeartbeats 380000 in
theorem temp_eq (x: (fixed ℝ)) :
    temp x = gain * (read _ (fun _ => ℝ) (fun η => η.1.1.2.avg (fun i => if η.1.2 i ≤ η.2 then 1 else 0)) (push _ (fun _ => ℝ) _ (push _ (fun _ => ℕ → ℝ) _ (push _ (fun _ => Leaf.Tree) _ empty tree) stamp) x) _ (by obtain ⟨r0,u0,h0⟩ := wdGet tree .first (fun _ => Leaf.Tree) (rep_std _ Leaf.Tree); obtain ⟨r1,u1,h1⟩ := wdGet stamp r0.stage (fun _ => ℕ → ℝ) (rep_arr (rep_std _ ℕ) (rep_std _ ℝ)); obtain ⟨r2,u2,h2⟩ := wdGet x r1.stage (fun _ => ℝ) (rep_std _ ℝ); refine fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ((models_push _ _ _ _ _ _ _ ((models_push _ _ _ _ _ _ _ (models_empty.reidx r0) h0).reidx r1) h1).reidx r2) h2) (rep_std _ ℝ))) := by
  rw [te14];congr 1
  have p:=mesh_pos;have e:=se14;have r:=tr14
  revert p e r;refine (ask (ad (ad (ad (ad (ad (ad (ad start bits) schedule) steps) mesh) stamp) tree) x) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,mesh⟩,stamp⟩,tree⟩,x⟩ p e r;dsimp at *
  subst tree;simp only [Design.cdf,e,le_div_iff₀ p]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem stamp_bounds (i: (fixed ℕ)) :
    0 ≤ stamp i ∧ stamp i ≤ W + cutoff:= by
  have h: stamp i ≤ (steps + (2:(fixed ℝ))^bits) * mesh:= by
    rw [se14]
    have p:= mesh_pos.le
    revert p;refine (ask (ad (ad (ad (ad (ad start bits) schedule) steps) i) mesh) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,i⟩,mesh⟩ p;dsimp at *
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Design.stamp_le ..) p
  constructor
  · rw [se14];have p:=mesh_pos
    revert p;refine (ask (ad (ad (ad (ad (ad start bits) schedule) steps) i) mesh) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,i⟩,mesh⟩ p;dsimp at *;positivity
  · rw [add_mul,mesh_exact] at h
    linarith [steps_time]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem temp_bounds (x: (fixed ℝ)) : 0 ≤ temp x ∧ temp x ≤ gain:= by
  rw [te14];have p:=gain_pos.le
  revert p;refine (ask (ad (ad (ad (ad (ad (ad start bits) schedule) steps) gain) x) mesh) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,gain⟩,x⟩,mesh⟩ p;dsimp at *
  constructor
  · exact mul_nonneg p (Design.cdf_bounds ..).1
  · exact mul_le_of_le_one_right p (Design.cdf_bounds ..).2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem temp_zero {x: (fixed ℝ)} (h: x < 0) : temp x = 0:= by
  rw [te14];have p:=mesh_pos
  revert h p;refine (ask (ad (ad (ad (ad (ad (ad start bits) schedule) steps) gain) x) mesh) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,gain⟩,x⟩,mesh⟩ h p;dsimp at *
  rw [Design.cdf_zero _ _ _ (div_neg_of_neg_of_pos h p),mul_zero]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem temp_full {x: (fixed ℝ)} (h: W + cutoff ≤ x) : temp x = gain:= by
  have h' : steps + (2:(fixed ℝ))^bits ≤ x/mesh:= by
    rw [le_div_iff₀ mesh_pos,add_mul,mesh_exact]
    linarith [steps_time]
  rw [te14];revert h';refine (ask (ad (ad (ad (ad (ad (ad start bits) schedule) steps) gain) x) mesh) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,gain⟩,x⟩,mesh⟩ h';dsimp at *
  rw [Design.cdf_one _ _ _ h',mul_one]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem temp_mono {x y: (fixed ℝ)} (h: x ≤ y) : temp x ≤ temp y:= by
  have p:= mesh_pos
  have q:= gain_pos.le
  rw [te14,te14];revert h p q;refine (ask (ad (ad (ad (ad (ad (ad (ad start bits) schedule) steps) gain) x) y) mesh) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,gain⟩,x⟩,y⟩,mesh⟩ h p q;dsimp at *
  exact mul_le_mul_of_nonneg_left (Design.cdf_mono _ _ _ (div_le_div_of_nonneg_right h p.le)) q
private theorem rate (x y: (fixed ℝ)) :
    (y-x+mesh)/gain =
    gain * ((y/mesh-x/mesh+1) / (2:(fixed ℝ))^bits) := by
  rw [← sub_div,← div_self mesh_pos.ne',← add_div,div_div,
    mul_comm mesh,mesh_exact,← gain_sq,sq,← div_div]
  rw [mul_div_cancel₀ _ gain_pos.ne']
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem temp_upper {x y: (fixed ℝ)} (h: x ≤ y) :
    temp y - temp x ≤ (y-x+mesh)/gain:= by
  rw [rate]
  have hr:x/mesh≤y/mesh:=div_le_div_of_nonneg_right h mesh_pos.le
  rw [te14,te14,←mul_sub];apply mul_le_mul_of_nonneg_left _ gain_pos.le
  generalize x/mesh=u at hr ⊢;generalize y/mesh=v at hr ⊢;revert hr;refine (ask (ad (ad (ad (ad (ad start bits) schedule) steps) u) v) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,u⟩,v⟩ hr;dsimp at *
  exact sub_le_iff_le_add'.mpr (Design.cdf_upper _ _ _ hr)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 380000 in
theorem temp_lower {x y: (fixed ℝ)} (hx: cutoff ≤ x) (hy: y ≤ W) :
    (y-x-mesh)/gain ≤ temp y - temp x:= by
  rw [show y-x-mesh = -(x-y+mesh) by ring,neg_div,rate]
  have rx:steps≤x/mesh:=(le_div_iff₀ mesh_pos).mpr (steps_time.1.trans hx)
  have ry: y/mesh ≤ (2:(fixed ℝ))^bits:= by rwa [div_le_iff₀ mesh_pos,mesh_exact]
  rw [te14,te14,←mul_sub,←mul_neg];apply mul_le_mul_of_nonneg_left _ gain_pos.le
  generalize x/mesh=u at rx ⊢;generalize y/mesh=v at ry ⊢;revert rx ry;refine (ask (ad (ad (ad (ad (ad start bits) schedule) steps) u) v) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,bits⟩,schedule⟩,steps⟩,u⟩,v⟩ rx ry;dsimp at *
  rw [neg_le,neg_sub]
  exact sub_le_iff_le_add'.mpr (Design.cdf_lower _ _ _ rx ry)
end OAI.NumberTheory.RankCircuits.Ramp
end
end
