import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B029
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
  data: Env Γ
  holds: (j: Stage) → (Sample → Γ) → Prop
  valid: ∃ j s,Models j data s ∧ holds j s
  move: ∀ {j s},holds j s → ∀ r: Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase: CapturePack Unit where
  data:=empty
  holds _ _:=True
  valid := ⟨.first,_,models_empty,trivial⟩
  move _ _:=trivial
private noncomputable abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    {I: Obj.{w₂}} (x: I)
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Sigma F) where
  data:=push _ F _ b.data x
  holds j u:=b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
  valid:=by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
    exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
  move h r := ⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdProof {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Prop)
    {p: Prop} (x: p)
    (hr: ∀ j s,b.holds j s → Tr j p (fun i => F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [tr_readProp,tr_nonempty,tr_not,rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Subtype F) where
  data:=assumeProof _ F _ b.data x
  holds j u:=b.holds j (fun i => (u i).1)
  valid:=by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,_,k⟩ := reindex_of_eventually ((hr j s h).mp x)
    exact ⟨_,_,models_assumeProof _ F _ _ x _ k (m.reidx r),b.move h r⟩
  move h r:=b.move h r
private noncomputable abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    (f: ∀ u,F u) {I: Obj.{w₂}}
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    I:=read _ F f b.data I (by
      obtain ⟨j,s,m,h⟩ := b.valid
      exact fits _ _ _ _ _ _ m (hr j s h))
end
-- OAI.NumberTheory.EllipticRank.Flux.Template
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux
open OAI.NumberTheory.RankCircuits NSA HX Growth
open XTR
variable {G: Scale} {k: Sig G}
structure Template (C: HX G k) where
  N: NSA.Obj.{0}
  [testable: Testable N]
  emit {V: C.Obj} : (N → V.Sub) → N → V.Sub
  penalty {V: C.Obj} : (N → V.Sub) → G.R
  legal_emit: Legal (@emit)
  legal_penalty: Legal (@penalty)
  stack {I: NSA.Obj.{0}} [G.Small I] {X: I → C.Obj} (h: Legal X)
    {u: ∀ i,N → (X i).Sub} (hu: Legal u)
    {Y: C.Obj} (α: HX.Obj.Iso (HX.Obj.pi X) Y) :
    let w: N → Y.Sub:=fun t => α.hom.image (.pi (fun i => u i t))
    (∀ t,emit w t = α.hom.image (.pi (fun i => emit (u i) t))) ∧
      penalty w ≤ Scale.sum (fun i => penalty (u i))
  lift (P: Recipient C):Output P →
    ∃ (V: C.Obj) (ok: V.Sub → Prop) (u: N → V.Sub),
      P V ok ∧ Legal u ∧ (∀ t,ok (emit u t)) ∧ penalty u ≤ 0
set_option synthInstance.maxSize 2048 in
instance cabLaunchInst1226x1: (fun {t: Sort _} (_: t) => t) (@Template.testable) := @Template.testable
end OAI.NumberTheory.EllipticRank.Flux
end
end
-- OAI.NumberTheory.EllipticRank.Housing.MCash.Solve
-- OAI.NumberTheory.EllipticRank.Housing.Ratio
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
structure Up (a x y: ℝ):Prop where
  left: 0 ≤ x
  bound: x ≤ Real.exp a * y
structure Close (a x y: ℝ):Prop where
  up: Up a x y
  down: Up a y x
variable {a b x y z x' y' : ℝ}
namespace Up
theorem right (h: Up a x y):0 ≤ y :=
  nonneg_of_mul_nonneg_right (h.left.trans h.bound) (Real.exp_pos _)
theorem lower (h: Up a x y):(1 - a) * x ≤ y:=by
  calc
    _ ≤ Real.exp (-a) * x :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-a)]) h.left
    _ ≤ _:=by
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.bound
theorem upper (h: Up a x y) (hb: 0 ≤ b) (hb' : b ≤ 1) (ha: a ≤ b/2) :
    x ≤ (1 + b) * y:=by
  have: 1 ≤ (1+b)*(1-a):=by nlinarith [mul_le_mul_of_nonneg_left ha hb]
  linarith only [mul_le_mul_of_nonneg_right this h.left,
    mul_le_mul_of_nonneg_left h.lower (show 0 ≤ 1+b by positivity)]
theorem widen (h: Up a x y) (hab: a ≤ b):Up b x y :=
  ⟨h.left,h.bound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h.right)⟩
theorem of_le (hx: 0 ≤ x) (hle: x ≤ y):Up 0 x y :=
  ⟨hx,by simpa⟩
theorem of_linear (hx: 0 ≤ x) (hy: 0 ≤ y) (hle: x ≤ (1+a)*y):Up a x y :=
  ⟨hx,hle.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) hy)⟩
theorem refl (hx: 0 ≤ x):Up 0 x x:=of_le hx le_rfl
theorem trans (h: Up a x y) (g: Up b y z):Up (a+b) x z :=
  ⟨h.left,by
    rw [Real.exp_add,mul_assoc]
    exact h.bound.trans (mul_le_mul_of_nonneg_left g.bound (Real.exp_pos _).le)⟩
theorem trans_le (h: Up a x y) (g: y ≤ z):Up a x z :=
  (add_zero) a ▸ h.trans (of_le h.right g)
theorem of_left (h: Up a x y) (hx' : 0 ≤ x') (g: x' ≤ x):Up a x' y :=
  ⟨hx',g.trans h.bound⟩
theorem mul (h: Up a x y) (g: Up b x' y'):Up (a+b) (x*x') (y*y') :=
  ⟨mul_nonneg h.left g.left,by
    rw [Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul h.bound g.bound g.left (h.left.trans h.bound)⟩
theorem mul_right (h: Up a x y) (hz: 0 ≤ z):Up a (x*z) (y*z) :=
  (add_zero) a ▸ h.mul (refl hz)
theorem mul_left (h: Up a x y) (hz: 0 ≤ z):Up a (z*x) (z*y) :=
  zero_add a ▸ (refl hz).mul h
theorem add (h: Up a x y) (g: Up a x' y'):Up a (x+x') (y+y') :=
  ⟨add_nonneg h.left g.left,by rw [mul_add]; exact add_le_add h.bound g.bound⟩
theorem pow (h: Up a x y) (n: ℕ):Up (n*a) (x^n) (y^n) :=
  ⟨pow_nonneg h.left _,by
    rw [Real.exp_nat_mul,← mul_pow]
    exact pow_le_pow_left₀ h.left h.bound n⟩
theorem pos (h: Up a x y) (hx: 0 < x):0 < y :=
  pos_of_mul_pos_right (hx.trans_le h.bound) (Real.exp_pos _).le
theorem inv (h: Up a x y) (hx: 0 < x):Up a y⁻¹ x⁻¹ :=
  ⟨inv_nonneg.mpr h.right,by
    rw [← div_eq_mul_inv,le_div_iff₀ hx,inv_mul_le_iff₀ (h.pos hx),mul_comm]
    exact h.bound⟩
theorem sum {ι: Type*} {s: Finset ι} {f g: ι → ℝ} (h: ∀ i ∈ s,Up a (f i) (g i)) :
    Up a (∑ i ∈ s,f i) (∑ i ∈ s,g i) :=
  ⟨Finset.sum_nonneg fun i hi => (h i hi).left,by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).bound⟩
end Up
namespace Close
theorem refl (hx: 0 ≤ x):Close 0 x x := ⟨.refl hx,.refl hx⟩
theorem symm (h: Close a x y):Close a y x := ⟨h.down,h.up⟩
theorem trans (h: Close a x y) (g: Close b y z):Close (a+b) x z :=
  ⟨h.up.trans g.up,by rw [add_comm]; exact g.down.trans h.down⟩
theorem widen (h: Close a x y) (hab: a ≤ b):Close b x y :=
  ⟨h.up.widen hab,h.down.widen hab⟩
theorem of_abs (hy: 0 ≤ y) (ha: 0 ≤ a) (ha' : a ≤ 1) (h: |x-y| ≤ a/2*y) :
    Close a x y:=by
  have: y/2 ≤ x:=by linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_right ha' hy]
  exact ⟨.of_linear (by linarith) hy (by linarith only [(abs_le.mp h).2,mul_nonneg ha hy]),.of_linear hy (by linarith) (by linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left this ha])⟩
theorem of_unit (ha: a ≤ 1) (h: |x-1| ≤ a/2):Close a x 1 :=
  of_abs zero_le_one (by linarith [abs_nonneg (x-1)]) ha (by simpa)
theorem abs (h: Close a x y) (hb: 0 ≤ b) (hb' : b ≤ 1) (ha: a ≤ b/2) :
    |x-y| ≤ b*y:=by
  rw [abs_le]; constructor <;> linarith only [h.up.upper hb hb' ha,
    (h.down.widen (show a ≤ b by linarith)).lower]
theorem mul (h: Close a x y) (g: Close b x' y'):Close (a+b) (x*x') (y*y') :=
  ⟨h.up.mul g.up,h.down.mul g.down⟩
theorem mul_right (h: Close a x y) (hz: 0 ≤ z):Close a (x*z) (y*z) :=
  ⟨h.up.mul_right hz,h.down.mul_right hz⟩
theorem mul_left (h: Close a x y) (hz: 0 ≤ z):Close a (z*x) (z*y) :=
  ⟨h.up.mul_left hz,h.down.mul_left hz⟩
theorem pow (h: Close a x y) (n: ℕ):Close (n*a) (x^n) (y^n) :=
  ⟨h.up.pow n,h.down.pow n⟩
theorem inv (h: Close a x y):Close a x⁻¹ y⁻¹:=by
  rcases h.up.left.eq_or_lt with hx | hx
  · have hy: 0 = y :=
      h.down.left.antisymm (by simpa [←hx] using h.down.bound)
    rw [←hx,←hy,inv_zero]
    exact ⟨⟨le_rfl,by simp⟩,⟨le_rfl,by simp⟩⟩
  exact ⟨h.down.inv (h.up.pos hx),h.up.inv hx⟩
theorem div (h: Close a x y) (g: Close b x' y'):Close (a+b) (x/x') (y/y'):=by
  simpa only [div_eq_mul_inv] using h.mul g.inv
theorem sum {ι: Type*} {s: Finset ι} {f g: ι → ℝ} (h: ∀ i ∈ s,Close a (f i) (g i)) :
    Close a (∑ i ∈ s,f i) (∑ i ∈ s,g i) :=
  ⟨.sum fun i hi => (h i hi).up,.sum fun i hi => (h i hi).down⟩
end Close
end OAI.NumberTheory.EllipticRank.Housing
end
end
-- OAI.NumberTheory.EllipticRank.Rebase.Radial
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
def Slot.Carve (s S: Slot) :=
  S.a ≤ s.a ∧ s.b ≤ S.b ∧ s.t = S.t
namespace Slot.Carve
variable {s S: Slot} (h: s.Carve S)
include h
set_option synthInstance.maxSize 2048 in
theorem cell: S.Cell s.a s.b := ⟨h.1,s.lt.le,h.2.1⟩
set_option synthInstance.maxSize 2048 in
theorem t: s.t = S.t:=h.2.2
set_option synthInstance.maxSize 2048 in
theorem le: s ≤ S:=(le_def ..).mpr ⟨HB.subset.mpr ⟨h.1,h.2.1⟩,h.t.le⟩
set_option synthInstance.maxSize 2048 in
theorem muOn: S.muOn s.a s.b = s.mu:=by
  rw [h.cell.muOn,← h.t,← muOn_full,s.full.muOn]
set_option synthInstance.maxSize 2048 in
theorem nuOn: S.nuOn s.a s.b = s.nu:=by rw [h.cell.nuOn,← h.t,nu]
set_option synthInstance.maxSize 2048 in
theorem mod {g:Scale} (hg:S.Mod g):s.Mod g:=by
  refine ⟨?_,?_,by rw [h.t];exact hg.2.2⟩
  · have v:=hg.1.add hg.1
    rw [←two_mul] at v
    exact v.of_between s.a_pos.le (s.lt.le.trans (h.2.1.trans S.b_le))
  · exact hg.2.1.of_between (inv_pos.mpr s.a_pos).le
      ((inv_le_inv₀ s.a_pos S.a_pos).mpr h.1)
omit h
set_option synthInstance.maxSize 2048 in
theorem refl (s: Slot):s.Carve s := ⟨le_rfl,le_rfl,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem trim (s: Slot) (l r: (fixed ℝ)):(s.trim l r).Carve s :=
  have h:=HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  ⟨h.1,h.2,s.trim_t l r⟩
end Slot.Carve
namespace Slot
variable {s m l r: Slot}
set_option synthInstance.maxSize 2048 in
theorem Carve.then_sub (h: l.Carve m) (k: m.Carve s):l.Carve s :=
  ⟨k.1.trans h.1,h.2.1.trans k.2.1,h.t.trans k.t⟩
set_option synthInstance.maxSize 2048 in
theorem Carve.trim_eq_self (h: l.Carve s):s.trim l.a l.b = l :=
  (s.trim _ _).ext (HB.ext (h.cell.trim l.lt).1 (h.cell.trim l.lt).2)
    ((s.trim_t ..).trans h.t.symm)
def SplitCell (m l r: Slot) :=
  l.a = m.a ∧ l.b = r.a ∧ r.b = m.b ∧ l.t = m.t ∧ r.t = m.t
set_option synthInstance.maxSize 2048 in
theorem SplitCell.left (p: m.SplitCell l r):l.Carve m :=
  ⟨p.1.ge,by rw [p.2.1,←p.2.2.1]; exact r.lt.le,p.2.2.2.1⟩
set_option synthInstance.maxSize 2048 in
theorem SplitCell.right (p: m.SplitCell l r):r.Carve m :=
  ⟨by rw [←p.1,←p.2.1]; exact l.lt.le,p.2.2.1.le,p.2.2.2.2⟩
set_option synthInstance.maxSize 2048 in
theorem SplitCell.mu (p: m.SplitCell l r):l.mu + r.mu = m.mu:=by
  rw [←p.left.muOn,←p.right.muOn,p.2.1,p.1,p.2.2.1,muOn_add,muOn_full]
set_option synthInstance.maxSize 2048 in
theorem SplitCell.nu (p: m.SplitCell l r):l.nu + r.nu = m.nu:=by
  rw [←p.left.nuOn,←p.right.nuOn,p.2.1,p.1,p.2.2.1,nuOn_add,nuOn_full]
end Slot
variable {G: Scale}
set_option maxHeartbeats 525000 in
theorem tight_interval {a b: (fixed ℝ)} (ha: G.Mod a) (hb: G.Mod b) (hab: a < b)
    (f: (fixed ℝ) → (fixed ℝ) → G.R) (C: G.R)
    (add: ∀ x y,a < x → x < y → y ≤ b → f a x + f x y ≤ f a y)
    (step: ∀ x y,a ≤ x → x < y → y ≤ b → -(f x y) ≤ C * G.res ((y-x)^2))
    (legal_start: Legal (f a):=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    0 ≤ f a b:=by
  let u (x y: (fixed ℝ)):=if x < y then -(f x y) else 0
  have lu:Legal (u a):=legal_fun fun _ _ x=>
    plot_ite (legal_truth.map (Lift.plot_map₂ (·<·) (legal_all a).plot x))
      (Scale.legal_neg.map (legal_start.map x)) (legal_all (0:G.R)).plot
  have e:=telescope_quadratic (f:=u) le_rfl hab.le (hb.sub ha)
    C.val C.mod
    (fun x y i j k => by
      unfold u
      rcases i.eq_or_lt with rfl | i'
      · rw [ite_eq_right (lt_irrefl a)]
        exact B35.le (by rw [Scale.R.val_zero,zero_add])
      rcases j.eq_or_lt with rfl | j'
      · rw [ite_eq_right (lt_irrefl x)]
        exact B35.le (by rw [Scale.R.val_zero,add_zero])
      rw [ite_eq_left (i'.trans j'),ite_eq_left i',ite_eq_left j']
      apply B35.le
      rw [← Scale.R.val_add]
      exact Scale.R.val_le.mpr (by rw [←neg_add];exact neg_le_neg (add x y i' j' k)))
    (fun x y i j k => by
      unfold u
      rcases j.eq_or_lt with rfl | j'
      · rw [ite_eq_right (lt_irrefl _),sub_self]
        exact B35.le (by simp)
      rw [ite_eq_left j']
      have m:=((hb.sub ha).of_between (sub_nonneg.mpr j'.le) (sub_le_sub k i)).pow 2
      apply (Scale.res_le_iff (-(f x y)).mod (C.mod.mul m)).mp
      rw [Scale.res_mul C.mod m,Scale.res_val,Scale.res_val]
      exact step x y i j' k) lu
  unfold u at e
  rw [ite_eq_left hab] at e
  apply neg_nonpos.mp
  apply Scale.R.le_iff.mpr
  rw [Scale.R.val_zero]
  exact e
namespace Slot
set_option synthInstance.maxSize 2048 in
theorem split_trim (s: Slot) {x y w: (fixed ℝ)} (h: s.a ≤ x) (i: x < y) (j: y < w) (k: w ≤ s.b) :
    (s.trim x w).SplitCell (s.trim x y) (s.trim y w) :=
  let u:=Cell.trim ⟨h,i.le,j.le.trans k⟩ i
  let v:=Cell.trim ⟨h.trans i.le,j.le,k⟩ j
  let p:=Cell.trim ⟨h,(i.trans j).le,k⟩ (i.trans j)
  ⟨u.1.trans p.1.symm,u.2.trans v.1.symm,v.2.trans p.2.symm,
    by simp [trim_t],by simp [trim_t]⟩
set_option synthInstance.maxSize 2048 in
private theorem quad {s m: Slot} (h: m.Carve s) :
    m.nu - m.mu / m.b ≤ (s.t / s.a^3) * (m.b - m.a)^2:=by
  have i:=h.cell.mu_le
  rw [h.muOn] at i
  calc
    _ ≤ m.mu / m.a - m.mu / m.b:=sub_le_sub_right m.nu_bounds.2 _
    _ = m.mu * (m.b-m.a) / (m.a*m.b):=by field_simp [m.a_pos.ne',m.b_pos.ne']
    _ ≤ (s.t/s.a * (m.b-m.a)) * (m.b-m.a) / (s.a*s.a):=by
      have d:=sub_pos.mpr m.lt
      have e: 0 < s.a:=s.a_pos
      have f: 0 < s.t:=s.t_pos
      have a:=h.1
      have b:=a.trans m.lt.le
      gcongr
      exact m.a_pos.le
    _ = _:=by field_simp [s.a_pos.ne']
open NSA.Pin21
private def radialCut (s:Stamp) (v:ℝ×ℝ):Stamp:=
  if h:s.a ≤ v.1 ∧ v.1 < v.2 ∧ v.2 ≤ s.b then
    ⟨⟨v.1,v.2,s.pos.trans_le h.1,h.2.1⟩,s.t,s.t_pos,
      h.2.2.trans (s.b_le.trans (mul_le_mul_of_nonneg_left h.1 zero_le_two))⟩
  else s
private lemma radialTrim (s:Slot) (l r:Hy ℝ):
    s.trim l r=Lift.map₂ radialCut s (Lift.map₂ Prod.mk l r):=by
  apply Slot.ext
  · apply HB.ext <;> unfold Slot.trim <;> split <;> rename_i h <;>
      (try simp only [Slot.I_mk,HB.a_mk,HB.b_mk]) <;> revert h <;>
      refine (ask (ad (ad (ad start s) l) r) _).use ?_ <;>
      rintro ⟨⟨⟨_,s⟩,l⟩,r⟩ h <;> dsimp only [ask,im] at h ⊢ <;> simp [radialCut,h]
  rw [Slot.trim_t]
  refine (ask (ad (ad (ad start s) l) r) _).use ?_
  rintro ⟨⟨⟨_,s⟩,l⟩,r⟩
  change s.t=(radialCut s (l,r)).t
  unfold radialCut;split <;> rfl
set_option maxHeartbeats 870000 in
theorem tighten {s: Slot} (hs: s.Mod G)
    (f: Slot → G.R) {d: G.R} (hd: 0 ≤ d)
    (add: ∀ m l r,m.Carve s → m.SplitCell l r → f l + f r ≤ f m)
    (step: ∀ m,m.Carve s → d * G.res (m.mu / m.b) ≤ f m)
    (hf: Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    d * G.res s.nu ≤ f s:=by
  rw [← sub_nonneg,← (Carve.refl s).trim_eq_self]
  have mb:G.Mod s.b:=by
    have v:=hs.1.add hs.1
    rw [←two_mul] at v
    exact v.of_between s.b_pos.le s.b_le
  have L:Legal (fun x=>s.trim s.a x):=by
    simp_rw [radialTrim]
    exact legal_fun fun _ _ v=>Lift.plot_map₂ radialCut (legal_all s).plot
      (Lift.plot_map₂ Prod.mk (legal_all s.a).plot v)
  have LN:Legal (fun x=>(s.trim s.a x).nu):=by
    refine legal_fun fun _ _ v=>?_
    have q:=L.map v
    simp only [nu,Slot.a,Slot.b,Slot.I,Slot.t,HB.a,HB.b] at q ⊢
    exact p36 _
  have N:=Scale.legal_res_of_mod LN (fun x=>nu35 (hs.trim s.a x))
  refine tight_interval hs.1 mb s.lt
    (fun x y=>f (s.trim x y)-d*G.res (s.trim x y).nu)
    (d*G.res (s.t/s.a^3)) ?_ ?_
    (legal_fun fun _ _ v=>(Scale.legal_sub.map (hf.map (L.map v))).app
      ((Scale.legal_mul.map (legal_all d).plot).app (N.map v)))
  · intro x y i j k
    have w:=s.split_trim le_rfl i j k
    rw [←w.nu,Scale.res_add (nu35 (hs.trim s.a x)) (nu35 (hs.trim x y))]
    linarith only [add _ _ _ (Carve.trim ..) w]
  intro x y i j k
  have t:=hs.trim x y
  have h:=Carve.trim s x y
  have q:=quad h
  obtain ⟨l,r⟩ := Cell.trim ⟨i,j.le,k⟩ j
  rw [l,r] at q
  have u: G.res (s.trim x y).nu - G.res ((s.trim x y).mu / y) ≤
      G.res (s.t/s.a^3)*G.res ((y-x)^2):=by
    have a:G.Mod ((s.trim x y).mu/y):=by
      rw [div_eq_mul_inv]
      have u:=t.2.1.of_between (inv_pos.mpr (s.trim x y).b_pos).le
        ((inv_le_inv₀ (s.trim x y).b_pos (s.trim x y).a_pos).mpr (s.trim x y).lt.le)
      rw [r] at u
      exact (mu35 t).mul u
    have b:G.Mod (s.t/s.a^3):=by
      rw [div_eq_mul_inv,←inv_pow]
      exact hs.2.2.mul (hs.2.1.pow 3)
    have c:=((mb.sub hs.1).of_between (sub_nonneg.mpr j.le) (sub_le_sub k i)).pow 2
    rw [←Scale.res_sub (nu35 t) a,←Scale.res_mul b c]
    exact B35.res ((nu35 t).sub a) (b.mul c) q
  have v:=step _ h
  rw [r] at v
  linarith only [v,mul_le_mul_of_nonneg_left u hd]
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Function Filter Topology
open scoped Classical
variable {S M: Type} {d: S → S → ℝ} {a b x: S} {t: ℝ}
section
def Between (d: S → S → ℝ) (a b x: S) (t: ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b
def Pull (d: S → S → ℝ) (i: M) (a b: S) (c: ℝ) (f g: (M → S) → ℝ) :=
  ∀ z t,t ∈ Set.Icc (0: ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c
def Splits (d: S → S → ℝ) (F: ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄,F f → ∀ (i: M) (a b: S) (z: M → S) (c: ℝ) ⦃ε: ℝ⦄,0 < ε →
    ∃ g,F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
end
lemma Between.swap (dsymm: ∀ x y,d x y = d y x) (h: Between d a b x t) :
    Between d b a x (1 - t):=by
  rw [Between,dsymm b x,dsymm x a,dsymm b a,sub_sub_cancel]
  exact ⟨h.2,h.1⟩
variable {F: ((M → S) → ℝ) → Prop} {f g: (M → S) → ℝ} {i: M} {z: M → S}
variable (splitter: Splits d F) (dself: ∀ x,d x x = 0) (dsymm: ∀ x y,d x y = d y x)
include splitter dsymm in
lemma single (hf: F f) (ht: t ∈ Set.Icc (0: ℝ) 1) (hz: Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b):=by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g,_,h,hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h,(hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0: ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    linarith only [h,(hp z _ ht' (hz.swap dsymm)).2]
include dself in
lemma Pull.start {c: ℝ} (h: Pull d i a b c f g) (hz: z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c:=by
  simpa only [sub_zero,one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between,hz,dself])
include dself in
lemma Pull.stop {c: ℝ} (h: Pull d i a b c f g) (hz: z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between,hz,dself])).1
include splitter dself in
lemma couple (hf: F f) (i: M) (p q z: M → S) {ε: ℝ} (hε: 0 < ε) :
    ∃ g,F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2:=by
  have e₁:=update_self i (p i) q
  have e₂:=update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_,hg,h,(hp.start dself rfl).1,hp.stop dself rfl,?_⟩
    have h₁:=(hp.start dself e₁).2
    rw [update_idem,update_eq_self] at h₁
    linarith only [h₁,hp.stop dself e₂]
  · refine ⟨_,hg,h,hp.stop dself rfl,(hp.start dself rfl).1,?_⟩
    have h₂:=(hp.start dself e₂).2
    rw [update_idem,update_eq_self] at h₂
    linarith only [h₂,hp.stop dself e₁]
include splitter dself dsymm
theorem Splits.joint (s: Finset M) (ht: t ∈ Set.Icc (0: ℝ) 1)
    {p q z: M → S}
    (hz: ∀ i,Between d (p i) (q i) (z i) t)
    (hstatic: ∀ i ∉ s,p i = z i ∧ q i = z i)
    (hf: F f) :
    f z ≤ (1 - t) * f p + t * f q:=by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp: p = z:=funext fun i => (hstatic i (by simp)).1
    have hq: q = z:=funext fun i => (hstatic i (by simp)).2
    rw [hp,hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u:=fun n: ℕ => (1 - t) * t * (1 / 2: ℝ) ^ n
    let avg:=fun (r: ℝ) (f: (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h: ∀ n,f z ≤ avg (u n) f by
      have hu: Tendsto u atTop (𝓝 0):=by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2: ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc: Continuous (fun r => avg r f):=by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a: S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a):=by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h: j = i
          · simp [Between,h,dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h: j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h,hj])
      have rp:=rest (p i)
      have rq:=rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht',mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0: 0 ≤ u n:=mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu: u n ≤ (1 - t) * t:=mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl: 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr: 0 ≤ t - u n:=by linarith only [hu,sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g,hg,h,hp,hq,hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u,pow_succ,mul_assoc]]
      have hi:=hn hg
      unfold avg at hi ⊢
      linarith only [h,hi,mul_le_mul_of_nonneg_left hp hl,mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end
-- OAI.NumberTheory.RankCircuits.Collision.Hears
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {V W U: C.Obj}
def Hears (g: Scale) (X: V.Flag) (i: HX.Hom V W) (Y: W.Flag):Prop:=g.Tiny (X.leak i Y)
namespace Hears
variable {X Z: V.Flag} {Y T: W.Flag} {i i' : HX.Hom V W}
set_option synthInstance.maxSize 2048 in
theorem via (h: X.Via i Y):Hears g X i Y:=by
  unfold Hears;rw [h.leak,Scale.R.val_zero];exact g.tiny_zero
set_option synthInstance.maxSize 2048 in
theorem weaken {f:Scale} (h:Hears g X i Y) (hf:f≤g):Hears f X i Y:=Scale.Tiny.mono h hf
set_option synthInstance.maxSize 2048 in
theorem zero (X: V.Flag) (Y: W.Flag):Hears g X 0 Y:=by
  unfold Hears;rw [X.leak_zero,Scale.R.val_zero];exact g.tiny_zero
set_option synthInstance.maxSize 2048 in
theorem add (h: Hears g X i Y) (k: Hears g Z i T):Hears g (X+Z) i (Y+T):=by
  exact D37.td (y:=X.leak i Y+Z.leak i T) (by rw [Scale.R.val_add];exact Scale.Tiny.add h k)
    ((X+Z).leak_nonneg ..) (X.leak_add_add i Y Z T)
set_option synthInstance.maxSize 2048 in
theorem sup (h: Hears g X i Y) (k: Hears g Z i T):Hears g (X⊔Z) i (Y⊔T):=by
  exact D37.td (y:=X.leak i Y+Z.leak i T) (by rw [Scale.R.val_add];exact Scale.Tiny.add h k)
    ((X⊔Z).leak_nonneg ..) ((le_add_of_nonneg_left ((X⊓Z).leak_nonneg ..)).trans (Flag.leak_sort i X Z Y T))
set_option synthInstance.maxSize 2048 in
theorem inf (h: Hears g X i Y) (k: Hears g Z i T):Hears g (X⊓Z) i (Y⊓T):=by
  exact D37.td (y:=X.leak i Y+Z.leak i T) (by rw [Scale.R.val_add];exact Scale.Tiny.add h k)
    ((X⊓Z).leak_nonneg ..) ((le_add_of_nonneg_right ((X⊔Z).leak_nonneg ..)).trans (Flag.leak_sort i X Z Y T))
set_option synthInstance.maxSize 2048 in
theorem shift (h: Hears g X i Y) (a ma):Hears g (X.shift a ma) i (Y.shift a ma):=by
  unfold Hears; rw [Flag.leak_shift]; exact h
set_option synthInstance.maxSize 2048 in
theorem scale (h: Hears g X i Y) {a ma} (ha: g.Mod a) :
    Hears g (X.scale a ma) i (Y.scale a ma):=by
  unfold Hears;rw [Flag.leak_scale,Scale.R.val_mul,mul_comm]
  apply Scale.Tiny.mul_mod h
  rw [Scale.R.val_max,Scale.R.val_zero]
  apply Scale.Mod.max _ g.mod_zero
  rcases le_total g G with e|e
  · exact B35.resMod e ha
  exact (G.res a).mod.mono e
set_option synthInstance.maxSize 2048 in
theorem seg (h: Hears g X i Y) (k: Hears g Z i T) (a) :
    Hears g (X.seg Z a) i (Y.seg T a) :=
  (h.scale (g.mod_one.sub (Flag.factorMod g a))).add (k.scale (Flag.factorMod g a))
set_option synthInstance.maxSize 2048 in
theorem plus (h: Hears g X i Y) (k: Hears g X i' Y):Hears g X (i+i') Y:=by
  exact D37.td (y:=X.leak i Y+X.leak i' Y) (by rw [Scale.R.val_add];exact Scale.Tiny.add h k)
    (X.leak_nonneg ..) (X.leak_add i Y i')
set_option synthInstance.maxSize 2048 in
theorem trans {S: U.Flag} {j: HX.Hom W U} (h: Hears g X i Y) (k: Hears g Y j S) :
    Hears g X (j.comp i) S:=by
  exact D37.td (y:=X.leak i Y+Y.leak j S) (by rw [Scale.R.val_add];exact Scale.Tiny.add h k)
    (X.leak_nonneg ..) (X.leak_comp i Y j S)
set_option synthInstance.maxSize 2048 in
theorem smul (h: Hears g X i Y) {u: V.Aut} {v: W.Aut}
    (eq: i.comp u.hom = v.hom.comp i) :
    Hears g (u • X) i (v • Y):=by
  unfold Hears at *
  rw [Flag.smul_eq,Flag.smul_eq,Iso.leak_move,eq,Iso.leak_move_right]
  rwa [show v.symm.hom.comp (v.hom.comp i) = i by apply Hom.ext;intro x;simp]
set_option synthInstance.maxSize 2048 in
theorem order (h: X ≤ Z):Hears g X (Hom.id V) Z:=by
  unfold Hears;rw [Flag.leak_id,Flag.over_of_le h,Scale.R.val_zero];exact g.tiny_zero
set_option synthInstance.maxSize 2048 in
theorem const (i: HX.Hom V W) (a ma):Hears g (V.const a ma) i (W.const a ma) :=
  via (fun t => by simp; split <;> simp)
end Hears
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.DeskTheory.Sweep
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
namespace Sweep
open Filter
def Hits (p x ε: ℝ) := ∃ z: ℤ,|x - z*p| ≤ ε
lemma Hits.add {p x y a b: ℝ} (h: Hits p x a) (k: Hits p y b) :
    Hits p (x+y) (a+b):=by
  obtain ⟨z,h⟩ := h
  obtain ⟨w,k⟩ := k
  refine ⟨z+w,?_⟩
  rw [Int.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h k)
lemma Hits.small {p x ε: ℝ} (h: |x| ≤ ε):Hits p x ε :=
  ⟨0,by simpa⟩
lemma Hits.mono {p x a b: ℝ} (h: Hits p x a) (ab: a ≤ b):Hits p x b:=by
  obtain ⟨z,h⟩ := h
  exact ⟨z,h.trans ab⟩
lemma Hits.nmul {p x a: ℝ} (h: Hits p x a) (n: ℕ):Hits p (n*x) (n*a):=by
  induction n with
  | zero => exact Hits.small (by simp)
  | succ n ih => simpa [add_mul] using ih.add h
lemma reset {p: ℝ} (hp: 0 < p) (x: ℝ) :
    ∃ z: ℤ,x - z*p ∈ Set.Icc 0 p:=by
  obtain ⟨z,h⟩ := (existsUnique_sub_zsmul_mem_Ico hp x 0).exists
  exact ⟨z,Set.Ico_subset_Icc_self (by simpa using h)⟩
variable {I: Type}
lemma recur [Finite I] (p: I → ℝ) (hp: ∀ i,0 < p i)
    {ε: ℝ} (h: 0 < ε) (M: ℝ) :
    ∃ t,M ≤ t ∧ ∀ i,Hits (p i) t ε:=by
  choose z hz using fun (n: ℕ) i => reset (hp i) n
  let u (n: ℕ) i:=(n:ℝ) - z n i * p i
  have hu (n):u n ∈ Set.Icc 0 p := ⟨fun i => (hz n i).1,fun i => (hz n i).2⟩
  obtain ⟨x,_,φ,g,lim⟩ := isCompact_Icc.tendsto_subseq hu
  have ev: ∀ᶠ n in atTop,∀ i,dist (u (φ n) i) (x i) < ε/2 :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp lim i).eventually
      (Metric.ball_mem_nhds _ (half_pos h))
  obtain ⟨n,hn⟩ := ev.exists
  obtain ⟨m,hm,le⟩ := (ev.and
    ((tendsto_natCast_atTop_atTop.comp g.tendsto_atTop).eventually
      (eventually_ge_atTop (M + φ n)))).exists
  refine ⟨(φ m:ℝ) - φ n,le_sub_iff_add_le.mpr le,?_⟩
  intro i
  refine ⟨z (φ m) i - z (φ n) i,?_⟩
  rw [Int.cast_sub,sub_mul,sub_sub_sub_comm,← Real.dist_eq]
  exact (dist_triangle_right _ _ (x i)).trans
    ((add_le_add (hm i).le (hn i).le).trans (by linarith))
variable {A: Type}
structure Source (A: Type) where
  period: A → ℝ
  pos: ∀ a,0 < period a
  late (δ: ℝ) (h: 0 < δ) : ∀ᶠ t in atTop,∃ a,|period a - t| ≤ δ
lemma Source.next (S: Source A) [Finite I] (a: I → A) (δ: ℝ)
    {ε: ℝ} (h: 0 < ε) :
    ∃ b,∀ i,Hits (S.period (a i)) (S.period b - δ) ε:=by
  obtain ⟨M,e⟩ := eventually_atTop.mp (S.late _ (half_pos h))
  obtain ⟨t,ht,g⟩ := recur (S.period ∘ a) (fun _ => S.pos _) (half_pos h) (M-δ)
  obtain ⟨b,hb⟩ := e (t+δ) (by linarith)
  refine ⟨b,fun i => ?_⟩
  simpa [Function.comp_def,show t+(S.period b-(t+δ)) = S.period b - δ by ring] using
    (g i).add (Hits.small hb)
namespace Source
variable [Finite I] (S: Source A)
lemma dense_fin (s: Finset I) {ε: ℝ} (h: 0 < ε) :
    ∃ (a: I → A) (R: ℝ),0 ≤ R ∧
      ∀ x: I → ℝ,∃ t ∈ Set.Icc 0 R,∀ i ∈ s,Hits (S.period (a i)) (t - x i) ε:=by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨_,a,_⟩ := (S.late _ h).exists
    exact ⟨fun _ => a,0,le_rfl,fun _ => ⟨0,⟨le_rfl,le_rfl⟩,by simp⟩⟩
  | @insert i s hi ih =>
    let δ:=ε/3
    have pos: 0 < δ:=by unfold δ; positivity
    obtain ⟨a,R,R0,g⟩ := ih pos
    obtain ⟨L,hL⟩ := exists_nat_gt (R/δ)
    have L0:=lt_of_le_of_lt (div_nonneg R0 pos.le) hL
    obtain ⟨b,step⟩ := S.next a δ (div_pos pos L0)
    have bp:=S.pos b
    refine ⟨Function.update a i b,S.period b + L*S.period b,by positivity,?_⟩
    intro x
    obtain ⟨z,hz0,hz⟩ := reset bp (x i)
    let u:=x i - z*S.period b
    obtain ⟨t,⟨t0,tt⟩,hit⟩ := g (fun j => x j-u)
    let n := ⌊t/δ⌋₊
    have ne: (n:ℝ) ≤ t/δ:=Nat.floor_le (by positivity)
    have le:=ne.trans ((div_le_div_of_nonneg_right tt pos.le).trans hL.le)
    have err: |(n:ℝ)*δ - t| ≤ δ:=by
      rw [abs_le]
      have ne' : t/δ < n+1:=Nat.lt_floor_add_one _
      constructor
      · linarith [(div_lt_iff₀ pos).mp ne']
      · linarith [(le_div_iff₀ pos).mp ne]
    refine ⟨u + n*S.period b,⟨add_nonneg hz0 (by positivity),
      (add_le_add) hz (mul_le_mul_of_nonneg_right le bp.le)⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|jmem
    · rw [Function.update_self]
      refine ⟨(n:ℤ)-z,?_⟩
      push_cast
      unfold u
      ring_nf
      simpa using h.le
    · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ jmem))]
      have nearness:=((step j).nmul n).mono
        (show (n:ℝ)*(δ/L) ≤ δ by
          calc _ ≤ L*(δ/L):=by gcongr
               _ = δ:=by field_simp)
      rw [show u + n*S.period b - x j =
        (t - (x j-u)) + n*(S.period b-δ) + (n*δ-t) by ring]
      exact (((hit j jmem).add nearness).add (Hits.small err)).mono (by unfold δ; linarith)
lemma monochrome {ε: ℝ} (h: 0 < ε) (color: ℝ → I → Prop)
    (hc: ∀ᶠ t in atTop,∃ i,color t i) :
    ∃ (i: I) (a: A),∀ M x: ℝ,∃ t ≥ M,color t i ∧ Hits (S.period a) (t-x) ε:=by
  classical
  let:=Fintype.ofFinite I
  obtain ⟨a,R,-,g⟩ := S.dense_fin (I:=I) Finset.univ h
  by_contra! bad
  choose M x miss using fun i => bad i (a i)
  obtain ⟨d,late⟩ := eventually_atTop.mp
    (hc.and (eventually_all.mpr fun i => eventually_ge_atTop (M i)))
  obtain ⟨t,⟨t0,-⟩,hit⟩ := g (fun i => x i - d)
  obtain ⟨⟨i,hi⟩,hm⟩ := late (t+d) (by linarith)
  apply miss i (t+d) (hm i) hi
  rw [show t+d-x i = t-(x i - d) by ring]
  exact hit i (Finset.mem_univ i)
theorem cover (δ: ℝ) (h: 0 < δ) (color: ℝ → I → Prop)
    (hc: ∀ᶠ t in atTop,∃ i,color t i) :
    ∃ (i: I) (a: A) (J: Type),Finite J ∧
      ∀ M: ℝ,∃ f: J → ℝ,
        (∀ j,M ≤ f j ∧ color (f j) i) ∧
        ∀ x: ℝ,∃ (j: J) (k: ℤ),x + k*S.period a ∈ Set.Ioo (f j) (f j+δ):=by
  have h4: 0 < δ/4:=by positivity
  obtain ⟨i,a,g⟩ := S.monochrome h4 color hc
  obtain ⟨J,_,fin,net⟩ :=
    (isCompact_Icc (a:=0) (b:=S.period a)).finite_cover_balls h4
  refine ⟨i,a,J,fin,?_⟩
  intro M
  choose f ge col hit using fun j: J => g M (j.val-δ/2)
  refine ⟨f,fun j => ⟨ge j,col j⟩,?_⟩
  intro x
  obtain ⟨z,hz⟩ := reset (S.pos a) x
  obtain ⟨y,m,d⟩ := Set.mem_iUnion₂.mp (net hz)
  let j: J := ⟨y,m⟩
  have d' : |x-z*S.period a-j.val| < δ/4:=d
  obtain ⟨w,hw⟩ := hit j
  refine ⟨j,w-z,?_⟩
  rw [abs_le] at hw
  rw [abs_lt] at d'
  push_cast
  constructor <;> linarith
end Source
open PNT
def prime (D: ℝ) (hD: 0 < D) (pnt: Basic) (good: Nat.Primes → Prop)
    (hg: ∀ᶠ p in cofinite,good p):Source {p: Nat.Primes // good p} where
  period p:=D * logp p
  pos _:=mul_pos hD (logp_pos _)
  late δ h:=by
    rw [eventually_cofinite] at hg
    obtain ⟨M,hm⟩ := (Set.Finite.image logp hg).bddAbove
    have lim: Tendsto (· / D) atTop atTop:=tendsto_id.atTop_div_const hD
    filter_upwards [lim.eventually (pnt.prime (div_pos h hD)),
      lim.eventually (eventually_ge_atTop M)] with t ht tm
    obtain ⟨p,l,r⟩ := ht
    rw [add_zero] at l
    rw [← add_div] at r
    have gp: good p:=by
      by_contra np
      exact (tm.trans_lt l).not_ge (hm ⟨p,np,rfl⟩)
    refine ⟨⟨p,gp⟩,?_⟩
    change |D*logp p-t| ≤ δ
    rw [abs_le]
    constructor
    · linarith [(div_lt_iff₀ hD).mp l]
    · linarith [(lt_div_iff₀ hD).mp r]
end Sweep
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
-- OAI.NumberTheory.RankCircuits.EC.Palette
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Grid
variable {n: ℕ}
open Classical
def half (t s: Grid n):Bool :=
  decide (chi n t s ≠ 1)
private lemma half_false (t s: Grid n):half t s = false ↔ chi n t s = 1:=by
  simp [half]
private lemma half_true (t s: Grid n):half t s = true ↔ chi n t s ≠ 1:=by
  simp [half]
private def sign (b: Bool):ℂ:=if b then -1 else 1
private lemma chirp {t: Grid n} (h: 2 • t = 0) (s) :
    chi n t s = sign (half t s):=by
  cases e: half t s
  · exact (half_false ..).mp e
  · have: chi n t s ^ 2 = (1:ℂ)^2:=by rw [←Bichar.nsmul_left,h]; simp
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).resolve_left ((half_true ..).mp e)
variable [NeZero n]
private lemma half_sum {t q: Grid n} (h: 2 • t = 0) (ne: q+t ≠ 0) (b: Bool) :
    2 * (∑ s: {s // half t s = b},chi n q s.val) =
      if q = 0 then (n:ℂ)^2 else 0:=by
  calc
    _ = ∑ s,if half t s = b then 2 * chi n q s else 0:=by
      rw [←Finset.sum_subtype (Finset.univ.filter (fun s ↦ half t s = b)) (by simp),
        Finset.mul_sum,Finset.sum_filter]
    _ = ∑ s,(chi n q s + sign b * chi n (q+t) s):=by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Bichar.add_left,chirp h]
      cases b <;> cases half t s <;> simp [sign,two_mul]
    _ = _:=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,(perfect n).sum_row,(perfect n).sum_row,
        ite_eq_right ne,mul_zero,add_zero,card,Nat.cast_pow]
private lemma half_card {t: Grid n} (h: 2 • t = 0) (ne: t ≠ 0) (b: Bool) :
    2 * Fintype.card {s // half t s = b} = n^2:=by
  have e:=half_sum (q:=0) h (by simpa) b
  simp at e
  exact_mod_cast e
private lemma half_kernel {t s: Grid 2} (ne: t ≠ 0) (h: chi 2 t s = 1) :
    s = 0 ∨ s = t:=by
  let K := {s // half t s = false}
  have: Fintype.card K = 2:=by
    have hc: 2 * Fintype.card K = 4:=half_card t.killed ne false
    omega
  let a: K := ⟨0,by simp [half_false]⟩
  let b: K := ⟨t,by simp [half_false]⟩
  let c: K := ⟨s,by simp [half_false,h]⟩
  let e:=Fintype.equivFinOfCardEq this
  have d: e b ≠ e a:=e.injective.ne fun h ↦ ne (congrArg Subtype.val h)
  have: e c = e a ∨ e c = e b:=by omega
  exact this.imp (fun h ↦ congrArg Subtype.val (e.injective h)) (fun h ↦ congrArg Subtype.val (e.injective h))
lemma exists_basis_two: ∃ t u: Grid 2,chi 2 t u ≠ 1:=by
  let: Nontrivial (Grid 2):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [card]; decide)
  obtain ⟨t,ne⟩ := exists_ne (0: Grid 2)
  refine ⟨t,?_⟩
  by_contra! h
  exact ne ((perfect 2).detect t h)
end Grid
namespace Job
variable {E: Env} (J: Job E)
def paintN:=8*J.d^2
structure Palette where
  a: ℕ
  dvd: a ∣ J.d
namespace Palette
variable {J} (P: Palette J)
def m:=2*P.a
instance: NeZero P.a := ⟨(Nat.pos_of_dvd_of_pos P.dvd J.d_pos).ne'⟩
instance: NeZero P.m:=by unfold m; infer_instance
lemma odd: Odd P.a:=J.d_odd.of_dvd_nat P.dvd
abbrev Sheet:=Grid P.m
def count:=2*P.a^2
instance: NeZero P.count:=by unfold count; infer_instance
lemma twice_count: 2 * P.count = P.m^2:=by unfold count m; ring
def inc: Grid 2 →+ P.Sheet:=Grid.inc (dvd_mul_right 2 _)
def cut: P.Sheet →+ Grid 2 where
  toFun s := ⟨P.a • s.val,mem_grid.mpr (by rw [←mul_smul]; exact s.prop)⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _:=Subtype.ext (smul_add ..)
lemma cut_inc (x):P.cut (P.inc x) = x:=by
  refine Subtype.ext ?_
  change P.a • x.val = _
  obtain ⟨k,h⟩ := P.odd
  rw [h,add_smul,mul_comm,mul_smul,x.val_killed]
  simp
lemma chi_inc (x s):Grid.chi P.m (P.inc x) s = Grid.chi 2 x (P.cut s):=by
  rw [Grid.chi_eq (x:=P.inc x) (z:=x.up) x.pr_up s.pr_up,
    Grid.chi_eq x.pr_up (w:=P.a • s.up) (by rw [map_nsmul,s.pr_up]; rfl),
    Bichar.nsmul_left,←pow_mul]
  congr 1; unfold m; ring
def t: Grid 2:=Grid.exists_basis_two.choose
def u: Grid 2:=Grid.exists_basis_two.choose_spec.choose
lemma sep: Grid.chi 2 t u ≠ 1:=Grid.exists_basis_two.choose_spec.choose_spec
lemma t_ne: t ≠ 0:=fun h ↦ sep (by rw [h]; simp)
lemma u_ne: u ≠ 0:=fun h ↦ sep (by rw [h]; simp)
lemma apart: t ≠ u:=fun h ↦ sep (by rw [h]; simp)
def mark (b: Bool):Grid 2:=if b then u else 0
def half (s: P.Sheet):Bool:=Grid.half (P.inc t) s
abbrev Half (b) := {s // P.half s = b}
abbrev Word := {s // Grid.half (P.inc u) s = false}
private lemma two (x):2 • P.inc x = 0:=by rw [←map_nsmul,x.killed,map_zero]
private lemma card {x} (ne: x ≠ 0) (b) :
    Fintype.card {s // Grid.half (P.inc x) s = b} = P.count:=by
  rw [←Nat.mul_right_inj (by decide: 2 ≠ 0),P.twice_count]
  exact Grid.half_card (P.two x) (fun e ↦ ne (by rw [←P.cut_inc x,e,map_zero])) b
lemma half_card (b):Fintype.card (P.Half b) = P.count:=P.card t_ne b
lemma word_card: Fintype.card P.Word = P.count:=P.card u_ne _
instance (b):Nonempty (P.Half b):=Fintype.card_pos_iff.mp (by rw [P.half_card]; exact NeZero.pos _)
instance: Nonempty P.Word:=Fintype.card_pos_iff.mp (by rw [P.word_card]; exact NeZero.pos _)
lemma orthogonality [DecidableEq P.Word] (b) (q r: P.Word) :
    (∑ s: P.Half b,Grid.chi P.m (r.val - q.val) s.val) =
      if q = r then (P.count:ℂ) else 0:=by
  classical
  have ne: r.val - q.val + P.inc t ≠ 0:=by
    intro h
    have e:=congrArg (Grid.chi P.m (P.inc u)) h
    rw [Bichar.add_right,Bichar.sub_right,
      (Grid.half_false ..).mp q.prop,(Grid.half_false ..).mp r.prop,
      chi_inc,P.cut_inc,Grid.chi_swap] at e
    exact sep (by simpa using e)
  apply mul_left_cancel₀ (by norm_num: (2:ℂ) ≠ 0)
  refine (Grid.half_sum (P.two t) ne b).trans ?_
  simp only [sub_eq_zero,Subtype.val_inj,eq_comm (a:=r)]
  split
  · exact_mod_cast P.twice_count.symm
  · rw [mul_zero]
private lemma tag (s) :
    Grid.chi 2 t (mark (P.half s)) = Grid.chi 2 t (P.cut s):=by
  rw [←P.chi_inc,Grid.chirp (P.two t)]
  change _ = Grid.sign (P.half s)
  cases P.half s
  · simp [mark,Grid.sign]
  · simpa [mark,(Grid.half_true ..).mpr sep] using Grid.chirp t.killed u
lemma mark_diff (s r) :
    (mark (P.half s)).val - (mark (P.half r)).val = P.a • (s-r).val ∨
    (mark (P.half s)).val - (mark (P.half r)).val = t.val + P.a • (s-r).val:=by
  rcases Grid.half_kernel (s:=mark (P.half s) - mark (P.half r) - P.cut (s-r)) t_ne
    (by rw [Bichar.sub_right,Bichar.sub_right,P.tag,P.tag,map_sub,Bichar.sub_right]
        exact div_self (by simp))
    with e|e
  · exact .inl (congrArg Subtype.val (sub_eq_zero.mp e))
  · exact .inr (congrArg Subtype.val (sub_eq_iff_eq_add.mp e))
end Palette
end Job
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.Frost.Dial
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open Square HX NSA Growth
variable {z: Params} {kx: HX.Sig z.G}
variable {s t u: Slot} {x y: (fixed ℝ)}
def Notch (s: Slot) (x: (fixed ℝ)):=s.a < x ∧ x < s.b
namespace Wise
abbrev fore (s: Slot) (x: (fixed ℝ)):=s.trim s.a x
abbrev aft (s: Slot) (x: (fixed ℝ)):=s.trim x s.b
set_option synthInstance.maxSize 2048 in
lemma fore_le (s: Slot) (x: (fixed ℝ)):fore s x ≤ s:=s.trim_le ..
set_option synthInstance.maxSize 2048 in
lemma aft_le (s: Slot) (x: (fixed ℝ)):aft s x ≤ s:=s.trim_le ..
end Wise
namespace Notch
open Wise
set_option synthInstance.maxSize 2048 in
lemma before (h: Notch s x):s.Cell s.a x := ⟨le_rfl,h.1.le,h.2.le⟩
set_option synthInstance.maxSize 2048 in
lemma after (h: Notch s x):s.Cell x s.b := ⟨h.1.le,h.2.le,le_rfl⟩
set_option synthInstance.maxSize 2048 in
lemma seam (h: Notch s x):(fore s x).b = x ∧ (aft s x).a = x :=
  ⟨(h.before.trim h.1).2,(h.after.trim h.2).1⟩
set_option synthInstance.maxSize 2048 in
lemma apart (h: Notch s x):(fore s x).Apart (aft s x) :=
  Or.inl (h.seam.1.trans h.seam.2.symm).le
set_option synthInstance.maxSize 2048 in
lemma sum (h: Notch s x):s.mu = (fore s x).mu + (aft s x).mu:=by
  rw [fore,aft,h.before.trim_mu h.1,h.after.trim_mu h.2,s.muOn_add,s.muOn_full]
set_option synthInstance.maxSize 2048 in
lemma le_fore (h: Notch s x) (ht: t ≤ s) (p: t.b ≤ x):t ≤ fore s x:=by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [fore,s.trim_t]
  exact ⟨⟨(h.before.trim h.1).1.le.trans ht.1.1,p.trans h.seam.1.ge⟩,ht.2⟩
set_option synthInstance.maxSize 2048 in
lemma le_aft (h: Notch s x) (ht: t ≤ s) (p: x ≤ t.a):t ≤ aft s x:=by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [aft,s.trim_t]
  exact ⟨⟨h.seam.2.le.trans p,ht.1.2.trans (h.after.trim h.2).2.ge⟩,ht.2⟩
end Notch
open Wise in
structure Wise (z: Params) {kx: HX.Sig z.G} {C: HX z.G kx} {X: Slot → C.Obj}
    (r: ∀ s t,HX.Hom (X s) (X t)):Prop where
  legal_X: Legal X
  legal_r: Legal r
  self {s: Slot} : z.Live s → r s s = Hom.id _
  trans {s t u: Slot} : z.Live s → t ≤ s → u ≤ t → (r t u).comp (r s t) = r s u
  split {s: Slot} {x: (fixed ℝ)} : z.Live s → Notch s x →
    ((r s (fore s x)).pair (r s (aft s x))).Bijective
namespace Wise
variable {C: HX z.G kx} {X Y: Slot → C.Obj}
  {r: ∀ s t,HX.Hom (X s) (X t)} (w: Wise z r) {o: Obs z.G}
include w
open Classical in
def dial (w: Wise z r) (s: Slot):RadialView (X s):=fun x =>
  if h: z.Live s ∧ Notch s x then
    (Hom.inv _ (w.split h.1 h.2)).comp ((r s (fore s x)).pair 0)
  else if s.b ≤ x then Hom.id _ else 0
omit w in
set_option maxHeartbeats 970000 in
set_option synthInstance.maxSize 2048 in
lemma legal_dial (z: Params) {kx: HX.Sig z.G} (C: HX z.G kx):Legal (@dial z kx C):=by
  classical
  unfold dial
  refine legal_fun fun _ _ x=>plot_fun fun _ l _ r=>plot_fun fun _ m _ _=>
    plot_fun fun _ n _ s=>plot_fun fun P o _ t=>?_
  have a:=s.reindex o
  have b:=((r.reindex m).reindex n).reindex o
  have c:=(((x.reindex l).reindex m).reindex n).reindex o
  have d:=c.app a
  have i:=Lift.plot_map Stamp.toBand a
  have j:=Lift.plot_map Band.a i
  have k:=Lift.plot_map Band.b i
  have u:=Lift.plot_map Stamp.t a
  have p:=(legal_all z.slotCap).plot (I:=P)
  have v:=(legal_and.map (legal_truth.map (Lift.plot_map₂ (·≤·) k p))).app
    ((legal_and.map (legal_truth.map (Lift.plot_map₂ (·≤·) (PV.inv j) p))).app
      (legal_truth.map (Lift.plot_map₂ (·≤·) u p)))
  have w:=(legal_and.map (legal_truth.map (Lift.plot_map₂ (·<·) j t))).app
    (legal_truth.map (Lift.plot_map₂ (·<·) t k))
  refine plot_dite ((legal_and.map v).app w) (plot_fun fun _ q _ _=>?_)
    (plot_fun fun _ q _ _=>plot_ite (legal_truth.map (Lift.plot_map₂ (·≤·) (k.reindex q) (t.reindex q)))
      (Hom.legal_id.map (d.reindex q)) ((Hom.legal_zero.map (d.reindex q)).app (d.reindex q)))
  have f:=Lift.plot_map₂ Slot.radialCut a (Lift.plot_map₂ Prod.mk j t)
  have g:=Lift.plot_map₂ Slot.radialCut a (Lift.plot_map₂ Prod.mk t k)
  simp only [←Slot.radialTrim] at f g
  have y:=c.app f
  have z':=c.app g
  have l':=(b.app a).app f
  have r':=(b.app a).app g
  have pr:=((Hom.legal_pair.map d).app y).app z'
  have a':=(pr.app l').app r'
  have b':=(pr.app l').app ((Hom.legal_zero.map d).app z')
  have P:=(HX.Obj.legal_prod.map y).app z'
  have inv:=(((Hom.legal_inv.map d).app P).app a').reindex q
  exact ((((Hom.legal_comp.map (d.reindex q)).app (P.reindex q)).app (d.reindex q)).app
    (inv.app (plot_proof _))).app (b'.reindex q)
set_option synthInstance.maxSize 2048 in
lemma legal: Legal w.dial:=by
  exact (((legal_dial z C).app w.legal_X).app w.legal_r).app (legal_all w)
set_option synthInstance.maxSize 2048 in
lemma test (hs: z.Live s) (x: (fixed ℝ)) {a b: (X s).El o}
    (l: ∀ t,t ≤ s → t.b ≤ x → r s t a = r s t b)
    (p: ∀ t,t ≤ s → x ≤ t.a → r s t a = r s t b):a = b:=by
  rcases le_or_gt s.b x with e|e
  · simpa [w.self hs] using l s le_rfl e
  rcases le_or_gt x s.a with f|f
  · simpa [w.self hs] using p s le_rfl f
  have h: Notch s x := ⟨f,e⟩
  apply (w.split hs h).1
  rw [Hom.pair_apply,Hom.pair_apply,
      l _ (fore_le s x) h.seam.1.le,p _ (aft_le s x) h.seam.2.ge]
set_option synthInstance.maxSize 2048 in
lemma halves (hs: z.Live s) (h: Notch s x) (a: (X s).El o) :
    r s (fore s x) (w.dial s x a) = r s (fore s x) a ∧
    r s (aft s x) (w.dial s x a) = 0:=by
  rw [dial,dite_eq_left ⟨hs,h⟩,Hom.comp_apply]
  have:=Hom.apply_inv (w.split hs h) (((r s (fore s x)).pair 0) a)
  rw [HX.Obj.El.ext_iff] at this
  simpa only [Hom.pair_apply,Hom.zero_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair] using this
set_option synthInstance.maxSize 2048 in
lemma start (h: x ≤ s.a):w.dial s x = 0:=by
  rw [dial,dite_eq_right (fun p => (not_lt_of_ge h) p.2.1),ite_eq_right (not_le.mpr (h.trans_lt s.lt))]
set_option synthInstance.maxSize 2048 in
lemma finish (h: s.b ≤ x):w.dial s x = Hom.id _:=by
  rw [dial,dite_eq_right (fun p => (not_lt_of_ge h) p.2.2),ite_eq_left h]
set_option synthInstance.maxSize 2048 in
lemma before (hs: z.Live s) (ht: t ≤ s) (p: t.b ≤ x) (a: (X s).El o) :
    r s t (w.dial s x a) = r s t a:=by
  rcases le_or_gt s.b x with e|e
  · rw [w.finish e,Hom.id_apply]
  have l:=HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h: Notch s x := ⟨l.1.trans_lt (t.lt.trans_le p),e⟩
  rw [← w.trans hs (fore_le ..) (h.le_fore ht p),Hom.comp_apply,(w.halves hs h a).1,
      Hom.comp_apply]
set_option synthInstance.maxSize 2048 in
lemma after (hs: z.Live s) (ht: t ≤ s) (p: x ≤ t.a) (a: (X s).El o) :
    r s t (w.dial s x a) = 0:=by
  rcases le_or_gt x s.a with e|e
  · simp [w.start e]
  have l:=HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h: Notch s x := ⟨e,p.trans_lt (t.lt.trans_le l.2)⟩
  rw [← w.trans hs (aft_le ..) (h.le_aft ht p),Hom.comp_apply,(w.halves hs h a).2,
      Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
lemma dial_res (hs: z.Live s) (ht: t ≤ s) (x) :
    (r s t).comp (w.dial s x) = (w.dial t x).comp (r s t):=by
  apply Hom.ext;intro a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply w.test (hs.mono ht) x
  · intro u hu p
    rw [w.before (hs.mono ht) hu p]
    rw [← Hom.comp_apply,w.trans hs ht hu,w.before hs (hu.trans ht) p,
        ← Hom.comp_apply,w.trans hs ht hu]
  · intro u hu p
    rw [w.after (hs.mono ht) hu p,← Hom.comp_apply,w.trans hs ht hu]
    exact w.after hs (hu.trans ht) p a
set_option synthInstance.maxSize 2048 in
lemma dial_map {q: ∀ s t,HX.Hom (Y s) (Y t)} (v: Wise z q)
    (hs: z.Live s) (f: ∀ t,HX.Hom (X t) (Y t))
    (comm: ∀ t,t ≤ s → (q s t).comp (f s) = (f t).comp (r s t)) (x) :
    (v.dial s x).comp (f s) = (f s).comp (w.dial s x):=by
  apply Hom.ext;intro a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply v.test hs x
  · intro t ht p
    rw [v.before hs ht p,← Hom.comp_apply,← Hom.comp_apply,comm t ht,
        Hom.comp_apply,Hom.comp_apply,w.before hs ht p]
  · intro t ht p
    rw [v.after hs ht p,← Hom.comp_apply,comm t ht,
        Hom.comp_apply,w.after hs ht p,Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
lemma dial_on (hs: z.Live s):(w.dial s).On s.a s.b where
  legal:=w.legal.app (legal_all s)
  left:=w.start le_rfl
  right:=w.finish le_rfl
  comp x y:=by
    apply Hom.ext;intro a
    rw [Hom.comp_apply]
    apply w.test hs x
    · intro t ht p
      rw [w.before hs ht p]
      rcases le_total y x with h|h
      · rw [min_eq_right h]
      · rw [min_eq_left h,w.before hs ht (p.trans h),w.before hs ht p]
    · intro t ht p
      rw [w.after hs ht p,w.after hs ht ((min_le_left x y).trans p)]
set_option synthInstance.maxSize 2048 in
lemma notch_rank (hs: z.Live s) (h: Notch s x) :
    (w.dial s x).rank = (X (fore s x)).dim:=by
  have surj: (r s (fore s x)).Surjective:=by
    intro o a
    obtain ⟨b,hb⟩ := (w.split hs h).2 (a.pair 0)
    exact ⟨b,by simpa using congrArg HX.Obj.El.fst hb⟩
  have ker: (w.dial s x).ker = (r s (fore s x)).ker:=by
    apply HX.Obj.Sub.ext;intro a
    rw [Hom.mem_ker,Hom.mem_ker]
    constructor
    · intro ha
      rw [← (w.halves hs h a).1,ha,Hom.apply_zero]
    · intro ha
      apply (w.split hs h).1
      simp [(w.halves hs h a).1,(w.halves hs h a).2,ha]
  rw [← surj.rank,Hom.rank,Hom.rank]
  apply add_left_cancel (a:=(w.dial s x).ker.dim)
  rw [Hom.dim_ker_add_range,ker,Hom.dim_ker_add_range]
omit w in
set_option synthInstance.maxSize 2048 in
lemma slice_diff {P: C.Obj} {r: RadialView P} {a b: (fixed ℝ)} (h: r.On a b)
    (e: x ≤ y):(r.slice x y).rank + (r x).rank = (r y).rank:=by
  have step:=(r x).dim_inf_ker_add_image (r y).range
  rw [inf_comm,← h.range_slice e] at step
  have image: (r x).image (r y).range = (r x).range:=by
    rw [Hom.range,← Hom.image_comp,h.comp,min_eq_left e]
    rfl
  rwa [image] at step
set_option synthInstance.maxSize 2048 in
lemma dial_rank (hs: z.Live s) (k: z.G.R)
    (d: ∀ t,t ≤ s → (X t).dim = k * z.G.res t.mu)
    (c: s.Cell x y) :
    ((w.dial s).slice x y).rank = k * z.G.res (s.muOn x y):=by
  have pref (t: (fixed ℝ)) (p: s.a ≤ t) (q: t ≤ s.b) :
      (w.dial s t).rank = k * z.G.res (s.muOn s.a t):=by
    rcases eq_or_lt_of_le p with rfl|lt
    · simp [w.start (le_refl s.a),Slot.muOn_self,Hom.rank]
      apply HX.Obj.Sub.ext;intro a;simp [Hom.mem_range,eq_comm]
    rcases eq_or_lt_of_le q with rfl|gt
    · have surj: (Hom.id (X s)).Surjective:=by intro _ a; exact ⟨a,by simp⟩
      rw [w.finish le_rfl,surj.rank,d s le_rfl,s.muOn_full]
    have h: Notch s t := ⟨lt,gt⟩
    rw [w.notch_rank hs h,d _ (fore_le ..),fore,h.before.trim_mu h.1]
  apply add_right_cancel (b:=(w.dial s x).rank)
  rw [slice_diff (w.dial_on hs) c.2.1,pref x c.1 (c.2.1.trans c.2.2),
      pref y (c.1.trans c.2.1) c.2.2,add_comm,← mul_add,
      ← Scale.res_add,Slot.muOn_add] <;> exact (Slot.mm36 hs.mod _ _).mono
        ((B35.gap z.gaps_d.2 z.on_r.2).trans z.rG.le)
end Wise
end OAI.NumberTheory.RankCircuits.Frost
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Ruler
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open EC
variable {m: ℕ} [NeZero m]
def strip (m b r: ℕ):Finset (ZMod m) :=
  (Finset.range (m/b+2)).biUnion fun i =>
    (Finset.Icc (-(r: ℤ)) r).image fun t: ℤ => ((i*b:ℕ):ZMod m) + t
omit [NeZero m] in
lemma strip_count (b r: ℕ) :
    (strip m b r).card ≤ (m/b+2)*(2*r+1):=by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans ?_)
  rw [Finset.sum_const,Finset.card_range,Int.card_Icc,smul_eq_mul]
  gcongr; omega
lemma peel {b r: ℕ} (hp: 0 < b) {x y: ZMod m} (ok: x ∉ strip m b r)
    (dy: (y-x).valMinAbs.natAbs ≤ r):y.val / b = x.val / b:=by
  let q:=x.val/b
  have low: q*b ≤ x.val:=Nat.div_mul_le_self ..
  have high: x.val < (q+1)*b:=(Nat.div_lt_iff_lt_mul hp).mp (lt_add_one q)
  have qm: q ≤ m/b:=Nat.div_le_div_right x.val_lt.le
  have far (a i: ℕ) (hi: i < m/b+2) (e: (a: ZMod m) = ↑(i*b)) :
      ¬ (-(r:ℤ) ≤ (x.val:ℤ) - a ∧ (x.val:ℤ) - a ≤ r):=by
    intro t
    refine ok (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_image.mpr
      ⟨_,Finset.mem_Icc.mpr t,?_⟩⟩)
    rw [←e]
    simp
  have lo: q*b+r < x.val:=by
    have:=far (q*b) q (by omega) rfl; omega
  have hi: x.val+r < (q+1)*b:=by
    have:=far ((q+1)*b) (q+1) (by omega) rfl; omega
  have sz: x.val+r < m:=by
    have g:=far m 0 (Nat.succ_pos _) (by simp)
    have:=x.val_lt; omega
  let k:=(x.val: ℤ) + (y-x).valMinAbs
  have lk: 0 ≤ k:=by omega
  have cast: (k.toNat: ZMod m) = y:=by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg lk]
    simp [k,ZMod.coe_valMinAbs]
  have gy: y.val = k.toNat:=cast ▸ ZMod.val_natCast_of_lt (by omega)
  rw [gy]
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (show k.toNat < (q+1)*b by omega))
  · exact (Nat.le_div_iff_mul_le hp).mpr (show q*b ≤ k.toNat by omega)
lemma span_div {b: ℕ} (hp: 0 < b) {x y: ZMod m}
    (h: x.val/b = y.val/b):(y-x).valMinAbs.natAbs ≤ b:=by
  have half (x y: ZMod m) (h: x.val/b = y.val/b) (le: x.val ≤ y.val) :
      (y-x).valMinAbs.natAbs ≤ b:=by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    apply le_trans (min_le_left ..)
    have cast: ((y.val-x.val:ℕ):ZMod m) = y-x:=by rw [Nat.cast_sub le]; simp
    rw [← cast,ZMod.val_natCast_of_lt ((Nat.sub_le ..).trans_lt y.val_lt)]
    have lo:=Nat.div_mul_le_self x.val b
    have hi: y.val < (x.val/b+1)*b:=(Nat.div_lt_iff_lt_mul hp).mp (by rw [h]; exact lt_add_one _)
    rw [add_mul,one_mul] at hi; omega
  rcases le_total x.val y.val with le|le
  · exact half x y h le
  rw [← neg_sub x y,ZMod.natAbs_valMinAbs_neg]
  exact half y x h.symm le
lemma grid_distance (x: Grid m) :
    m * ‖(x: Pt)‖ =
      max |((Grid.ofPair.symm x).1.valMinAbs: ℝ)|
          |((Grid.ofPair.symm x).2.valMinAbs: ℝ)| := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Grid.ofPair.surjective x
  rw [Grid.ofPair.symm_apply_apply]
  have e:=Grid.pair_intCast (n:=m) a.valMinAbs b.valMinAbs
  rw [ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at e
  have mp: (0:ℝ) < m:=by exact_mod_cast NeZero.pos m
  change _ * ‖(Grid.pair (a,b):Pt)‖ = _
  have hz: ‖Z.mk (a.valMinAbs/m) (b.valMinAbs/m)‖ =
      max |(a.valMinAbs:ℝ)| |(b.valMinAbs:ℝ)| / m:=by
    rw [Z.norm_def,Z.u_mk,Z.v_mk,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
      abs_of_pos mp,max_div_div_right mp.le]
  rw [e,norm_pr,hz,mul_div_cancel₀ _ mp.ne']
  rw [hz,div_le_iff₀ mp,max_le_iff]
  have hh (y: ZMod m) : |(y.valMinAbs:ℝ)| ≤ 1/2 * m:=by
    have: y.valMinAbs.natAbs*2 ≤ m:=(Nat.le_div_iff_mul_le (by decide)).mp (ZMod.natAbs_valMinAbs_le y)
    have: |(y.valMinAbs:ℝ)| * 2 ≤ m:=by simpa using Nat.cast_le (α:=ℝ) |>.mpr this
    linarith
  exact ⟨hh _,hh _⟩
lemma close_iff (x y: Grid m) (r: ℕ) :
    m * dist (y: Pt) (x: Pt) ≤ (r: ℝ) ↔
      ((Grid.ofPair.symm y).1 - (Grid.ofPair.symm x).1).valMinAbs.natAbs ≤ r ∧
      ((Grid.ofPair.symm y).2 - (Grid.ofPair.symm x).2).valMinAbs.natAbs ≤ r:=by
  rw [dist_eq_norm,← AddSubgroup.coe_sub,grid_distance,map_sub,max_le_iff]
  simp only [Prod.fst_sub,Prod.snd_sub,←Int.cast_abs,←Int.natCast_natAbs,
    Int.cast_natCast,Nat.cast_le]
variable (a: ℕ) (s: Grid m ≃ Grid m)
abbrev Bin (m a: ℕ):=Fin (m/a+1) × Fin (m/a+1)
def segment (x: ZMod m):Fin (m/a+1) :=
  ⟨x.val/a,Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le)⟩
def bin (x: Grid m):Bin m a :=
  (segment a (Grid.ofPair.symm (s x)).1,segment a (Grid.ofPair.symm (s x)).2)
def face {m a} (j: Bin m a):ℕ × ℕ:=(j.1.val/a,j.2.val/a)
@[simp] lemma faced (x: Grid m) :
    face (bin a s x) =
      ((Grid.ofPair.symm (s x)).1.val/(a*a),(Grid.ofPair.symm (s x)).2.val/(a*a)):=by
  simp [face,bin,segment,Nat.div_div_eq_div_mul]
lemma span_bin (ap: 0 < a) {x y: Grid m} (h: bin a s x = bin a s y) :
    m * dist (s y: Pt) (s x: Pt) ≤ (a: ℝ):=by
  rw [close_iff]
  exact ⟨span_div ap (congrArg (fun j => j.1.val) h),span_div ap (congrArg (fun j => j.2.val) h)⟩
lemma span_face (ap: 0 < a) {x y: Grid m} (h: face (bin a s x) = face (bin a s y)) :
    m * dist (s y: Pt) (s x: Pt) ≤ ((a*a:ℕ):ℝ):=by
  simp only [faced,Prod.mk.injEq] at h
  rw [close_iff]
  exact ⟨span_div (by positivity) h.1,span_div (by positivity) h.2⟩
open Finset Classical
def rim (r: ℕ):Finset (Grid m) :=
  ((strip m (a*a) r ×ˢ univ) ∪ (univ ×ˢ strip m (a*a) r)).map
    (Grid.ofPair.toEquiv.trans s.symm).toEmbedding
lemma rim_count (r: ℕ) :
    (rim a s r).card ≤ 2*m*((m/(a*a)+2)*(2*r+1)):=by
  rw [rim,card_map]
  refine (card_union_le ..).trans ?_
  rw [card_product,card_product,card_univ,ZMod.card]
  nlinarith [Nat.mul_le_mul_left m (strip_count (m:=m) (a*a) r)]
lemma rim_near (ap: 0 < a) {x y: Grid m} {r: ℕ} (ok: x ∉ rim a s r)
    (h: m * dist (s y: Pt) (s x: Pt) ≤ (r: ℝ)):face (bin a s x) = face (bin a s y):=by
  have w: Grid.ofPair.symm (s x) ∉
      (strip m (a*a) r ×ˢ univ) ∪ (univ ×ˢ strip m (a*a) r) :=
    fun hw => ok (mem_map.mpr ⟨_,hw,by
      change s.symm (Grid.ofPair (Grid.ofPair.symm (s x))) = _
      simp⟩)
  simp [mem_product] at w
  rw [close_iff] at h
  rw [faced,faced]
  congr 1
  · exact (peel (by positivity) w.1 h.1).symm
  exact (peel (by positivity) w.2 h.2).symm
end OAI.NumberTheory.RankCircuits.Glaze
end
end
-- OAI.NumberTheory.RankCircuits.MW.Cabinet.Box
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open Square NSA Growth
open scoped Igneous
namespace Cabinet
structure Lobby (k: NF) where
  kit: (k).kits
  complex: (Truth (hmap (fun k => NumberField.IsTotallyComplex k.K) k))
  K0: (fixed ℝ)
  bound_K0: 1 ≤ K0 ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (K0) (1)
lemma lobbyComplex (k:NF):k.complexCore↔Truth (hmap (fun k=>NumberField.IsTotallyComplex k.K) k):=by
  obtain ⟨j,a,t⟩:=exists_rep_hy k
  exact (tr_readProp _ _ _ _ (models_push _ (fun _:Unit=>StationField) (fixed StationField) empty k _ _ models_empty t)).trans
    (rep_truth (Pin27.mapRep (fun k:StationField=>NumberField.IsTotallyComplex k.K) t)).symm
abbrev Lobby.ambient {k: NF} (a: Lobby k):Ambient where
  k:=k
  kit:=a.kit
  complex:=(lobbyComplex k).mpr a.complex
  K0:=a.K0
  bound_K0:=a.bound_K0
section Instruments
variable (k: NF) (L Ω: Obj.{0}) [i: HFinite L]
open Classical NSA.Pin21
private abbrev lobbyC (k:NF) (L Ω:Obj.{0}) [i:HFinite L]:=
  hold (ad (ad (ad start k ⟨_,constV⟩) L ⟨_,constV⟩) Ω ⟨_,constV⟩) i.out
    (q:=fun η=>Finite η.1.2) ⟨fun h=>rep_finite h.1.2⟩
def Rack: Obj.{0} :=
  obj (lobbyC k L Ω) (fun η=>letI:=η.2;letI:=Fintype.ofFinite η.1.1.2;Spectral.Spectrum η.1.1.1.2.K η.1.1.2 η.1.2)
variable {k L Ω}
private abbrev rackC (s:Rack k L Ω):=
  extend (lobbyC k L Ω) s (a:=fun η=>letI:=η.2;letI:=Fintype.ofFinite η.1.1.2;Spectral.Spectrum η.1.1.1.2.K η.1.1.2 η.1.2)
    ⟨fun h=>rep_readType _ _ _ _ ((lobbyC k L Ω).sound h)⟩
private abbrev lineC (s:Rack k L Ω) (f:Arr Ω k.K):=
  extend (rackC s) f (a:=fun η=>η.1.1.2 → η.1.1.1.1.2.K)
    ⟨fun h=>rep_arr h.1.2 (NF.rep_K h.1.1.1.2)⟩
def den (s:Rack k L Ω):fixed ℕ:=
  (im (rackC s) (fixed ℕ) ⟨_,constV⟩).pick (fun η=>letI:=η.1.2;letI:=Fintype.ofFinite η.1.1.1.2;η.2.den)
def matrix (s:Rack k L Ω) (f:Arr Ω k.K):k.mat L L:=
  (im (lineC s f) (k.mat L L) ⟨(fun η=>Matrix η.1.1.1.1.2 η.1.1.1.1.2 η.1.1.1.1.1.2.K),
    ⟨fun h=>NF.rep_mat h.1.1.1.1.2 h.1.1.1.2 h.1.1.1.2⟩⟩).pick
    (fun η=>letI:=η.1.1.2;letI:=Fintype.ofFinite η.1.1.1.1.2;η.1.2.mat η.2)
end Instruments
end Cabinet
structure Cabinet extends Settings where
  E: EC.Env
  toLobby: Cabinet.Lobby (Igneous.field E)
  fits: Fits toLobby.ambient toSettings
  dock: Dock ⟨toLobby.ambient,toSettings,fits⟩
  Ω: Obj.{0}
  [seats: HFinite Ω]
  [stock: Nonempty Ω]
  rack: Cabinet.Rack (Igneous.field E) L Ω
  depth: u.Mod (Igneous.depthN E)
  space: G.Tiny (hlog (hcard Ω) / n)
  loss: G.Tiny (hlog (Cabinet.den rack) / n)
namespace Cabinet
set_option synthInstance.maxSize 2048 in
instance (C: Cabinet):HFinite C.Ω:=C.seats
instance (C: Cabinet):Nonempty C.Ω:=C.stock
variable (C: Cabinet)
abbrev z: Station:=C.dock.station
set_option synthInstance.maxSize 2048 in
instance: Pages C.z.toPlates:=C.z.pages
set_option synthInstance.maxSize 2048 in
instance: PricePage C.z.toPlates:=C.z.price_page
set_option synthInstance.maxSize 2048 in
instance: C.G.Pocket:=C.z.pocket
set_option synthInstance.maxSize 2048 in
instance: C.z.C.Compact:=C.z.compact
set_option synthInstance.maxSize 2048 in
instance (g: Scale) [Fact (g < C.G)]:Arena.BoxCompact (C.z.C.views g):=C.z.box g
set_option synthInstance.maxSize 2048 in
example: C.z.C.Compact:=inferInstance
abbrev k: NF:=Igneous.field C.E
abbrev job:=Igneous.job C.E
abbrev Line: Obj.{0} := Arr C.Ω C.k.K
abbrev mat (f: C.Line):C.z.mat:=matrix C.rack f
def const (x: C.k.K):C.Line:=(iconst _ x)
def Bright (f: C.Line):Prop := ∀ i,f i ≠ 0
section
variable {k: NF} {I: Obj.{0}}
set_option synthInstance.maxSize 2048 in
scoped instance: SMul k.K (Arr I k.K) := ⟨fun x y => (ipack (fun j => x * y j))⟩
set_option synthInstance.maxSize 2048 in
scoped instance: Pow (Arr I k.K) (fixed ℕ):=by
  exact ⟨fun x n=>ipack (fun j=>P743Read.action StationField.K k (fun _ m t=>t^m) n (x j))⟩
end
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 Classical
set_option synthInstance.maxSize 2048 in
local instance (α: Type*) [Finite α]:Fintype α:=Fintype.ofFinite α
open NSA.ShelfModel NF
section
variable {k:NF} {L Ω:Obj} [f:HFinite L] {s:Rack k L Ω}
private lemma mrep {x:Arr Ω k.K} {j:Stage} {u} (q:(rackC s).valid j u)
    {X:∀i,(u i).1.1.2 → (u i).1.1.1.1.2.K} (v:Rep j x X):
    Rep j (matrix s x) (fun i=>letI:=(u i).1.2;letI:=Fintype.ofFinite (u i).1.1.1.2;(u i).2.mat (X i)):=by
  exact rep_read _ _ _ _ _ _ _ ((lineC s x).sound (s:=fun i=>⟨u i,X i⟩) ⟨q,v⟩)
private lemma mzero (s:Rack k L Ω):matrix s 0=0:=by
  obtain ⟨j,u,t⟩:=(rackC s).ok
  have h:=t.1.1.1.2
  have l:=t.1.1.2
  have r:=t.1.2
  refine ((mrep (s:=s) (u:=u) t (rep_iconst r (rep_K h) (rep_fieldZero h))).eq_iff
    (rep_matrixZero h l l)).mpr (.of_forall fun i=>?_)
  letI:=(u i).1.2
  exact map_zero (u i).2.mat
private lemma mone (s:Rack k L Ω):matrix s 1=1:=by
  obtain ⟨j,u,t⟩:=(rackC s).ok
  have h:=t.1.1.1.2
  have l:=t.1.1.2
  refine ((mrep (s:=s) (u:=u) t (rep_iconst t.1.2 (rep_K h) (rep_fieldOne h))).eq_iff
    (rep_matrixOne h l)).mpr (.of_forall fun i=>?_)
  letI:=(u i).1.2
  exact map_one (u i).2.mat
set_option synthInstance.maxSize 2048 in
private lemma mboth (s:Rack k L Ω) (x y:Arr Ω k.K):
    matrix s (x+y)=matrix s x+matrix s y ∧ matrix s (x*y)=matrix s x*matrix s y:=by
  obtain ⟨j,u,t⟩:=(lineC s x).ok
  obtain ⟨r,Y,w⟩:=(rep_arr t.1.1.2 (rep_K t.1.1.1.1.2)).exists_rep y
  let z i:=(u (r i)).1
  let X i:=(u (r i)).2
  have q:(rackC s).valid r.stage z:=(rackC s).ext t.1 r
  have h:=q.1.1.1.2
  have l:=q.1.1.2
  have a:=q.1.2
  have b:=rep_K h
  have v:Rep r.stage x X:=t.2.reidx r
  have U:=mrep (s:=s) (u:=z) q v
  have V:=mrep (s:=s) (u:=z) q w
  constructor
  · have M:Rep r.stage (x+y) (fun i=>X i+Y i):=
      opack_rep Ω k.K (fun p=>x p+y p) _ _ (fun i=>X i+Y i) a b
        (fun _ o _ p=>rep_fieldAdd (h.reidx o) (rep_ieval (a.reidx o) (b.reidx o) (v.reidx o) p)
          (rep_ieval (a.reidx o) (b.reidx o) (w.reidx o) p))
    refine ((mrep (s:=s) (u:=z) q M).eq_iff (rep_matrixAdd h l l U V)).mpr (.of_forall fun i=>?_)
    letI:=(z i).1.2
    exact map_add (z i).2.mat (X i) (Y i)
  have M:Rep r.stage (x*y) (fun i=>X i*Y i):=
    opack_rep Ω k.K (fun p=>x p*y p) _ _ (fun i=>X i*Y i) a b
      (fun _ o _ p=>rep_fieldMul (h.reidx o) (rep_ieval (a.reidx o) (b.reidx o) (v.reidx o) p)
        (rep_ieval (a.reidx o) (b.reidx o) (w.reidx o) p))
  refine ((mrep (s:=s) (u:=z) q M).eq_iff (rep_mmul h l l l U V f.out (fun i=>(z i).1.2))).mpr
    (.of_forall fun i=>?_)
  letI:=(z i).1.2
  letI:=Fintype.ofFinite (z i).1.1.1.2
  exact map_mul (z i).2.mat (X i) (Y i)
set_option synthInstance.maxSize 2048 in
private lemma mconst (s:Rack k L Ω) (x:k.K):matrix s (iconst Ω x)=x • (1:k.mat L L):=by
  obtain ⟨j,u,t⟩:=(rackC s).ok
  obtain ⟨r,X,v⟩:=(rep_K t.1.1.1.2).exists_rep x
  have q:=(rackC s).ext t r
  have h:=q.1.1.1.2
  have l:=q.1.1.2
  refine ((mrep (s:=s) (u:=fun i=>u (r i)) q (rep_iconst q.1.2 (rep_K h) v)).eq_iff
    (rep_matrixSMul h l l v (rep_matrixOne h l))).mpr (.of_forall fun i=>?_)
  letI:=(u (r i)).1.2
  have p:=(u (r i)).2.mat.commutes (X i)
  exact p.trans (Algebra.algebraMap_eq_smul_one _)
end
theorem mat_zero:C.mat 0=0:=mzero C.rack
theorem mat_one:C.mat 1=1:=mone C.rack
theorem mat_add (x y:C.Line):C.mat (x+y)=C.mat x+C.mat y:=(mboth C.rack x y).1
theorem mat_mul (x y:C.Line):C.mat (x*y)=C.mat x*C.mat y:=(mboth C.rack x y).2
set_option synthInstance.maxSize 2048 in
theorem mat_const (x:C.k.K):C.mat (C.const x)=C.z.scalar x:=mconst C.rack x
private lemma nzBox {k:NF} {x y:k.K} (p:x≠0) (q:y≠0):
    x*y≠0 ∧ x⁻¹≠0 ∧ x⁻¹*x=1:=by
  revert p q
  refine (ask (ad (ad (ad start k) x) y) _).use ?_
  rintro ⟨⟨⟨_,k⟩,x⟩,y⟩ p q
  exact ⟨mul_ne_zero p q,inv_ne_zero p,inv_mul_cancel₀ p⟩
private lemma unitBox (k:NF):(1:k.K)≠0:=(ask (ad start k) _).use fun _=>one_ne_zero
variable {C}
set_option synthInstance.maxSize 2048 in
theorem Bright.mul {x y: C.Line} (hx: C.Bright x) (hy: C.Bright y) :
    C.Bright (x*y):=fun i=>by rw [NF.row_mul];exact (nzBox (hx i) (hy i)).1
set_option synthInstance.maxSize 2048 in
theorem bright_one (C:Cabinet):C.Bright 1:=fun i=>by rw [NF.row_one];exact unitBox _
set_option synthInstance.maxSize 2048 in
theorem Bright.inv {x: C.Line} (hx: C.Bright x):C.Bright x⁻¹:=by
  intro i;rw [NF.row_inv];exact (nzBox (hx i) (hx i)).2.1
set_option synthInstance.maxSize 2048 in
theorem Bright.inv_mul {x: C.Line} (hx: C.Bright x):x⁻¹*x = 1:=by
  apply arr_ext;intro i
  rw [NF.row_mul,NF.row_inv,NF.row_one]
  exact (nzBox (hx i) (hx i)).2.2
private lemma fullBox {k:NF} {I:Obj} [f:HFinite I] {A B:k.mat I I} (h:A*B=1):NF.Full B:=by
  revert h
  refine (liftC ((Pin21.ask (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad start k) I) A) B) (HFinite I)).keep f) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,k⟩,I⟩,A⟩,B⟩,f⟩ h
  letI:=f
  letI:=Fintype.ofFinite I
  intro x y he
  simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] using congrArg A.mulVec he
set_option synthInstance.maxSize 2048 in
theorem Bright.full {x: C.Line} (hx: C.Bright x):C.z.Full (C.mat x):=by
  have e: C.mat x⁻¹ * C.mat x = 1:=by rw [← C.mat_mul,hx.inv_mul,C.mat_one]
  exact fullBox e
end Cabinet
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Refine
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Oracle
variable {G H: Scale}
namespace Oracle
theorem Low.exists_gt (h: Low G) : ∃ H,G < H ∧ Low H:=by
  obtain ⟨H,e⟩ := NoMaxOrder.exists_gt G
  by_cases p: Low H
  · exact ⟨H,e,p⟩
  have hp:H.Mod precision:=Classical.byContradiction p
  have b:BelowHorizon precision:=fun t=>H.below (Grow.change t hp)
  obtain ⟨K,u,v⟩:=exists_between (show G < Scale.of precision b from
    lt_of_not_ge fun q=>h (Scale.of_le.mp q))
  exact ⟨K,u,fun q=>v.not_ge (Scale.of_le.mpr q)⟩
variable {S: Site} {m: Menu}
theorem Viable.refined (v: Viable S G m) (low: Low H) (e: G ≤ H) :
    Viable S H m where
  safe r hr :=
    ⟨fun _=>(v.safe r hr).guard (fun q=>low (Grow.change q e)),fun n=>(n low).elim⟩
  upper r hr:=(v.upper r hr).mono e
  has :=
    let ⟨r,hr,p⟩ := v.has
    ⟨r,hr,p.mono e⟩
theorem Viable.exists_offers (v: Viable S G m) :
    ∃ x: G.R,Offers S m x:=by
  obtain ⟨p,h⟩ := select (iconst (fixed Unit) m) (fun _ => by simpa using v)
  have w: Winner G m (p m):=by simpa using h (std ())
  have e:=Scale.res_approx w.mod
  exact ⟨_,v.safe,fun r hr => (w.beats r hr).trans e.le,_,w.mem,e⟩
theorem Offers.compare {x: G.R} {y: H.R} (e: G ≤ H)
    (u: Offers S m x) (v: Offers S m y) :
    AlmostEq G.v y.val x.val:=by
  obtain ⟨r,hr,r_eq⟩ := u.attain
  obtain ⟨s,hs,s_eq⟩ := v.attain
  exact AlmostLE.antisymm (B35.seq (B35.right e s_eq) (u.le s hs))
    (B35.seq r_eq.symm.le (B35.weaken e (v.le r hr)))
end Oracle
theorem Reward.refined {I: Obj} {f: I → G.R} (hf: Reward f) (low: Low H) (e: G ≤ H) :
    ∃ g:I → H.R,Reward g ∧ ∀ i,AlmostEq G.v (g i).val (f i).val:=by
  obtain ⟨S,m,o⟩ := hf
  choose g og using fun i => ((o i).viable.refined low e).exists_offers
  exact ⟨g,⟨S,m,og⟩,fun i => (o i).compare e (og i)⟩
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Score
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open XTR Flux
variable {G G' : Scale} {k: Sig G} {k' : Sig G'} {C: HX G k} {C' : HX G' k'}
variable {V: C.Obj} {W: C'.Obj}
abbrev receipt:=SlackS 600000000
structure Forwards {N: Type} (x: N → V.Sub) (y: N → W.Sub):Prop where
  bot {i} : x i = ⊥ → y i = ⊥
  top {i} : x i = ⊤ → y i = ⊤
  mono {i j} : x i ≤ x j → y i ≤ y j
  dim (i j) :
    AlmostEq receipt.v ((y i ⊓ y j).dim / W.dim).val ((x i ⊓ x j).dim / V.dim).val
def Reads (p: Concert) (t: Template C) :=
  ∀ {V: C.Obj} (u: t.N → V.Sub),Legal u → 1 ≤ V.dim → t.penalty u ≤ V.dim / 100 →
  ∀ {k' : Sig receipt} {C' : HX receipt k'} {W: C'.Obj} (y: t.N → W.Sub),
    Legal y → W.dim = 1 → Forwards (t.emit u) y →
    ∃ (book: p.Book W) (sel: Temp p.I → Lane p.I lanes → (fixed ℝ) → t.N),
      Legal sel ∧
      ∀ v l a,y (sel v l a) = (book.flag v l).cut a
def SheetMusic :=
  ∀ {G: Scale},receipt ≤ G → ∀ {k: Sig G} (C: HX G k) (p: Concert),
    ∃ t: Template C,Reads p t
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.RankCircuits.Collision.Hush
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {V W U: C.Obj}
set_option synthInstance.maxSize 2048 in
lemma away {X: V.Flag} (h: X.Fits g) {t} (k: ¬ g.Mod t) :
    X.cut t = (0: V.Flag).cut t:=by
  obtain ⟨b,m,s⟩ := h
  rw [Flag.cut_zero]
  split
  · rename_i h
    apply s.low
    by_contra! e
    have v:g.Mod (-t):=m.of_between (neg_nonneg.mpr h) (neg_lt.mp e).le
    exact k (by simpa using v.neg)
  · rename_i h
    exact s.high (lt_of_not_ge fun e=>k (m.of_between (le_of_not_ge h) e))
set_option synthInstance.maxSize 2048 in
lemma hears_of_cut (hg: g ≤ G) {X: V.Flag} {Y: W.Flag} {f: HX.Hom V W}
    (hx: X.Fits g) (hy: Y.Fits g)
    (h: ∀ t,g.Tiny ((f.image (X.cut t)).leak (Y.cut t))):Hears g X f Y:=by
  have p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) (X.leak f Y) 0:=by
    rw [Flag.leak_layer]
    apply Piece.Layer.left
    intro t
    simp only [Piece.Layer.Rule.Goal,Flag.leakDensity_val,Piece.zero_val]
    by_cases m: g.Mod t
    · right
      refine ⟨(C38.same hg).mpr ?_,C38.rise hg m⟩
      change g.Tiny (((f.image (X.cut t)).leak (Y.cut t)).val-(0:G.R).val)
      rw [Scale.R.val_zero,sub_zero]
      exact h t
    · left; rw [away hx m,away hy m]
      simp only [Flag.cut_zero]
      split <;> simp
  have z:=(C38.same hg).mp p
  change g.Tiny ((X.leak f Y).val-(0:G.R).val) at z
  rw [Scale.R.val_zero,sub_zero] at z
  exact z
set_option synthInstance.maxSize 2048 in
lemma tr_rat {c: G.R} (hg: g ≤ G) {X: V.Flag} {Y: W.Flag}
    (hx: X.Fits g) (hy: Y.Fits g)
    (e:AlmostEq (G.res g.v) V.dim (c*W.dim))
    (h:∀ t,AlmostEq (G.res g.v) (X.cut t).dim (c*(Y.cut t).dim)):
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) X.tr (c*Y.tr):=by
  rw [Flag.tr_layer,Flag.tr_layer,←Piece.integral_smul]
  apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.smul_val,Flag.density_val]
  by_cases m: g.Mod t
  · right
    simp only [mul_sub,Flag.cut_zero]
    split <;> simp only [Sub.dim_top,Sub.dim_bot,mul_zero,sub_zero]
    · exact ⟨(h t).sub e,C38.rise hg m⟩
    exact ⟨h t,C38.rise hg m⟩
  · left; rw [away hx m,away hy m,sub_self,sub_self,mul_zero]
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.Collision.Quiet
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
variable {G g f: Scale} {κC: HX.Sig G} {C: HX G κC} {V: C.Obj}
open Flag
private lemma quietBound {a b c r u v h:G.R} (ru:r*u=1) (rp:0<r)
    (ab:a≤b+c) (bb:r*r*b≤h) (cc:r/2*c≤r*r*v):
    a≤h*(u*u)+r*(2*v):=by
  apply ab.trans
  apply add_le_add
  · apply (mul_le_mul_iff_right₀ (mul_pos rp rp)).mp
    rw [show r*r*(h*(u*u))=h*(r*u)^2 by ring,ru,one_pow,mul_one]
    exact bb
  apply (mul_le_mul_iff_right₀ (half_pos rp)).mp
  convert cc using 1
  ring
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma exists_quiet (fg: f < g) (gg: g ≤ G) (dim: f.Mod V.dim) (X: V.Flag) :
    ∃ Y: V.Flag,Y.Nudged X g.v⁻¹ ∧
      ∀ i,Hears g X i X → ∀ t,f.Tiny ((i.image (Y.cut t)).leak (Y.cut t)):=by
  let d:=g.v⁻¹
  let e:=g.v⁻¹ * d
  have dd: d = g.v⁻¹:=rfl
  have ee: e = g.v⁻¹ * d:=rfl
  have mv:G.Mod g.v:=Scale.le_def.mp gg
  have dp:0<d:=inv_pos.mpr g.v_pos
  have one:(1:Hy ℝ)≤g.v:=one_le_two.trans g.two_le
  have dd1:d≤1:=inv_le_one_of_one_le₀ one
  have md:G.Mod d:=G.mod_one.of_between dp.le dd1
  have me:G.Mod e:=md.mul md
  let X' := X.shift e me
  obtain ⟨r,hx,hx'⟩ := X.common X'
  have l:=r.lo_le_hi
  have: ∃ s: Grain G,s.HasMesh r.lo (r.hi+1) (d/2) d:=by
    rw [show d/2=min ((r.hi+1)-r.lo) (d/2) from (min_eq_right (by linarith only [dd1,l])).symm]
    exact ⟨Grain.mesh G _ _ _ (l.trans (le_add_of_nonneg_right zero_le_one)) dp
      r.lo_mod (r.hi_mod.add G.mod_one) (by simpa only [d,inv_inv] using mv),Grain.mesh_spec⟩
  obtain ⟨s,m⟩ := this
  have h: X.Within s.lo s.hi:=by
    rw [m.lo,m.hi];exact hx.within.mono le_rfl (le_add_of_nonneg_right zero_le_one)
  have h' : X'.Within s.lo s.hi:=by
    rw [m.lo,m.hi];exact hx'.within.mono le_rfl (le_add_of_nonneg_right zero_le_one)
  have L:Legal (@Sub.leak G κC C V):=Sub.legal_leak.app (legal_all V)
  have M:G.Mod (d/2):=md.of_between (half_pos dp).le (half_le_self dp.le)
  obtain ⟨p,a⟩:=s.exists_pick (fun t=>(X'.cut t).leak (X.cut t))
    (s ∪ r) Grain.subset_union_left
    (fun _ _ ht => congrArg₂ Sub.leak ((hx'.mono Grain.subset_union_right).ceil ht)
      ((hx.mono Grain.subset_union_right).ceil ht))
    (legal_fun fun _ _ v=>(L.map (((Flag.legal_cut.app (legal_all V)).app (legal_all X')).map v)).app
      (((Flag.legal_cut.app (legal_all V)).app (legal_all X)).map v))
  obtain ⟨left,right⟩ := h.round_bounds p m.fine
  refine ⟨X.round p,Nudged.of_bracket left right,?_⟩
  intro i hi t
  rcases s.cases t with ht|ht|⟨j,hj⟩
  · rw [(X.round_on p).low ht];simpa using f.tiny_zero
  · rw [(X.round_on p).high ht];simpa using f.tiny_zero
  have gap :=
    ((X'.round_on p).mass_le_over (X.round_on p) m.massFloor t).trans
      ((h'.round_cross_le p h Sub.leak a).trans
        (show X'.over X ≤ max (G.res e) 0 * V.dim from
          over_le_of_le_shift le_rfl))
  rw [X'.round_cell p hj,X.round_cell p hj,cut_shift] at gap
  rw [X.round_cell p hj]
  let u:=p.sample j
  have mu:G.Mod u:=by
    have h:=p.has j
    exact Z37.absmod ((s.left_mod j).abs.add (s.right_mod j).abs) (abs_le.mpr (by
      unfold u
      constructor <;> linarith only [h.1,h.2,neg_le_abs (s.left j),le_abs_self (s.right j),
        abs_nonneg (s.left j),abs_nonneg (s.right j)]))
  let A:=i.image (X.cut u)
  have span:=X.cut_le_leak i X (u-e) u (mu.sub me) mu
  rw [Scale.res_sub mu me,sub_sub_cancel] at span
  change G.res (d/2) * (X.cut (u-e)).leak (X.cut u) ≤ _ at gap
  have ru:G.res d*G.res g.v=1:=by
    rw [←Scale.res_mul md mv,dd,inv_mul_cancel₀ g.v_pos.ne',Scale.res_one]
  have rp:0<G.res d:=(B35.nonneg md dp.le).lt_of_ne (by
    intro k
    rw [←k,zero_mul] at ru
    exact zero_ne_one ru)
  have re:G.res e=G.res d*G.res d:=Scale.res_mul md md
  have two:¬G.Tiny 2:=fun h=>h (Grow.of_abs_le (by rw [abs_one,abs_of_pos zero_lt_two];exact one_le_two))
  rw [re,max_eq_left (mul_pos rp rp).le] at span gap
  rw [Scale.res_div md (B35.twoMod G) two,Scale.res_ofNat] at gap
  have bound:=quietBound ru rp (A.leak_triangle (X.cut (u-e)) (X.cut u)) span gap
  have td:f.Tiny (G.res d).val:=by
    have t:f.Tiny d:=B35.bigInv (Scale.lt_def.mp fg)
    have q:G.Tiny (d-(G.res d).val):=Scale.res_approx md
    simpa only [sub_sub_cancel] using t.sub (q.mono (fg.le.trans gg))
  refine D37.td ?_ (A.leak_nonneg _) bound
  rw [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_mul]
  have mv':=B35.resMod gg (B35.selfMod g)
  exact ((Scale.Tiny.mul_mod hi (mv'.mul mv')).mono fg.le).add
    (td.mul_mod (by rw [Scale.R.val_ofNat];exact (B35.twoMod f).mul dim))
end OAI.NumberTheory.RankCircuits.Collision
end
end
-- OAI.NumberTheory.RankCircuits.MW.Cabinet.Build
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Igneous NSA Growth Square MW
open MW.Cabinet
variable (a: Archive) (Ω: Obj.{0})
variable [HFinite Ω] [Nonempty Ω]
abbrev mwBooth (r: Rack a.k a.main.L Ω)
    (space: a.main.G.Tiny (hlog (hcard Ω) / a.main.n))
    (loss: a.main.G.Tiny (hlog (den r) / a.main.n)):Cabinet where
  E:=a.E
  toSettings:=(a.main).toSettings
  toLobby := {
    kit:=a.ambient.kit
    complex:=(lobbyComplex _).mp a.ambient.complex
    K0:=a.ambient.K0
    bound_K0:=a.ambient.bound_K0
  }
  dock:=a.dock
  fits:=(a.main).fits
  Ω:=Ω
  rack:=r
  depth:=by
    change Camp.main.u.Mod (depthN a.E)
    rw [depthN_cast]
    exact ((Scale.of_le (h:=ScaleSeq.Q_below 200)).mp
      (ScaleSeq.QS_strictMono.monotone (by decide:200≤200000000))).pow 8
  space:=space
  loss:=loss
end OAI.NumberTheory.RankCircuits.Archive
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Tactic.Sqrt
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth Oracle Scale.R
variable {G H: Scale} {I: Obj} {f: I → G.R}
namespace Reward
private theorem sqrt_sq {x: G.R} (hx: x < 0) :
    (-x).sqrt^2 = -x:=by
  rw [(-x).sqrt_props.2,max_eq_left (neg_pos.mpr hx).le]
private theorem denom_pos {x: G.R} (hx: x < 0) :
    0 < 2 * (-x).sqrt:=by
  have h:=(-x).sqrt_props.1
  have p:=sqrt_sq hx
  rcases h.eq_or_lt with e|e
  · rw [← e] at p; linarith
  · exact mul_pos (by norm_num) e
private theorem tangent {x y: G.R} (hx: x < 0) (hy: y < 0) :
    - (-x).sqrt + (2 * (-x).sqrt)⁻¹ * (y-x) ≤ - (-y).sqrt:=by
  rw [inv_mul_eq_div,← le_sub_iff_add_le',div_le_iff₀ (denom_pos hx)]
  linarith [sqrt_sq hx,sqrt_sq hy,sq_nonneg ((-x).sqrt - (-y).sqrt)]
private theorem bounded (hf: Reward f) (a b: G.R) (ab: a ≤ b)
    (bound: ∀ i,f i ∈ Set.Icc a b) (hb: b < 0) :
    Reward (fun i => - (-f i).sqrt):=by
  have hp j:=denom_pos ((Scale.probeMesh_bounds ab j).2.trans_lt hb)
  have t:Global (Scale.probeMesh a b):=((Scale.legal_probeMesh.app (legal_all a)).app (legal_all b)).global
  refine hf.of_tangent (fun x=> -(-x).sqrt) (fun x=>(2*(-x).sqrt)⁻¹)
    a b ab bound ?_ ?_ ?_ ?_
  · exact fun _ hx => inv_nonneg.mpr (denom_pos (hx.2.trans_lt hb)).le
  · exact fun _ hx _ hy => tangent (hx.2.trans_lt hb) (hy.2.trans_lt hb)
  · exact t.neg.sqrt.neg.legal
  · exact (Global.inv ((Global.const 2).mul t.neg.sqrt) (fun j=>(hp j).ne')).legal
set_option maxHeartbeats 520000 in
private theorem low_bounded [Nonempty I] (hf: Reward f) (nn: ∀ i,f i ≤ 0)
    (low: Low H) (gap: G < H) :
    ∃ g:I → H.R,Reward g ∧ (∀ i,AlmostEq G.v (g i).val (f i).val) ∧
      ∃ a b,(∀ i,g i ∈ Set.Icc a b) ∧ b < 0:=by
  obtain ⟨g,hg,e⟩ := hf.refined low gap.le
  obtain ⟨j,maxg⟩ := hg.exists_max
  let c:=Max.max (g j) 0
  have tiny: G.Tiny c.val:=by
    have n: (f j).val ≤ 0:=nn j
    unfold c
    rw [val_max,val_zero]
    have k:=(e j).max (AlmostEq.refl (g:=G.v) 0)
    rw [max_eq_right n] at k
    change G.Tiny (Max.max (g j).val 0-0) at k
    rwa [sub_zero] at k
  let b:=H.res (-H.v⁻¹)
  have one:(1:Hy ℝ)≤H.v:=one_le_two.trans H.two_le
  have nt:¬H.Tiny H.v:=fun w=>w (Grow.of_abs_le (by rw [abs_one,abs_of_pos H.v_pos];exact one))
  have eb:AlmostEq H.v (-H.v⁻¹) b.val:=Scale.res_approx (Scale.mod_inv_of_nontiny nt).neg
  let z i:=g i - c + b
  have ez i:AlmostEq G.v (z i).val (f i).val:=by
    unfold z
    rw [val_add,val_sub]
    have t:AlmostEq G.v c.val 0:=by
      change G.Tiny (c.val-0)
      rwa [sub_zero]
    have u:AlmostEq G.v b.val 0:=by
      apply AlmostEq.trans (y:= -H.v⁻¹) (Scale.Tiny.mono eb.symm gap.le)
      change G.Tiny (-H.v⁻¹-0)
      rw [sub_zero]
      exact (B35.bigInv (Scale.lt_def.mp gap)).neg
    simpa only [sub_zero,add_zero] using ((e i).sub t).add u
  refine ⟨z,(hg.sub (.const _)).add (.const _),ez,H.res (-H.v),b,fun i => ⟨?_,?_⟩,?_⟩
  · exact Scale.R.le_iff.mpr (by
      apply B35.seq (B35.right le_rfl (Scale.res_approx (B35.selfMod H).neg))
      apply B35.le
      exact (neg_lt.mp (B35.far (B35.approx (ez i) (f i).mod).neg (Scale.lt_def.mp gap) H.v_pos)).le)
  · exact add_le_of_nonpos_left (sub_nonpos.mpr ((maxg i).trans (le_max_left ..)))
  · unfold b
    rw [Scale.res_neg,Scale.res_inv (B35.selfMod H) nt]
    have r:=B35.res H.mod_one (B35.selfMod H) one
    rw [Scale.res_one] at r
    exact neg_neg_of_pos (inv_pos.mpr (zero_lt_one.trans_le r))
private theorem approx_sqrt {x:G.R} {y:H.R} (e:AlmostEq G.v y.val x.val):
    AlmostEq G.v (-(-y).sqrt).val (-(-x).sqrt).val:=by
  have ne:G.res (-y).val= -x:=Scale.res_eq (by rw [val_neg,val_neg];exact e.neg)
  have mod:G.Mod (-y).val:=by rw [val_neg];exact (B35.approx e x.mod).neg
  have sq: G.res (hsqrt (-y).val) = (-x).sqrt:=by rw [Scale.res_sqrt mod,ne]
  rw [← sq,val_neg,val_neg,val_sqrt]
  exact (Scale.res_approx (Scale.Mod.root24 mod)).neg
theorem neg_sqrt (hf: Reward f) (nn: ∀ i,f i ≤ 0) :
    Reward (fun i => - (-f i).sqrt):=by
  cases isEmpty_or_nonempty I
  · exact (Reward.const (G:=G) 0).congr isEmptyElim
  by_cases l: Low G
  · obtain ⟨H,gap,low⟩ := l.exists_gt
    obtain ⟨g,hg,e,a,b,h,k⟩ := low_bounded hf nn low gap
    have ab:=h (Classical.ofNonempty: I)
    exact (bounded hg a b (ab.1.trans ab.2) h k).coarsen gap.le (fun i => approx_sqrt (e i))
  · exact (hf.global_of_high l).neg.sqrt.neg.reward
end Reward
theorem Penalty.sqrt (nn: ∀ i,0 ≤ f i) (hf: Penalty f) :
    Penalty (fun i => (f i).sqrt) :=
  (Reward.neg_sqrt hf (fun i => neg_nonpos.mpr (nn i))).congr (fun i => by rw [neg_neg])
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.MW.Breeze.Rack
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze
variable {E: EC.Env}
open Keys
section
variable {j: EC.Job E} {L: Type} (A: Action j L) (I: Type)
def repeatLeft: Action j (I × L) where
  go x a:=(a.1,A.go x a.2)
  color _:=()
  zero _:=Prod.ext rfl (A.zero _)
  add _ _ _:=Prod.ext rfl (A.add ..)
  inv _ _:=rfl
set_option synthInstance.maxSize 2048 in
theorem mat_repeatLeft (f: Board j → j.K) :
    mat (repeatLeft A I) f = Pas.bundle (fun _ => mat A f):=by
  classical
  ext ⟨i,x⟩ ⟨k,y⟩
  rw [mat_eq,mat_eq,Pas.bundle_apply,Spectral.Shift.row,Spectral.Shift.row]
  by_cases h: i=k <;> simp [h,repeatLeft]
end
open NSA.Pin21 NSA.ShelfModel
section
variable {L:Obj.{0}} [f:HFinite L] (A:Console E L)
private abbrev ac:=(ad (ad (ad start (job E)) L) A)
private abbrev spectC:=hold (ac A) f.out (q:=fun η=>Finite η.1.2) ⟨fun h=>rep_finite h.1.2⟩
private lemma fitC {j:Stage} {s} (h:(spectC A).valid j s):
    (Cabinet.lobbyC (field E) L (Freeze.Sensor E)).valid j
      (fun i=>⟨⟨⟨⟨(),Job.nf (s i).1.1.1.2⟩,(s i).1.1.2⟩,Board (s i).1.1.1.2⟩,(s i).2⟩):=by
  have t:=(ad start (job E)).sound (s:=fun i=>(s i).1.1.1) h.1.1
  exact ⟨⟨⟨rfl,rep_read _ _ _ _ _ _ _ t⟩,h.1.2⟩,
    (im (ad start (job E)) (Freeze.Sensor E)).val.get (s:=fun i=>(s i).1.1.1) h.1.1⟩
open Classical in
def spectrum: Cabinet.Rack (field E) L (Freeze.Sensor E) :=
  (im (spectC A) _ ⟨(fun η=>letI:=η.2;letI:=Fintype.ofFinite η.1.1.2;
    Spectral.Spectrum η.1.1.1.2.K η.1.1.2 (Board η.1.1.1.2)),
    ⟨fun {j s} h=>rep_readType _ _ _ _ ((Cabinet.lobbyC (field E) L (Freeze.Sensor E)).sound
      (s:=fun i=>⟨⟨⟨⟨(),Job.nf (s i).1.1.1.2⟩,(s i).1.1.2⟩,Board (s i).1.1.1.2⟩,(s i).2⟩)
      (fitC A (s:=s) h))⟩⟩).pick (fun η=>letI:=η.2;letI:=Fintype.ofFinite η.1.1.2;Keys.spec η.1.2)
set_option synthInstance.maxSize 2048 in
theorem spectrum_matrix (u: Wave E):Cabinet.matrix (spectrum A) u = A.mat u:=by
  classical
  obtain ⟨j,s,h⟩:=(spectC A).ok
  obtain ⟨r,X,w⟩:=(rep_arr (fitC A (s:=s) h).2 (NF.rep_K (fitC A (s:=s) h).1.1.2)).exists_rep u
  let t i:=s (r i)
  have g:=(spectC A).ext h r
  have e:=fitC A (s:=t) g
  have q:=(ad (ac A) u).sound (s:=fun i=>⟨(t i).1,X i⟩) ⟨g,w⟩
  refine ((Cabinet.mrep (s:=spectrum A) (u:=fun i=>letI:=(t i).2;letI:=Fintype.ofFinite (t i).1.1.2;
    ⟨⟨⟨⟨⟨(),Job.nf (t i).1.1.1.2⟩,(t i).1.1.2⟩,Board (t i).1.1.1.2⟩,(t i).2⟩,Keys.spec (t i).1.2⟩)
    ⟨e,rep_read _ _ _ _ _ _ _ ((spectC A).sound (s:=t) g)⟩ w).eq_iff
      (show Rep r.stage (A.mat u) (fun i=>Keys.mat (t i).1.2 (X i)) from rep_read _ _ _ _ _ _ _ q)).mpr
    (.of_forall fun i=>?_)
  letI:=(t i).2
  letI:=Fintype.ofFinite (t i).1.1.2
  exact Keys.spec_mat ..
set_option synthInstance.maxSize 2048 in
theorem spectrum_den: Cabinet.den (spectrum A) = groupOrder E:=by
  classical
  obtain ⟨j,s,h⟩:=(spectC A).ok
  have e:=fitC A (s:=s) h
  have q:=(Cabinet.rackC (spectrum A)).sound (s:=fun i=>letI:=(s i).2;letI:=Fintype.ofFinite (s i).1.1.2;
    ⟨⟨⟨⟨⟨(),Job.nf (s i).1.1.1.2⟩,(s i).1.1.2⟩,Board (s i).1.1.1.2⟩,(s i).2⟩,Keys.spec (s i).1.2⟩)
    ⟨e,rep_read _ _ _ _ _ _ _ ((spectC A).sound (s:=s) h)⟩
  refine ((show Rep j (Cabinet.den (spectrum A)) (fun i=>letI:=(s i).2;letI:=Fintype.ofFinite (s i).1.1.2;
    (Keys.spec (s i).1.2).den) from rep_read _ _ _ _ _ _ _ q).eq_iff (rep_hcard e.2)).mpr (.of_forall fun i=>?_)
  letI:=(s i).2
  letI:=Fintype.ofFinite (s i).1.1.2
  rw [Keys.spec_den,Nat.card_eq_fintype_card,Keys.board_card]
end
variable {z: Archive} (T: Torch z)
def consoleTorch:Console z.E z.main.L:=by
  refine (Pin21.im (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad start (job z.E)) z.Spect) (Rest z)) T.keys) _).pick ?_
  rintro ⟨⟨⟨⟨_,j⟩,I⟩,L⟩,a⟩
  exact repeatLeft a I
private lemma boothTiny (E:EC.Env):Camp.main.G.Tiny (hlog (groupOrder E)/(Camp.main.n:Hy ℝ)):=by
  let s:=QS 510000000
  have l:Camp.main.G ≤ s:=by
    apply Scale.of_le.mpr
    exact Scale.Mod.of_between (QS_cmp 510000000).2 (Slack_positive _).le
      ((Slack_growth 600000000).2.2.1.trans_eq Slack_zero)
  have j:s.Mod (Q 200):=Scale.of_le.mp (QS_strictMono.monotone (by decide:200≤510000000))
  have m:s.Mod (hlog (groupOrder E)):=by
    rw [groupOrder_log,log_master]
    exact (s.mod_std _).mul ((B35.twoMod s).mul ((j.pow 8).mul (Grow.weaken (primeLog_size E).2)))
  have t:s.Tiny (Q 1000000000)⁻¹:=B35.bigInv
    (fun r=>Q_gap (by decide:510000000<1000000000) (Grow.change r (QS_cmp _).1))
  rw [div_eq_mul_inv,mul_comm]
  exact (t.mul_mod m).mono l
abbrev booth: Cabinet :=
  z.mwBooth (Freeze.Sensor z.E) (spectrum (consoleTorch T))
    (boothTiny z.E)
    (by rw [spectrum_den];exact boothTiny z.E)
set_option synthInstance.maxSize 2048 in
theorem booth_matrix (u: Wave z.E) :
    (booth T).mat u = z.k.ditto _ (T.keys.mat u):=by
  refine (spectrum_matrix (consoleTorch T) u).trans ?_
  unfold consoleTorch
  refine (Pin21.ask (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad start (job z.E)) z.Spect)
    (Rest z)) T.keys) u) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,j⟩,I⟩,L⟩,a⟩,u⟩
  exact mat_repeatLeft a I u
set_option synthInstance.maxSize 2048 in
theorem booth_vertical (u: Wave z.E) :
    (booth T).mat u = T.vertical (iconst _ u):=by
  rw [booth_matrix]
  refine (Pin21.ask (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad (Pin21.ad start (job z.E)) z.Spect)
    (Rest z)) T.keys) u) _).use ?_
  intro t;rfl
end OAI.NumberTheory.RankCircuits.MW.Breeze
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Metric
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g: Scale} {A: Arena g}
namespace Pt
variable {I: NSA.Obj.{3}} {v: I → A.Obj} {x y: ∀ i,(v i).Pt} {t: I → g.R}
set_option synthInstance.maxSize 2048 in
theorem penalty_d (hx: Richly x) (hy: Richly y) :
    Penalty (fun i => (x i).d (y i)):=by
  unfold d
  apply Penalty.sqrt
  · intro i; rw [← d_sq_pair]; exact sq_nonneg _
  · have h:=(twoway_d_sq hx hy).penalty
    simp only [d_sq_pair] at h
    exact h
set_option synthInstance.maxSize 2048 in
theorem penalty_norm (hx: Richly x):Penalty (fun i => (x i).norm):=by
  have:=petit_ambient hx
  have s:=Penalty.sqrt (fun i=>sq_nonneg _) (twoway_norm_sq hx).penalty
  refine s.congr fun i=>?_
  apply (sq_eq_sq₀ (Scale.R.sqrt_props _).1 (norm_nonneg _)).mp
  rw [(Scale.R.sqrt_props _).2,max_eq_left (sq_nonneg _)]
set_option synthInstance.maxSize 2048 in
theorem penalty_tail (hx: Richly x) (hy: Richly y) (ht: Petit t) :
    Penalty (fun i=>(x i).tail (y i) (t i)):=by
  exact penalty_d (A.rich_sup (rich_shift hx ht) hy) hy
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.EC.Coefficient
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace World
lemma exists_count (w: World) (m: ℕ) : ∃ n: ℕ,m < n ∧ w.v (n:ℂ) = (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w) n:=by
  cases w with
  | inf g=>exact ⟨_,m.lt_succ_self,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_nat g _⟩
  | @fin p e =>
    obtain ⟨q,l,qpr⟩ := Nat.exists_infinite_primes (max (m+1) (p.val+1))
    exact ⟨q,by omega,(v_nat_unit ..).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))⟩
lemma cauchy (w: World) {ι: Type*} (s: Finset ι) (p: ι → ℕ) (c: ι → ℂ)
    (inj: Set.InjOn p s) (x: ℂ) {A: ℝ}
    (h: ∀ z,w.v z = w.v x → w.v (∑ i ∈ s,c i * z^p i) ≤ A)
    {i} (hi: i ∈ s) :
    w.v (c i * x^p i) ≤ A:=by
  obtain ⟨n,l,r⟩ := w.exists_count (s.sup p)
  have pos: 0 < n:=by omega
  have sm {j} (hj: j ∈ s):p j < n:=lt_of_le_of_lt (Finset.le_sup (f:=p) hj) l
  obtain ⟨ζ,hζ⟩ : ∃ ζ: ℂ,IsPrimitiveRoot ζ n := ⟨_,Complex.isPrimitiveRoot_exp _ pos.ne'⟩
  have vζ:=w.v_of_pow pos hζ.pow_eq_one
  let F (k: ℕ) := ∑ j ∈ s,c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum: ∑ k ∈ Finset.range n,F k = c i * x ^ p i * n:=by
    have nz:ζ^p i≠0:=pow_ne_zero _ (hζ.ne_zero pos.ne')
    unfold F
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u: ζ ^ p j / ζ ^ p i ≠ 1:=mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u,div_pow,pow_right_comm ζ _ n,pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b (k: ℕ):w.v (F k) ≤ A:=by
    have a: F k = (∑ j ∈ s,c j * (x*ζ^k)^p j) / (ζ ^ p i)^k:=by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ ↦ by rw [div_pow,mul_pow,pow_right_comm ζ k]; ring)
    rw [a,map_div₀,map_pow,map_pow,vζ,one_pow,one_pow,div_one]
    exact h _ (by simp [vζ])
  have ub:=w.v_sum (Finset.range n) F ((w.v.nonneg _).trans (b 0)) (fun k _ ↦ b k)
  rw [sum,map_mul,r,Finset.card_range,mul_comm] at ub
  have a:0<OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w n:=by
    rw [←r]
    exact w.v.pos (by exact_mod_cast pos.ne')
  exact le_of_mul_le_mul_left ub a
end World
namespace Geo
variable (E: Geo) (w: World) {d: ℕ}
lemma v_two: 1 ≤ w.v 2 * E.slack w:=by
  cases w with
  | inf g=>
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_num]
    norm_num
    linarith [le_max_left (2:ℝ) (E.Cgeo:ℝ)]
  | @fin p e =>
    by_cases ne: p.val ≠ 2
    · have h: (World.fin e).v 2 = 1:=by
        exact_mod_cast (World.v_nat_unit e 2).mpr
          (mt (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp ne)
      rw [h,one_mul];exact E.one_le_slack _
    · have np:=not_not.mp ne
      have bad: ¬ E.Good p:=fun h ↦ by have:=h.1; omega
      have v: (World.fin e).v 2 = (2:ℝ)⁻¹:=by simpa [np] using OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_p e
      rw [E.slack_fin,ite_eq_right bad]
      rw [v];linarith [le_max_left (2:ℝ) (E.Cgeo:ℝ)]
private lemma sumV {x y:ℂ} {A:ℝ} (h:w.v x≤A) (k:w.v y≤A):
    w.v (x+y)≤E.slack w*A:=
  (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_add w x y).trans
    (mul_le_mul (E.slack_basic w).2 (max_le h k) ((w.v.nonneg _).trans (le_max_left ..))
      (zero_le_one.trans (E.one_le_slack _)))
private lemma subV {x y:ℂ} {A:ℝ} (h:w.v x≤A) (k:w.v y≤A):
    w.v (x-y)≤E.slack w*A:=by
  rw [sub_eq_add_neg]
  exact E.sumV w h (by rw [w.v.map_neg];exact k)
section
lemma y_big {P} (h: E.slack w ^ 4 < w.v (E.T.x P)):1 ≤ w.v (E.T.y P):=by
  have hs:=E.one_le_slack w
  have l:1<w.v (E.T.x P):=(one_le_pow₀ hs).trans_lt h
  have np:P≠0:=by rintro rfl;rw [Theta.x_zero,map_zero] at l;exact not_lt_of_ge zero_le_one l
  have e: E.T.x P ^ 3 = E.T.y P ^ 2 - E.b - E.a * E.T.x P:=by
    rw [show _ = _ from E.on np]; ring
  by_contra! k
  have sp:=zero_le_one.trans hs
  have xp:=zero_lt_one.trans l
  have sx:E.slack w<w.v (E.T.x P):=(le_self_pow₀ hs (by decide:4≠0)).trans_lt h
  have m:w.v (E.T.y P^2)≤E.slack w:=by
    rw [map_pow]
    exact (pow_le_one₀ (w.v.nonneg _) k.le).trans hs
  have u:=(E.subV w m (E.v_coeff w).2).trans (mul_le_mul_of_nonneg_left sx.le sp)
  have v:w.v ((E.a:ℂ)*E.T.x P)≤E.slack w*w.v (E.T.x P):=by
    rw [map_mul];exact mul_le_mul_of_nonneg_right (E.v_coeff w).1 xp.le
  have z:=E.subV w u v
  rw [←e,map_pow,pow_succ,←mul_assoc] at z
  exact (mul_lt_mul_of_pos_right (show E.slack w*E.slack w<w.v (E.T.x P)^2 by
    rw [sq];exact mul_self_lt_mul_self sp sx) xp).not_ge z
end
variable (c: Weight d → ℂ)
def probeSum (P) := ∑ i,c i * E.T.mono i P
def partSet (d k: ℕ):Finset (Weight d) :=
  Finset.univ.filter (fun i ↦ ypow i = k)
def part (k: ℕ) (x: ℂ) := ∑ i ∈ partSet d k,c i * x ^ xpow i
lemma probe_decomp (P) :
    E.probeSum c P = part c 0 (E.T.x P) + part c 1 (E.T.x P) * E.T.y P:=by
  unfold probeSum part
  rw [Finset.sum_mul]
  simp only [partSet,Finset.sum_filter,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h: ypow i = 0 ∨ ypow i = 1:=by unfold ypow; omega
  rcases h with h|h <;> simp [Theta.mono,h,mul_assoc]
lemma part_bound (x: ℂ) (hx: E.slack w ^ 4 < w.v x) {A: ℝ}
    (h: ∀ P,E.T.x P = x → w.v (E.probeSum c P) ≤ A) (k: ℕ) (hk: k ≤ 1) :
    w.v (part c k x) ≤ E.slack w ^ 2 * A:=by
  obtain ⟨P,_,rfl⟩ := E.T.x_surj x
  have a:=E.probe_decomp c P
  have b:=E.probe_decomp c (-P)
  rw [Theta.x_neg,Theta.y_neg] at b
  have p:=h P rfl; have q:=h (-P) (by simp)
  have two {t:ℝ} (ht:0≤t) (l:w.v 2*t≤E.slack w*A):t≤E.slack w^2*A:=by
    calc
      t≤(w.v 2*E.slack w)*t:=le_mul_of_one_le_left ht (E.v_two w)
      _=E.slack w*(w.v 2*t):=by ring
      _≤E.slack w*(E.slack w*A):=mul_le_mul_of_nonneg_left l (zero_le_one.trans (E.one_le_slack w))
      _=_:=by ring
  interval_cases k
  · have e: 2 * part c 0 (E.T.x P) = E.probeSum c P + E.probeSum c (-P):=by rw [a,b]; ring
    apply two (w.v.nonneg _)
    rw [←map_mul,e];exact E.sumV w p q
  · have e: 2 * part c 1 (E.T.x P) * E.T.y P = E.probeSum c P - E.probeSum c (-P):=by
      rw [a,b]; ring
    apply two (w.v.nonneg _)
    rw [←map_mul]
    apply (le_mul_of_one_le_right (w.v.nonneg _) (E.y_big w hx)).trans
    rw [←map_mul,e];exact E.subV w p q
open Filter Topology
lemma cauchy_delta {A: ℝ}
    (h: ∀ P,P ≠ 0 → w.v (E.probeSum c P) * (E.delta w P)^d ≤ A)
    (i: Weight d):w.v (c i) ≤ E.slack w ^ 2 * (A * (E.slack w ^ 4)^d):=by
  let S:=E.slack w ^ 4
  have hs:=E.one_le_slack w
  have s1:1≤S:=one_le_pow₀ hs
  have sp:0<S:=zero_lt_one.trans_le s1
  apply ge_of_tendsto ((continuous_const.mul
    (continuous_const.mul (continuous_id'.pow d))).continuousWithinAt (s:=Set.Ioi S))
  filter_upwards [self_mem_nhdsWithin] with R hr
  change S < R at hr
  change _ ≤ E.slack w ^ 2 * (A * R^d)
  obtain ⟨x,l,u⟩ := w.exists_between sp hr
  have bound P (hp: w.v (E.T.x P) = w.v x):w.v (E.probeSum c P) ≤ A * R ^ d:=by
    have ne:P≠0:=by rintro rfl;rw [Theta.x_zero,map_zero] at hp;exact (sp.trans l).ne hp
    have low:1≤E.delta w P*R:=by
      have u':=(E.delta_x w ne).2
      rw [hp,max_eq_right (s1.trans l.le),mul_left_comm] at u'
      have sr:E.slack w≤R:=(le_self_pow₀ hs (by decide:4≠0)).trans hr.le
      have r:=sp.trans hr
      have a:1≤(E.delta w P*R)^2:=by
        rw [mul_pow,sq R]
        exact u'.trans (mul_le_mul_of_nonneg_left (mul_le_mul sr u.le (w.v.nonneg _) r.le) (sq_nonneg _))
      exact le_of_sq_le_sq (by rwa [one_pow]) (mul_nonneg (E.delta_nonneg ..) r.le)
    calc
      _ ≤ w.v (E.probeSum c P) * (E.delta w P * R)^d :=
        le_mul_of_one_le_right (w.v.nonneg _) (one_le_pow₀ low)
      _ ≤ _:=by
        rw [mul_pow,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (h P ne) (pow_nonneg (sp.trans hr).le _)
  calc
    _ ≤ w.v (c i * x ^ xpow i):=by
      rw [map_mul,map_pow]
      exact le_mul_of_one_le_right (w.v.nonneg _) (one_le_pow₀ (s1.trans l.le))
    _ ≤ _:=by
      refine w.cauchy (partSet d (ypow i)) (fun j ↦ xpow j) c ?_ x ?_ (by simp [partSet])
      · intro j hj k hk eq
        change xpow j = xpow k at eq
        simp only [Finset.mem_coe,partSet,Finset.mem_filter] at hj hk
        exact Subtype.ext (by
          rw [← weight_eq (mem_weights.mp j.property).2,←weight_eq (mem_weights.mp k.property).2,
            hj.2,hk.2,eq])
      · intro y hy
        exact E.part_bound w c y (hy.symm ▸ l)
          (fun P h ↦ bound P (by rw [h,hy])) _ (by unfold ypow; omega)
lemma coeff_bound {A: ℝ}
    (h: ∀ x,w.v (∑ i,c i * E.T.mon d i x) / E.weight w d 0 x ≤ A) (i: Weight d) :
    w.v (c i) ≤ E.slack w ^ (4*d+2) * A:=by
  rw [pow_add,pow_mul,show _ * E.slack w ^ 2 * A = E.slack w ^ 2 * (A*(E.slack w ^ 4)^d) by ring]
  apply E.cauchy_delta w
  intro P hp
  obtain ⟨x,rfl⟩ := pr_surjective P
  have a:=h x
  rw [E.T.sum_mon_of_ne c hp,map_mul,map_pow,metric,mul_pow,
    weight_zero,Int.cast_natCast,Real.exp_nat_mul] at a
  rw [mul_right_comm,mul_div_cancel_right₀ _ (by positivity)] at a
  rwa [mul_comm]
lemma mon_bound {i} (hi: i ∈ weights d) (x) :
    w.v (E.T.mon d i x) ≤ E.slack w ^ (2*d) * E.weight w d 0 x:=by
  let B:=E.slack w ^ 2 * Real.exp (E.logN w (pr x))
  have hs:=E.one_le_slack w
  have a:w.v (E.T.sigma x)≤B:=by
    rw [E.metric]
    exact mul_le_mul_of_nonneg_right ((E.delta_le w _).trans (le_self_pow₀ hs (by decide))) (Real.exp_pos _).le
  have b: w.v (E.T.X x) ≤ B^2:=by
    have h:=E.X_bounds w x
    dsimp only at h
    apply ((le_max_right _ _).trans h.2).trans
    unfold B
    rw [mul_pow,←pow_mul,← Real.exp_nat_mul]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by decide)) (Real.exp_pos _).le
  have c:w.v (E.T.Y x)≤B^3:=by
    apply (E.Y_bound w x).trans
    unfold B
    rw [mul_pow,←pow_mul,← Real.exp_nat_mul]
    norm_num
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide)) (Real.exp_pos _).le
  rw [weight_zero,Int.cast_natCast,Real.exp_nat_mul,pow_mul,←mul_pow,
    Theta.mon,map_mul,map_mul,map_pow,map_pow,map_pow]
  change _ ≤ B^d
  have hB:0≤B:=(w.v.nonneg _).trans a
  calc
    _ ≤ B^(d-i) * (B^2)^xpow i * (B^3)^ypow i:=by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (w.v.nonneg _) a _)
        (pow_le_pow_left₀ (w.v.nonneg _) b _) (pow_nonneg (w.v.nonneg _) _) (pow_nonneg hB _))
        (pow_le_pow_left₀ (w.v.nonneg _) c _) (pow_nonneg (w.v.nonneg _) _) (by positivity)
    _ = B^d:=by
      rw [mul_assoc,←pow_mul,←pow_mul,←pow_add,weight_eq (mem_weights.mp hi).2,
        ←pow_add,Nat.sub_add_cancel (mem_weights.mp hi).1]
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.DiskInterpolation
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter
namespace Theta.Regular
variable {T: Theta} {d z S} {f: Z → ℂ}
lemma congr_pr (hf: T.Regular d z S f) {x y} (hx: x ∈ S) (hy: y ∈ S) (h: pr x = pr y) :
    f x = mult (x-y) y ^ d * f y:=by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  apply mul_right_cancel₀ (e x hx).1
  rw [← (e x hx).2,hn.per.congr h,hb.per.congr h,(e y hy).2,zpow_add₀ (mult_ne _ _)]
  ring
lemma zero_iff (hf: T.Regular d z S f) {x y} (hx: x ∈ S) (hy: y ∈ S) (h: pr x = pr y) :
    f x = 0 ↔ f y = 0:=by rw [hf.congr_pr hx hy h,mul_eq_zero_iff_left (zpow_ne_zero _ (mult_ne _ _))]
lemma to_ell {s} (hf: T.Regular 0 0 (pr ⁻¹' s) f):T.Ell s (fun P ↦ f P.up) :=
  hf.congr fun x hx ↦ by
    simpa using hf.congr_pr hx (by simpa [pr_up] using hx)
      (pr_up (pr x)).symm
end Theta.Regular
namespace Geo
variable (E: Geo) (w: World) [Mist.Ultra w.v] (good: E.slack w = 1)
  {r: ℝ} (hr: 0 < r) (hr1: r ≤ 1)
  {L: Pt → ℂ} (hL: E.T.Ell {P | E.rho w P < r} L)
  (vL: ∀ P,E.rho w P < r → w.v (L P) = E.rho w P)
include good hr hr1 hL vL
lemma ell_mult {f} (hf: E.T.Ell (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)) f) (h0: f 0 = 0) :
    ∃ g,E.T.Ell (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)) g ∧ ∀ P,E.rho w P < r → f P = L P * g P:=by
  have z: (0:Z) ∈ pr ⁻¹' (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)):=by
    change E.rho w (pr 0) < r
    simpa using hr
  obtain ⟨N,hN,eN⟩ := hf.regular.divide_sigma z (by simpa using h0)
  have zl: L (pr 0) = 0:=w.v.eq_zero.mp ((vL _ z).trans (by simp))
  obtain ⟨B,hB,eB⟩ := hL.regular.divide_sigma z zl
  have m x (hx: E.rho w (pr x) < r) (p: 0 < E.rho w (pr x)) :
      w.v (B x) / E.weight w (0-1) 0 x = 1:=by
    have a:=vL _ hx
    rw [eB _ hx,map_mul,metric] at a
    rw [weight_zero,Int.cast_sub,Int.cast_zero,Int.cast_one,zero_sub,neg_one_mul]
    have e:E.delta w (pr x)=E.rho w (pr x):=by
      have t:=E.delta_compare w (pr x)
      rw [good,one_mul,one_mul] at t
      exact le_antisymm t.1 t.2
    rw [e] at a
    rw [Real.exp_neg,div_inv_eq_mul]
    apply mul_left_cancel₀ p.ne'
    rw [mul_one]
    convert a using 1 <;> ring
  have n0: B 0 ≠ 0:=by
    intro eq
    have:=E.rim_neBot w hr hr1
    have mn: ∀ᶠ x in E.rim w r,w.v (B x) / E.weight w (0-1) 0 x ≤ 1:=by
      filter_upwards [E.rim_lt w r,E.rim_gt w hr] with x hx p
      exact (m x hx p).le
    obtain ⟨x,hx,p⟩ := ((E.rim_lt w r).and (E.rim_gt w hr)).exists
    have s:=E.schwarz w good hr hr1 hB eq mn hx
    rw [m x hx p,one_mul] at s
    exact (div_lt_one hr |>.mpr hx).not_ge s
  have nb x (hx: x ∈ pr ⁻¹' (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r))):B x ≠ 0:=by
    by_cases h: pr x = 0
    · exact (hB.zero_iff hx z (by simpa)).not.mpr n0
    intro zero
    have t:=m x hx (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_pos E.toModel w h)
    rw [zero,map_zero,zero_div] at t
    exact zero_ne_one t
  have ratio: E.T.Regular 0 0 (pr ⁻¹' (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r))) (fun x ↦ N x / B x):=by simpa using hN.div hB nb
  refine ⟨_,ratio.to_ell,fun P hp ↦ ?_⟩
  have u: P.up ∈ pr ⁻¹' (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)):=by simpa [pr_up,Set.mem_preimage]
  have n:=eN _ u
  have b:=eB _ u
  rw [pr_up] at n b
  rw [n,b,mul_assoc,mul_div_cancel₀ _ (nb _ u)]
lemma ell_step {f} (hf: E.T.Ell (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)) f) {A: ℝ} (b: ∀ P,E.rho w P < r → w.v (f P) ≤ A) :
    ∃ g,E.T.Ell (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)) g ∧ (∀ P,E.rho w P < r → w.v (g P) ≤ A / r) ∧
      ∀ P,E.rho w P < r → f P = f 0 + L P * g P:=by
  obtain ⟨g,hg,e⟩ := E.ell_mult w good hr hr1 hL vL (hf.sub (E.T.ell_const (f 0))) (sub_self _)
  refine ⟨g,hg,fun P hp ↦ ?_,fun P hp ↦ sub_eq_iff_eq_add'.mp (e P hp)⟩
  obtain ⟨x,rfl⟩ := pr_surjective P
  have:=E.rim_neBot w hr hr1
  obtain ⟨y,h,hy,p⟩ := ((E.rim_regular w good hg.regular hp).and
    ((E.rim_lt w r).and (E.rim_gt w hr))).exists
  have c:=E.ell_lipschitz w good hr hr1 hf b hy (Q:=0) (by simpa)
  rw [e _ hy,map_mul,vL _ hy,sub_zero] at c
  simp only [weight_zero,Int.cast_zero,zero_mul,Real.exp_zero,div_one] at h
  refine h.trans ((mul_le_mul_iff_right₀ p).mp ?_)
  convert c using 1
  ring
lemma ell_interp {f} (hf: E.T.Ell (Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)) f) {A: ℝ} (b: ∀ P,E.rho w P < r → w.v (f P) ≤ A)
    (n: ℕ) :
    ∃ c: ℕ → ℂ,(∀ i < n,w.v (c i) ≤ A / r ^ i) ∧
      ∀ P,E.rho w P < r →
        w.v (f P - ∑ i ∈ Finset.range n,c i * L P ^ i) ≤ A * (E.rho w P / r) ^ n:=by
  induction n generalizing f A with
  | zero => exact ⟨0,by simp,by simpa⟩
  | succ n ih =>
    obtain ⟨g,hg,bg,e⟩ := E.ell_step w good hr hr1 hL vL hf b
    obtain ⟨c,bc,h⟩ := ih hg bg
    let c' : ℕ → ℂ
      | 0 => f 0
      | i+1 => c i
    refine ⟨c',?_,fun P hp ↦ ?_⟩
    · rintro (_|i) hi
      · simpa [c'] using b 0 (by simpa)
      · simp only [c',pow_succ]
        (first | nlinarith [bc i (by omega)] | (field_simp; nlinarith [bc i (by omega)]) | grind)
    have u: (∑ i ∈ Finset.range (n+1),c' i * L P ^ i) =
        f 0 + L P * ∑ i ∈ Finset.range n,c i * L P ^ i:=by
      rw [Finset.sum_range_succ',Finset.mul_sum,add_comm]
      congr 1
      · simp [c']
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [c',pow_succ]
        ring
    rw [u,e P hp,add_sub_add_left_eq_sub,←mul_sub,map_mul,vL _ hp,pow_succ]
    refine (mul_le_mul_of_nonneg_left (h P hp) (E.rho_nonneg w P)).trans_eq ?_
    ring
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.HaloDisk
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open fwdDiff
variable {n: ℕ}
lemma Theta.halo_ell (T: Theta) (x: Grid n) (b: Pt) :
    T.Ell {y | n • y + b ≠ 0} (T.halo x b):=by
  obtain ⟨b,rfl⟩ := pr_surjective b
  refine Theta.ell_of_sections (T.ray_sec x.up_mem b)
    (((T.sec_psi b).pull_nat n).adjust (by simp) rfl) ?_
  intro y h
  have ne: T.psi b (n • y) ≠ 0:=by simpa using h
  exact ⟨ne,(div_eq_iff ne).mp (T.halo_ray x.pr_up b y).symm⟩
lemma Model.rho_zsmul_le (E: Model) (w: World) [Mist.Ultra w.v]
    (n: ℤ) (P):E.rho w (n • P) ≤ E.rho w P:=by
  rcases n with n | n
  · exact E.rho_nsmul_le ..
  · rw [negSucc_zsmul,(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_neg E)]; exact E.rho_nsmul_le ..
namespace Geo
variable (E: Geo) (w: World)
lemma halo_v (x: Grid n) (b y: Pt) :
    w.v (E.T.halo x b y) =
      (E.delta w (x.val + (n • y + b)) / E.delta w (x.val + b)) /
      (E.delta w (n • y + b) / E.delta w b):=by
  have a:=map_add ((E.quad w).diff x.val) (n • y) b
  have e: (E.quad w).diff x.val (n • y) = 0:=by
    rw [map_nsmul,Quadratic.symm,←map_nsmul,x.val_killed,map_zero]
  rw [e,zero_add,Quadratic.diff_apply,Quadratic.diff_apply] at a
  unfold Theta.halo Theta.beam
  rw [map_div₀,map_div₀,map_div₀,v_psi,v_psi,metric,metric,map_add,map_nsmul,
    x.pr_up,pr_up,pr_up]
  rw [mul_div_mul_comm,mul_div_mul_comm (E.delta w (n • y + b)),
    mul_div_mul_comm,← Real.exp_sub,← Real.exp_sub,← Real.exp_sub]
  convert mul_one _ using 2
  rw [Real.exp_eq_one_iff]
  linarith only [a]
variable [Mist.Ultra w.v] (good: E.slack w = 1)
include good
private lemma unitTranslate {x y:Pt} (hx:E.rho w x=1) (hy:E.rho w y<1) (n:ℕ):
    E.rho w (n • y+x)=1:=by
  have t:=(E.rho_nsmul_le w n y).trans_lt hy
  have a:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_add_rules E.toModel w (n • y) x).2.2
  rw [hx,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_ultra,one_mul] at a
  exact (E.rho_le_one w _).antisymm (le_of_not_gt fun j=> (max_lt t j).not_ge a)
lemma halo_v_disk (x:Grid n) {b y} (hb:E.rho w b=1)
    (hx: E.rho w (x.val + b) = 1) (hy: E.rho w y < 1) :
    w.v (E.T.halo x b y) = 1:=by
  rw [halo_v,add_left_comm _ (n • y)]
  have eq (P):E.delta w P=E.rho w P:=by
    have t:=E.delta_compare w P
    rw [good,one_mul,one_mul] at t
    exact le_antisymm t.1 t.2
  simp only [eq,E.unitTranslate w good hx hy n,E.unitTranslate w good hb hy n,hb,hx,div_one]
lemma ell_difference {y} (hy: E.rho w y < 1) (d: ℕ) (i: ℤ) {f: Pt → ℂ} {B: ℝ}
    (h: E.T.Ell {z | E.rho w z < 1} f)
    (b: ∀ z,E.rho w z < 1 → w.v (f z) ≤ B) :
    w.v ((fwdDiff (1:ℤ))^[d] (fun j ↦ f (j • y)) i) ≤ B * E.rho w y ^ d:=by
  induction d generalizing f B with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,mul_one]
    exact b _ ((E.rho_zsmul_le ..).trans_lt hy)
  | succ d ih =>
    have add z (hz:E.rho w z<1):E.rho w (z+y)<1:=
      (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E.toModel w z y).trans_lt (max_lt hz hy)
    let g z:=f (z+y) - f z
    rw [Function.iterate_succ_apply,
      show fwdDiff (1:ℤ) (fun j: ℤ ↦ f (j • y)) = fun j ↦ g (j • y) by
        ext; rw [fwdDiff,add_smul,one_smul],
      pow_succ',←mul_assoc]
    refine ih ((h.translate y add).sub h) ?_
    intro z hz
    simpa using E.ell_lipschitz w good zero_lt_one le_rfl h b (add z hz) hz
lemma halo_difference (x: Grid n) {b y} (hb: E.rho w b = 1)
    (hx: E.rho w (x.val + b) = 1) (hy: E.rho w y < 1) (d: ℕ) (i: ℤ) :
    w.v ((fwdDiff (1:ℤ))^[d] (fun j ↦ E.T.halo x b (j • y)) i) ≤ E.rho w y ^ d:=by
  rw [← one_mul (_ ^ d)]
  refine E.ell_difference w good hy d i ((E.T.halo_ell x b).restrict ?_)
    (fun z hz ↦ (E.halo_v_disk w good x hb hx hz).le)
  intro z hz
  change E.rho w z < 1 at hz
  change n • z + b ≠ 0
  have e:=E.unitTranslate w good hb hz n
  intro a;rw [a] at e;simpa using e
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.Inertia
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Aut
variable {p: Nat.Primes} {S: Subfield ℂ}
  {e: ℂ ≃+* Cp p} {g: G} {n: ℕ}
namespace Aut
def Inertia (S: Subfield ℂ) (e: ℂ ≃+* Cp p) (g: G):Prop :=
  ∀ x ∈ S,(World.fin e).v x ≤ 1 → (World.fin e).v (g x - x) < 1
lemma unramified [NumberField S]
    (h: ∀ (e: ℂ ≃+* Cp p) g,Inertia S e g → g ∈ fixes S) :
    UnramifiedAt S p:=by
  have: Countable S:=Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  intro V σ a
  obtain ⟨e,he⟩ := extend_pair_Cp S.subtype V
  obtain ⟨g,hg⟩ := extend_pair S.subtype (S.subtype.comp σ.toRingHom)
  have f:=h e g (by
    intro x hx
    change ‖e (S.subtype ⟨x,hx⟩)‖ ≤ 1 → ‖e (g (S.subtype ⟨x,hx⟩) - S.subtype ⟨x,hx⟩)‖ < 1
    rw [map_sub,he,hg,RingHom.comp_apply,he]
    exact a _)
  exact AlgEquiv.ext fun x => Subtype.ext ((hg x).symm.trans (f _ x.property))
private lemma closeSum (e:ℂ ≃+* Cp p) (x y:ℂ):
    (World.fin e).v (x+y) ≤ max ((World.fin e).v x) ((World.fin e).v y):=by
  simpa using OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_add (World.fin e) x y
lemma unity_close (hn:(World.fin e).v (n:ℂ)=1) {z:ℂ} (hz:z^n=1) (hc:(World.fin e).v (z-1)<1):
    z = 1:=by
  have h (k: ℕ):(World.v (World.fin e)) ((∑ i ∈ Finset.range k,z ^ i) - k) < 1:=by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ]
      rw [show ∀ S: ℂ,z * S + 1 - (k.succ:ℂ) = (S-k) * z + k*(z-1) by
        intro S; push_cast; ring]
      have np:0<n:=Nat.pos_of_ne_zero (by intro u;subst n;simp at hn)
      have u:=(World.fin e).v_of_pow np hz
      have v:(World.fin e).v (k:ℂ)≤1:=by
        rw [World.v_nat_fin]
        exact IsUltrametricDist.norm_natCast_le_one _ _
      refine (closeSum e _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul,u,mul_one];exact ih
      rw [map_mul]
      exact (mul_le_of_le_one_left ((World.fin e).v.nonneg _) v).trans_lt hc
  by_contra he
  simpa [geom_sum_eq he,hz,hn] using h n
lemma Inertia.radical (h: Inertia S e g) (hn: (World.v (World.fin e)) (n:ℂ) = 1)
    {x: ℂ} (xs: x ∈ S) (unit: (World.v (World.fin e)) x = 1)
    (hx: (g x / x) ^ n = 1):g x = x:=by
  have nz:x≠0:=by intro t;subst x;simp at unit
  rw [← div_eq_one_iff_eq nz]
  apply unity_close hn hx
  rw [div_sub_one nz]
  rw [map_div₀,unit,div_one];exact h x xs unit.le
lemma Inertia.radical_normalize (h: Inertia S e g) (hn: (World.v (World.fin e)) (n:ℂ) = 1)
    {x: ℂ} (xs: x ∈ S) (hx: (g x / x) ^ n = 1) (nz: x ≠ 0)
    {a: ℂ} (am: a ∈ S) (norm: (World.v (World.fin e)) a = (World.v (World.fin e)) x) (fixed: g a = a) :
    g x = x:=by
  have unit:(World.fin e).v (x/a)=1:=by
    rw [map_div₀,norm,div_self ((World.fin e).v.pos nz).ne']
  have an:a≠0:=by intro t;subst a;simp at unit
  have he: g (x/a) / (x/a) = g x / x:=by rw [map_div₀,fixed,div_div_div_cancel_right₀ an]
  rw [← div_eq_one_iff_eq nz,← he]
  exact (div_eq_one_iff_eq (div_ne_zero nz an)).mpr
    (h.radical hn (S.div_mem xs am) unit (by rwa [he]))
lemma Inertia.integral (h: Inertia S e g) {x: ℂ} (xs: x ∈ S) :
    (World.v (World.fin e)) (g x) ≤ 1 ↔ (World.v (World.fin e)) x ≤ 1:=by
  constructor
  · intro b
    by_contra! hx
    have c:=h _ (S.inv_mem xs) (by rw [map_inv₀];exact inv_le_one_of_one_le₀ hx.le)
    rw [map_inv₀] at c
    have: g x ≠ 0:=by
      rintro e'
      rw [(map_eq_zero g).mp e'] at hx
      rw [map_zero] at hx;exact not_lt_of_ge zero_le_one hx
    have u:=(closeSum e ((g x)⁻¹-x⁻¹) x⁻¹).trans_lt
      (max_lt c (by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx))
    rw [sub_add_cancel,map_inv₀] at u
    exact (one_le_inv₀ ((World.fin e).v.pos this)).mpr b |>.not_gt u
  · intro b
    simpa using (closeSum e (g x-x) x).trans (max_le (h _ xs b).le b)
end Aut
namespace Base
variable {E: Base}
lemma inertia_point (h: Inertia (E.field n) e g) (good: E.Good p)
    (hn: (World.v (World.fin e)) (n:ℂ) = 1) {P} (hp: P ∈ E.level n) :
    E.auto g P = P:=by
  rw [← sub_eq_zero]
  by_contra ne
  have u:=E.rho_grid_unit (World.fin e) hn (E.drift_grid g hp) ne
  have x:=E.in_field (.x _ hp)
  have y:=E.in_field (.y _ hp)
  have eq: E.rho (World.fin e) (E.auto g P) = 1 ↔ E.rho (World.fin e) P = 1:=by
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_eq_one,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_eq_one,E.auto_x,h.integral x]
    simp
  have r:E.rho (World.fin e) P=1:=by
    by_contra d
    have a:=(E.rho_le_one (World.fin e) P).lt_of_ne d
    have b:=(E.rho_le_one (World.fin e) (E.auto g P)).lt_of_ne (mt eq.mp d)
    have c:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_sub_rules E.toModel
      (World.fin e) (E.auto g P) P).1
    rw [u,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_fin_pin,one_mul] at c
    exact (max_lt b a).not_ge c
  have lo:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_lower E.toModel) (World.fin e) (eq.mpr r) r
  rw [good.unit,u,E.auto_x,E.auto_y] at lo
  obtain ⟨bx,by'⟩ := (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) (World.fin e) r
  rw [Real.sqrt_one,one_mul] at lo
  exact (max_lt (h _ x bx) (h _ y by')).not_ge lo
namespace Tune
variable {ι: Type} (T: Tune E ι) [NeZero n]
include T
lemma inertia_lead (h: Inertia (E.field n) e g) (good: E.Good p)
    (hn: (World.v (World.fin e)) (condN n:ℂ) = 1) {z} (hz: pr z ∈ E.level n)
    (hp: E.auto g (pr z) = pr z) :
    g (E.T.lead z) = E.T.lead z:=by
  rcases eq_or_ne (pr z) 0 with zero|ne
  · rw [E.T.lead_of_period zero]
    rcases sq_eq_one_iff.mp (eps_sq zero) with e|e <;> simp [e]
  have norm: (World.v (World.fin e)) (E.T.lead z) = E.rho (World.fin e) (pr z):=by
    rw [E.T.lead_of_ne ne,E.metric,E.logN_fin _ hz,Real.exp_zero,mul_one,E.delta_good _ good]
  have pow:=T.diagonal_pow hz hp
  have mem:=E.in_field (.lead _ hz)
  rcases (E.rho_le_one (World.fin e) (pr z)).eq_or_lt with eq|lt
  · exact h.radical hn mem (norm.trans eq) pow
  refine h.radical_normalize hn mem pow (E.T.lead_ne _) ?_
    ((E.v_param (World.fin e) lt).trans norm.symm) ?_
  · exact (E.field n).div_mem (E.in_field (.x _ hz)) (E.in_field (.y _ hz))
  · rw [Model.param,map_div₀,← E.auto_x,← E.auto_y,hp]
lemma inertia (h: Inertia (E.field n) e g)
    (hp: p ∉ E.bad) (cop: Nat.Coprime p.val n) :
    g ∈ E.Fix n:=by
  have good:=E.clean_good p hp
  have hn:=(World.v_nat_unit e n).mpr (p.prop.coprime_iff_not_dvd.mp cop)
  have two:=(World.v_nat_unit e 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) good.1))
  have hd: (World.fin e).v (condN n:ℂ) = 1:=by
    rw [condN,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,two,hn]; simp
  refine E.mem_Fix ?_ ?_ (fun _ => inertia_point h good hn)
    (fun _ hz => T.inertia_lead h good hd hz (inertia_point h good hn hz))
  · have unit: (World.fin e).v E.root ^ 2 = 1:=by
      rw [← map_pow,E.root_sq]
      exact (World.v_int_unit ..).mpr (E.clean_rad _ hp)
    have uroot: (World.fin e).v E.root = 1 :=
      (pow_left_inj₀ ((World.fin e).v.nonneg E.root) zero_le_one (by decide: 2 ≠ 0)).mp
        (by simpa only [one_pow] using unit)
    apply h.radical two (E.in_field .root) uroot
    rw [div_pow,← map_pow,E.root_sq,map_intCast,div_self]
    exact_mod_cast E.rad_ne
  · intro z hz
    apply h.radical hd (E.in_field (.unity _ hz)) (World.v_of_pow (World.fin e) (NeZero.pos _) hz)
    rw [div_pow,← map_pow,hz,map_one,div_one]
lemma unr [Finite ι] (hp: p ∉ E.bad) (cop: Nat.Coprime p.val n) :
    UnramifiedAt (E.field n) p :=
  have:=(T.arithmetic n).1
  unramified (fun _ _ h => T.inertia h hp cop)
end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.SeedHeight
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Steps Model
variable {r: ℕ} {S: Shoots r} {bad: Finset Nat.Primes}
namespace Shoots
def gen (S: Shoots r):Fin r ⊕ Bool → Z
  | .inl i => S.lift (step i)
  | .inr false => Z.mk 1 0
  | .inr true => Z.mk 0 1
lemma mem_lift (S: Shoots r) (x) :
    S.lift x ∈ AddSubgroup.closure (Set.range (fun i => S.lift (step i))):=by
  induction x using Steps.induction with
  | basis i => exact AddSubgroup.subset_closure (Set.mem_range_self i)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg _ hx => rw [map_neg]; exact neg_mem hx
lemma generates (S: Shoots r) :
    AddSubgroup.closure (Set.range S.gen) = S.point.range.comap pr:=by
  apply le_antisymm
  · rw [AddSubgroup.closure_le,Set.range_subset_iff]
    rintro (i|(_|_))
    · exact ⟨step i,rfl⟩
    · exact ⟨0,by simpa [gen] using (period 1 0).symm⟩
    · exact ⟨0,by simpa [gen] using (period 0 1).symm⟩
  · rintro z ⟨x,hx⟩
    obtain ⟨i,j,h⟩ := (pr_eq_zero_iff (z-S.lift x)).mp (by rw [map_sub,S.pr_lift,hx,sub_self])
    have k: Z.mk i j = i • S.gen (.inr false) + j • S.gen (.inr true):=by
      apply OAI_S2Pin.NumberTheory.RankCircuits.EC.Z.ext <;> simp [gen]
    rw [sub_eq_iff_eq_add.mp h,k]
    exact add_mem (add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _)
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _))
      (AddSubgroup.closure_mono (k:=Set.range S.gen) (Set.range_subset_iff.mpr fun l => ⟨.inl l,rfl⟩) (S.mem_lift x))
end Shoots
namespace Model.Primed
variable {E: Model} (H: E.Primed S bad)
include H
lemma bar_ok (z) (hz: pr z ∈ S.point.range):pr (bar z) = 0:=by
  obtain ⟨x,hx⟩ := hz
  have hp: pr (z-S.lift x) = 0:=by rw [map_sub,S.pr_lift,hx,sub_self]
  rw [← sub_add_cancel z (S.lift x),map_add,map_add,bar_period hp,hp,H.flat,zero_add]
lemma lead_lift (g: Aut.G) (x) :
    g (E.T.lead (S.lift x)) = E.T.lead (S.lift x):=by
  have aux y (hy: Key y) :
      g (E.T.lead (S.lift y)) = E.T.lead (S.lift y):=by
    rw [E.T.lead_of_ne (H.point_ne hy),H.fixed _ hy]
  refine E.lead_fixed ?_ ?_ ?_ (S.mem_lift x)
  · exact fun _ => H.rat _ g
  · exact fun _ => aux _ (.one _)
  · intro i j ne
    simpa using aux _ (.pair i j ne)
lemma all_fixed (g: Aut.G) (z) (hz: pr z ∈ S.point.range) :
    g (E.T.lead z) = E.T.lead z:=by
  obtain ⟨x,hx⟩ := hz
  have sq:=lead_sq_congr E.T (H.flat x) (w:=z) hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq.symm with he|he <;>
    simp [he,H.lead_lift]
lemma sigma_fixed (g: Aut.G) (x) :
    g (E.T.sigma (S.lift x)) = E.T.sigma (S.lift x):=by
  rcases eq_or_ne (pr (S.lift x)) 0 with h|h
  · rw [(E.T.sigma_eq_zero _).mpr h,map_zero]
  rw [← E.T.lead_of_ne h,H.lead_lift]
end Model.Primed
namespace Geo
structure Planted (E: Geo) (S: Shoots r) (bad: Finset Nat.Primes):Prop
    extends E.toModel.Primed S bad where
  good: ∀ p,p ∉ bad → E.Good p
namespace Planted
variable {E: Geo} (H: E.Planted S bad)
include H
lemma delta_fin (p) (e: ℂ ≃+* Cp p) (x) :
    E.delta (.fin e) (S.point x) = E.rho (.fin e) (S.point x):=by
  by_cases hp: p ∈ bad
  · exact E.delta_small _ (H.small p hp e x)
  exact E.delta_good e (H.good p hp) _
lemma log_fin (p) (e: ℂ ≃+* Cp p) (x) :
    E.logN (.fin e) (S.point x) = 0:=by
  have aux y (hy: Key y):E.logN (.fin e) (S.point y) = 0:=by
    have pos:=E.delta_pos (.fin e) (H.point_ne hy)
    have eq:=H.norm y hy p e
    rw [S.pr_lift] at pos
    rw [E.metric,S.pr_lift,← H.delta_fin] at eq
    apply Real.exp_injective
    rw [Real.exp_zero]
    apply mul_left_cancel₀ pos.ne'
    simpa only [mul_one] using eq
  exact ((E.quad _).comp S.point).vanishes
    (fun _ => aux _ (.one _)) (fun _ _ ne => aux _ (.pair _ _ ne)) x
lemma log_arch (g k: Aut.G) (x) :
    E.logN (.inf g) (S.point x) ≤ E.logN (.inf k) (S.point x):=by
  let C:=(E.slack (.inf g)) * E.slack (.inf k)
  have bd y: Real.exp (E.logN (.inf g) (S.point y) - E.logN (.inf k) (S.point y)) ≤ C:=by
    unfold C
    rcases eq_or_ne (S.point y) 0 with h|h
    · rw [h,logN_zero,logN_zero,sub_self,Real.exp_zero]
      have hg:=E.one_le_slack (.inf g)
      have hk:=E.one_le_slack (.inf k)
      simpa only [one_mul] using mul_le_mul hg hk zero_le_one (zero_le_one.trans hg)
    have eq: (World.inf g).v (E.T.sigma (S.lift y)) =
        (World.inf k).v (E.T.sigma (S.lift y)):=by
      rw [World.v_inf,World.v_inf,H.sigma_fixed,H.sigma_fixed]
    rw [E.metric,E.metric,S.pr_lift] at eq
    have dist: E.rho (.inf g) (S.point y) = E.rho (.inf k) (S.point y):=by
      rw [rho_inf,rho_inf,H.rat y g,H.rat y k]
    have dg:=E.delta_pos (.inf g) h
    have dkb:=(E.delta_compare (.inf k) (S.point y)).1
    rw [←dist] at dkb
    have rgb:=(E.delta_compare (.inf g) (S.point y)).2
    have dk: E.delta (.inf k) (S.point y) ≤
        (E.slack (.inf g) * E.slack (.inf k)) * E.delta (.inf g) (S.point y):=calc
      _ ≤ E.slack (.inf k) * E.rho (.inf g) (S.point y):=dkb
      _ ≤ E.slack (.inf k) * (E.slack (.inf g) * E.delta (.inf g) (S.point y)) :=
        mul_le_mul_of_nonneg_left rgb (zero_le_one.trans (E.one_le_slack (.inf k)))
      _ = _:=by ring
    rw [Real.exp_sub]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    apply le_of_mul_le_mul_left _ dg
    calc
      _ = E.delta (.inf k) (S.point y) * Real.exp (E.logN (.inf k) (S.point y)):=eq
      _ ≤ ((E.slack (.inf g)*E.slack (.inf k))*E.delta (.inf g) (S.point y)) *
          Real.exp (E.logN (.inf k) (S.point y)) :=
        mul_le_mul_of_nonneg_right dk (Real.exp_pos _).le
      _ = _:=by ring
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log C /
    (E.logN (.inf g) (S.point x) - E.logN (.inf k) (S.point x)))
  have sq: (n:ℝ) ≤ n^2:=by exact_mod_cast Nat.le_self_pow (by decide: 2 ≠ 0) n
  have b:=Real.log_le_log (Real.exp_pos _) (bd (n • x))
  rw [Real.log_exp,map_nsmul,logN_nsmul,logN_nsmul,← mul_sub] at b
  exact not_lt_of_ge b ((div_lt_iff₀ (sub_pos.mpr lt)).mp (hn.trans_le sq))
lemma northcott (C: ℝ) : {x | E.logN (.inf 1) (S.point x) ≤ C}.Finite:=by
  let s x:=E.T.sigma (S.lift x)
  let X x:=s x ^ 2 * E.T.x (S.point x)
  let Y x:=s x ^ 3 * E.T.y (S.point x)
  let f x:=(s x,X x,Y x)
  have zero x: s x = 0 ↔ S.point x = 0:=E.T.sigma_eq_zero _
  have inj: Function.Injective f:=by
    intro x y h
    simp only [f,X,Y,Prod.mk.injEq] at h
    obtain ⟨hs,hx,hy⟩ := h
    have eq: S.point x = 0 ↔ S.point y = 0:=by rw [← zero,← zero,hs]
    apply H.inj
    by_cases hz: s y = 0
    · rw [zero] at hz; rw [eq.mpr hz,hz]
    rw [hs] at hx hy
    exact E.curve.ext eq (mul_left_cancel₀ (pow_ne_zero _ hz) hx)
      (mul_left_cancel₀ (pow_ne_zero _ hz) hy)
  let B:=E.slack (.inf 1) ^ 5 * Real.exp (3 * max C 0)
  have fin:=finite_boundedRats B
  refine Set.Finite.of_finite_image ((fin.prod (fin.prod fin)).subset ?_) inj.injOn
  rintro _ ⟨x,h,rfl⟩
  change E.logN _ _ ≤ C at h
  have pad (p) (e: ℂ ≃+* Cp p) :
      (World.fin e).v (s x) ≤ 1 ∧ (World.fin e).v (X x) ≤ 1 ∧ (World.fin e).v (Y x) ≤ 1:=by
    unfold X Y
    rcases eq_or_ne (S.point x) 0 with hz|ne
    · simp [(zero x).mpr hz]
    have v: (World.fin e).v (s x) = E.rho (.fin e) (S.point x):=by
      unfold s
      rw [E.metric,S.pr_lift,H.delta_fin,H.log_fin,Real.exp_zero,mul_one]
    refine ⟨?_,?_,?_⟩
    · rw [v]
      exact E.rho_le_one (.fin e) _
    · rw [map_mul,map_pow,v]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)).trans_eq
        (E.rho_x (.fin e) ne)
    · rw [map_mul,map_pow,v]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (pow_nonneg (E.rho_nonneg (.fin e) _) _)).trans_eq (E.rho_y (.fin e) ne)
  have arch :
      (World.inf 1).v (s x) ≤ B ∧ (World.inf 1).v (X x) ≤ B ∧ (World.inf 1).v (Y x) ≤ B:=by
    unfold X Y s B
    have eq:=E.metric (.inf 1) (S.lift x)
    rw [S.pr_lift] at eq
    let A:=max C 0
    let D:=E.delta (.inf 1) (S.point x)
    let Q:=E.logN (.inf 1) (S.point x)
    let L:=E.slack (.inf 1)
    have hA: 0 ≤ A:=le_max_right _ _
    have hQ: Q ≤ A:=h.trans (le_max_left _ _)
    have hL: 1 ≤ L:=E.one_le_slack (.inf 1)
    have hL0: 0 ≤ L:=zero_le_one.trans hL
    have hLp: L ≤ L^5:=by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide: 1 ≤ (5:ℕ))
    have exp1: Real.exp Q ≤ Real.exp (3*A):=Real.exp_le_exp.mpr (by linarith)
    have exp2: Real.exp (2*Q) ≤ Real.exp (3*A):=Real.exp_le_exp.mpr (by linarith)
    have exp3: Real.exp (3*Q) ≤ Real.exp (3*A):=Real.exp_le_exp.mpr (by linarith)
    have he2: Real.exp (2*Q) = Real.exp Q ^ 2:=by rw [two_mul,Real.exp_add,pow_two]
    have he3: Real.exp (3*Q) = Real.exp Q ^ 3:=by
      rw [show 3*Q = Q+Q+Q by ring,Real.exp_add,Real.exp_add]
      ring
    refine ⟨?_,?_,?_⟩
    · rw [eq]
      calc
        _ ≤ L * Real.exp Q:=mul_le_mul_of_nonneg_right (E.delta_le (.inf 1) _) (Real.exp_pos _).le
        _ ≤ L^5*Real.exp (3*A) :=
          mul_le_mul hLp exp1 (Real.exp_pos _).le (pow_nonneg hL0 _)
    · rw [map_mul,map_pow,eq]
      calc
        _ = (D^2 * (World.inf 1).v (E.T.x (S.point x))) * Real.exp (2*Q):=by rw [he2]; ring
        _ ≤ L * Real.exp (2*Q) :=
          mul_le_mul_of_nonneg_right (E.delta_xy (.inf 1) (S.point x)).1 (Real.exp_pos _).le
        _ ≤ L^5*Real.exp (3*A) :=
          mul_le_mul hLp exp2 (Real.exp_pos _).le (pow_nonneg hL0 _)
    · rw [map_mul,map_pow,eq]
      calc
        _ = (D^3 * (World.inf 1).v (E.T.y (S.point x))) * Real.exp (3*Q):=by rw [he3]; ring
        _ ≤ L^5 * Real.exp (3*Q) :=
          mul_le_mul_of_nonneg_right (E.delta_xy (.inf 1) (S.point x)).2 (Real.exp_pos _).le
        _ ≤ L^5*Real.exp (3*A):=mul_le_mul_of_nonneg_left exp3 (pow_nonneg hL0 _)
  refine ⟨⟨fun g => H.sigma_fixed g x,fun p e => (pad p e).1,arch.1⟩,
    ⟨?_,fun p e => (pad p e).2.1,arch.2.1⟩,⟨?_,fun p e => (pad p e).2.2,arch.2.2⟩⟩
  · intro g
    change g (X x) = X x
    unfold X s
    rw [map_mul,map_pow,H.sigma_fixed,← E.auto_x,H.rat x g]
  · intro g
    change g (Y x) = Y x
    unfold Y s
    rw [map_mul,map_pow,H.sigma_fixed,← E.auto_y,H.rat x g]
lemma vector :
    ∃ v: Pt →+ EuclideanSpace ℝ (Fin r),∃ C: ℝ,
      (∀ g x,E.logN (.inf g) (S.point x) = ‖v (S.point x)‖ ^ 2) ∧
      ∀ t,∃ x,dist (v (S.point x)) t ≤ C:=by
  obtain ⟨v,C,hv,hC⟩ := ((E.quad (.inf 1)).comp S.point).euclidean H.northcott H.inj
  exact ⟨v,C,fun g x => ((H.log_arch g 1 x).antisymm (H.log_arch 1 g x)).trans (hv x),hC⟩
end Planted
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
end
