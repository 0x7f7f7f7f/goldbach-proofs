import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.SupportTests

/- Tensoring the P751 signature with each coefficient space. Products and tuples. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open FiniteModel (copy)

def amp (b : Z) (f : M) : M := hyMap₂ (fun c g => copy c g) b f

theorem amp_mul (b : Z) (f g : M) : amp b (f*g) = amp b f * amp b g := by
  obtain ⟨j,u,v,w,rfl,rfl,rfl⟩ := hy_triple_germ b f g
  simp only [amp,gmul,hyMap₂_germ,germ_eq]
  exact Eventually.of_forall fun _ => FiniteModel.copy_mul ..

theorem amp_add (b : Z) (f g : M) : amp b (f+g) = amp b f + amp b g := by
  obtain ⟨j,u,v,w,rfl,rfl,rfl⟩ := hy_triple_germ b f g
  simp only [amp,gadd,hyMap₂_germ,germ_eq]
  exact Eventually.of_forall fun _ => map_add _ _ _

theorem amp_zero (b : Z) : amp b 0 = 0 := by
  obtain ⟨j,u,rfl⟩ := hy_single_germ b
  change amp _ (std 0) = std 0
  rw [amp,← germ_const j,hyMap₂_germ,germ_eq]
  exact Eventually.of_forall fun _ => map_zero _

theorem amp_bound (b a : Z) : fin (amp b (P a)) ∧ rk (amp b (P a)) ≤ dim a * dim b := by
  obtain ⟨j,u,v,rfl,rfl⟩ := hy_pair_germ b a
  simp only [fin,amp,P,rk,dim,hyMap_germ,hyMap₂_germ,hyPred_iff,gmul,gle]
  exact ⟨Eventually.of_forall fun _ => (FiniteModel.copy_size ..).1,
    Eventually.of_forall fun _ => (FiniteModel.copy_size ..).2⟩

theorem coded_amp {I : Obj.{0}} (b : Z) {f : I → M} (h : Coded f) :
    Coded (fun i => amp b (f i)) :=
  (Coded.const I b).map₂ h (fun c g => copy c g)

open GermKit in
theorem amp_total {I : Obj.{0}} (b : Z) (x : I → M) (hx : Coded x) :
    amp b (total I x) = total I (fun i => amp b (x i)) := by
    obtain ⟨t,ht⟩ := get_rep hx
    obtain ⟨j,v,u,rfl,hb⟩ := pair_surj t (germEquiv P751.Std.Flat b)
    have h : b = germ j u := ((germEquiv P751.Std.Flat).symm_apply_eq.mpr hb).symm
    let p := Reidx.grow (Stage.le_joint_left j (support I.token))
    obtain ⟨c,hc⟩ := support_le (d:=I.token) (j:=p.stage) (Stage.le_joint_right ..)
    let a := joinT (fun d y => copy d y) (G.map (fun e _ => e) (g j u)) (g j v)
    have ha (i : I) : get a i = amp b (x i) := by
      unfold a
      rw [← ht i,P751.get,ev_join,ev_const,amp,hyMap₂,← hb,P751.get,Equiv.apply_symm_apply]
    rw [total_get ha,total_get ht,h,show germ j u = germ p.stage (fun k => u (p k))
      from congrArg (germEquiv P751.Std.Flat).symm (g_reidx p _).symm]
    unfold a joinT amp
    rw [← g_reidx p u,← g_reidx p v,G.map_g,G.map₂_g,sumT_at hc.symm,sumT_at hc.symm,
      hyMap₂_germ,germ_eq]
    refine Eventually.of_forall fun i => ?_
    by_cases hf : Finite (c i)
    · let _ := Fintype.ofFinite (c i)
      simp only [addRow_eq,map_sum]
    · simp [addRow,hf]

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

structure Factor (H : Scale) where
  z : Z
  mod : H.Mod (dim z)

namespace Factor
variable {H : Scale} (b : Factor H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

def wire (A : Wire H) : Wire H :=
  ⟨spaceOf (amp b.z (P A.z)),by
    obtain ⟨hf,le⟩ := amp_bound b.z A.z
    rw [spaceDim _ hf]
    exact mod_le (mod_mul A.mod b.mod) (rk_nonneg _) le⟩

theorem wire_size (A : Wire H) :
    dim (b.wire A).z ≤ dim A.z * dim b.z := by
  rw [wire,spaceDim _ (amp_bound ..).1]
  exact (amp_bound ..).2

theorem left (A : Wire H) :
    P (b.wire A).z * amp b.z (P A.z) = amp b.z (P A.z) :=
  spaceFix _ (amp_bound ..).1

theorem right (A : Wire H) :
    amp b.z (P A.z) * P (b.wire A).z = P (b.wire A).z :=
  fixSpace _ (amp_bound ..).1 (by rw [← amp_mul,idem])

theorem holds {A : Wire H} (U : Zone (b.wire A)) :
    amp b.z (P A.z) * P U.z = P U.z := by
  rw [← U.sub,← mul_assoc,b.right]

theorem unital {A : Wire H} (U : Zone (b.wire A)) :
    amp b.z 1 * P U.z = P U.z := by
  rw [← b.holds U,← mul_assoc,← amp_mul,one_mul]

theorem fixed {A : Wire H} (x : Pin s (b.wire A)) :
    obs s (amp b.z (P A.z)) * val x = val x := by
  rw [← pin_fix x,← mul_assoc,← map_mul,b.right]

theorem one_fixed {A : Wire H} (x : Pin s (b.wire A)) :
    obs s (amp b.z 1) * val x = val x := by
  rw [← b.fixed x,← mul_assoc,← map_mul,← amp_mul,one_mul]

def arrow (f : Hom A B) : Hom (b.wire A) (b.wire B) :=
  rect _ _ (amp b.z f.val)

theorem target (f : Hom A B) : P (b.wire B).z * amp b.z f.val = amp b.z f.val := by
  rw [← f.property.2,amp_mul,← mul_assoc,b.left]

theorem restrict (f : Hom A B) (U : Zone (b.wire A)) :
    (b.arrow f).val * P U.z = amp b.z f.val * P U.z := by
  change P (b.wire B).z * amp b.z f.val * P (b.wire A).z * P U.z = _
  rw [b.target,mul_assoc,U.sub]

theorem apply (f : Hom A B) (x : Pin s (b.wire A)) :
    val (act (b.arrow f) x) = obs s (amp b.z f.val) * val x := by
  change obs s (P (b.wire B).z * amp b.z f.val * P (b.wire A).z) * val x = _
  rw [b.target,map_mul,mul_assoc,pin_fix]

theorem act_id (x : Pin s (b.wire A)) : act (b.arrow (P751.id A)) x = x := by
  apply pin_ext
  rw [b.apply]
  exact b.fixed x

theorem act_comp (g : Hom B C) (f : Hom A B) (x : Pin s (b.wire A)) :
    act (b.arrow (comp g f)) x = act (b.arrow g) (act (b.arrow f) x) := by
  apply pin_ext
  rw [b.apply,b.apply,b.apply,← mul_assoc,← map_mul,← amp_mul]
  rfl

theorem act_add_map (f g : Hom A B) (x : Pin s (b.wire A)) :
    act (b.arrow (f+g)) x = act (b.arrow f) x + act (b.arrow g) x := by
  apply pin_ext
  change _ = val (act (b.arrow f) x) + val (act (b.arrow g) x)
  rw [b.apply,b.apply,b.apply,← add_mul,← map_add,← amp_add]
  rfl

end Factor

end WriteObstruction

end

noncomputable section

open P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX
open XTR.EnginePlot (IndexPlot Row)
open scoped Classical

namespace WriteObstruction

namespace Factor

variable {H : Scale} (b : Factor H) {I : Obj.{0}} {s : Obs H} {W : I → Wire H}

theorem eval_act (hi : H.Small I) (hw : good W) (i : I) (x : Pin s (b.wire (box W))) :
    val (act (b.arrow (P751.eval W i)) x) = obs s (amp b.z (d i)) * val x := by
  rw [b.apply, eval_eq hi hw, amp_mul, map_mul, mul_assoc, b.fixed]

theorem mat_fix (hi : H.Small I) (hw : good W) (x : Pin s (b.wire (box W))) :
    obs s (amp b.z (mat W)) * val x = val x := by
  rw [← b.fixed x, ← mul_assoc, ← map_mul, ← amp_mul, box_r hi hw]

private theorem mat_zero (hs : s.q.Small I) (hw : good W) {y : R s}
    (h : ∀ i : I, obs s (amp b.z (d i)) * y = 0) :
    obs s (amp b.z (mat W)) * y = 0 := by
  obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective y
  change obs s m = y at hm
  subst y
  have hc := (ec I).mul ((Coded.proj hw).mul (dc I))
  have ha := coded_amp b.z hc
  rw [← map_mul, mat, matrix, bundle, amp_total b.z _ hc, ← (total_dist _ ha m).2]
  refine obs_zero s (ha.mul (Coded.const I m)) hs ?_
  intro i
  simp only [amp_mul, map_mul, mul_assoc, h, mul_zero]

theorem mat_ext (hs : s.q.Small I) (hw : good W) {x y : R s}
    (hx : obs s (amp b.z (mat W)) * x = x) (hy : obs s (amp b.z (mat W)) * y = y)
    (h : ∀ i : I, obs s (amp b.z (d i)) * x = obs s (amp b.z (d i)) * y) : x = y := by
  have hz : obs s (amp b.z (mat W)) * (x - y) = 0 :=
    b.mat_zero hs hw (fun i => by rw [mul_sub, h i, sub_self])
  rwa [mul_sub, hx, hy, sub_eq_zero] at hz

theorem collect_ext (hs : s.q.Small I) (hw : good W) (x y : Pin s (b.wire (box W)))
    (h : ∀ i, act (b.arrow (P751.eval W i)) x = act (b.arrow (P751.eval W i)) y) :
    x = y := by
  have hi := coarse s hs
  refine pin_ext _ _ (b.mat_ext hs hw (b.mat_fix hi hw x) (b.mat_fix hi hw y) ?_)
  intro i
  rw [← b.eval_act hi hw, ← b.eval_act hi hw, h]

/-- Insert representatives via the amplified coordinate inclusions. -/
def assemble (W : I → Wire H) (u : I → M) : M :=
  total I (fun i => amp b.z (single W i).val * u i)

private theorem assemble_spec (hi : H.Small I) (hw : good W) {u : I → M} (hu : Coded u) :
    P (b.wire (box W)).z * b.assemble W u = b.assemble W u ∧
    ∀ i, amp b.z (P751.eval W i).val * b.assemble W u = amp b.z (P (W i).z) * u i := by
  have hc : Coded (fun i => (single W i).val) := by
    simp only [single_eq hi hw]
    exact (ec I).mul (Coded.proj hw)
  have ha := (coded_amp b.z hc).mul hu
  unfold assemble
  constructor
  · rw [← (total_dist _ ha _).1]
    simp only [← mul_assoc, b.target]
  · intro i
    rw [← (total_dist _ ha _).1]
    rw [total_single ((Coded.const I _).mul ha) i _ hi.1]
    · rw [← mul_assoc, ← amp_mul, eval_single hi hw, ite_eq_left rfl]
    · intro j hj
      rw [← mul_assoc, ← amp_mul, eval_single hi hw, ite_eq_right (Ne.symm hj), amp_zero, zero_mul]

def assemblePin (hs : s.q.Small I) (hw : good W) {u : I → M} (hu : Coded u) :
    Pin s (b.wire (box W)) :=
  ⟨⟨obs s (b.assemble W u), by
    change obs s (P (b.wire (box W)).z) * obs s (b.assemble W u) = _
    rw [← map_mul, (b.assemble_spec (coarse s hs) hw hu).1]⟩⟩

def collect (hs : s.q.Small I) (x : ∀ i, Pin s (b.wire (W i))) : Pin s (b.wire (box W)) :=
  if h : good W ∧ Present (obs s) (fun i => val (x i)) then
    b.assemblePin hs h.1 h.2.choose_spec.1
  else 0

theorem collect_from (hs : s.q.Small I) (hw : good W) (x : ∀ i, Pin s (b.wire (W i)))
    {u : I → M} (hu : Coded u) (he : ∀ i, obs s (u i) = val (x i)) (i : I) :
    act (b.arrow (P751.eval W i)) (b.assemblePin hs hw hu) = x i := by
  apply pin_ext
  rw [b.apply]
  change obs s (amp b.z (P751.eval W i).val) * obs s (b.assemble W u) = _
  rw [← map_mul, (b.assemble_spec (coarse s hs) hw hu).2, map_mul, he, b.fixed]

theorem collect_eval (hs : s.q.Small I) (hw : good W) {x : ∀ i, Pin s (b.wire (W i))}
    (hx : Present (obs s) (fun i => val (x i))) (i : I) :
    act (b.arrow (P751.eval W i)) (b.collect (W:=W) hs x) = x i := by
  rw [collect, dite_eq_left (And.intro hw hx)]
  exact b.collect_from hs hw x hx.choose_spec.1 hx.choose_spec.2 i

theorem collect_val (hs : s.q.Small I) (hw : good W) (x : ∀ i, Pin s (b.wire (W i)))
    {u : I → M} (hu : Coded u) (he : ∀ i, obs s (u i) = val (x i)) :
    val (b.collect (W:=W) hs x) = obs s (b.assemble W u) := by
  have eq : b.collect (W:=W) hs x = b.assemblePin hs hw hu := by
    apply b.collect_ext hs hw
    intro i
    rw [b.collect_eval hs hw ⟨u, hu, he⟩, b.collect_from hs hw x hu he]
  rw [eq]
  rfl

theorem collect_plot {Q : Probe} {F : Q → Obj.{0}} {W' : ∀ p, F p → Wire H}
    (h : IndexPlot F) (hs : ∀ p, s.q.Small (F p)) (hw : Row (P:=Q) (I:=F) W')
    {x : ∀ p i, Pin s (b.wire (W' p i))} (hx : Row (P:=Q) (I:=F) x) :
    Plot (I:=Q) (fun p => b.collect (W:=W' p) (hs p) (x p)) := by
  have sm := fun p => coarse s (hs p)
  have ha := rwires hw
  have gw (p : Q) : good (W' p) := Rows.each h sm ha p
  obtain ⟨c, hc, he⟩ := regroup h sm (obs s) (fun p i => val (x p i))
    (fun L u k hk => hx L u k hk)
  let z p (i : F p) := P751.get (c p) i
  have hz : Rows (Q:=Q) (F:=F) z := by
    intro L u k hk
    unfold Coded z P751.get
    simp only [Equiv.apply_symm_apply]
    exact (hc.reidx u).app (encData hk.1)
  refine (pinPlot _).mpr ⟨fun p => b.assemble (W' p) (z p), ?_, fun p =>
    (b.collect_val (hs p) (gw p) (x p) (get_code _ (c p)) (he p)).symm⟩
  unfold assemble
  apply totalRow h sm
  intro L u k hk
  have ej := readCode (F:=fun q => F (ieval u q)) (k:=k) (fun a => (P751.Std.split a).2)
    (encData hk.1)
  simp only [single_eq (sm _) (gw _)]
  exact (coded_amp b.z (ej.mul (ha L u k hk).proj)).mul (hz L u k hk)

end Factor

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Factor
variable {H : Scale} (b : Factor H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

variable {W : I → Wire H}

def grid (x : I → Z) : M :=
  total I (fun i => amp b.z (e i) * P (x i) * amp b.z (d i))

theorem cell_code {u : I → Z} (h : Coded u) :
    Coded (fun i => amp b.z (e i) * P (u i) * amp b.z (d i)) :=
  ((coded_amp _ (ec I)).mul h.proj).mul (coded_amp _ (dc I))

theorem grid_finite (hi : H.Small I) {U : ∀ i, Zone (b.wire (W i))}
    (hu : Coded (fun i => (U i).z)) :
    fin (b.grid (fun i => (U i).z)) := by
  have h (i : I) := rk_l (amp b.z (e i)) _ (finP (U i).z)
  have k (i : I) := rk_r _ (amp b.z (d i)) (h i).1
  refine (summed (b.cell_code hu) hi (fun i => (k i).1) ?_).1
  intro i
  apply mod_le (U i).mod (rk_nonneg _)
  rw [← rkP]
  exact (k i).2.trans (h i).2

theorem read_grid (hi : H.Small I) {U : ∀ i, Zone (b.wire (W i))}
    (hu : Coded (fun i => (U i).z)) (i : I) :
    amp b.z (d i) * b.grid (fun j => (U j).z) = P (U i).z * amp b.z (d i) := by
  rw [grid,← (total_dist _ (b.cell_code hu) _).1]
  refine total_single ((Coded.const _ _).mul (b.cell_code hu)) i ?_ hi.1 |>.trans ?_
  · intro j hj
    rw [← mul_assoc,← mul_assoc,← amp_mul,de hi.1,ite_eq_right hj.symm,amp_zero,
      zero_mul,zero_mul]
  · rw [← mul_assoc,← mul_assoc,← amp_mul,de hi.1,ite_eq_left rfl,b.unital]

theorem grid_square (hi : H.Small I) {U : ∀ i, Zone (b.wire (W i))}
    (hu : Coded (fun i => (U i).z)) :
    b.grid (fun i => (U i).z) * b.grid (fun i => (U i).z) = b.grid (fun i => (U i).z) := by
  change total I _ * b.grid _ = total I _
  rw [← (total_dist _ (b.cell_code hu) _).2]
  apply congrArg (total I)
  funext i
  rw [mul_assoc,b.read_grid hi hu,← mul_assoc, mul_assoc (amp b.z (e i)),idem]

theorem grid_inside (hi : H.Small I) (hw : good W)
    {U : ∀ i, Zone (b.wire (W i))} (hu : Coded (fun i => (U i).z)) :
    amp b.z (P (box W).z) * b.grid (fun j => (U j).z) = b.grid (fun j => (U j).z) := by
  rw [grid,← (total_dist _ (b.cell_code hu) _).1]
  apply congrArg (total I)
  funext i
  have he := congrArg (amp b.z) (be hi hw i)
  simp only [amp_mul] at he
  have e := congrArg (· * P (U i).z) he
  rw [mul_assoc,mul_assoc,b.holds] at e
  rw [← mul_assoc,e]

theorem grid_sub (hi : H.Small I) (hw : good W)
    {U : ∀ i, Zone (b.wire (W i))} (hu : Coded (fun i => (U i).z)) :
    P (b.wire (box W)).z * P (spaceOf (b.grid (fun i => (U i).z))) =
      P (spaceOf (b.grid (fun i => (U i).z))) := by
  have h := fixSpace _ (b.grid_finite hi hu) (b.grid_square hi hu)
  have g := b.grid_inside hi hw hu
  have k := congrArg (fun t => t * P (spaceOf (b.grid (fun i => (U i).z)))) g
  rw [mul_assoc,h] at k
  rw [← k,← mul_assoc,b.left]

def packZone (hi : H.Small I) (U : ∀ i, Zone (b.wire (W i))) : Zone (b.wire (box W)) :=
  if h : good W ∧ Coded (fun i => (U i).z) then
    ⟨_,b.grid_sub hi h.1 h.2⟩
  else bot _

theorem packZone_eq (hi : H.Small I) (hw : good W) {U : ∀ i, Zone (b.wire (W i))}
    (hu : Coded (fun i => (U i).z)) :
    (b.packZone hi U).z = spaceOf (b.grid (fun i => (U i).z)) := by
  rw [packZone,dite_eq_left (And.intro hw hu)]

end Factor

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Factor
variable {H : Scale} (b : Factor H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

open XTR.EnginePlot
open Conjectures.Bsd.ErXtrClean.XTR.Player
variable {Q : Probe} {F : Q → Obj.{0}} {W : ∀ p, F p → Wire H}

set_option maxHeartbeats 900000 in
theorem grid_plot (h : IndexPlot F) (sm : ∀ p, H.Small (F p))
    {U : ∀ p i, Zone (b.wire (W p i))}
    (hu : Rows (Q:=Q) (F:=F) (fun p i => (U p i).z)) :
    Coded (I:=Q.obj) (fun p => b.grid (fun i => (U p i).z)) := by
  apply totalRow h sm
  intro L u k hk
  let T := fun q => F (ieval u q)
  have hc (f : P751.Dyn → E) := readCode (J:=L.obj) (F:=T) (k:=k) f (encData hk.1)
  exact ((coded_amp _ (hc (fun a => (P751.Std.split a).2))).mul (hu L u k hk).proj).mul
    (coded_amp _ (hc (fun a => (P751.Std.split a).1)))

theorem packZone_plot (h : IndexPlot F) (sm : ∀ p, H.Small (F p))
    (hw : Row (P:=Q) (I:=F) W) {U : ∀ p i, Zone (b.wire (W p i))}
    (hu : Rows (Q:=Q) (F:=F) (fun p i => (U p i).z)) :
    Coded (I:=Q.obj) (fun p => (b.packZone (sm p) (U p)).z) := by
  have he (p : Q) := b.packZone_eq (sm p) (Rows.each h sm (rwires hw) p) (U:=U p)
    (Rows.each h sm hu p)
  simp only [he]
  exact (b.grid_plot h sm (U:=U) hu).map part

end Factor

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Factor
variable {H : Scale} (b : Factor H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

variable {W : I → Wire H}

theorem packZone_repr (hs : s.q.Small I) (hi : H.Small I) (hw : good W)
    {U : ∀ i, Zone (b.wire (W i))} (hu : Coded (fun i => (U i).z))
    (x : Pin s (b.wire (box W))) :
    x ∈ P751.repr s (b.packZone hi U) ↔
      ∀ i, act (b.arrow (P751.eval W i)) x ∈ P751.repr s (U i) := by
  let g := b.grid (fun i => (U i).z)
  have h0 : P (b.packZone hi U).z * g = g := by
    rw [b.packZone_eq hi hw hu]
    exact spaceFix _ (b.grid_finite hi hu)
  have h1 : g * P (b.packZone hi U).z = P (b.packZone hi U).z := by
    rw [b.packZone_eq hi hw hu]
    exact fixSpace _ (b.grid_finite hi hu) (b.grid_square hi hu)
  have h2 : amp b.z (mat W) * g = g := by
    have t := b.grid_inside hi hw hu
    change amp b.z (P (box W).z) * g = g at t
    rw [← t,← mul_assoc,← amp_mul,box_r hi hw]
  have hv (i : I) : obs s (amp b.z (d i)) * (obs s g * val x) =
      obs s (P (U i).z) * val (act (b.arrow (P751.eval W i)) x) := by
    rw [← mul_assoc,← map_mul,show amp b.z (d i) * g = _ from b.read_grid hi hu i,
      map_mul,mul_assoc,b.eval_act hi hw]
  constructor
  · intro h i
    have e : obs s g * val x = val x := by
      rw [← (P751.mem ..).mp h,← mul_assoc,← map_mul,h1]
    rw [P751.mem,← hv,e,b.eval_act hi hw]
  · intro h
    have e : obs s g * val x = val x := by
      refine b.mat_ext hs hw ?_ (b.mat_fix hi hw x) ?_
      · rw [← mul_assoc,← map_mul,h2]
      · intro i
        rw [hv,(P751.mem ..).mp (h i),b.eval_act hi hw]
    rw [P751.mem,← e,← mul_assoc,← map_mul,h0]

end Factor

end WriteObstruction

end
