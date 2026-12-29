import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F005
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- Local arithmetic from ClosureApexGateW28Reserve.AGHinge and AGTiles
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Dial
section
variable (d : Dial)
private theorem wdB117_G1 : (1:ℝ) ≤ d.I.G := by
  have hl : (1:ℝ) ≤ d.I.l := by
    exact_mod_cast (le_trans (by decide : 1 ≤ (10:ℕ)^6) (d.I.large.trans d.I.J_le))
  have hL : 1 ≤ d.I.L := (one_le_pow₀ hl).trans d.I.l_le
  exact (one_le_pow₀ hL).trans d.I.L_le
private theorem wdB117_Gn : (d.I.G:ℝ) ≤ d.n := by
  have hn : (1:ℝ) ≤ d.N := le_trans (by norm_num) d.N_large
  have h : (10000:ℕ) ≠ 0 := by decide
  exact (le_self_pow₀ d.wdB117_G1 h).trans
    (d.G_N.trans ((le_self_pow₀ hn h).trans d.N_n))
private theorem wdB117_H1 : 1 ≤ d.I.H := le_trans (by norm_num) d.H_large
private theorem wdB117_s1 : d.s ≤ 1 := d.s_small.trans (by norm_num)
private theorem wdB117_spow {j k : ℕ} (h : j ≤ k) : d.s^k ≤ d.s^j :=
  pow_le_pow_of_le_one d.s_pos.le d.wdB117_s1 h
private theorem wdB117_reduce_power {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/1000000)
    {j k : ℕ} (h : j < k) {c : ℝ} (hc : c ≤ 1000000) :
    c*x^k ≤ x^j := by
  have h1 := hx'.trans (by norm_num : (1:ℝ)/1000000 ≤ 1)
  have c1 : 1000000*x ≤ 1 := by linarith only [hx']
  have v := pow_le_pow_of_le_one hx.le h1 h
  rw [pow_succ] at v
  exact (mul_le_mul hc v (pow_nonneg hx.le _) (by norm_num)).trans
    (by linarith only [mul_le_mul_of_nonneg_right c1 (pow_nonneg hx.le j)])
private theorem wdB117_scut {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) : c*d.s^j ≤ d.s^i :=
  wdB117_reduce_power d.s_pos d.s_small h hc
private theorem wdB117_invs : 1000000 ≤ d.s⁻¹ :=
  d.H_large.trans ((le_self_pow₀ d.wdB117_H1 (by decide : (10000:ℕ) ≠ 0)).trans d.H_s)
private theorem wdB117_invs1 : 1 ≤ d.s⁻¹ := le_trans (by norm_num) d.wdB117_invs
end
section
variable (e : Dial)
private theorem wdB117_s_shift {i j k : ℕ} (h : i+j ≤ k) : e.s^k * e.s⁻¹^i ≤ e.s^j := by
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos e.s_pos _),mul_comm,← pow_add]
  exact e.wdB117_spow h
private theorem wdB117_up_s {i j : ℕ} (h : i < j) {c : ℝ} (hc : c ≤ 1000000) :
    c * e.s⁻¹^i ≤ e.s⁻¹^j := by
  apply (mul_le_mul_of_nonneg_right (hc.trans e.wdB117_invs) (pow_nonneg (inv_nonneg.mpr e.s_pos.le) i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ e.wdB117_invs1 h
private theorem wdB117_dim_big : (e.d:ℝ)^2 ≤ e.s⁻¹ := by
  rw [← one_div]
  exact (le_div_iff₀ e.s_pos).mpr e.valid.s_hi
end
end OAI.NumberTheory.EllipticRank.Gate.Dial
end
-- OAI.NumberTheory.EllipticRank.ANG.Paint.Coin
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Config Spectrum LEX LEX.Env Filter
lemma pay_tint [WAPI] {E : Env} {τ : E.Trace} {X : Exact E.Ω} {A B : Type}
    (est : Estate E.kit)
    (g : τ.Good X) {f : E.Ω → A} {v : E.Ω → B}
    (l : τ.Live X f) (t : τ.Live X v)
    (o : Function.Surjective f) :
    ∀ᶠ c in E.charts,∃ y : Station E.C A,
      E.ht y ≤ (∑ r ∈ τ.roots,r.ht) ∧
      τ.H X (fun u => (f u,v u)) - τ.H X v ≤ E.rate y ∧
      c.Colors f y ∧ c.Tints f v y := by
  let pair := fun u => (f u,v u)
  let h := fun b : Set.range pair => b.val.1
  let k := fun b : Set.range pair => b.val.2
  have oh : Function.Surjective h := .of_comp (show Function.Surjective (h ∘ wrap pair) from o)
  filter_upwards [g.mint_cast est (l.pair t).wrap (wrap_onto pair)] with c
    ⟨x,p,co,ca⟩
  let j := x.ready.residual k
  have sj : x.reel.Scripted (x.reel.residual k) id :=
    Reel.attach_scripted _ good_send
  let r := j.flight oh good_zero
  refine ⟨r.box,?_,?_,(co.post j sj).post r (Reel.flight_scripted _ _ good_zero),?_⟩
  · have b : j.ht ≤ x.ready.ht :=
      sub_le_sub (x.ready.residual_pot k) ((x.ready.residual_ext k).cap x.ready j)
    have e : E.ht x ≤ ∑ r ∈ τ.roots,r.ht := by simpa using p.height ∅
    exact le_trans (div_le_div_of_nonneg_right ((j.short_ht oh).trans b) E.Z_pos.le) e
  · calc
      _ ≤ τ.H X (wrap pair) - E.value x k :=
        sub_le_sub (g.H_mono (l.pair t).wrap (fun _ _ => congrArg Subtype.val)) (p.value_le k)
      _ = E.rate j.box := by
        rw [← p.rate]
        change _ = (x.reel.residual k).e * _
        rw [(x.ready.residual_result k).2,sub_mul]
        rfl
      _ ≤ E.value j.box h + E.value j.box k := E.value_pair j.box h k Subtype.val_injective
      _ = _ := by
        change (x.reel.residual k).H h * _ + (x.reel.residual k).H k * _ =
          ((x.reel.residual k).flight h 0).e * _
        rw [x.ready.residual_trivial,zero_mul,add_zero,(j.flight_result oh good_zero).2]
  · obtain ⟨carry,v⟩ := est.traffic.residual x.ready k
    exact ⟨j.box,(show Desk.Carries .. from ca).trans carry,v,est.traffic.flight j oh good_zero⟩
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Paint.Fresh
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}
open Set Filter
open scoped Topology Pointwise RealInnerProductSpace
variable {U : Set (Space ι)}
private lemma buffer (c : HBd U)
    (g : ∀ q ∈ closure U,mom ι q ∉ k.cone) :
    ∃ p ∈ interior k.cone,∀ q ∈ U,mom ι q + p ∉ k.cone := by
  obtain ⟨m,b,h⟩ := c
  let C := {p ∈ k.cone | p none ≤ b+1}
  let D := (mom ι).symm ⁻¹' closure U
  have hc : IsClosed (C - D) := by
    rw [sub_eq_add_neg]
    exact (isClosed_closure.preimage (mom ι).symm.continuous).neg.add_left_of_isCompact
      (k.cone_slice_compact _)
  have ne : 0 ∉ C - D := by
    rintro ⟨p,hp,q,hq,e⟩
    obtain rfl := sub_eq_zero.mp e
    apply g _ hq
    simpa using hp.1
  obtain ⟨s,hs⟩ := k.solid
  have lim : Tendsto (fun t : ℝ => t • dir s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.smul (tendsto_const_nhds (x := dir s))) :
      Tendsto (fun t : ℝ => t • dir s) (𝓝[>] 0) (𝓝 ((0 : ℝ) • dir s)))
  obtain ⟨t,ht,p⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (lim.eventually (hc.isOpen_compl.mem_nhds ne))).exists
  refine ⟨_,Sector.smul_interior ht.1 ((Sector.dir_mem_interior_cone _).mpr hs),
    fun q hq hmem => p ⟨_,⟨hmem,?_⟩,mom ι q,?_,add_sub_cancel_left _ _⟩⟩
  · simpa using add_le_add (h hq).2.le ht.2
  · change _ ∈ _ ⁻¹' _
    rw [mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    exact subset_closure hq
lemma bare_cut (w : World S p α) (F : Frame S) {U : Set F.M} {l : F.M} {b : ℝ}
    (c : IsCut U l b) {x : α → ℤ}
    (L : Bare w F (U ∩ half l b) x) (R : Bare w F (U ∩ half (-l) (-b)) x) :
    Bare w F U x := by
  unfold Bare iproj at *
  rw [← proj_cut w F c,L,R,add_zero]
variable {d : Desk P α} {x : α → ℤ}
lemma haze_walls (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p,p ∈ k.cone ↔ ∀ f ∈ N,f p ≤ 0)
    (wall : ∀ f ∈ N,d.Wall (frame a) (dual ι f) x) :
    Haze a k d x := by
  intro v U cell c g
  obtain ⟨p,hp,z⟩ := buffer c g
  have neg : ∀ f ∈ N,f p < 0 := by
    intro f mf
    have s : k.cone ⊆ f ⁻¹' Iic 0 := fun q mq => (exactly q).mp mq _ mf
    have t := interior_mono s hp
    rw [Wind.interior_half (by rintro rfl;contradiction)] at t
    exact t
  obtain ⟨b,hb,r⟩ : ∃ b > (0:ℝ),∀ f ∈ N,b < -f p := by
    apply (eventually_mem_nhdsWithin.and _ : ∀ᶠ b in 𝓝[>] (0:ℝ),_).exists
    rw [eventually_all_finset]
    exact fun f mf => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr (neg f mf)))
  refine or_inside cell N b nz (fun _ => hb.ne') (fun V => Bare (d.world v) (frame a) V x)
    (fun _ _ _ _ cut => bare_cut _ _ cut) ?_ ?_
  · intro V s cv f mf m
    have lo : ∀ q ∈ V,b ≤ ⟪dual ι f,q⟫ := by
      intro q hq;rw [dual_inner];exact (m q hq).le
    exact wall f mf v V cv (c.mono s) ⟨b,hb,lo⟩ Int.cast
  · intro V s cv m
    have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      z q (s hq) ((exactly _).mpr fun f mf => by
        rw [map_add];linarith only [m q hq f mf,r f mf])
    subst V
    exact (d.world v).M.wact.empty (frame a) _
def Crisp (a : Chart S ι) (k : Sector ι) (d : Desk P α) (x : α → ℤ) : Prop :=
  Haze a k d x ∧
    ∀ v,∀ U : Set (Space ι),IsCell U → PosBand U →
      (∀ q ∈ U,mom ι q ∉ interior k.cone) →
        Bare (d.world v) (frame a) U x
lemma Crisp.carry {d' : Desk P β} {x' : β → ℤ}
    (h : Crisp a k d x) (j : d.Carries x d' x') : Crisp a k d' x' :=
  ⟨h.1.carry j,fun v U c b g => (j v).zero (frame a) U c b.hBd Int.cast (h.2 v U c b g)⟩
lemma Crisp.zero : Crisp a k d 0 :=
  ⟨Haze.zero,fun _ _ _ _ _ => bare_zero⟩
open DeskTheory.Proof
lemma crisp_fresh [WAPI] [Finite α] [Nonempty α] {C : Config.Costs S K} {L : Kit C}
    (est : Estate L) (a : Chart S ι) (k : Sector ι) (x : α → ℤ) :
    Crisp a k (L.box (sectorStation C a k α)) x := by
  constructor
  · have n (f : Face ι) (m : f ∈ k.faces) : dual ι f ∈ k.normals :=
      Finset.mem_image_of_mem _ m
    exact haze_walls k.faces k.zero_notMem_faces (fun _ => Sector.cone_faces)
      (fun _ m => (sectorWall a k α est _ (n _ m)).comp x)
  · intro v U c b g
    let w := (L.box (sectorStation C a k α)).world v
    refine or_cone c k b.zero_notMem (fun V => Bare w (frame a) V x)
      (fun _ _ _ _ cut => bare_cut _ _ cut) ?_ ?_
    · intro V s cv f mf m
      have n : dual ι f ∈ k.normals := Finset.mem_image_of_mem _ mf
      have pos : ∀ q ∈ V,0 ≤ ⟪dual ι f,q⟫ := by
        intro q hq;rw [dual_inner];exact (m q hq).le
      exact (sectorChamber a k α est).wall _ n v V cv (b.mono s) pos (fun u => x u)
    · intro V s cv m
      have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => g q (s hq) (m q hq)
      subst V
      exact w.M.wact.empty (frame a) _
variable {X Y : α → A → ℤ} {z : Sector ι} {T : SKU K A} {r : ℝ}
lemma Inky.discard [Finite A] (h : Inky a z T r d X)
    (j : ∀ i,Crisp a k d (fun u => Y u i))
    (out : ∀ q ∈ z.cone,q ∉ interior k.cone) :
    Inky a z T r d (X - Y) := by
  intro v c m b ij U cell band g
  rw [show c.form ∘ (X-Y) = c.form ∘ X - c.form ∘ Y from funext fun _ => map_sub _ _ _]
  apply (h v c m b ij U cell band g).sub
  have byCoord (i : A) :=
    (j i).2 v U cell (slab_positive (frame a) band) (fun q m => out _ (g q m))
  unfold World.Tag
  rw [bare_form_oe byCoord]
  exact Ideal.zero_mem _
lemma Inky.wash [Finite A] (h : Inky a z T r d (X+Y))
    (j : ∀ i,Crisp a z d (fun u => X u i)) :
    Wash a z T r d X Y := by
  refine ⟨fun i => (j i).1,fun v c m b ij U cell band =>
    ⟨h v c m b ij U cell band,fun g => ?_⟩⟩
  have byCoord (i : A) :=
    (j i).2 v U cell (slab_positive (frame a) band)
      (fun q m n => g q m (interior_subset n))
  unfold World.Tag
  rw [bare_form_oe byCoord]
  exact Ideal.zero_mem _
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Leak.Stagger
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum
variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}
namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}
namespace Pack
open Ping (Tray)
variable (P : Pack E A R I k) {a b M claim : ℝ}
def time (j : Fin k) : ℝ := 2*k - 2*j.val
lemma time_lower (j : Fin k) : 0 ≤ time j := sub_nonneg.mpr (by gcongr;exact j.isLt.le)
lemma time_upper (j : Fin k) : time j ≤ 2*k := sub_le_self _ (by positivity)
def before : ((A.repeatOn R (I × Fin k))).Wire → ℝ :=
  Sum.elim (fun x => time x.2.1.2) (fun _ => 0)
section
variable {S : Realm E} (h : ∀ i,S.Held (P.bit i) (before i))
include h
private lemma y : S.Held P.g 0 :=
  .pi fun r => .pi fun y => h (.inr (r,y))
private lemma low_input (j : Fin k) : S.Held (P.atX (low j)) (time j + 2) := by
  refine .pi fun r => .pi fun s => .pi fun x => ?_
  unfold atX low
  rw [← Finset.sum_fn]
  refine .sum fun i _ => ?_
  by_cases l : i < j
  · simp only [ite_eq_left l]
    apply ((h (.inl (r,(s,i),x))).map
      (fun b => (b.val : Bits k) * 2 ^ i.val * scale j)).down
    change time j + 2 ≤ time i
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ _ from l)
    unfold time
    linarith
  · simp only [ite_eq_right l]
    exact .constant _
private lemma raise_input (j : Fin k) : S.Held (P.atX (raise j)) (time j) := by
  rw [show P.atX (raise j) = P.atX (low j) + P.atX (loft j) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => peel ..]
  refine ((P.low_input h j).down (by linarith)).add
    (.pi fun r => .pi fun s => .pi fun x => ?_)
  exact (h (.inl (r,(s,j),x))).map (lift j)
end
private lemma onward {S : Realm E} (r : A.Range a b)
    {s z} {c d e : ℝ} (x : S.Held (P.atX s) d) (y : S.Held P.g e)
    (le : ∀ q ∈ Set.Icc a b,c ≤ d*(1-q) + e*q) :
    S.Held (P.view s z) c :=
  (output_held (P.type_at _) P.ty r le x y).map (fun v => v z.1 z.2.1.1 z.2.2)
def front (b : ℝ) (z : ((A.repeatOn R (I × Fin k))).Z) := (1-b)*time (tick z)
def peak (z) := P.view (loft (tick z)) z
variable (ready : Ready A k a b M claim) (live : τ.Live G P.all) (good : τ.Good G)
include ready live good
lemma crest : Tray τ G P.bit P.peak before (fun z => 1 + front b z)
    (τ.H G (output A P.f P.g)) := by
  have meal : Tray τ G P.bit P.raised (fun _ => 0) (fun _ => 1)
      (τ.H G (output A P.f P.g)) := by
    refine Tray.toast (P.live live) good
      (output_live P.tx P.ty (live.map Prod.fst) (live.map Prod.snd))
      fun S h z => (P.raised_agree z).symm.holds ?_
    exact h.map (fun v => scale (tick z) * v z.1 z.2.1.1 z.2.2)
  have offset : Tray τ G P.bit P.raised before (front b) 0 := by
    refine Tray.serve P.typed (P.live live) good
      (Sum.rec (fun _ => time_lower _) (fun _ => le_rfl))
      fun S h z => P.onward ready.range (P.raise_input h _) (P.y h) ?_
    intro q k
    unfold front
    nlinarith only [k.2,time_lower (tick z)]
  refine (meal.carry offset (fun _ => (zero_add _).symm) (fun _ => le_rfl)).replace ?_
  intro S h z o
  have low : S.Held (P.view (low (tick z)) z) (1 + front b z) := by
    apply P.onward ready.range (P.low_input h _) (P.y h)
    intro q k
    unfold front
    nlinarith only [ready.b_le,k.2,time_lower (tick z)]
  simpa [peak] using ((P.raised_peel z).holds o).sub low
lemma release :
    Tray τ G P.bit (Ping.sum P.bit) (fun _ => 2*k)
      (fun _ => 2*k + (1-(b-a)*(2*k))) (τ.H G (output A P.f P.g)) := by
  have offset : Tray τ G P.bit P.peak (fun i => 2*k - before i)
      (fun z => 2*k - front a z) 0 := by
    refine Tray.serve P.typed (P.live live) good ?_ ?_
    · rintro (x|y)
      · exact sub_nonneg.mpr (time_upper _)
      · exact sub_nonneg.mpr (show 0 ≤ _ by positivity)
    intro S h z
    refine P.onward ready.range (d := 2*k - time (tick z)) (e := 2*k - 0) ?_ ?_ ?_
    · exact .pi fun r => .pi fun i => .pi fun x =>
        (h (.inl (r,(i,tick z),x))).map (lift (tick z))
    · exact .pi fun r => .pi fun y => h (.inr (r,y))
    · intro q l
      unfold front
      nlinarith only [l.1,time_lower (tick z)]
  refine ((P.crest ready live good).carry offset (fun _ => by ring) ?_).replace ?_
  · intro z
    unfold front
    nlinarith only [time_upper (tick z),ready.a_le]
  · intro S _ z h
    exact ((P.loft_agree z).holds h).by_eq (fun _ _ e => inj (tick z) e)
end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Gate.Tag.Room
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open ANG Real
namespace Stage
variable (t : Stage)
def room (b : ℝ) (i : t.Row) := (t.N : ℝ)^10/4 + i.val*(t.N:ℝ)^8 + b
def tagTrim (i : t.Row) := t.s^5/4 + i.val*t.s^6
lemma room_start (i) : (t.N : ℝ)^10/4 ≤ t.room 0 i := by
  simp [room];positivity
lemma room_end {b} (h : b ≤ 1) (i) : t.room b i ≤ (t.N : ℝ)^10 := by
  have h1 : (1:ℝ) ≤ (t.N:ℝ)^10/4 := by (exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr ((le_trans (by norm_num) t.N_large).trans
      (le_self_pow₀ (le_trans (by norm_num) t.N_large) (by decide))))
  have h2 : (i.val:ℝ)*(t.N:ℝ)^8 ≤ (t.N:ℝ)^10/4 := by
    have hi : (i.val:ℝ) ≤ 2*(t.N:ℝ) := by exact_mod_cast i.isLt.le
    have hN := t.N_large
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (t.N:ℝ)^8),
      mul_le_mul_of_nonneg_right (show 8 ≤ (t.N:ℝ) by linarith only [hN])
        (by positivity : 0 ≤ (t.N:ℝ)^9)]
  unfold room
  linarith only [h,h1,h2]
lemma tagTrim_start (i) : t.s^5/4 ≤ t.tagTrim i := by
  simp [tagTrim];positivity
lemma tagTrim_end (i) : t.tagTrim i ≤ t.s^5 := by
  unfold tagTrim
  have hi : (i.val:ℝ) ≤ 2*(t.N:ℝ) := by exact_mod_cast i.isLt.le
  have hs := t.s_pos
  have hx : 4*(t.N:ℝ)*t.s ≤ 1 := (le_div_iff₀ hs).mp (by
    rw [one_div]
    apply le_trans _ t.H_s
    apply le_trans _ (le_self_pow₀ (le_trans (by norm_num) t.H_large) (by decide))
    apply le_trans _ (t.N_n.trans t.n_H)
    apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) t.N_large) (by decide : 2 ≤ (10000:ℕ)))
    nlinarith only [t.N_large])
  linarith only [mul_le_mul_of_nonneg_right hi (pow_pos hs 6).le,
    mul_le_mul_of_nonneg_right hx (pow_pos hs 5).le,pow_pos hs 5]
lemma tagTrim_skip {i j : t.Row} (h : i.val < j.val) : t.tagTrim i + t.s^6 ≤ t.tagTrim j := by
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold tagTrim
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ t.s^6 by positivity)]
lemma room_step (b) (i) : t.room (b+t.eps^16) i = t.room b i + t.eps^16 := by
  unfold room;ring
lemma room_skip (b z) {i j : t.Row} (h : i.val < j.val) :
    exp (z + t.room b j) + exp (z + t.room b i + (t.N:ℝ)^6) ≤
      exp (z + t.room (b+t.eps^16) j) := by
  rw [room_step,← add_assoc,Real.exp_add (y := t.eps^16)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  rw [add_comm (t.eps^16),mul_add,mul_one]
  apply add_le_add le_rfl
  rw [← Real.exp_log (pow_pos t.eps_pos 16),← exp_add,exp_le_exp]
  have l : log (t.eps^16)⁻¹ ≤ (t.N:ℝ)^8 - (t.N:ℝ)^6 := by
    have h1 : (t.N:ℝ)^6 ≤ (t.N:ℝ)^8/2 := by
      linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (t.N:ℝ)^2 by nlinarith only [t.N_large]) (by positivity : 0 ≤ (t.N:ℝ)^6)]
    have h2 : log (t.eps^16)⁻¹ ≤ (t.N:ℝ)^8/2 := by
      rw [← inv_pow,log_pow]
      have a : log t.eps⁻¹ ≤ t.N := by
        rcases le_total (log t.eps⁻¹) 1 with h|h
        · exact h.trans (le_trans (by norm_num) t.N_large)
        · exact (le_self_pow₀ h (by decide : (10000:ℕ) ≠ 0)).trans t.eps_N
      rw [Real.log_inv] at a
      norm_num
      linarith only [a,mul_le_mul_of_nonneg_right (show 32 ≤ (t.N:ℝ)^7 from
        (le_trans (by norm_num) t.N_large).trans (le_self_pow₀
          (le_trans (by norm_num) t.N_large) (by decide))) (Nat.cast_nonneg (α := ℝ) t.N)]
    linarith only [h1,h2]
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  rw [Real.log_inv] at l
  unfold room
  linarith only [l,mul_le_mul_of_nonneg_right h (show 0 ≤ (t.N:ℝ)^8 by positivity)]
end Stage
namespace Theater.Item
variable {t : Theater} (A : t.Item)
set_option maxRecDepth 8192 in
lemma unpack {z : ℤ} (a) (h : |(z : ℝ)| ≤ exp (A.sku.width a + (t.N:ℝ)^10)) :
    (z : t.R).valMinAbs = z := by
  have l : Real.log 2 + (t.N:ℝ)^10 < (t.n:ℝ)*(t.N:ℝ)⁻¹^100 := by
    have h1 : log 2 ≤ (t.N:ℝ)^10 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num;exact one_le_pow₀ (le_trans (by norm_num) t.N_large))
    have h2 : 2*(t.N:ℝ)^10 < (t.n:ℝ)*(t.N:ℝ)⁻¹^100 := by
      have pn := zero_lt_one.trans_le (le_trans (by norm_num) t.N_large)
      rw [inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos pn _)]
      rw [mul_assoc,← pow_add]
      have hN := t.N_large
      have a : (1:ℝ) ≤ t.N := le_trans (by norm_num) hN
      have b : (2:ℝ) < t.N := lt_of_lt_of_le (by norm_num) hN
      have c := mul_lt_mul_of_pos_right b (pow_pos pn (10+100))
      rw [← pow_succ'] at c
      have d := pow_le_pow_right₀ a (by decide : (10+100)+1 ≤ (10000:ℕ))
      exact c.trans_le (d.trans t.N_n)
    rw [two_mul] at h2
    exact lt_of_le_of_lt (add_le_add_left h1 _) h2
  have w : A.sku.width a + (t.N:ℝ)^10 + Real.log 2 < t.k * Real.log 2 := by
    have e := A.width a
    rw [mul_sub,Dial.width,mul_div_cancel₀ _ t.n_pos.ne'] at e
    rw [add_assoc,add_comm ((t.N:ℝ)^10)]
    exact lt_of_lt_of_le (add_lt_add_right l _) (le_sub_iff_add_le.mp e)
  have e := exp_lt_exp.mpr w
  rw [exp_nat_mul,exp_add (y := Real.log 2),Real.exp_log (by norm_num)] at e
  have v := (mul_le_mul_of_nonneg_right h (by norm_num)).trans_lt e
  have v' : |z| * 2 < ((2^t.k:ℕ):ℤ) := by exact_mod_cast v
  rw [← abs_of_pos (show (0:ℤ) < 2 by decide)] at v'
  rw [← abs_mul] at v'
  exact (ZMod.valMinAbs_spec ..).mpr ⟨rfl,(abs_lt.mp v').1,(abs_lt.mp v').2.le⟩
end Item
end Theater
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Mask.Pallet
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
namespace Mask
variable {t : Theater} {A : t.Item}
abbrev Sec (t : Theater) := Sector (Axis t.d)
structure Pallet (A : t.Item) (Z : Sec t) (r : Shard) (w trim : ℝ) where
  Ω : Type
  desk : Desk t.P Ω
  x : Ω → r.label → t.Lane → ℤ
  costume (i) : Costume t.frame Z A.sku w trim desk (fun u => x u i)
  hue (i) (j) : Hue t.frame (Kit.st desk) Z (fun u => (x u i j : t.R))
  inj : Function.Injective (fun u i j => (x u i j : t.R))
def slack (t : Theater) := (t.N : ℝ)⁻¹ / 4
def room (t : Theater) := (t.N : ℝ)^10 / 4
def cut (t : Theater) := t.s^5 / 4
def InStock (A : t.Item) (Z : Sec t) : Prop :=
  ∃ (r : Shard) (P : Pallet A Z r (room t) (cut t)),
    P.desk.ht ≤ A.h * t.n * (t.base * (Nat.card r.label * Z.mass)) ∧
    (A.e - slack t) * (t.base * (Nat.card r.label * Z.mass)) ≤ P.desk.e
theorem base_ge (t : Theater) : 1 ≤ t.base := by
  unfold Theater.base
  have h := t.ratio_pos
  rw [one_le_div h]
  have u : (t.I.G:ℝ) ≤ t.n := t.wdB117_Gn
  have v : (1:ℝ) ≤ Nat.card t.D := Nat.one_le_cast.mpr Nat.card_pos
  exact (t.ratio_le.trans u).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) v)
lemma recover {w} (h : w ≤ room t) {z : t.Lane → ℤ} (s : A.sku.Short w z) (a) :
    (z a : t.R).valMinAbs = z a :=
  A.unpack a ((s a).trans (Real.exp_le_exp.mpr (by
    gcongr
    apply h.trans
    unfold room
    linarith only [show (0:ℝ) ≤ t.N ^ 10 by positivity])))
lemma recover_inj {I Ω : Type} {w} (h : w ≤ room t) {x : Ω → I → t.Lane → ℤ}
    (s : ∀ i u,A.sku.Short w (x u i)) (j : Function.Injective x) :
    Function.Injective (fun u i a => (x u i a : t.R)) := by
  intro u v e
  apply j
  funext i a
  rw [←recover h (s i u),←recover h (s i v),show (x u i a : t.R) = (x v i a : t.R)
    from congrFun (congrFun e i) a]
lemma lanes (t : Theater) : (Nat.card t.Lane : ℝ) ≤ t.s⁻¹^2 := by
  rw [Nat.card_sum,Nat.cast_add,← two_mul]
  apply (mul_le_mul_of_nonneg_left t.card (by norm_num : (0:ℝ) ≤ 2)).trans
  simpa using t.wdB117_up_s (by decide : 1 < 2) (by norm_num : (2:ℝ) ≤ 1000000)
lemma width (t : Theater) : t.k * Real.log 2 ≤ t.s⁻¹ := by
  rw [t.klog]
  have hg := t.wdB117_Gn.trans t.n_H
  have hw : t.width * t.n ≤ t.I.H ^ 2 := by
    rw [sq]
    exact mul_le_mul (t.width_le.trans hg) t.n_H (Nat.cast_nonneg _) (zero_le_one.trans t.wdB117_H1)
  exact hw.trans ((pow_le_pow_right₀ t.wdB117_H1 (by decide : (2:ℕ) ≤ 10000)).trans t.H_s)
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Mask.Wall
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}
open DeskTheory.Proof Config Set
variable {C : Costs S K} {L : Kit C}
lemma hue_walls {x : Station C α} {f : α → A}
    (N : Finset (Face ι))
    (exactly : ∀ p,(∀ r ∈ N,r p ≤ 0) → p ∈ k.cone)
    (ray : ∀ r ∈ N,solo x a f r = 0) :
    Hue a x k f := by
  intro q low
  apply le_antisymm _ (solo_nonneg ..)
  have cv : ConvexOn ℝ univ (solo x a f) := by
    refine ⟨convex_univ,?_⟩
    intro r _ z _ m n hm hn _
    rw [smul_eq_mul,smul_eq_mul,←solo_smul _ _ _ hm,←solo_smul _ _ _ hn]
    simpa only [add_zero] using! solo_recede a f x good_zero (m • r) (n • z)
  have cv' : Convex ℝ {r | solo x a f r ≤ 0} := by simpa using cv.convex_le 0
  by_contra bad
  obtain ⟨g,b,lt,gt⟩ := geometric_hahn_banach_closed_point cv'
    (isClosed_le (continuousOn_univ.mp (cv.continuousOn isOpen_univ)) continuous_const)
    (show q ∉ {r | solo x a f r ≤ 0} from bad)
  let y := (InnerProductSpace.toDual ℝ (Space ι)).symm
    (g.comp (dual ι).symm.toContinuousLinearMap)
  have e (r : Face ι) : r (mom ι y) = g r := by
    rw [← dual_inner,real_inner_comm,InnerProductSpace.toDual_symm_apply]
    simp
  have bp : 0 < b := by simpa using lt 0 (solo_zero ..).le
  have mem : mom ι y ∈ k.cone := exactly _ fun r m => by
    rw [e]
    by_contra! pos
    have le : solo x a f ((b/g r) • r) ≤ 0 := by rw [solo_smul _ _ _ (div_nonneg bp.le pos.le),
      ray r m,mul_zero]
    exact (lt _ le).ne (by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne'])
  rw [← e] at gt
  obtain ⟨s,hs,u,hu,eq⟩ := mem
  apply (bp.trans gt).not_ge
  rw [eq,map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hs (low u hu)
variable [WAPI]
open Filter Kit
private lemma rim (E : Estate L) {Ω : Type} [Finite Ω] [Nonempty Ω]
    {x : Reel C Ω α} (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    Flank (L.desk hx) F n f (L.desk (hx.upgrade
      (T := record (F.site n) f) good_record)) := by
  have hT : (record (K := K) (F.site n) f).Good := good_record
  constructor
  · exact L.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · intro t
    exact hx.flank_liquid (F.site n) f (fun w => good_manifest S K (t w))
  · intro v U i bd e g
    apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
    refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
    intro t _
    filter_upwards [Clock.eventually_now t] with s hs
    refine ⟨s.now,hs,?_⟩
    rw [Scene.shift_zero]
    simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
    exact holds_record.add_left
  · rw [desk_e,desk_e]
    exact hx.flank F n hn f
lemma rims (E : Estate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N,flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      ∀ r ∈ N,solo (st y) a id r = 0 ∧ y.Wall (frame a) (dual ι r) id := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨x,Desk.Carries.refl x id,le_rfl,by simp,by simp⟩
  | @insert r N ne ih =>
    simp only [Finset.mem_insert,not_or] at nz
    obtain ⟨y,j,h,p,b⟩ := ih nz.2
    let hy := (st y).ready
    let T := tap (K := K) a (@id α) r
    have g : T.Good := good_record
    let z := L.desk (hy.upgrade g)
    have nr : dual ι r ≠ 0 := by simpa using Ne.symm nz.1
    have v : Flank y (frame a) (dual ι r) id z := rim E hy (frame a) _ nr id
    refine ⟨z,j.trans v.carry,(v.liquid 0).trans h,?_,?_⟩
    · rw [Finset.sum_insert ne,add_mul,add_comm,← sub_add_sub_cancel x.e y.e z.e]
      exact add_le_add p v.loss
    intro q mq
    rcases Finset.mem_insert.mp mq with rfl | m
    · refine ⟨le_antisymm ((hy.upgrade_base .cold g g zero_le_one).trans ?_) (solo_nonneg ..),
        v.wall⟩
      rw [scale_one,one_mul,sub_nonpos]
      apply le_of_eq
      refine hy.roll.record_free _ g (.of_forall fun s => RD.holds ?_)
      rw [Reel.trial_cfg]
      exact (holds_record.pull _).add_left
    refine ⟨le_antisymm ?_ (solo_nonneg ..),(b q m).2.carry v.carry⟩
    exact (hy.upgrade_na (by constructor) g good_record).trans (b q m).1.le
lemma castwalls (E : Estate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p,p ∈ k.cone ↔ ∀ f ∈ N,f p ≤ 0) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N,flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      Hue a (st y) k id ∧ ∀ f,Haze a k y f := by
  obtain ⟨y,j,h,p,b⟩ := rims E x a N nz
  exact ⟨y,j,h,p,hue_walls N (fun p => (exactly p).mpr) (fun f m => (b f m).1),
    fun f => haze_walls N nz exactly (fun g m => (b g m).2.comp f)⟩
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Paint.Fuel
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open Wind Apex Gate
variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}
lemma carry_pi {L : Kit C} (tr : L.Traffic) {I : Type} [Fintype I]
    {A : I → Type} (x : ∀ i,Station C (A i)) (i) :
    (L.box (x i)).Carries id (L.box (piSt x)) (· i) :=
  tr.inlet (x i).ready (piSt x).ready (Reel.inlet_pi i)
variable {ι : Type} [Fintype ι] {E : Studio ι}
lemma carry_air {I : Type} [Finite I] {A : I → Type} (tr : E.kit.Traffic)
    (x : ∀ i,Station E.C (A i)) (i) :
    (E.kit.box (x i)).Carries id (E.kit.box (piAir (F := E) x)) (· i) :=
  letI := Fintype.ofFinite I;carry_pi tr x i
lemma fuel_flake [WAPI] (est : Estate E.kit) {A : Problem ι} {R : Type} [Finite R]
    (z : E.lex.Seat (Drum.fuel E A R)) (r y) :
    Flake (A.sy y) (fun u => ((z.sym u r y).val : ℤ)) := by
  let x y := sectorStation E.C E.a (A.sy y) Dig
  let station (_ : R) := piAir (F := E) x
  have j := (carry_air est.traffic x y).trans ((carry_air est.traffic station r).comp (· y))
  let g (b : Dig) : ℤ := b.val
  refine Flake.seat est.traffic z (y := fun f => g (f r y))
    ((Drum.fuel_hue E A R r y).by_eq (fun _ _ => congrArg g))
    ((crisp_fresh est E.a (A.sy y) g).1.carry (j.comp g)) ?_
  intro f
  unfold g
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ (f r y).val_lt
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Paint.Mint
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]
variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}
open Spectrum
variable [Finite A] [IsGalois ℚ E.K]
variable {I : Type} [Finite I] {T : SKU E.K A} {r s fee : ℝ}
lemma mint_shaded' {r s : I → ℝ} (est : Estate E.kit) (g : τ.Good X)
    {f : E.Ω → I → A → ZMod m} {k : I → Sector ι}
    (l : τ.Live X f)
    (a : ∀ i,Shaded τ X (k i) T (r i) (s i) fee (fun u => f u i)) :
    ∃ (α : Type) (d : Station E.C α) (z : α → I → A → ℤ),
      E.lex.ht d ≤ (∑ root ∈ τ.roots,root.ht) ∧
      τ.H X f - Nat.card I * fee ≤ E.lex.rate d ∧
      Function.Injective z ∧
      ∀ i,Hue E.a d (k i) (fun u => z u i) ∧
        Lit E.a (k i) T (r i) (E.kit.box d) (fun u => z u i) ∧
        Fits T (s i) (fun u => z u i) := by
  choose x fog h using a
  let v := fun u i => fog i u
  let y := fun u i => x i u
  have t : τ.Live X v := .pi fun i => (h i).ghost
  have jy : τ.Live X (wrap y) := (Trace.Live.pi (f := y) fun i => (h i).live).wrap
  have w : ∀ᶠ c in E.lex.charts,∀ i,
      Wash E.a (k i) T (r i) c.gallery (x i ∘ c.emb) (fog i ∘ c.emb) :=
    eventually_all.mpr fun i => (h i).wash
  obtain ⟨c,w,d,bd,e,color,tint⟩ := (w.and (pay_tint est g jy t (wrap_onto y))).exists
  refine ⟨_,d,Subtype.val,bd,(sub_le_sub ?_ ?_).trans e,Subtype.val_injective,
    fun i => ⟨Typed.tint (f := wrap y) (h i).typed color,tint_lit tint _ (· i) (w i),?_⟩⟩
  · rw [← add_zero (τ.H X (fun u => (wrap y u,v u)))]
    apply g.H_compare l (jy.pair t)
    apply may
    intro R
    rw [LEX.Env.tap,LEX.Env.tap,Realm.has_add,Realm.has_tap,Realm.has_tap]
    intro j
    apply Realm.Holds.pi
    intro i
    have p := (h i).diff_holds (j.2.map (fun q => q.2 i))
    have n : R.Holds (castLetter m (x i)) (vert 1) :=
      j.2.map fun q => castLetter _ (fun b => b.val i) q.1
    simpa only [sub_add_cancel] using p.add n
  · let := Fintype.ofFinite I
    refine (g.H_pi (fun i => (h i).ghost)).trans
      ((Finset.sum_le_sum (fun i _ => (h i).price)).trans ?_)
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨_,u,rfl⟩;exact (h i).fits u
lemma mint_shaded (est : Estate E.kit) (g : τ.Good X)
    {f : E.Ω → I → A → ZMod m} {k : I → Sector ι}
    (l : τ.Live X f)
    (a : ∀ i,Shaded τ X (k i) T r s fee (fun u => f u i)) :
    ∃ (α : Type) (d : Station E.C α) (z : α → I → A → ℤ),
      E.lex.ht d ≤ (∑ root ∈ τ.roots,root.ht) ∧
      τ.H X f - Nat.card I * fee ≤ E.lex.rate d ∧
      Function.Injective z ∧
      ∀ i,Hue E.a d (k i) (fun u => z u i) ∧
        Lit E.a (k i) T r (E.kit.box d) (fun u => z u i) ∧
        Fits T s (fun u => z u i) :=
  mint_shaded' est g l a
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Spill.Dress
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]
variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}
namespace Split
variable (s : Split k f)
private lemma crisp_pair (est : Estate E.kit)
    {x : E.Ω → ℤ} {n : ℕ} {name : E.lex.Name n (s.kind m)}
    (p : (s.key n name).pad = s.pad (modSignal m x))
    {c : E.lex.Chart} (j : Spot.key (s.key n name) ∈ c) :
    Crisp E.a s.l c.gallery (s.minus m x ∘ c.emb) ∧
    Crisp E.a s.r c.gallery (s.plus m x ∘ c.emb) := by
  let l := sectorReady E.C E.a s.l (ZMod m)
  let r := sectorReady E.C E.a s.r (ZMod m)
  have pair : (E.kit.desk (l.prod r)).Carries id c.gallery (s.pad (modSignal m x) ∘ c.emb) := by
    rw [← p]
    exact spot_carries est.traffic j
  let z := fun a : ZMod m => (a.val : ℤ)
  exact ⟨(crisp_fresh est E.a s.l z).carry
      (((est.traffic.inlet l (l.prod r) Reel.inlet_left).trans (pair.comp Prod.fst)).comp z),
    (crisp_fresh est E.a s.r z).carry
      (((est.traffic.inlet r (l.prod r) (f := Prod.snd)
        ⟨Prod.snd,Prod.snd_surjective,rfl,fun _ => ⟨_,add_comm _ _⟩⟩).trans (pair.comp Prod.snd)).comp z)⟩
private lemma one (est : Estate E.kit)
    {x : E.Ω → ℤ} {w L H : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hh : 2 ≤ H) (max : w * H^3 ≤ Real.exp L)
    (b : fits x w) (t : Typed k x)
    (g : τ.Good X) (live : τ.Live X x) :
    ∃ y z,Typed s.l y ∧ Typed s.r z ∧ fits y (w * H^3) ∧
      τ.Live X y ∧ τ.Live X (x-y-z) ∧
      τ.H X (x-y-z) ≤ spillage L H * (E.D / E.Z) ∧
      ∀ᶠ c in E.lex.charts,Crisp E.a s.l c.gallery (y ∘ c.emb) ∧
        Crisp E.a s.r c.gallery (z ∘ c.emb) := by
  have dp := div_pos E.D_pos E.Z_pos
  by_cases n : ∀ u v,x u = x v
  · refine ⟨0,0,.zero,.zero,fun u => by simpa using (show 0 ≤ w * H^3 by positivity),
      live_const (fun _ _ => rfl),?_⟩
    rw [sub_zero,sub_zero,g.H_zero n]
    exact ⟨live,by unfold spillage;positivity,.of_forall fun _ => ⟨Crisp.zero,Crisp.zero⟩⟩
  have bw : 1 ≤ w := by
    by_contra! he
    apply n
    have e (u) : |x u| < 1 := by exact_mod_cast (b u).trans_lt he
    intro u v
    have := abs_lt.mp (e u)
    have := abs_lt.mp (e v)
    omega
  let q := ⌈w*H^2⌉₊
  have lo : w*H^2 ≤ q := Nat.le_ceil _
  have hi : (q : ℝ) ≤ w*H^3 := calc
    _ ≤ w*H^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by
      have e : 1 ≤ w*H^2 := one_le_mul_of_one_le_of_one_le bw (one_le_pow₀ (by linarith))
      nlinarith only [hh,e]
  obtain ⟨q,lo,hi⟩ : ∃ q : ℕ,w*H^2 ≤ q ∧ (q:ℝ) ≤ w*H^3 := ⟨q,lo,hi⟩
  have qp : 0 < (q : ℝ) := (by positivity : 0 < w*H^2).trans_le lo
  have : NeZero q := ⟨by exact_mod_cast qp.ne'⟩
  have p : Typed k (modSignal q x) := t.map _
  rcases s.cases p with ⟨e,_⟩ | ⟨d,N,_,pad,m⟩
  · exact (n (fun u v => b.mod_eq ((show 2*w < w*H^2 by nlinarith only [bw,show 2 < H^2 by nlinarith only [hh]]).trans_le lo) u v (e u v))).elim
  have a := (live.map _).split (s.enabled p)
  have l : τ.Live X (s.minus q x) := a.map (fun z => (z.1.val : ℤ))
  have r : τ.Live X (s.plus q x) := a.map (fun z => (z.2.val : ℤ))
  have j : τ.Live X (s.spill q x) := (live.map₂ l (·-·)).map₂ r (·-·)
  refine ⟨s.minus q x,s.plus q x,s.minus_typed t,s.plus_typed t,(onPaper_fits _).mono hi,
    l,j,(s.spill_fee hh (b.mono ((le_div_iff₀ (by positivity)).mpr lo)) t g j).trans ?_,
    m.mono fun _ => s.crisp_pair est pad⟩
  have fee := (Real.log_le_iff_le_exp qp).mpr (hi.trans max)
  unfold spillage
  gcongr
lemma dress (est : Estate E.kit)
    [Finite A] {T : SKU E.K A} {x : E.Ω → A → ℤ} {w L H : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hh : 2 ≤ H)
    (max : ∀ i,w*H^3 * Real.exp (T.width i) ≤ Real.exp L)
    (b : Fits T w x) (t : Typed k x)
    (g : τ.Good X) (live : τ.Live X x) :
    ∃ y z : E.Ω → A → ℤ,Typed s.l y ∧ Typed s.r z ∧ Fits T (w * H^3) y ∧
      τ.Live X y ∧ τ.Live X (x-y-z) ∧
      τ.H X (x-y-z) ≤ Nat.card A * (spillage L H * (E.D / E.Z)) ∧
      ∀ᶠ c in E.lex.charts,∀ i,
        Crisp E.a s.l c.gallery (fun u => y (c.emb u) i) ∧
        Crisp E.a s.r c.gallery (fun u => z (c.emb u) i) := by
  let := Fintype.ofFinite A
  choose y z a d f l j p e using fun i => s.one est
    (mul_nonneg hw (Real.exp_pos (T.width i)).le) hl hh
    (by rw [mul_right_comm];exact max i) (fun u => b u i)
    (t.map (· i)) g (live.map (· i))
  refine ⟨fun u i => y i u,fun u i => z i u,.pi a,.pi d,fun u i => ?_,
    Trace.Live.pi l,Trace.Live.pi j,(g.H_pi j).trans ?_,eventually_all.mpr e⟩
  · rw [mul_right_comm];exact f i u
  refine (Finset.sum_le_sum (fun i _ => p i)).trans ?_
  simp [Nat.card_eq_fintype_card]
end Split
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Leak.Spirit
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum
variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}
namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}
namespace Pack
open Ping (Tray)
variable (P : Pack E A R I k) {a b M claim : ℝ}
lemma cap : Ping.cap E (A.repeatOn R (I × Fin k)) = xCap E A R I k + yCap E A R := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp [Ping.cap,Problem.Wire,Problem.repeatOn,Problem.color,xCap,yCap,
    finsum_eq_sum_of_fintype,Fintype.sum_sum_type,Fintype.sum_prod_type,
    ← Finset.sum_mul,Nat.card_eq_fintype_card]
  ring
lemma glow (ready : Ready A k a b M claim) (l : Nat.card I * k ≤ M) :
    Light (A.repeatOn R (I × Fin k)) (Nat.card R * Nat.card I * k * claim) := by
  rw [mul_assoc (Nat.card R : ℝ) _ (k : ℝ),
    show (Nat.card I : ℝ) * k = Nat.card (I × Fin k) by simp]
  have count : (Nat.card (I × Fin k) : ℝ) ≤ M := by simpa
  rcases ready.cert with e|e
  · exact (e.repeatOn R _ count).light
  · exact (e.repeatOn R _ count).light
theorem play (C : Call E)
    (ready : Ready A k a b M claim) (l : Nat.card I * k ≤ M)
    (live : τ.Live G P.all) (good : τ.Good G) :
    val E R I k a b claim ≤ τ.H G (output A P.f P.g) +
      (2*k + 1/a) * (xCap E A R I k + yCap E A R - τ.H G P.all) := by
  have pos := ready.a_pos
  have r : A.Range a (1-a) := by
    intro x y z e p hp q hq m u
    have f := ready.range x y z e p hp q hq m u
    exact ⟨f.1,f.2.trans (by linarith only [ready.a_le,ready.b_le])⟩
  have low := sub_nonneg.mpr ready.narrow
  obtain ⟨F,d⟩ := Ping.crowd (A.repeatOn R (I × Fin k)) τ.roots
  rw [val,mul_assoc,← cap]
  refine (mul_le_mul_of_nonneg_left (C F (glow ready l)) low).trans ?_
  refine (Ping.exchange P.typed (P.live live) good
    (P.release ready live good).settle pos (r.repeatOn R _) low
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ready.a_le) (by positivity)))
    (by positivity) F d).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (P.height live good)
    (show 0 ≤ 2*k + 1/a by positivity)]
end Pack
end Roll
theorem Call.spirit (C : Call E) : Spirit E where
  lower ready l good lf lg tx ty :=
    Roll.Pack.play ⟨_,_,tx,ty⟩ C ready l (lf.map₂ lg Prod.mk) good
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Mask.Broad
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}
open DeskTheory.Proof Config Set
open scoped Classical
private def tilt (u : ℝ) (i : ι) (r : ℝ) :=
  r • coord (some i) - u • coord none
variable {u : ℝ}
private lemma tilt_ok (hu : 0 < u) (a : Chart S ι) (i : ι) (r : ℝ) (e : |r| = 1) :
    tilt u i r ≠ 0 ∧ flankFee (frame a) (dual ι (tilt u i r)) ≤ u⁻¹ := by
  let q := dual ι (tilt u i r)
  have eq : q = Scene.xy (-u) (PiLp.single 2 i r) := by
    apply ext_inner_right ℝ
    intro p
    rw [dual_inner]
    simp [tilt,WithLp.prod_inner_apply,Scene.xy,EuclideanSpace.inner_single_left]
    ring
  have fst : q.fst = -u := by rw [eq];rfl
  have k : ‖q‖^2 = u^2 + 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,eq]
    simp [Scene.xy,e]
  have lo : u ≤ ‖q‖ := by nlinarith only [k,norm_nonneg q]
  have hi : ‖q‖ ≤ u + 1 := by nlinarith only [k,hu]
  refine ⟨fun n => (norm_pos_iff.mp (hu.trans_le lo)) (by unfold q;rw [n,map_zero]),?_⟩
  change (1 + q.fst / ‖q‖) / 2 ≤ _
  rw [fst,one_add_div (hu.trans_le lo).ne']
  have qp := hu.trans_le lo
  field_simp
  nlinarith only [lo,hu,hi]
variable [Nonempty ι]
private lemma tilts (hu : 0 < u) (a : Chart S ι)
    (box : k.carrier = rect 0 (fun _ => 2*u)) :
    ∃ N : Finset (Face ι),0 ∉ N ∧
      (∀ p,p ∈ k.cone ↔ ∀ r ∈ N,r p ≤ 0) ∧
      (∑ r ∈ N,flankFee (frame a) (dual ι r)) ≤ 2*Fintype.card ι*u⁻¹ := by
  let g : Bool × ι → Face ι := fun w => tilt u w.2 (if w.1 then 1 else -1)
  let N := Finset.univ.image g
  have ok (r) (m : r ∈ N) : r ≠ 0 ∧ flankFee (frame a) (dual ι r) ≤ u⁻¹ := by
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp m
    exact tilt_ok hu a i _ (by cases b <;> simp)
  refine ⟨N,fun m => (ok _ m).1 rfl,fun p => ?_,
    (Finset.sum_le_sum (fun _ m => (ok _ m).2)).trans ?_⟩
  · rw [Sector.cone_rect box]
    have w : p none * (2*u) / 2 = u * p none := by ring
    rw [Finset.forall_mem_image]
    simp [w,g,tilt,abs_le,forall_and]
    constructor
    · rintro ⟨_,l,h⟩;exact ⟨fun i => by linarith only [l i],h⟩
    · rintro ⟨l,h⟩
      refine ⟨nonneg_of_mul_nonneg_right ?_ hu,fun i => by linarith only [l i],h⟩
      let i : ι := Classical.ofNonempty
      linarith only [l i,h i]
  · rw [Finset.sum_const,nsmul_eq_mul]
    have m : N.card ≤ 2 * Fintype.card ι :=
      Finset.card_image_le.trans (by simp)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) (by positivity)
variable [WAPI] {C : Costs S K} {L : Kit C}
lemma broaden (hu : 0 < u) (box : k.carrier = rect 0 (fun _ => 2*u))
    (E : Estate L) (x : Desk L.setup α) (a : Chart S ι) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ 2*Fintype.card ι*u⁻¹ * Real.log (Nat.card α) ∧
      Hue a (Kit.st y) k id ∧ ∀ f,Haze a k y f := by
  obtain ⟨N,n,m,b⟩ := tilts hu a box
  obtain ⟨y,j,h,p,r⟩ := castwalls E x a N n m
  have log : 0 ≤ Real.log (Nat.card α) := by
    rcases Nat.eq_zero_or_pos (Nat.card α) with e | e
    · simp [e]
    exact Real.log_nonneg (by exact_mod_cast e)
  rw [show rangeLog (@id α) = Real.log (Nat.card α) from by simp [rangeLog]] at p
  exact ⟨y,j,h,p.trans (mul_le_mul_of_nonneg_right b log),r⟩
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Mask.Pool
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t : Theater} {A : t.Item}
abbrev Port (t : Theater) := t.stock.slot × t.Row
abbrev site {t : Theater} (p : Port t) := t.site p.2 (t.stock.color p.1)
def unit (p : Port t) (r : Shard) :=
  t.base * (Nat.card r.label * (site p).mass)
lemma total (t : Theater) (r) :
    (∑ᶠ p : Port t,unit p r) = t.E r := by
  unfold unit site
  rw [←mul_finsum,←mul_finsum,FSum.prod]
  simp_rw [t.rows_mass]
  rw [←mul_finsum,Stage.E,t.sizeLab,Theater.base,Stage.W,FSum.prod]
  simp_rw [FSum.const]
  rw [←mul_finsum]
  ring
structure Pool (A : t.Item) where
  r : Port t → Shard
  w : Shard
  link (p) : (r p).Lift w
  P (p) : Pallet A (site p) (r p) (room t) (cut t)
  cost (p) : (P p).desk.ht ≤ A.h * t.n * unit p (r p)
  rate (p) : (A.e - slack t) * unit p (r p) ≤ (P p).desk.e
namespace Pool
variable (B : Pool A)
abbrev I := Σ p,(B.link p).I
local instance : Fintype (Port t) := Fintype.ofFinite _
abbrev Ω := ∀ i : B.I,(B.P i.1).Ω
abbrev tray (i : B.I) := Kit.st (B.P i.1).desk
abbrev desk : Desk t.P B.Ω := t.kit.box (piSt B.tray)
lemma weight :
    (∑ i : B.I,unit i.1 (B.r i.1)) = t.E B.w := by
  rw [←total,finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold unit
  rw [Nat.card_congr (B.link p).coord,Nat.card_prod,Nat.cast_mul,
    ←Nat.card_eq_fintype_card]
  ring
lemma cost_total : B.desk.ht ≤ A.h * t.Z B.w := by
  rw [Stage.Z,mul_comm _ (t.n:ℝ),←mul_assoc,←B.weight,Finset.mul_sum,Kit.ht_eq]
  apply (Reel.ht_pi (fun i => (B.tray i).ready)).trans
  exact Finset.sum_le_sum fun i _ =>
    (Kit.ht_eq (B.P i.1).desk).ge.trans (B.cost _)
lemma rate_total : (A.e - slack t) * t.E B.w ≤ B.desk.e := by
  rw [←B.weight,Finset.mul_sum,Kit.e_eq]
  have eq := Reel.H_tuple (fun i => (B.tray i).ready.roll) (fun _ => id)
  apply le_trans _ eq.ge
  exact Finset.sum_le_sum fun i _ => (B.rate i.1).trans (Kit.e_eq _).le
def letter (u : B.Ω) (p : Port t) (j : B.w.label) : t.Lane → ℤ :=
  (B.P p).x (u ⟨p,((B.link p).coord j).1⟩) ((B.link p).coord j).2
def signal (u : B.Ω) : (t.Pair B.w).Label :=
  fun i => (t.Pair B.w).coord.symm fun
    | .inl (l,a) => B.letter u (l,i.2) i.1 (.inl a)
    | .inr (l,a) => B.letter u (l,i.2) i.1 (.inr a)
lemma pitch (u : B.Ω) (i l a) :
    t.pitch B.w (a := t.Pair B.w) i (t.line B.w l a) (B.signal u) =
      B.letter u (l,i.2) i.1 a := by
  unfold Stage.pitch signal
  rw [AddEquiv.apply_symm_apply]
  cases a <;> rfl
lemma inj : Function.Injective B.signal := by
  intro u v e
  funext ⟨p,x⟩
  apply (B.P p).inj
  funext y a
  obtain ⟨j,k⟩ := (B.link p).coord.surjective (x,y)
  have eq : (B.letter u p j a : t.R) = (B.letter v p j a : t.R) := by
    rw [← B.pitch u (j,p.2) p.1,← B.pitch v (j,p.2) p.1,e]
  unfold letter at eq
  rw [k] at eq
  exact eq
lemma tone_letter (p j a) :
    Hue t.frame (Kit.st B.desk) (site p) (fun u => (B.letter u p j a : t.R)) := by
  let v := (B.link p).coord j
  exact (hue_pi t.frame B.tray ⟨p,v.1⟩ (fun u => ((B.P p).x u v.2 a : t.R))).mpr
    ((B.P p).hue v.2 a)
lemma tone (i l a) :
    Hue t.frame (Kit.st B.desk)
      (t.site i.2 ((t.Pair B.w).cell (t.line B.w l a)))
      (t.pitch B.w (a := t.Pair B.w) i (t.line B.w l a) ∘ B.signal) := by
  let p : Port t := (l,i.2)
  rw [show (t.Pair B.w).cell (t.line B.w l a) = t.stock.color l by cases a <;> rfl]
  exact Eq.mpr (congrArg _ (funext (fun u => B.pitch u i l a))) (B.tone_letter p i.1 a)
abbrev pile : Pile t B.w (t.Pair B.w) where
  packet := ⟨B.desk.bundle,B.signal,B.inj⟩
  tone := by
    rintro i (⟨l,a⟩|⟨l,a⟩)
    · exact B.tone i l (.inl a)
    · exact B.tone i l (.inr a)
lemma starts [WAPI] (tr : t.kit.Traffic) : A.Starts B.pile where
  cost := ((div_le_iff₀ (t.Z_pos B.w)).mpr B.cost_total).trans (le_add_of_nonneg_right (by positivity))
  rate := sub_le_iff_le_add.mp ((le_div_iff₀ (t.E_pos B.w)).mpr B.rate_total)
  tag i l := by
    let p : Port t := (l,i.2)
    let v := (B.link p).coord i.1
    have c : Costume t.frame (site p) A.sku (room t) (cut t) B.desk
        (fun u => B.letter u p i.1) :=
      ((B.P p).costume v.2).carry _ (carry_pi tr B.tray ⟨p,v.1⟩)
    rwa [show t.lineLift B.w i l ∘ B.pile.packet.signal = (fun u => B.letter u p i.1) by
      funext u a
      change (t.pitch _ _ _ (B.signal u)).valMinAbs = _
      rw [pitch]
      exact recover le_rfl (c.fit.1 u) a]
end Pool
lemma pool [WAPI] (tr : t.kit.Traffic) (h : ∀ p,InStock A (site p)) : A.Initial := by
  choose r P k using h
  obtain ⟨w,l⟩ := Shard.common r
  let B : Pool A := ⟨r,w,fun p => (l p).some,P,fun p => (k p).1,fun p => (k p).2⟩
  exact ⟨B.w,B.pile,B.starts tr⟩
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Spill.Dyed
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]
variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}
variable [Finite A] {n : ℕ} {z : Sector ι} {T : SKU E.K A}
    {ideal : E.Ω → A → ZMod m} {x fog : E.Ω → A → ℤ}
    {H L r w fee : ℝ}
private abbrev readMod (m : ℕ) (i : A) (x : E.Ω → A → ℤ) := fun u => (x u i : ZMod m)
private lemma to_shade
    (est : Estate E.kit) (g : τ.Good X) (hl : 0 ≤ L) (hh : 2 ≤ H)
    (p : Peel z k n) (hw : 0 ≤ w)
    (max : ∀ i,w * (H^3)^n * Real.exp (T.width i) ≤ Real.exp L)
    (b : Fits T w x) (t : Typed k x) (color : Colorful fog)
    (live : τ.Live X x) (ghost : τ.Live X fog)
    (price : τ.H X fog ≤ fee)
    (ink : ∀ᶠ c in E.lex.charts,Inky E.a z T r c.gallery ((x+fog) ∘ c.emb))
    (fresh : n = 0 → ∀ᶠ c in E.lex.charts,∀ i,
      Crisp E.a k c.gallery (fun u => x (c.emb u) i))
    (tracks : ∀ i,Agree (fun u => ideal u i) (proj z (readMod m i (x+fog)))) :
    Shaded τ X z T r (w * (H^3)^n)
      (fee + n * (Nat.card A * (spillage L H * (E.D / E.Z)))) ideal := by
  induction p generalizing x fog w fee with
  | refl =>
    rw [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
    refine ⟨x,fog,t,b,color,live,ghost,price,
      (ink.and (fresh rfl)).mono (fun _ h => Inky.wash h.1 h.2),?_⟩
    intro i
    have tx : Typed z (readMod m i x) := t.map fun x => (x i : ZMod m)
    have cy : Colorful (readMod m i fog) := color.map fun x => (x i : ZMod m)
    specialize tracks i
    rw [show readMod m i (x+fog) = readMod m i x + readMod m i fog from
      funext fun _ => Int.cast_add ..] at tracks
    refine ((tracks.trans (proj_add z tx.color cy)).sub (proj_of_typed tx).symm).trans ?_
    apply Agree.of_eq
    rw [add_sub_cancel_left]
  | @step k f n s p ih =>
    have rise : 1 ≤ H^3 := one_le_pow₀ (by linarith)
    rw [pow_succ',← mul_assoc] at max ⊢
    obtain ⟨y,d,ty,td,by',ly,le,pr,j⟩ := s.dress est hw hl hh (fun i =>
      le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ rise)) (Real.exp_pos _).le) (max i))
      b t g live
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_left_comm,
        (add_comm) ((n:ℝ) * _)]
    have e : y + (fog + (x-y-d)) = (x+fog)-d := by abel
    refine ih (by positivity) max by' ty (color.add ((t.color.sub ty.color).sub td.color))
      ly (ghost.map₂ le (·+·)) ((fee_add g ghost le).trans (add_le_add price pr))
      ?_ (fun _ => j.mono fun _ h i => (h i).1) ?_
    · rw [e]
      filter_upwards [ink,j] with c hc h
      exact hc.discard (Y := d ∘ c.emb) (fun i => (h i).2) (s.out p.le)
    · rw [e]
      intro i
      rw [show readMod m i (x+fog-d) = readMod m i (x+fog) - readMod m i d from
        funext fun _ => Int.cast_sub ..]
      have ca : Colorful (readMod m i (x+fog)) := (t.color.add color).map fun x => (x i : ZMod m)
      have ta : Typed s.r (readMod m i d) := td.map fun x => (x i : ZMod m)
      refine (tracks i).trans ((proj_sub z ca ta.color).trans ?_).symm
      simpa only [sub_zero] using (Agree.refl (proj z (readMod m i (x+fog)))).sub
        (agree_zero.mpr (proj_orthogonal ta (s.ortho p.le)))
variable [PrismAPI] [IsGalois ℚ E.K] [Nonempty ι]
  {l : Sector ι} {δ : ℝ} {y : E.Ω → ℤ}
theorem dyed (est : Estate E.kit) (g : τ.Good X)
    (hl : 0 ≤ L) (hh : 2 ≤ H) (hw : 0 ≤ w)
    (max : ∀ i,w * (H^3)^(2 * Fintype.card ι) * Real.exp (T.width i) ≤ Real.exp L)
    (live : τ.Live X x) (live' : τ.Live X y)
    (c : Clear k T r w x) (a : Flake l y)
    (box : ∃ c w,z.carrier = rect c w) (h : Grazes k l z δ)
    (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    Shaded τ X z T (r + 2*δ) (w * (H^3)^(2 * Fintype.card ι))
      ((2 * Fintype.card ι : ℝ) * (Nat.card A * (spillage L H * (E.D / E.Z))))
      (stroke z m x y) := by
  obtain ⟨K,n,b,d,p,s,e⟩ := peel_path k l box
  have u : w * (H^3)^n ≤ w * (H^3)^(2 * Fintype.card ι) := by
    gcongr;exact one_le_pow₀ (by linarith)
  refine Shaded.mono (to_shade (x := mix x y) est g hl hh p hw
    (fun i => (mul_le_mul_of_nonneg_right u (Real.exp_pos _).le).trans (max i))
    ?_ ?_ .zero (live.map₂ live' (fun x y i => x i * y)) (live_const fun _ _ => rfl)
    (g.H_zero fun _ _ => rfl).le ?_ (fun e => (s.ne' e).elim) ?_) le_rfl u ?_
  · intro v i
    rw [mix,Int.cast_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (a.fits v)).trans (c.fits v i)
  · exact ((c.typed.mono b).pair (a.typed.mono d)).map (fun v i => v.1 i * v.2)
  · rw [add_zero]
    filter_upwards [c.lit,a.haze] with chart cx ay
    exact pmix_inky (est.forward _) cx ay h hn hs
  · intro i
    rw [add_zero]
    apply Agree.of_eq
    unfold stroke
    apply congrArg (proj z)
    exact funext fun _ => (Int.cast_mul ..).symm
  · have := div_pos E.D_pos E.Z_pos
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by unfold spillage;positivity)
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Hospitality
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum
private def chart (ι : Type) [Fintype ι] : Wind.Chart Star.scene ι :=
  ⟨_,Star.flat_chart ((Fintype.equivFin ι).toEmbedding.trans
    ⟨Fin.val,Fin.val_injective⟩)
    (r := fun _ => 0) (s := fun _ => 1) (fun _ => show (0 : Star.Ray) ≠ 1 by decide)⟩
theorem hospitality [WAPI] (h : Star.Goal) : Casting.Hospitality := by
  intro K _ _ _ _ d
  obtain ⟨C,f⟩ := from_scene K h
  choose R bank using f
  obtain ⟨k,⟨e⟩⟩ := DeskTheory.Proof.exists_estate (C := C) R
  let v : FinEmb K Beacon.two := Classical.ofNonempty
  exact ⟨{
    scene := Star.scene
    costs := C
    desk := k
    chart := chart _
    tripods := Star.tripods
    estate := e
    spirit := fun _ _ => by
      apply Call.spirit
      exact call (bank _ v)
  }⟩
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.ANG.DyeTheorem
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind Gate OAI.NumberTheory.RankCircuits DeskTheory.Proof Spectrum
private lemma tiny (x : ℝ) (eps : 0 < x) (big : 1000000 ≤ x⁻¹) :
    x⁻¹ * x⁻¹ * (x⁻¹^2 / x⁻¹^100100) ≤ x^100000 := by
  have hx : x ≤ 1 := by
    have u : 1 ≤ 1 / x := by rw [one_div];exact le_trans (by norm_num) big
    simpa using (le_div_iff₀ eps).mp u
  refine le_trans (b := x^100096) ?_ (pow_le_pow_of_le_one eps.le hx (by decide))
  apply le_of_eq
  rw [← pow_two,← mul_div_assoc,← pow_add,div_eq_iff (pow_pos (inv_pos.mpr eps) _).ne']
  rw [show x⁻¹ ^ 100100 = x⁻¹ ^ 100096 * x⁻¹ ^ (2+2) by rw [← pow_add],
      ← mul_assoc,inv_pow x 100096,mul_inv_cancel₀ (pow_pos eps _).ne',one_mul]
private lemma numbers (d : Dial) (A : Type) (card : (Nat.card A : ℝ) ≤ d.eps⁻¹) :
    ∃ H : ℝ,2 ≤ H ∧ d.eps ≤ 1/2 ∧ (d.N:ℝ) ≤ d.eps⁻¹ ∧
      (H^3)^(2 * Fintype.card (Housing.Axis d.d)) ≤ Real.exp (d.N/2) ∧
      (2 * Fintype.card (Housing.Axis d.d) : ℝ) * Nat.card A *
        spillage (2 * d.eps⁻¹) H ≤ d.eps^100000 := by
  have eps := d.eps_pos
  have large := d.d_large
  have dn := d.d_N
  have ne : (d.N:ℝ) ≤ d.eps⁻¹ := by
    have hs : d.s ≤ 1 := d.s_small.trans (by norm_num)
    have he : d.eps ≤ d.s := d.eps_s.trans (by
      simpa only [pow_one] using pow_le_pow_of_le_one d.s_pos.le hs (show 1 ≤ (1000000 : ℕ) by decide))
    calc
      _ ≤ (d.N : ℝ)^10000 := by
        simpa only [pow_one] using pow_le_pow_right₀
          (show 1 ≤ (d.N : ℝ) by linarith only [d.N_large]) (show 1 ≤ (10000 : ℕ) by decide)
      _ ≤ d.I.H := d.N_n.trans d.n_H
      _ ≤ d.I.H^10000 := by
        simpa only [pow_one] using pow_le_pow_right₀
          (show 1 ≤ d.I.H by linarith only [d.H_large]) (show 1 ≤ (10000 : ℕ) by decide)
      _ ≤ d.s⁻¹ := d.H_s
      _ ≤ _ := (inv_le_inv₀ d.s_pos eps).mpr he
  have very : 2 ≤ d.eps⁻¹ := le_trans (by norm_num) (d.N_large.trans ne)
  have hh : 2 ≤ d.eps⁻¹ ^ 100100 := by
    refine very.trans ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (show 1 ≤ d.eps⁻¹ by linarith only [very]) (show 1 ≤ (100100 : ℕ) by decide)
  have hs : d.eps ≤ 1/2 := (le_one_div eps (by norm_num)).mpr (by rw [one_div];exact very)
  have log : 0 ≤ Real.log d.eps⁻¹ := Real.log_nonneg (by linarith only [very])
  have ax : 2 * (Fintype.card (Housing.Axis d.d) : ℝ) ≤ 3*d.d := by
    simp [Housing.Axis,Housing.Tag];linarith only [large]
  have growth : ((d.eps⁻¹ ^ 100100)^3)^(2 * Fintype.card (Housing.Axis d.d)) ≤
      Real.exp (d.N/2) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    simp only [Real.log_pow]
    push_cast
    refine (mul_le_mul_of_nonneg_right ax (by positivity)).trans ?_
    let m : ℝ := max d.d (Real.log d.eps⁻¹)
    have dm : (d.d : ℝ) ≤ m := le_max_left _ _
    have lm : Real.log d.eps⁻¹ ≤ m := le_max_right _ _
    have ml := large.trans dm
    have mn : m ^ 10000 ≤ d.N := by
      rcases max_choice (d.d : ℝ) (Real.log d.eps⁻¹) with h|h
      · unfold m;rw [h];exact dn
      · unfold m;rw [h];exact d.eps_N
    have h4 := (pow_le_pow_right₀ (show 1 ≤ m by linarith only [ml])
      (show (4:ℕ) ≤ 10000 by decide)).trans mn
    have h2 : 1801800 ≤ m^2 := by nlinarith only [ml]
    have hmul := mul_le_mul dm lm log (show 0 ≤ m by linarith only [ml])
    linarith only [hmul,h4,mul_le_mul_of_nonneg_right h2 (sq_nonneg m)]
  refine ⟨_,hh,hs,ne,growth,?_⟩
  unfold spillage
  have ae := ax.trans (show (3:ℝ)*d.d ≤ d.eps⁻¹ from
    le_trans (by
      have h2 := (pow_le_pow_right₀ (show 1 ≤ (d.d : ℝ) by linarith only [large])
        (show (2:ℕ) ≤ 10000 by decide)).trans dn
      nlinarith only [large,h2]) ne)
  have big : 1000000 ≤ d.eps⁻¹ := d.N_large.trans ne
  have lin : 2*(2*d.eps⁻¹) + 8 ≤ d.eps⁻¹^2 := by nlinarith only [big]
  calc
    _ ≤ d.eps⁻¹ * d.eps⁻¹ * (d.eps⁻¹^2 / d.eps⁻¹^100100) := by
      exact mul_le_mul (mul_le_mul ae card (by positivity) (by positivity))
        (div_le_div_of_nonneg_right lin (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := tiny _ eps big
variable [WAPI] [PrismAPI] {d : Dial} {E : Studio (Housing.Axis d.d)} [IsGalois ℚ E.K]
theorem dye (est : Estate E.kit) : Dye d E := by
  intro A _ T trim side τ X k l z x y g live live' c a box grazes card sn width m _
  have eps := d.eps_pos
  obtain ⟨H,hh,hs,ne,growth,fee⟩ := numbers d A card
  refine Shaded.mono (dyed (L := 2 * d.eps⁻¹) est g (by positivity) hh sn ?_
    live live' c a box grazes eps.le hs) le_rfl (mul_le_mul_of_nonneg_left growth sn) ?_
  · intro i
    rw [mul_right_comm]
    calc _ ≤ Real.exp d.eps⁻¹ * Real.exp (d.N/2) :=
           mul_le_mul (width i) growth (by positivity) (Real.exp_pos _).le
         _ ≤ _ := by rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [ne])
  · rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (div_pos E.D_pos E.Z_pos).le
    exact fee
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.ANG.Mask.Source
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex
namespace Mask
variable {t : Theater} {A : t.Item}
abbrev Source (A : t.Item) (r : Shard) := Pallet A (Huge.source t.toDial) r 0 0
structure CheapSource {r} (P : Source A r) : Prop where
  cost : P.desk.ht ≤ A.h * t.n * (t.base * Nat.card r.label)
  rate : (A.e - t.s^10) * (t.base * Nat.card r.label) ≤ P.desk.e
lemma axes (t : Theater) : (Fintype.card (Axis t.d) : ℝ) ≤ t.s⁻¹ := by
  rw [Housing.axis_card]
  push_cast
  have k : (t.d : ℝ) ≤ t.s⁻¹ / 2 := by nlinarith only [t.wdB117_dim_big,t.d_large]
  linarith only [k,t.d_large]
lemma source [WAPI] (h : t.House) (A : t.Item) :
    ∃ (r : Shard) (P : Source A r),CheapSource P := by
  obtain ⟨I,Ω,fi,ne,d,x,cost,rate,inj,fit⟩ := A.supply
  have inj' := recover_inj (t := t) (by unfold room;positivity) (fun i => (fit i).1) inj
  obtain ⟨y,j,c,f,hue,haze⟩ := broaden (k := Huge.source t.toDial) (Huge.U_pos _)
    rfl h.estate d t.frame
  have on' (i) := (fit i).2.carry (j.comp (fun u => x u i))
  have less : d.e - y.e ≤ t.s^10 * (t.base * Nat.card I) := f.trans (by
    have log : Real.log (Nat.card Ω) ≤
        Nat.card I * (Nat.card t.Lane * (t.k * Real.log 2)) := by
      rcases Nat.eq_zero_or_pos (Nat.card Ω) with e|e
      · simp only [e,Nat.cast_zero,Real.log_zero]
        positivity
      apply le_trans (Real.log_le_log (by exact_mod_cast e)
        (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ inj')))
      rw [Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,t.log_ring]
    have hs := t.s_pos
    have hu := Huge.U_pos t.toDial
    have a := (mul_le_mul (lanes t) (width t) (by positivity) (by positivity : 0 ≤ t.s⁻¹^2))
    have v := log.trans (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
    have g : 0 ≤ 2*(Fintype.card (Axis t.d):ℝ)*(Huge.U t.toDial)⁻¹ := by positivity
    apply (mul_le_mul_of_nonneg_left v g).trans
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (axes t)
      (by norm_num : (0:ℝ) ≤ 2)) (inv_nonneg.mpr hu.le)) (by positivity))
    rw [Huge.U,inv_pow,inv_inv]
    have hh : 2*t.s^20 * t.s⁻¹^4 ≤ t.s^10 := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (t.wdB117_s_shift (by decide : 4+11 ≤ 20)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (t.wdB117_scut (by decide) (by norm_num))
    have w := mul_le_mul_of_nonneg_right (base_ge t) (Nat.cast_nonneg (α:=ℝ) (Nat.card I))
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Nat.card I)),mul_le_mul_of_nonneg_left w (pow_pos hs 10).le])
  refine ⟨⟨I⟩,⟨Ω,y,x,fun i => ⟨⟨on' i,fun _ => haze _⟩,
    fun u a => by simpa using (fit i).1 u a⟩,fun _ _ =>
    hue.by_eq (fun _ _ e => by cases e;rfl),inj'⟩,⟨c.trans (cost.trans ?_),?_⟩⟩
  · exact le_of_eq (by ring)
  · change (A.e - t.s^10) * (t.base * Nat.card I) ≤ y.e
    linarith only [less,rate]
lemma CheapSource.nn {r} {P : Source A r} (h : CheapSource P) :
    0 ≤ A.h := by
  have x := zero_lt_one.trans_le (base_ge t)
  have y : (0:ℝ) < Nat.card r.label := Nat.cast_pos.mpr Nat.card_pos
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (P.desk.ht_nonneg.trans h.cost) (mul_pos x y)) t.n_pos
end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Request
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z : Roost) {x y : (fixed Real)} {s : Slot}
open Flux
theorem legal_quote : Legal z.quote := legal_ieval_const z.sheet.ask
private abbrev cart117 (v w:View) (f:(z.piece.plates v .big).Cart) :
    (z.piece.plates w .solo).Cart:=f
abbrev ask : Request z.high where
  V := z.H.V 1
  guards := z.Guards
  guardMap := z.guard
  K := z.K
  small := z.highK
  tests := z.Tests
  src j := z.H.Load (z.quote j)
  tube j := z.duct (z.quote j) (z.cart117 .mid .high (z.order j))
  rate j := z.H.G.res (z.quote j).floor
  target j := z.H.G.res (z.M.target (z.quote j))
lemma bareV (x) : Bare (m := z.high) (z.H.V x) :=
  ⟨z.H.ht_v x,z.H.ht_den⟩
lemma bareLoad (c) : Bare (m := z.high) (z.H.Load c) :=
  (((z.bareV _).pow _).prod (z.bareV _)).prod (z.bareV _)
lemma dimV : (z.H.V 1).dim = 1 := by
  rw [z.H.dim_V_mass (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩),Scale.res_one,show z.H.unit = 1 from rfl,mul_one]
lemma dimTotal : z.total.dim = z.H.G.res (Ej 12) := by
  rw [Obj.dim_pi (fun _ : Chorus => z.H.V 1) (legal_fun fun J _ _ => legal_auto (z.H.V 1) J),Scale.sum_const,z.dimV,mul_one,card_chorus]
lemma price (j : z.Tests) (Y : z.total.Sub) :
    z.ask.price j Y =
      z.toll (z.quote j) (z.cart117 .mid .high (z.order j)) ⊥ - z.toll (z.quote j) (z.cart117 .mid .high (z.order j)) Y - z.ask.rate j * Y.dim :=
  rfl
private lemma ej117 {i j:ℕ}(h:i<j):EjS i<EjS j:=
  fun k=>Ej_gap h (Grow.change (Grow.change (EjS_cmp j).2 k) (EjS_cmp i).1)
private theorem floor117 (j:ℕ) (i:ℕ):(EjS i).Mod (Slack j):=by
  apply Grow.change _ (EjS_cmp i).2
  apply Grow.base_of_le
  rw [abs_of_pos (Slack_positive _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le i))]
  exact (Slack_growth j).2.2.1.trans (by rw [Slack_zero,←Ej_zero];exact (Ej_trigger i).1)
private theorem simple117 {G g:Scale} {x:Hy ℝ} (e:g≤G) (h:g.Mod x):g.Mod (G.res x).val:=
  AlmostEq.bounded (AlmostEq.symm (show AlmostEq g.v x (G.res x).val from
    Scale.Tiny.mono (Scale.res_approx (h.mono e)) e)) h
private theorem inv117 {g:Scale} {x:Hy ℝ} (p:0<x) (h:g.Mod x⁻¹): ¬g.Tiny x:=by
  intro v
  have k:=v.mul_mod h
  rw [mul_inv_cancel₀ p.ne'] at k
  exact k g.mod_one
private theorem numerics (G : Scale) (ge : compileScale ≤ G) (f a b : (fixed Real))
    (h : b ≤ f + a / 10000)
    (fl : 0 ≤ f ∧ f ≤ Slack 580000000)
    (target : (Slack 580000000)⁻¹ ≤ a ∧ a ≤ Slack 580000000)
    (cb : |b| ≤ 2 * Slack 580000000) :
    0 < G.res a ∧ compileScale.Mod (G.res a).val ∧ ¬compileScale.Tiny (G.res a).val ∧
    payScale.Mod (G.res f).val ∧ G.res b ≤ G.res f + G.res a / 1000 := by
  have pos:0<a:=(inv_pos.mpr (Slack_positive _)).trans_le target.1
  have S:=floor117 580000000 5
  have ma:=S.of_between pos.le target.2
  have mi:=S.of_between (inv_pos.mpr pos).le ((inv_le_comm₀ pos (Slack_positive _)).mpr target.1)
  have mf:=S.of_between fl.1 fl.2
  have mb:compileScale.Mod b:=Grow.trans (Grow.of_abs_le (cb.trans (le_abs_self _))) ((B35.twoMod _).mul S)
  have na:¬compileScale.Tiny (G.res a).val:=by
    intro h
    have j:compileScale.Tiny (a-(G.res a).val):=Scale.Tiny.mono (Scale.res_approx (ma.mono ge)) ge
    have k:=j.add h
    rw [sub_add_cancel] at k
    exact inv117 pos mi k
  have pa:0<G.res a:=by
    refine lt_of_le_of_ne (B35.nonneg (ma.mono ge) pos.le) ?_
    intro e
    rw [←e,Scale.R.val_zero] at na
    exact na compileScale.tiny_zero
  refine ⟨pa,simple117 ge ma,na,(simple117 ge mf).mono (ej117 (by decide:5<14)).le,?_⟩
  have mr:= (ma.mono ge).of_between (show 0≤a/1000 from by positivity) (div_le_self pos.le (by norm_num))
  have v:=(Scale.res_le_iff (mb.mono ge) ((mf.mono ge).add mr)).mpr
    (AlmostLE.of_le (show b≤f+a/1000 by linarith only [h,pos]))
  have m:G.Mod 1000:=G.mod_std 1000
  have k:¬G.Tiny 1000:=fun t=>t (Grow.of_abs_le (by norm_num))
  rw [Scale.res_add (mf.mono ge) mr,Scale.res_div (ma.mono ge) m k,Scale.res_ofNat] at v
  exact v
lemma target_ok (j : z.Tests) :
    0 < z.ask.target j ∧ compileScale.Mod (z.ask.target j).val ∧
    ¬compileScale.Tiny (z.ask.target j).val ∧ payScale.Mod (z.ask.rate j).val ∧
    z.H.G.res (z.M.cashBound (z.quote j)) ≤ z.ask.rate j + z.ask.target j / 1000 :=
  numerics z.H.G (ej117 (by decide:5<50)).le _ _ _ (z.mesh.slack (z.client j))
    (z.mesh.floor (z.client j)) (z.mesh.target (z.client j)) (z.cash_abs (z.client j))
set_option synthInstance.maxSize 2048 in
lemma top_bound (j : z.Tests) :
    z.ask.price j (⊤ : z.total.Sub) ≤ (z.ask.target j / 1000) * z.total.dim := by
  rw [price,z.toll_floor (z.client j),Obj.Sub.dim_top,z.dimTotal]
  have s := z.upper_sale (z.client j) (z.filled j)
  have b := (z.target_ok j).2.2.2.2
  have nn : 0 ≤ z.toll (z.quote j) (z.cart117 .mid .high (z.order j)) ⊤ := charge_nonneg _
  linarith [mul_le_mul_of_nonneg_left (s.trans b) (show 0 ≤ z.H.G.res (Ej 12) by rw [← z.dimTotal]; exact Obj.dim_nonneg _)]
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Threshold
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z : Roost) {x y : (fixed Real)} {s : Slot}
open Flux
lemma dim_enter (Y : z.total.Sub) : Carry Y.dim (z.enter Y).dim := z.line.dim_send Y
lemma leak_enter (Y Y' : z.total.Sub) : Carry (Y.leak Y') ((z.enter Y).leak (z.enter Y')) := by
  rw [Obj.Sub.leak,Obj.Sub.leak]
  unfold enter
  erw [←z.line.send_inf Y Y']
  exact (z.dim_enter Y).sub (z.dim_enter (Y ⊓ Y'))
lemma enter_attuned {Y : z.total.Sub} (h : z.ask.Sync Y) : z.lit.Attuned (z.enter Y) := by
  apply z.play
  · exact Carry.tiny (z.line.ht_send Y) h.1
  · intro i;apply Obj.Sub.leak_eq_zero.mp
    have r:z.line.Runs z.line (z.guard i) (z.shadow i):=z.runs_guard i
    unfold Relay.Runs at r
    rw [←r,enter]
    erw [←z.line.send_image z.line (z.guard i) Y]
    exact (z.leak_enter _ _).tiny (h.2 i)
abbrev extend (Y : z.total.Sub) : z.M.C.Zone z.M.w := (z.lit.spread (z.enter Y)).zone
theorem legal_extend : Legal z.extend := by
  exact legal_fun fun J _ h=>(Obj.Sub.legal_zone.map (legal_auto (z.lit.hub) J)).app
    (z.lit.legal_spread.map (z.line.legal_send.map h))
lemma extend_mono : Monotone z.extend := fun _ _ h =>
  Obj.Sub.zone_le.mpr (z.lit.spread_mono (z.line.send_mono h))
lemma extend_radix {Y} (h : z.ask.Sync (Y : z.total.Sub)) :
    RadixSync z.lit.grid z.lit.W (z.extend Y) :=
  (z.enter_attuned h).radix
lemma dim_extend (Y : z.total.Sub) : Carry Y.dim (z.M.mass (z.extend Y)) := by
  rw [extend,z.lit.spread_mass]
  exact z.dim_enter Y
lemma toll_carry {Y : z.total.Sub} (h : z.ask.Sync Y) (j : z.Tests) :
    Carry (z.toll (z.quote j) (z.cart117 .mid .high (z.order j)) Y)
      (z.M.costCart (z.quote j) (z.order j) (z.extend Y)) := by
  have a := z.enter_attuned h
  rw [extend,← Marquee.probe_eq (z.client j) a.full a.level]
  exact z.toll_corr (z.client j) (z.filled j) Y
lemma target_carry (j : z.Tests) :
    Carry (z.ask.target j) (z.M.G.res (z.M.target (z.quote j))) :=
  Carry.res z.zoom.le ((floor117 580000000 17).of_between
    ((inv_pos.mpr (Slack_positive _)).le.trans (z.mesh.target (z.client j)).1) (z.mesh.target (z.client j)).2)
variable {Y Y' : z.total.Sub}
variable (h : z.ask.Sync Y) (h' : z.ask.Sync Y') (le : Y ≤ Y')
def span : Span z.M where
  L := z.extend Y
  U := z.extend Y'
  le := z.extend_mono le
  syncL := (z.extend_radix h).toSync
  syncU := (z.extend_radix h').toSync
lemma amount_carry : Carry (Y'.dim - Y.dim) (z.span h h' le).amount :=
  (z.dim_extend _).sub (z.dim_extend _)
private lemma fees {R : Type*} [CommRing R] (F a b r x y : R) :
    (F - b - r * y) - (F - a - r * x) = (a - b) - r * (y-x) := by ring
lemma gain_carry (j : z.Tests) :
    Carry (z.ask.price j Y' - z.ask.price j Y) ((z.span h h' le).gain (z.quote j) (z.order j)) := by
  have rate : Carry (z.ask.rate j) (z.M.G.res (z.quote j).floor) :=
    Carry.res z.zoom.le ((floor117 580000000 17).of_between (z.mesh.floor (z.client j)).1 (z.mesh.floor (z.client j)).2)
  rw [z.price,z.price,fees]
  exact ((z.toll_carry h j).sub (z.toll_carry h' j)).sub (rate.mul (z.amount_carry h h' le))
private lemma compare_fee {x y : View.high.level.R} {g : View.mid.level.R}
    (a : Carry (y-x) g) (b : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Ej 12) (0) (g.val))) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (feeScale.v) (x.val) (y.val)) := by
  unfold Carry at a
  rw [Scale.R.val_sub] at a
  have v:AlmostEq feeScale.v (y.val-x.val) g.val:=
    Scale.Tiny.mono (G:=EjS 17) (x:=y.val-x.val-g.val) a (ej117 (by decide:10<17)).le
  have w:AlmostLE feeScale.v 0 g.val:=by
    intro q
    apply b
    exact Grow.change q (Grow.change (show EjS 10 ≤ EjS 12 from (ej117 (by decide)).le) (EjS_cmp 12).1)
  have l:=AlmostLE.trans w (AlmostEq.le (AlmostEq.symm v))
  unfold AlmostLE at l
  rw [zero_sub,neg_sub] at l
  exact l
include h h' le in
lemma price_mono (j : z.Tests) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (feeScale.v) ((z.ask.price j Y).val) ((z.ask.price j Y').val)) :=
  compare_fee (z.gain_carry h h' le j)
    (z.ready.watered.gainLaw _ _ _ (z.client j) (z.filled j))
lemma grid_span : (z.span h h' le).Grid z.lit.grid :=
  fun _ => ⟨(z.extend_radix h).strut _,(z.extend_radix h').strut _⟩
private lemma loose {g a : View.mid.level.R} {t : (fixed Real)} (ta : 0 ≤ t)
    (_tb : t ≤ Slack 580000000) (ha : 1 ≤ a)
    (b : g ≤ 10 * (View.mid.level.res t) * a) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Slack 600000000) ((g/a).val) (50 * t)) := by
  have : g/a ≤ 10 * (View.mid.level.res t) := (div_le_iff₀ (by linarith)).mpr b
  have h:=(Scale.R.val_le.mpr this)
  rw [Scale.R.val_mul,Scale.R.val_ofNat] at h
  have mt:=(floor117 580000000 17).of_between ta _tb
  have y:AlmostEq (EjS 17).v (10*(View.mid.level.res t).val) (10*t):=by
    change (EjS 17).Tiny (10*(View.mid.level.res t).val-10*t)
    rw [←mul_sub,mul_comm]
    exact Scale.Tiny.mul_mod (AlmostEq.symm (Scale.res_approx mt)) ((EjS 17).mod_std 10)
  have k:AlmostLE (EjS 17).v (g/a).val (50*t):=
    AlmostLE.trans (AlmostLE.of_le h) (AlmostLE.trans (AlmostEq.le y) (AlmostLE.of_le (by linarith)))
  intro e
  exact k (Grow.change e (floor117 600000000 17))
lemma mint (pos : 1 ≤ Y'.dim - Y.dim)
    (pay : ∀ j : z.Tests,z.ask.price j Y' - z.ask.price j Y ≤
      10 * z.ask.target j * (Y'.dim - Y.dim)) : (z.span h h' le).Mint z.sheet := by
  have a := z.amount_carry h h' le
  have ha := Carry.one.mono a pos
  refine ⟨z.net.1,lt_of_lt_of_le zero_lt_one ha,?_,fun j => ?_⟩
  · have k:=Scale.R.val_le.mpr ha
    rw [Scale.R.val_one] at k
    exact Grow.of_abs_le (by rw [abs_one]; exact k.trans (le_abs_self _))
  · refine ⟨_,z.saturated j,?_⟩
    have t := z.mesh.target (z.client j)
    exact loose (t := z.M.target (z.quote j)) ((inv_pos.mpr (Slack_positive _)).le.trans t.1) t.2 ha ((z.gain_carry h h' le j).mono
      (((Carry.ofNat 10).mul (z.target_carry j)).mul a) (pay j))
set_option maxHeartbeats 26000 in
structure Dressed : Prop where
  plain_V : Plain z.pool z.ask.V
  plain_den : ∃ d : ∀ j,z.pool.Paint (z.ask.src j).wire,
    Legal d ∧ ∀ j,(d j).read z.high = (z.ask.src j).den
  plain_guard : ∃ d : z.Guards → z.pool.Paint ((HX.Obj.prod (z.ask.V) (z.ask.V))).wire,
    Legal d ∧ ∀ i,(d i).read z.high = (z.guard i).graph.zone
  plain_tube : ∃ d : ∀ j,z.pool.Paint ((HX.Obj.prod (z.ask.src j) (z.ask.V.pow z.K))).wire,
    Legal d ∧ ∀ j,(d j).read z.high = (z.ask.tube j).graph.zone
lemma tests_small : menuScale.Small z.Tests :=
  ⟨inferInstance,by
    have m:Grow (Slack 550000000) (Slack 580000000) 1:=
      Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much (Slack_gap (by decide:550000000<580000000))).abs_lt.le
    exact Scale.Mod.of_between (m.change (SlackS_cmp _).2) (trop_hnatCast _) z.sheet.small⟩
lemma columns_small : payScale.Small z.K :=
  Scale.small_hFin z.ports_mod
lemma legal_src : Legal (fun j => z.H.Load (z.quote j)) :=
  legal_fun fun _ _ h=>z.H.legal_load.map (z.legal_quote.map h)
section
private abbrev hv117 (v:View):=z.piece.plates v .solo
private local instance kv117 (v:View):v.level.Small z.K:=z.midK.mono v.range.1
private abbrev ductV117 (v:View) (c) (f:(z.hv117 v).Cart):
    HX.Hom ((z.hv117 v).Load c) (((z.hv117 v).V 1).pow z.K):=
  (z.marquee v .solo).tube c f
set_option maxHeartbeats 26000 in
private lemma legV117 (v:View):Legal (z.ductV117 v):=
  (z.marquee v .solo).legal_tube
set_option maxHeartbeats 26000 in
private lemma legC117 (v w:View) (A:NSA.Obj.{0}) (f:NSA.Arr A (z.piece.plates v .big).Cart):
    Legal (fun i:A=>z.cart117 v w (f i)):=legal_ieval_const f
set_option maxHeartbeats 28000 in
private lemma ep117 (v:View) {c:Quote} (h:(z.hv117 v).Client c) (f:(z.hv117 v).Cart):
    (z.ductV117 v c f).Surjective:=(z.marquee v .solo).tube_surj h f
set_option maxHeartbeats 28000 in
private lemma go117 (v w:View) {c:Quote} {f:(z.piece.plates v .big).Cart}
    (g:(z.piece.plates v .big).Filled c f):
    (z.piece.plates w .solo).Filled c (z.cart117 v w f):=g
end
set_option maxHeartbeats 28000 in
lemma legal_duct :
    Legal (z.duct) := z.legV117 .high
set_option maxHeartbeats 28000 in
lemma legal_tube : Legal z.ask.tube :=
  legal_fun fun _ _ h=>(z.legal_duct.map (z.legal_quote.map h)).app ((z.legC117 .mid .high z.Tests z.order).map h)

lemma legal_rate : Legal (fun j => z.H.G.res (z.quote j).floor) := by
  refine Scale.legal_res_of_mod (legal_fun fun I _ p=>?_) ?_
  · have q:=z.legal_quote.map p
    have s:=Lift.plot_map QuoteData.s q
    have b:=Lift.plot_map Stamp.toBand s
    have t:=Lift.plot_map Stamp.t s
    have mu:=Lift.plot_map₂ (fun x y:ℝ=>x*y) t (Lift.plot_map Band.ell b)
    have nu:=Lift.plot_map₂ (fun x y:ℝ=>x*y) t (Lift.plot_map₂ (fun x y:ℝ=>x-y)
      (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.a b))
      (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.b b)))
    exact Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map₂ (fun x y:ℝ=>x-y) (Lift.plot_map QuoteData.y q) mu) nu
  · intro j
    exact (floor117 580000000 50).of_between (z.mesh.floor (z.client j)).1 (z.mesh.floor (z.client j)).2
lemma legal_target : Legal (fun j => z.H.G.res (z.M.target (z.quote j))) := by
  refine Scale.legal_res_of_mod (legal_fun fun I _ p=>?_) ?_
  · have s:=Lift.plot_map QuoteData.s (z.legal_quote.map p)
    have b:=Lift.plot_map Stamp.toBand s
    have t:=Lift.plot_map Stamp.t s
    have nu:=Lift.plot_map₂ (fun x y:ℝ=>x*y) t (Lift.plot_map₂ (fun x y:ℝ=>x-y)
      (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.a b))
      (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.b b)))
    have k:=Lift.plot_map Real.log (Lift.plot_map₂ (fun x y:ℝ=>x/y)
      (legal_auto (2:Hy ℝ) I) (Lift.plot_map Band.ell b))
    exact Lift.plot_map₂ (fun x y:ℝ=>x*y) (legal_auto (z.M.K0/100) I)
      (Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map₂ (fun x y:ℝ=>x*y) t nu) k)
  · intro j
    have h:=z.mesh.target (z.client j)
    exact (floor117 580000000 50).of_between ((inv_pos.mpr (Slack_positive _)).le.trans h.1) h.2
set_option synthInstance.maxSize 2048 in
lemma valid (p : z.Dressed) : z.ask.Valid z.pool where
  bareV := z.bareV _
  dim_mod := by change compileScale.Mod (z.H.V 1).dim.val;rw [dimV,Scale.R.val_one];exact compileScale.mod_one
  dim_visible := by change ¬ compileScale.Tiny (z.H.V 1).dim.val;rw [dimV,Scale.R.val_one];exact fun h=>h compileScale.mod_one
  guards_small := z.guards_small
  columns_small := z.columns_small
  tests_small := z.tests_small
  exists_test := z.sheet.nonempty
  legal_guard := z.legal_guard
  legal_src := z.legal_src
  legal_tube := z.legal_tube
  legal_rate := z.legal_rate
  legal_target := z.legal_target
  target_pos j := (z.target_ok j).1
  target_mod j := (z.target_ok j).2.1
  target_visible j := (z.target_ok j).2.2.1
  rate_mod j := (z.target_ok j).2.2.2.1
  epi j := z.ep117 .high (z.upstairs (z.client j)) (z.cart117 .mid .high (z.order j))
  bare_src j := z.bareLoad _
  price_top := z.top_bound
  price_mono j _ _ a b g := z.price_mono a b g j
  plain_V := p.plain_V
  plain_den := p.plain_den
  plain_guard := p.plain_guard
  plain_tube := p.plain_tube
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Box
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z : Roost) {x y : (fixed Real)} {s : Slot}
open Flux
variable {c : Quote}
def velvetClose (h : z.H.Client c) : z.DressH (z.H.closeUp c) :=
  Dress.move ( (z.velvetVx (h.live.mu.pass z.upper.stage (AlmostLE.of_le ((le_add_of_nonneg_right zero_le_one).trans h.live.offstage.ports)))).copair
    (z.velvetVx (z.H.pass_cursor h.live.mu.1 (z.upper.cuff_width h) z.upper.stage
      (show (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE _ (c.s.mu + z.H.cuff c) _) from by unfold Params.cuff;rw [add_comm,sub_add_cancel];exact AlmostLE.refl _)))) rfl
def velvetCol (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) (i : Quota) :
    z.DressH ((z.H.br c.s (f i)).comp (z.H.ev c.s c.x)) :=
  (z.velvetBr h.live ((hf i).cheap h (h.wide rfl).2)).comp
    (z.velvetEv h.live.offstage (h.wide rfl).1.width)
section
variable (u:Plates true)
set_option maxHeartbeats 26000 in
private lemma plotMat117 {W:Probe} {v:W→Hy ℕ} (hn:Plot v):
   Plot (fun i=>u.natMat (v i)):=by
 unfold Params.natMat
 exact (Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K)×Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2)
 (Transfer.Prog.plot_push ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_:(_:(_:PUnit.{1})×StationField)×Type)×Type)
 (fun ρ=>ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>Type) (GermKit.U.standard Type)
 (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty u.k) u.L) u.L) W) (Transfer.Prog.plot_read ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ρ.1.2.K) (fun ρ => ↑ρ.2)
 (Transfer.Prog.plot_push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty u.k) W) hn))) (legal_auto 1 W)))
end
private theorem pmove117 {u:Input} {m:Mill u} {r:Pool u} {P:Probe} {X Y:P→m.C.Obj}
    {f g:∀i,HX.Hom (X i) (Y i)} {a:∀i,Dress r (f i)}
    (p:Plot a) (e:∀i,f i=g i):Plot (fun i=>(a i).move (e i)):=p
private theorem compose117 {u:Input} {m:Mill u} {r:Pool u} {P:Probe} {X Y Z:P→m.C.Obj}
    {f:∀i,HX.Hom (X i) (Y i)} {g:∀i,HX.Hom (Y i) (Z i)}
    {a:∀i,Dress r (f i)} {b:∀i,Dress r (g i)}
    (x:Plot X) (y:Plot Y) (w:Plot Z) (hf:Plot f) (hg:Plot g) (pa:Plot a) (pb:Plot b):
    Plot (fun i=>(b i).comp (a i)):=
  (((((((Dress.legal_comp (r:=r) (m:=m)).map x).app y).app w).app hf).app hg).app pb).app pa
set_option maxHeartbeats 110000 in
theorem legal_velvetClose : Legal (@velvetClose z) := by
  refine legal_fun fun _ c a=>plot_fun fun J r h _=>?_
  have s:=Lift.plot_map QuoteData.s (a.reindex r)
  have u:=Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t s) (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand s))
  have p:=legal_auto (z.H.ports:Hy ℝ) J
  have f:=Lift.plot_map₂ (· - ·) p u
  have m:=plotMat117 z.H (Lift.plot_map₂ (fun (v:ℝ) (q:ℕ)=>(2:ℕ)^⌊v*q/Real.log 2⌋₊) u (legal_auto z.H.n J))
  have t:=z.H.toSheets.legal_V
  have y:=(((z.legal_velvetVx.map u).app p).app (legal_auto 1 J)).app (plot_proof fun i=>
    (h i).live.mu.pass z.upper.stage (AlmostLE.of_le ((le_add_of_nonneg_right zero_le_one).trans (h i).live.offstage.ports)))
  have b:=(((z.legal_velvetVx.map f).app p).app m).app (plot_proof fun i=>
    z.H.pass_cursor (h i).live.mu.1 (z.upper.cuff_width (h i)) z.upper.stage
      (show AlmostLE _ ((c (r i)).s.mu+z.H.cuff (c (r i))) _ from by
        unfold Params.cuff; rw [add_comm,sub_add_cancel];exact AlmostLE.refl _))
  unfold velvetClose
  apply pmove117
  exact (((((((Dress.legal_copair (m:=(z.fuel .high).toMill) (r:=z.pool)).map (t.map u)).app (t.map p)).app
    (t.map f)).app (((z.H.legal_vx.map u).app p).app (legal_auto 1 J))).app
    (((z.H.legal_vx.map f).app p).app m)).app y).app b
set_option maxHeartbeats 110000 in
theorem legal_velvetCol : Legal (@velvetCol z) := by
  refine legal_fun fun _ c a=>plot_fun fun _ u h _=>plot_fun fun _ v f b=>plot_fun fun _ w l _=>plot_fun fun J r j d=>?_
  have q:=(((a.reindex u).reindex v).reindex w).reindex r
  have s:=Lift.plot_map QuoteData.s q
  have x:=Lift.plot_map QuoteData.x q
  have ev:=(((z.legal_velvetEv.map x).app s).app (plot_proof fun i=>(h (v (w (r i)))).live.offstage)).app
    (plot_proof fun i=>((h (v (w (r i)))).wide rfl).1.width)
  have g:=(((legal_ieval.map (legal_auto Quota J)).app (legal_auto z.H.branch J)).app
    ((b.reindex w).reindex r)).app d
  have br:=(((z.legal_velvetBr.map s).app g).app (plot_proof fun i=>(h (v (w (r i)))).live)).app
    (plot_proof fun i=>(l (r i) (j i)).cheap (h (v (w (r i)))) ((h (v (w (r i)))).wide rfl).2)
  have y:=z.H.toSheets.legal_X.map s
  exact compose117 (m:=(z.fuel .high).toMill) (r:=z.pool) (z.H.toSheets.legal_V.map x) y y
    ((z.H.legal_ev.map s).app x) ((z.H.legal_br.map s).app g) ev br
set_option synthInstance.maxSize 2048 in
private lemma copy117 {u:Input} {m:Mill u} {r:Pool u} {P:Probe} {X Y:P→m.C.Obj}
  {I:NSA.Obj.{0}} [u.G.Small I] {g:∀i,I→HX.Hom (X i) (Y i)}
  {d:∀i,Canvas r (Y i)} {a:∀i,∀j,Dress r (g i j)}
  (x:Plot X) (y:Plot Y) (pg:Plot g) (pd:Plot d) (pa:Plot a)
  (lg:∀i,Legal (g i)) (la:∀i,Legal (a i)):
  Plot (fun i=>Dress.copi (d i) (a i) (lg i) (la i)):=by
  exact (((((((((Dress.legal_copi (m:=m) (r:=r)).map x).app y).app (legal_auto I P)).app
    (plot_proof fun _=>(inferInstance:u.G.Small I))).app pg).app pd).app pa).app
    (plot_proof lg)).app (plot_proof la)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 33000 in
private lemma cneg117 {u:Input} {m:Mill u} {r:Pool u} {P:Probe} {X Y Z:P→m.C.Obj}
  {I:NSA.Obj.{0}} [u.G.Small I] {g:∀i,I→HX.Hom (X i) (Y i)}
  {d:∀i,Canvas r (Y i)} {a:∀i,∀j,Dress r (g i j)}
  {f:∀i,HX.Hom (Z i) (Y i)} {b:∀i,Dress r (f i)}
  (x:Plot X) (y:Plot Y) (z:Plot Z) (pg:Plot g) (pd:Plot d) (pa:Plot a)
  (lg:∀i,Legal (g i)) (la:∀i,Legal (a i)) (pf:Plot f) (pb:Plot b):
  Plot (fun i=>(Dress.copi (d i) (a i) (lg i) (la i)).neg.copair (b i)):=by
  have co:=copy117 (m:=m) (r:=r) x y pg pd pa lg la
  have W:=legal_auto I P
  have A:=plot_proof (I:=P) (fun _=>(inferInstance:u.G.Small I))
  have k:=((Obj.legal_pow.map x).app W).app A
  have j:Plot (fun i=>fun _ : I=>X i):=plot_fun fun _ t _ _=>x.reindex t
  have B:Plot (fun i=>Hom.copi (A:=fun _ : I=>X i) (g i)):=((((Hom.legal_copi.map W).app A).app y).app j).app pg
  have n:=((((Dress.legal_neg (m:=m) (r:=r)).map k).app y).app B).app co
  exact (((((((Dress.legal_copair (m:=m) (r:=r)).map k).app y).app z).app
    (((Hom.legal_neg.map k).app y).app B)).app pf).app n).app pb
private lemma ic117 {a:Bool} (p:Plates a) (s:Slot) (x:Hy ℝ) (f:p.Cart):
    Legal (fun i:Quota=>(p.br s (f i)).comp (p.ev s x)):=by
  refine legal_fun fun J _ g=>?_
  have b:=(p.legal_br.map (legal_auto s J)).app ((legal_ieval_const f).map g)
  exact ((((Hom.legal_comp.map (legal_auto (p.V x) J)).app (legal_auto (p.X s) J)).app
    (legal_auto (p.X s) J)).app b).app (legal_auto (p.ev s x) J)
private lemma cc117 (h:z.H.Client c) {f:z.H.Cart} (hf:z.H.Filled c f) :
    Legal (z.velvetCol h hf):=by
  exact (((z.legal_velvetCol.app (legal_all c)).app (fun _=>plot_proof fun _=>h)).app
    (legal_all f)).app (fun _=>plot_proof fun _=>hf)
def velvetIssue (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    z.DressH (z.H.issueCols c f) :=
  Dress.move ((Dress.copi (z.velvet h.live.mu) (z.velvetCol h hf) (ic117 z.H c.s c.x f) (z.cc117 h hf)).neg.copair
    (z.velvetEv h.live.offstage (h.wide rfl).2.width)) rfl
def velvetTube (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    z.DressH (z.upper.tube c f) :=
  Dress.move (z.velvetUnsay.comp ((z.velvetClose h).comp ((z.velvetIssue h hf).twin
    (Dress.id (z.velvet (z.upper.cuff_width h)))))) rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 110000 in
theorem legal_velvetIssue : Legal (@velvetIssue z) := by
  refine legal_fun fun _ c a=>plot_fun fun _ r h _=>plot_fun fun _ t f b=>plot_fun fun J v l _=>?_
  have q:=((a.reindex r).reindex t).reindex v
  have s:=Lift.plot_map QuoteData.s q
  have x:=Lift.plot_map QuoteData.x q
  have y:=Lift.plot_map QuoteData.y q
  have X:=z.H.toSheets.legal_V.map x
  have Y:=z.H.toSheets.legal_X.map s
  have m:=Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t s) (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand s))
  have e:=(z.legal_velvet.map m).app (plot_proof fun i=>(h (t (v i))).live.mu)
  have W:=legal_auto Quota J
  have A:=plot_proof (I:=J) (fun _=>(inferInstance:z.H.G.Small Quota))
  have d:=(((z.legal_velvetCol.map q).app (plot_proof fun i=>h (t (v i)))).app (b.reindex v)).app (plot_proof l)
  have g:Plot (fun i=>fun j:Quota=>(z.H.br (c (r (t (v i)))).s (f (v i) j)).comp
    (z.H.ev (c (r (t (v i)))).s (c (r (t (v i)))).x)):=by
    refine plot_fun fun I u _ k=>?_
    have B:=(b.reindex v).reindex u
    have F:=(((legal_ieval.map (legal_auto Quota I)).app (legal_auto z.H.branch I)).app B).app k
    have R:=s.reindex u
    exact ((((Hom.legal_comp.map (X.reindex u)).app (Y.reindex u)).app (Y.reindex u)).app
      ((z.H.legal_br.map R).app F)).app ((z.H.legal_ev.map R).app (x.reindex u))
  have E:=(((z.legal_velvetEv.map y).app s).app (plot_proof fun i=>(h (t (v i))).live.offstage)).app
    (plot_proof fun i=>((h (t (v i))).wide rfl).2.width)
  unfold velvetIssue
  apply pmove117
  exact cneg117 (m:=(z.fuel .high).toMill) (r:=z.pool) (I:=Quota) X Y
    (z.H.toSheets.legal_V.map y) g e d (fun i=>ic117 z.H (c (r (t (v i)))).s (c (r (t (v i)))).x (f (v i)))
    (fun i=>z.cc117 (h (t (v i))) (l i)) ((z.H.legal_ev.map s).app y) E
set_option maxHeartbeats 93000 in
theorem legal_velvetTube : Legal (@velvetTube z) := by
  refine legal_fun fun _ c a=>plot_fun fun _ r h _=>plot_fun fun _ t f b=>plot_fun fun I v l _=>?_
  have k:=((a.reindex r).reindex t).reindex v
  have q:=Lift.plot_map QuoteData.s k
  have u:=Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t q) (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand q))
  have p:=legal_auto (z.H.ports:Hy ℝ) I
  have F:=Lift.plot_map₂ (· - ·) p u
  have x:=Lift.plot_map QuoteData.x k
  have y:=Lift.plot_map QuoteData.y k
  have V:=z.H.toSheets.legal_V
  have W:=legal_auto Quota I
  have A:=plot_proof (I:=I) (fun _=>(inferInstance:z.H.G.Small Quota))
  have w:=((Obj.legal_pow.map (V.map x)).app W).app A
  have d:=(Obj.legal_prod.map w).app (V.map y)
  have T:=V.map F
  have U:=z.H.toSheets.legal_X.map q
  have j:=(Obj.legal_prod.map U).app T
  have b':=b.reindex v
  have val:=((legal_ieval.map W).app (legal_auto z.H.branch I)).app b'
  have L:=(((((z.H.legal_emitCols.map W).app A).app q).app x).app y).app val
  have f':=Hom.legal_id.map T
  have g:=(((((Hom.legal_prod.map d).app U).app T).app T).app L).app f'
  have e:=((z.H.legal_linkUp.map u).app F).app p
  have D:=z.H.legal_load.map k
  have M:=V.map p
  have C:=((((Hom.legal_comp.map D).app j).app M).app e).app g
  have H:=plot_proof (I:=I) (fun i=>h (t (v i)))
  have ic:=(((z.legal_velvetIssue.map k).app H).app b').app (plot_proof l)
  have cw:=(z.legal_velvet.map F).app (plot_proof fun i=>z.upper.cuff_width (h (t (v i))))
  have idc:=((Dress.legal_id (m:=(z.fuel .high).toMill) (r:=z.pool)).map T).app cw
  have N:=((((((((Dress.legal_twin (m:=(z.fuel .high).toMill) (r:=z.pool)).map d).app U).app T).app T).app
    L).app f').app ic).app idc
  have J:=compose117 (m:=(z.fuel .high).toMill) (r:=z.pool) D j M g e N ((z.legal_velvetClose.map k).app H)
  unfold velvetTube
  apply pmove117
  exact compose117 (m:=(z.fuel .high).toMill) (r:=z.pool) D M (legal_auto ((z.H.V 1).pow z.H.Ports) I)
    C (legal_auto z.upper.unsay I) J (legal_auto z.velvetUnsay I)
section
private local instance kvb117 (v:View):v.level.Small z.K:=z.midK.mono v.range.1
set_option maxHeartbeats 33000 in
private abbrev skin117 (v:View) {p:Pool (z.input v)} {c:Quote} {f:(z.hv117 v).Cart}
    (d:Dress (m:=(z.fuel v).toMill) p ((z.marquee v .solo).tube c f)):
    Dress (m:=(z.fuel v).toMill) p (z.ductV117 v c f):=d
set_option maxHeartbeats 33000 in
private lemma skp117 (v:View) {p:Pool (z.input v)} {J:Probe} {c:J→Quote} {f:J→(z.hv117 v).Cart}
    {d:∀ i,Dress (m:=(z.fuel v).toMill) p ((z.marquee v .solo).tube (c i) (f i))}
    (a:Plot d):Plot (fun i=>z.skin117 v (d i)):=a
end

def robe (j : z.Tests) : z.DressH (z.ask.tube j) :=
  z.skin117 .high (z.velvetTube (z.upstairs (z.client j)) (z.go117 .mid .high (z.filled j)))
theorem legal_robe : Legal z.robe := by
  refine legal_fun fun J i p=>?_
  unfold robe
  apply z.skp117 .high
  exact (((z.legal_velvetTube.map (z.legal_quote.map p)).app
    (plot_proof fun a=>z.upstairs (z.client (i a)))).app ((z.legC117 .mid .high z.Tests z.order).map p)).app
    (plot_proof fun a=>z.go117 .mid .high (z.filled (i a)))
section
variable {u:Input} {m:Mill u} {r:Pool u}
private lemma plainC117 {X:m.C.Obj} (a:Canvas r X):Plain r X:=
  ⟨⟨_,a.1.prop⟩,⟨_,a.2.prop⟩⟩
variable {I:NSA.Obj.{0}} {X Y:I→m.C.Obj} {g:∀i,HX.Hom (X i) (Y i)} {a:∀i,Dress r (g i)}
private lemma plainD117 (p:Legal a):
    ∃d:∀ i,r.Paint (X i).wire,Legal d ∧ ∀i,(d i).read m=(X i).den:=
  ⟨fun i=>(a i).src.2.val,legal_fun fun _ _ h=>(p.map h).1.2,fun i=>(a i).src.2.prop⟩
private lemma plainG117 (p:Legal a):
    ∃d:∀ i,r.Paint ((HX.Obj.prod (X i) (Y i))).wire,Legal d ∧ ∀i,(d i).read m=(g i).graph.zone:=
  ⟨fun i=>(a i).map.val,legal_fun fun _ _ h=>(p.map h).2.2,fun i=>(a i).map.prop⟩
end
lemma dressed : z.Dressed where
  plain_V := plainC117 (z.velvet (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩))
  plain_den := plainD117 (I:=z.Tests) z.legal_robe
  plain_guard := plainG117 (I:=z.Guards) z.legal_velvetAlarm
  plain_tube := plainG117 (I:=z.Tests) z.legal_robe
lemma valid_ask : z.ask.Valid z.pool := z.valid z.dressed
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Hit
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z : Roost) {x y : (fixed Real)} {s : Slot}
open Flux
lemma extend_inf (Y V) : z.extend (Y ⊓ V) = z.extend Y ⊓ z.extend V := by
  have ee : z.enter (Y ⊓ V) = z.enter Y ⊓ z.enter V := Relay.send_inf ..
  unfold extend Marquee.spread
  erw [ee,←Obj.Sub.zone_inf,←Hom.image_inf_preimage,
    z.lit.digits_inj.preimage_image]
  congr 2
  have : z.M.G.Small (HFin z.lit.W) := Scale.small_hFin z.lit.canopy.mod
  exact Obj.Sub.pi_inf (A := fun _ : HFin z.lit.W => z.M.V 1) (U := fun _ => z.enter Y) (V := fun _ => z.enter V)
    (legal_fun fun J _ _ => legal_auto (z.M.V 1) J)
    (legal_fun fun J _ _ => legal_auto (z.enter Y) J)
    (legal_fun fun J _ _ => legal_auto (z.enter V) J)
section
open Obj
variable {p : Plates true} [Rooted p] (b : Span p)
variable {U V : p.C.Zone p.w}
lemma reb_v : b.sheets.v 1 = (b.U ⊓ p.v 1) ⊔ b.L := by
  change _ ⊓ p.v (min p.ledge (max 0 1)) ⊔ _ = _
  rw [max_eq_right zero_le_one,min_eq_right p.ledge_gaps.1.le]
private lemma remono117 {A:Type*} [Preorder A] {g:A→p.C.Zone p.w} (h:Monotone g):
    Monotone (fun a=>b.sheets.restrict (g a) 1):=fun _ _ v=>b.sheets.restrict_mono (h v) 1
lemma reb_restrict_lo : b.sheets.restrict b.L 1 = ⊥ :=
  Sub.zone_injective (by rw [b.sheets.zone_restrict_of (U := b.L) le_rfl];exact inf_eq_left.mpr (b.sheets.V 1).le)
lemma reb_restrict_hi : b.sheets.restrict b.U 1 = ⊤ :=
  Sub.zone_injective (by
    rw [b.sheets.zone_restrict_of b.le]
    exact inf_eq_right.mpr (show b.sheets.v 1 ≤ b.U from by rw [reb_v];exact sup_le inf_le_left b.le))
lemma reb_restrict_inf (h : b.L ≤ U) (k : b.L ≤ V) :
    b.sheets.restrict (U ⊓ V) 1 = b.sheets.restrict U 1 ⊓ b.sheets.restrict V 1 :=
  Sub.zone_injective (by
    rw [b.sheets.zone_restrict_of (le_inf h k),Sub.zone_inf,
      b.sheets.zone_restrict_of h,b.sheets.zone_restrict_of k]
    exact ((inf_inf_inf_comm U (b.sheets.v 1) V (b.sheets.v 1)).trans
      (congrArg (fun a=>U ⊓ V ⊓ a) (inf_idem _))).symm)
private lemma remeet117 {W:p.C.Zone p.w} (h:b.L≤U) (k:b.L≤V) (e:W=U⊓V):
    b.sheets.restrict W 1=b.sheets.restrict U 1⊓b.sheets.restrict V 1:=by
  rw [e]
  exact reb_restrict_inf b h k
lemma reb_restrict_dim (h : b.L ≤ U) (k : U ≤ b.U) :
    (b.sheets.restrict U 1).dim = p.mass U - p.mass b.L := by
  unfold Sheets.mass Sub.dim
  rw [b.sheets.zone_restrict_of h,p.toSheets.zone_restrict,p.toSheets.zone_restrict,reb_v]
  change (U ⊓ (_ ⊔ b.L)).dim - b.L.dim = _
  rw [inf_comm U,sup_comm _ b.L,sup_inf_assoc_of_le _ h,
    inf_comm b.U,inf_assoc,inf_eq_right.mpr k,inf_comm (p.v 1)]
  have e := b.L.dim_inf_add_sup (U ⊓ p.v 1)
  rw [←inf_assoc,inf_eq_left.mpr h] at e
  linarith
private lemma recarry117 {H:Scale} {x y w:H.R} (a:b.L≤U) (c:U≤b.U)
    (e:w=x+y) (k:Carry w (p.mass U)) (m:Carry y (p.mass b.L)):
    Carry x (b.sheets.restrict U 1).dim:=by
  rw [reb_restrict_dim b a c]
  have q:=k.sub m
  rw [e,add_sub_cancel_right] at q
  exact q
lemma reb_dim : (b.sheets.V 1).dim = b.amount := by
  rw [←Sub.dim_top,←reb_restrict_hi,reb_restrict_dim b b.le le_rfl];rfl
end
open OAI.NumberTheory.RankCircuits.XTR
structure Hit (p : Concert) where
  t : Template z.H.C
  reads : Reads p t
  room : z.total.Sector
  lower : z.ask.Sync room.lo
  upper : z.ask.Sync room.hi
  size : 1 ≤ room.obj.dim
  pay : ∀ j,z.ask.price j room.hi - z.ask.price j room.lo ≤ 10 * z.ask.target j * room.obj.dim
  x : t.N → room.obj.Sub
  legal : Legal x
  sync (i) : z.ask.Sync (room.up (t.emit x i))
  cheap : t.penalty x ≤ room.obj.dim / 100
lemma hit (music : SheetMusic) (sat : ∀ t,z.ask.Answer t) (p : Concert) :
    Nonempty (z.Hit p) := by
  obtain ⟨t,r⟩ := music ((SlackS_cmp _).1.change (floor117 600000000 50)) z.H.C p
  obtain ⟨s,x,l,h,a,b,c,d,e⟩ := sat t
  exact ⟨⟨t,r,s,l,h,b,a,x,c,d,e⟩⟩
namespace Hit
variable {z} {p : Concert} (d : z.Hit p)
abbrev b : Span z.M := z.span d.lower d.upper d.room.le
lemma mint : d.b.Mint z.sheet :=
  z.mint _ _ _ (d.room.dim_obj ▸ d.size)
    (fun j => d.room.dim_obj ▸ d.pay j)
abbrev pass (U : d.room.obj.Sub) := z.extend (d.room.up U)
abbrev menu (i : d.t.N) := d.pass (d.t.emit d.x i)
lemma legal_menu : Legal d.menu := by
  refine legal_fun fun I _ p=>z.legal_extend.map (((HX.Obj.Sector.legal_up.map (legal_auto z.total I)).app (legal_auto d.room I)).app ?_)
  exact ((d.t.legal_emit.map (legal_auto d.room.obj I)).app (d.legal I)).app p
lemma pass_mono : Monotone d.pass := fun _ _ h => z.extend_mono (d.room.up_le_up.mpr h)
lemma low (U) : d.b.L ≤ d.pass U := z.extend_mono (d.room.lo_le U)
lemma high (U) : d.pass U ≤ d.b.U := z.extend_mono (d.room.le_hi U)
lemma amountCarry : Carry d.room.obj.dim d.b.amount := by
  rw [d.room.dim_obj];exact z.amount_carry d.lower d.upper d.room.le
lemma grid : d.b.Grid z.lit.grid := z.grid_span d.lower d.upper d.room.le
variable [Rooted z.M]
abbrev seat (U) := d.b.sheets.restrict (d.pass U) 1
lemma seat_bot : d.seat ⊥ = ⊥ := reb_restrict_lo d.b
lemma seat_top : d.seat ⊤ = ⊤ := reb_restrict_hi d.b
lemma seat_mono : Monotone d.seat := remono117 d.b d.pass_mono
lemma seat_inf (U V) : d.seat (U ⊓ V) = d.seat U ⊓ d.seat V := by
  refine remeet117 d.b (W:=d.pass (U ⊓ V)) (d.low U) (d.low V) ?_
  unfold pass
  rw [d.room.up_inf,z.extend_inf]
set_option synthInstance.maxSize 2048 in
lemma seat_dim (U : d.room.obj.Sub) : Carry U.dim (d.seat U).dim :=
  recarry117 d.b (d.low U) (d.high U) (d.room.dim_up U)
    (z.dim_extend (d.room.up U)) (z.dim_extend d.room.lo)
end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Ask
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z : Roost) {x y : (fixed Real)} {s : Slot}
open Flux
private lemma small117 {x y:Hy ℝ} (h:Much x 1 y):Grow y x 1:=
 Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much h).abs_lt.le
set_option maxHeartbeats 720000 in
private lemma floorGrow117:StageSize.floorG<EjS 17:=by
 have t := (Slack_growth 600000000).2.2.1
 rw [Slack_zero,←Ej_zero] at t
 have u:StageSize.floorG≤EjS 16:=(SlackS_cmp _).1.change ((Grow.base_of_le (by
   rw [abs_of_pos (Slack_positive _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 16))]
   exact t.trans (Ej_trigger 16).1)).change (EjS_cmp _).2)
 exact lt_of_le_of_lt u (show EjS 16<EjS 17 from fun e=>Ej_gap (by decide:16<17) (Grow.change (Grow.change (EjS_cmp 17).2 e) (EjS_cmp 16).1))
private lemma under117:StageSize.H<StageSize.floorG:=by
 apply lt_trans (QS_strictMono (by decide:400000000<509999999))
 exact fun e=>Q_Slack_gap _ (Grow.change (Grow.change (SlackS_cmp _).2 e) (QS_cmp _).1)
private lemma rolls117:StageSize.floorG.Mod StageSize.rolls:=by
 rw [show (StageSize.rolls:fixed ℝ)=Q 500000000 from QN_cast _]
 exact Scale.Mod.mono (QS_cmp 500000000).2 ((QS_strictMono.monotone (by decide:500000000≤509999999)).trans
  ((QS_cmp _).1.change ((small117 (Q_Slack_gap _)).change (SlackS_cmp _).2)))
private lemma thin117:Oracle.Thin (EjS 17).v:=
 fun a=>cloud_thin (a.change ((EjS_cmp _).1.change ((small117 (Ej_trigger _).2.2).change (small117 (Q_Cloud_gap _ _)))))
open NSA.Pin21 in
private lemma log117 (S:NSA.Obj.{0}) [HFinite S] [Nonempty S]:0≤hlog (hcard S):=by
 letI:=HIdx.classical S
 obtain ⟨s⟩:=‹Nonempty S›
 refine (Pin21.ask (ad (ad (ad start S) s) (HIdx.idxFin (I:=S))) _).use ?_
 rintro ⟨⟨⟨_,S⟩,s⟩,f⟩
 letI:=f
 letI:Nonempty S:=⟨s⟩
 exact Real.log_nonneg (show (1:ℝ)≤Nat.card S by exact_mod_cast Nat.card_pos)
lemma lane_bound : receipt.Mod (hlog (hcard z.M.L)) :=
 Scale.Mod.of_between ((small117 (Slack_gap (by decide:600000000<640000000))).change (SlackS_cmp _).2)
   (log117 _) z.log_volume




lemma room : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (receipt.v) (1) ((z.pairing .mid).cold.A)) := by
  rw [show (z.pairing .mid).cold.A = logHorizonCore from (z.fuel .mid).budget]
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (StageSize.floorG.v) (_) (_))
  exact fun k=>Slack_horizon_gap (by decide:0<600000000) (k.change (SlackS_cmp _).1)
lemma discount : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (z.M.h.v) (z.M.rate.val) (1)) := by
 change Much StageSize.H.v _ _
 exact fun e=>z.ready.watered.rebate (e.change ((QS_cmp _).1.change ((small117 (Q_gap (by decide:400000000<509999999))).change
  ((small117 (Q_Slack_gap 600000000)).change ((SlackS_cmp _).2.change
  ((SlackS_cmp _).1.change (Grow.base_of_le (by
    rw [abs_of_pos (Slack_positive _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 12))]
    have u:=(Slack_growth 600000000).2.2.1
    rw [Slack_zero,←Ej_zero] at u
    exact u.trans (Ej_trigger 12).1))))))))


open Low OAI.NumberTheory.RankCircuits.XTR
namespace Hit
variable {z} {p : Concert} [Rooted z.M] (d : z.Hit p)
abbrev scope : Scope d.b.sheets.toParams :=
  ⟨receipt,floorGrow117.le,under117⟩
variable (r : Rolling z.M)
abbrev cuts := (r.trial d.b).toPlates
abbrev axis : GridAction (d.cuts r).toSheets := r.grid d.b z.lit.grid d.grid
variable {r}
omit [Rooted z.M] in
lemma lower_radix : RadixSync z.lit.grid z.lit.W d.b.L := z.extend_radix d.lower
omit [Rooted z.M] in
lemma upper_radix : RadixSync z.lit.grid z.lit.W d.b.U := z.extend_radix d.upper
set_option synthInstance.maxSize 2048 in
private def pack117 {m:Plates true} [Rooted m] (b:Span m) {a:Rolling m} (h:a.Sound)
    (sc:Scope b.sheets.toParams) {g:GridAction m.toSheets} (grid:b.Grid g)
    (W:Hy ℕ) (mw:sc.L.Mod W) (l:RadixSync g W b.L) (u:RadixSync g W b.U)
    (pos:0<b.amount) (disc:Much m.h.v m.rate.val 1) (strict:sc.L < m.G)
    (thin:Oracle.Thin m.G.v) (low:Oracle.Low sc.L)
    (pair:Pairing m.C m.H m.Q.red m.Q.ht) (room:Much sc.L.v 1 pair.cold.A)
    (S:NSA.Obj.{0}) (menu:S→m.C.Zone m.w) (ok:Legal menu)
    (lo:∀i,b.L ≤ menu i) (hi:∀i,menu i≤b.U) : Ask (a.trial b).toPlates sc where
  grid := a.grid b g grid
  pages := a.pages b
  total := a.total b
  W := W
  mod := mw
  top := b.U
  bounded := h.bounded grid l u
  pos := pos
  discount := disc
  strict := strict
  thin := thin
  low := low
  compiler := pair
  room := room
  S := S
  menu := menu
  legal_menu := ok
  range i := ⟨lo i,hi i⟩
set_option synthInstance.maxSize 2048 in
def file (h : r.Sound) : Ask (d.cuts r) d.scope :=
  pack117 d.b h d.scope d.grid z.lit.W rolls117 d.lower_radix d.upper_radix d.mint.pos
    z.discount floorGrow117 thin117 (low_slack (by decide)) (z.pairing .mid) z.room
    d.t.N d.menu d.legal_menu (fun i=>d.low _) (fun i=>d.high _)
lemma good_menu (h : r.Sound) (i) : GoodCut (d.cuts r) (d.axis r) (d.menu i) :=
  h.cuts d.grid (z.extend_radix (d.sync i)) (d.low _) (d.high _)
set_option synthInstance.maxSize 2048 in
lemma meshSale (h : r.Sound) : MeshSale (d.cuts r) z.sheet :=
  h.price z.ready.watered d.mint
end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Style
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z : Roost) {x y : (fixed Real)} {s : Slot}
open Flux
section
variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y Z : C.Obj}
variable {f : (HX.Hom (X) (Y))}
variable {a : (HX.Hom (X) (X))} {b : (HX.Hom (Y) (Y))} {c : (HX.Hom (Z) (Z))}
variable {I : NSA.Obj.{0}} [G.Small I]
lemma link_copair {g : (HX.Hom (Z) (Y))} (h : f.Links a b) (k : g.Links c b) :
    (f.copair g).Links (a.prod c) b := by
  unfold Hom.Links;refine Hom.ext fun x=>?_;simp [h.app,k.app]
lemma link_neg (h : f.Links a b) : (-f).Links a b := by
  unfold Hom.Links;refine Hom.ext fun x=>?_;simp [h.app]
lemma link_copi {g : I → (HX.Hom (X) (Y))} (h : ∀ i,(g i).Links a b) (hg : Legal g := by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) :
    (Hom.copi (A := fun _ => X) g).Links (a.pow I) b := by
  have hX : Legal (fun _ : I => X) := legal_fun fun J _ _ => legal_auto X J
  unfold Hom.Links
  refine Hom.pi_left_ext (fun i => Hom.ext fun x => ?_) hX
  simpa only [Hom.comp_apply, Hom.pow_single, Hom.copi_single hX hg] using (h i).app x
lemma link_eval (i : I) : (Hom.eval (fun _ => X) i).Links (a.pow I) a := by
  unfold Hom.Links
  refine Hom.ext fun x => ?_
  rw [Hom.comp_apply, Hom.comp_apply]
  exact Hom.eval_pow a x i
lemma link_id : (Hom.id X).Links a a := by simp [Hom.Links]
lemma link_inv (h : f.Links a b) (hf : f.Bijective) :
    (f.inv hf).Links b a := by
  unfold Hom.Links;refine Hom.ext fun x=>?_;apply hf.1
  simp [h.app]
end
lemma clean_prod {d : Input} {m : Mill d}
    {X Y : m.C.Obj} {a : (HX.Hom (X) (X))} {b : (HX.Hom (Y) (Y))}
    (h : Clean a) (k : Clean b) : Clean (a.prod b) :=
  have hx : Bare X := ⟨h.zero_num,h.zero_den⟩
  have hy : Bare Y := ⟨k.zero_num,k.zero_den⟩
  have p := hx.prod hy
  (h.comp (.spell (.fst X Y) p hx) p hx).pair
    (k.comp (.spell (.snd X Y) p hy) p hy) p hx hy
private abbrev castR117 (s:Soundstage) (v w:View)
    (u:(s.raw v).Ribbon):(s.raw w).Ribbon:=u
private abbrev rb117 : z.H.Ribbon:=castR117 z.sound .mid .high z.ribbon
variable (j : Jam z.H z.upper.grid)
lemma link_choice (hs : z.H.Extra s) (tag : Hy (Fin 4)) (i : (fixed Nat)) :
    (Marquee.branchChoice (z := z.H) z.rb117 s tag i).Links (j.op z.upper.stage) (j.op (z.upper.matinee hs)) := by
  have e := j.ev (.inr hs) z.upper.stage (z.upper.matinee hs)
  unfold Marquee.branchChoice
  split
  · next h => exact (j.br h.2 ((show z.H.Ribbon from z.rb117).gate_cheap i)).comp e
  · exact e
lemma link_jingle (i : z.H.Ports) : (z.H.jingle i).Links j.first (j.op z.upper.stage) :=
  j.vx (z.H.parcel_pass z.upper.stage i)
lemma link_pick (tag : Hy (Fin 4)) (pad : z.H.paddles) (k : (fixed Nat)) (i : z.H.Ports) :
    (z.upper.pick z.rb117 tag pad k s i).Links j.first (j.op z.upper.stage) := by
  unfold Marquee.pick;split
  · exact j.strut (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩) z.upper.stage (z.upper.paddle_desc pad)
  split
  · next h => exact (j.vx (z.upper.session h.2)).comp ((z.link_choice j h.2 _ _).comp (z.link_jingle j i))
  · have w:2≤(z.H.ports:Hy ℝ):=(le_add_of_nonneg_left (sq_nonneg _)).trans z.H.toParams.ports_bounds.1
    exact j.vx (z.H.notch_pass z.upper.stage w k)
lemma link_unsay : z.upper.unsay.Links (j.op z.upper.stage) (j.first.pow z.H.Ports) :=
  link_inv (link_copi (z.link_jingle j) z.H.legal_jingle) _
lemma link_alarm (i : z.Guards) : (z.guard i).Links j.first j.first := by
  have k : (z.upper.select z.rb117 notches rowCount (ifst i)).Links j.first (j.op z.upper.stage) := by
    unfold Marquee.select;exact z.link_pick j _ _ _ _
  exact (link_eval (isnd i)).comp ((z.link_unsay j).comp k)
variable {c : Quote}
set_option maxHeartbeats 28000 in
def baseLine (h : z.H.Client c) :=
  (((j.op (h.wide rfl).1.width).pow Quota).prod (j.op (h.wide rfl).2.width)).prod
    (j.op (z.upper.cuff_width h))
set_option maxHeartbeats 56000 in
lemma legal_baseLine : Legal (@baseLine z j) := by
  refine legal_fun fun _ c a=>plot_fun fun I r h _=>?_
  have k:=a.reindex r
  have q:=Lift.plot_map QuoteData.s k
  have u:=Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t q) (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand q))
  have p:=Lift.plot_map₂ (· - ·) (legal_auto (z.H.ports:Hy ℝ) I) u
  have x:=Lift.plot_map QuoteData.x k
  have y:=Lift.plot_map QuoteData.y k
  have V:=z.H.toSheets.legal_V
  have W:=legal_auto Quota I
  have A:=plot_proof (I:=I) (fun _=>(inferInstance:z.H.G.Small Quota))
  have X:=V.map x
  have Y:=V.map y
  have P:=V.map p
  have T:=((Obj.legal_pow.map X).app W).app A
  have D:=(Obj.legal_prod.map T).app Y
  have f:=(j.legal_op.map x).app (plot_proof fun i=>((h i).wide rfl).1.width)
  have g:=(j.legal_op.map y).app (plot_proof fun i=>((h i).wide rfl).2.width)
  have o:=(j.legal_op.map p).app (plot_proof fun i=>z.upper.cuff_width (h i))
  have h1:=((((Hom.legal_pow.map X).app X).app f).app W).app A
  have l:=(((((Hom.legal_prod.map T).app T).app Y).app Y).app h1).app g
  exact (((((Hom.legal_prod.map D).app D).app P).app P).app l).app o
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 65000 in
lemma link_tube (h : z.H.Client c) {f : z.H.Cart} (hf : z.H.Filled c f) :
    (z.upper.tube c f).Links (z.baseLine j h) (j.first.pow z.H.Ports) :=
  let col := fun i => (j.br h.live ((hf i).cheap h (h.wide rfl).2)).comp
    (j.live_ev h.live (h.wide rfl).1.width)
  let issue := link_copair (link_neg (link_copi col (ic117 z.H c.s c.x f))) (j.live_ev h.live (h.wide rfl).2.width)
  let zips := link_copair (j.vx (h.live.mu.pass z.upper.stage (AlmostLE.of_le ((le_add_of_nonneg_right zero_le_one).trans h.live.offstage.ports))))
    (j.vx (z.H.pass_cursor h.live.mu.1 (z.upper.cuff_width h) z.upper.stage
      (show (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE _ (c.s.mu + z.H.cuff c) _) from by unfold Params.cuff;rw [add_comm,sub_add_cancel];exact AlmostLE.refl _)))
  (z.link_unsay j).comp (zips.comp (issue.prod link_id))
lemma base_clean (h : z.H.Client c) : Clean (m := z.high) (z.baseLine j h) :=
  have k : Clean (m := z.high) (j.op (h.wide rfl).1.width) := j.clean _
  clean_prod (clean_prod (k.pow (z.bareV _) (z.bareV _) _) (j.clean _)) (j.clean _)
section
private local instance kg117 (v:View):v.level.Small z.K:=z.midK.mono v.range.1
private lemma links117 (v:View) {c:Quote} {f:(z.hv117 v).Cart}
    {a:HX.Hom ((z.hv117 v).Load c) ((z.hv117 v).Load c)}
    {b:HX.Hom ((z.hv117 v).V 1) ((z.hv117 v).V 1)}
    (l:((z.marquee v .solo).tube c f).Links a (b.pow (z.hv117 v).Ports)):
    (z.ductV117 v c f).Links a (b.pow z.K):=l
end
lemma good : z.ask.Good j.first :=
  ⟨j.clean _,fun i => Eq.symm (z.link_alarm j i),
    fun i => z.baseLine j (z.upstairs (z.client i)),
      legal_fun fun _ t p=>((z.legal_baseLine j).map (z.legal_quote.map p)).app (plot_proof fun i=>z.upstairs (z.client (t i))),
    fun i => ⟨z.base_clean j _,Eq.symm (z.links117 .high (b:=j.first) (z.link_tube j _ (z.go117 .mid .high (z.filled i))))⟩⟩
lemma setup (h : z.piece.Premiere) : Nonempty z.ask.Setup :=
  h.setup z.ask rfl z.good
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end
end
