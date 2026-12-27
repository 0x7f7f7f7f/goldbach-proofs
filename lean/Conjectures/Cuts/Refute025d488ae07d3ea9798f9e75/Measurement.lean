import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Rows

/- Read the cuts on one common stage and compute the actual mesh pairings and means. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

def clip (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if -b < x ∧ x ≤ b then f x else 0

theorem tick_mem {e : ℝ} (he : 0 < e) (b : ℝ) (i : ℤ) :
    i ∈ Mesh.ticks e (-b) b ↔ -b < (i : ℝ) * e ∧ (i : ℝ) * e ≤ b := by
  rw [Mesh.ticks, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ he, le_div_iff₀ he]

theorem extend_sum {e b d : ℝ} (he : 0 < e) (h : b ≤ d) (f : ℝ → ℝ) :
    Mesh.integralAt e b f = Mesh.integralAt e d (clip b f) := by
  have sub : Mesh.ticks e (-b) b ⊆ Mesh.ticks e (-d) d := by
    intro i hi
    rw [tick_mem he] at hi ⊢
    exact ⟨(neg_le_neg h).trans_lt hi.1, hi.2.trans h⟩
  unfold Mesh.integralAt
  refine (Finset.sum_congr rfl (g := fun i : ℤ => e * clip b f (i * e)) ?_).trans
    (Finset.sum_subset sub ?_)
  · intro i hi
    rw [clip, ite_eq_left ((tick_mem he b i).mp hi)]
  · intro i _ hi
    rw [clip, ite_eq_right (mt (tick_mem he b i).mpr hi), mul_zero]

theorem tick_bound {e d : ℝ} (he : 0 < e) (hd : 0 ≤ d) :
    ((Mesh.ticks e (-d) d).card : ℝ) * e ≤ 2 * d + e := by
  have h : 0 ≤ ⌊d / e⌋ - ⌊-d / e⌋ :=
    sub_nonneg.mpr (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) he.le))
  rw [Mesh.ticks, Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_sub,
    ← le_div_iff₀ he]
  rw [add_div, mul_div_assoc, div_self he.ne']
  have k := Int.lt_floor_add_one (-d / e)
  rw [neg_div] at k ⊢
  linarith [Int.floor_le (d / e)]

/-- One extremal sample controls a sum over an arbitrary number of ticks. -/
theorem peak {e d : ℝ} (he : 0 < e) (hd : 0 ≤ d) (f : ℝ → ℝ) :
    ∃ i : ℤ, |Mesh.integralAt e d f| ≤ |f (i * e)| * (2 * d + e) := by
  let S := Mesh.ticks e (-d) d
  by_cases h : S.Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image S (fun j : ℤ => |f (j * e)|) h
    refine ⟨i, ?_⟩
    calc
      _ ≤ ∑ j ∈ S, |e * f (j * e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, e * |f (i * e)| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_of_pos he]
        exact mul_le_mul_of_nonneg_left (hi j hj) he.le
      _ = |f (i * e)| * (S.card * e) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tick_bound he hd) (abs_nonneg _)
  · refine ⟨0, ?_⟩
    change |∑ j ∈ S, e * f (j * e)| ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, abs_zero]
    positivity

theorem diff_peak {e : ℝ} (he : 0 < e) (b c : ℝ) (f g : ℝ → ℝ) :
    ∃ i : ℤ, |Mesh.integralAt e b f - Mesh.integralAt e c g| ≤
      |clip b f (i * e) - clip c g (i * e)| * (2 * (|b| + |c|) + e) := by
  let d := |b| + |c|
  rw [extend_sum he ((le_abs_self b).trans (le_add_of_nonneg_right (abs_nonneg c))) f,
    extend_sum he ((le_abs_self c).trans (le_add_of_nonneg_left (abs_nonneg b))) g]
  obtain ⟨i, hi⟩ := peak he (show 0 ≤ d by unfold d; positivity)
    (fun x => clip b f x - clip c g x)
  refine ⟨i, ?_⟩
  simp only [Mesh.integralAt, mul_sub, Finset.sum_sub_distrib] at hi
  exact hi

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open GermKit

variable {j : Stage} {G : Scale}

theorem rebase {α : Type} (r : Reidx j) (f : Sample → α) :
    germ j f = germ r.stage (fun i => f (r i)) :=
  congrArg (germEquiv α).symm (g_reidx r f).symm

theorem const_at (j : Stage) (a : ℝ) : std a = germ j (fun _ => a) :=
  (germ_const j a).symm

theorem gneg (j : Stage) (a : Sample → ℝ) :
    -germ j a = germ j (fun i => -a i) := hyMap_germ _ _ _

theorem gabs (j : Stage) (a : Sample → ℝ) :
    |germ j a| = germ j (fun i => |a i|) := by
  by_cases h : 0 ≤ germ j a
  · rw [abs_of_nonneg h, germ_eq]
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _, gle] at h
    exact h.mono fun _ ha => (abs_of_nonneg ha).symm
  · have k := (le_of_not_ge h)
    rw [abs_of_nonpos k, gneg, germ_eq]
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _, gle] at k
    exact k.mono fun _ ha => (abs_of_nonpos ha).symm

theorem mod_of_eq {x : Hy ℝ} {a : G.R} (h : G.EqMod x a.val) : G.Mod x := by
  have hm := mod_add (mod_of_tiny (show G.Tiny (x - a.val) from h))
    (mod_mem (G := G) a.property)
  change G.Mod (x - a.val + a.val) at hm
  rwa [sub_add_cancel] at hm

theorem sub_eq {x y a b : Hy ℝ} (hx : G.EqMod x a) (hy : G.EqMod y b) :
    G.EqMod (x - y) (a - b) := by
  change G.Tiny (x - y - (a - b))
  rw [show x - y - (a - b) = (x - a) + -(y - b) by ring]
  exact tiny_add hx (tiny_neg hy)

theorem same_value {x y a : Hy ℝ} (hx : G.EqMod x a) (hy : G.EqMod y a) :
    G.EqMod x y := by
  change G.Tiny (x - y)
  rw [show x - y = (x - a) + -(y - a) by ring]
  exact tiny_add hx (tiny_neg hy)

theorem mesh_pos : 0 < Mesh.mesh :=
  inv_pos.mpr ((abs_nonneg _).trans_lt (XTR.Lab.mod_horizon (mod_one (⊥ : Scale))))

theorem mesh_mod (G : Scale) : G.Mod Mesh.mesh := by
  apply P751.mod_le (mod_one G) mesh_pos.le
  apply inv_le_one_of_one_le₀
  simpa only [abs_one] using (XTR.Lab.mod_horizon (mod_one G)).le

abbrev Fn := Arr (fixed ℝ) (fixed ℝ)

def evalIntegral (p : ℝ × ℝ) (f : P751.Dyn) : ℝ :=
  Mesh.integralAt p.1 p.2 (P751.dyn (fun g : ℝ → ℝ => g) f)

/-- A stage-independent expression for the particular choice in lineSum. -/
theorem line_map (b : Hy ℝ) (f : Fn) :
    Mesh.lineSum b f = (germEquiv ℝ).symm
      (GermKit.G.map₂ evalIntegral
        (GermKit.G.map₂ Prod.mk (germEquiv ℝ Mesh.mesh) (germEquiv ℝ b)) (payload f)) := by
  let st := hy_pair_germ Mesh.mesh b
  let k := st.choose
  let es := st.choose_spec.choose
  let bs := st.choose_spec.choose_spec.choose
  have he : germ k es = Mesh.mesh := st.choose_spec.choose_spec.choose_spec.1
  have hb : germ k bs = b := st.choose_spec.choose_spec.choose_spec.2
  have h := fixedTok ℝ k
  let t := exists_pay ((tok_payload f).trans (arrTok h h))
  let r := t.choose
  let fs := t.choose_spec.choose
  have hf : payload f = pay r.stage fs := t.choose_spec.choose_spec.symm
  change germ r.stage (fun i => Mesh.integralAt (es (r i)) (bs (r i)) (fs i)) = _
  rw [← he, ← hb, rebase r es, rebase r bs, hf]
  simp only [germ, Equiv.apply_symm_apply, pay, GermKit.G.map₂_g, evalIntegral, dyn_mk]

theorem line_at {e b : Sample → ℝ} {f : Fn} {v : Sample → ℝ → ℝ}
    (he : Mesh.mesh = germ j e) (hf : payload f = pay j v) :
    Mesh.lineSum (germ j b) f = germ j (fun i => Mesh.integralAt (e i) (b i) (v i)) := by
  rw [line_map, he, hf]
  simp only [germ, Equiv.apply_symm_apply, pay, GermKit.G.map₂_g, evalIntegral, dyn_mk]

theorem eval_at {u : Fn} {v : Sample → ℝ → ℝ} (h : payload u = pay j v) (t : Hy ℝ) :
    (ieval u t : Hy ℝ) = hyMap₂ (fun f a => f a) (germ j v) t := by
  obtain ⟨r, w, hw⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  have ht : t = germ r.stage w := fixedPay hw.symm
  have hu := fixedPay (evalPay (fixedTok ℝ r.stage) (payAt h r) hw.symm)
  rw [hu, ht, rebase r v, hyMap₂_germ]

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open GermKit

variable {j : Stage} {G : Scale} {f : Hy ℝ → G.R}
  {e b c : Sample → ℝ} {v w : Sample → ℝ → ℝ}

def area (j : Stage) (e b : Sample → ℝ) (v : Sample → ℝ → ℝ) : Hy ℝ :=
  germ j (fun k => Mesh.integralAt (e k) (b k) (v k))

def masked (j : Stage) (e b : Sample → ℝ) (v : Sample → ℝ → ℝ) (i : Sample → ℤ) : Hy ℝ :=
  germ j (fun k => clip (b k) (v k) (i k * e k))

theorem masked_eq {u : Fn} (he : Mesh.mesh = germ j e) (hu : payload u = pay j v)
    (hb : Mesh.Supported f (germ j b)) (h : Mesh.Represents (germ j b) f u)
    (i : Sample → ℤ) :
    G.EqMod (masked j e b v i) (f (Mesh.tick (germ j i))).val := by
  let t := Mesh.tick (germ j i)
  have ht : t = germ j (fun k => i k * e k) := by
    unfold t Mesh.tick
    rw [he, hyMap_germ, gmul]
  by_cases hi : -germ j b < t ∧ t ≤ germ j b
  · have hm : masked j e b v i = ieval u t := by
      rw [masked, eval_at hu, ht, hyMap₂_germ, germ_eq]
      rw [gneg, ht] at hi
      have ha := (hyPred₂_iff (· < ·)).mp hi.1
      have hd := (gle _ _).mp hi.2
      exact (ha.and hd).mono fun _ hq => ite_eq_left hq
    rw [hm]
    exact h _ hi.1 hi.2
  · have hz : masked j e b v i = 0 := by
      rw [masked, show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _, germ_eq]
      have hn : ¬ ∀ᶠ k in NSA.base j, -b k < i k * e k ∧ i k * e k ≤ b k := by
        intro hq
        apply hi
        rw [gneg, ht]
        exact ⟨(hyPred₂_iff (· < ·)).mpr (hq.mono fun _ hk => hk.1),
          (gle _ _).mpr (hq.mono fun _ hk => hk.2)⟩
      exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hq => ite_eq_right hq
    rw [hz, hb.2 t hi]
    exact eqMod_refl _

theorem difference_bound (he : Mesh.mesh = germ j e) (b c : Sample → ℝ)
    (v w : Sample → ℝ → ℝ) :
    ∃ i : Sample → ℤ, |area j e b v - area j e c w| ≤
      |(masked j e b v i - masked j e c w i) *
        (2 * (|germ j b| + |germ j c|) + Mesh.mesh)| := by
  have h : ∀ k, ∃ i : ℤ, 0 < e k →
      |Mesh.integralAt (e k) (b k) (v k) - Mesh.integralAt (e k) (c k) (w k)| ≤
      |clip (b k) (v k) (i * e k) - clip (c k) (w k) (i * e k)| *
        (2 * (|b k| + |c k|) + e k) := by
    intro k
    by_cases hk : 0 < e k
    · obtain ⟨i, hi⟩ := diff_peak hk (b k) (c k) (v k) (w k)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hn => (hk hn).elim⟩
  choose i hi using h
  refine ⟨i, ?_⟩
  have hp : 0 < germ j e := he ▸ mesh_pos
  rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _] at hp
  rw [abs_mul, abs_of_pos (show 0 < 2 * (|germ j b| + |germ j c|) + Mesh.mesh from add_pos_of_nonneg_of_pos (by positivity) mesh_pos), two_mul, he]
  simp only [area, masked, gsub, gabs, gadd, gmul, gle]
  exact ((hyPred₂_iff (· < ·)).mp hp).mono fun k hk => by
    simpa only [two_mul] using hi k hk

theorem area_mod {u : Fn} (he : Mesh.mesh = germ j e) (hu : payload u = pay j v)
    (hb : Mesh.Supported f (germ j b)) (h : Mesh.Represents (germ j b) f u) :
    G.Mod (area j e b v) := by
  obtain ⟨i, hi⟩ := difference_bound he b b v (fun _ _ => 0)
  have az : area j e b (fun _ _ => 0) = 0 := by
    simp only [area, Mesh.integralAt, mul_zero, Finset.sum_const_zero, germ_const]
    rfl
  have mz : masked j e b (fun _ _ => 0) i = 0 := by
    simp only [masked, clip, ite_self, germ_const]
    rfl
  rw [az, mz, sub_zero, sub_zero] at hi
  have hm := mod_of_eq (masked_eq he hu hb h i)
  have m := mod_abs hb.1
  obtain ⟨n, hn⟩ := mod_iff.mp
    (mod_mul hm (mod_add (mod_mul (mod_two _) (mod_add m m)) (mesh_mod _)))
  exact mod_iff.mpr ⟨n, hi.trans hn⟩

theorem area_eq {u z : Fn} (he : Mesh.mesh = germ j e)
    (hu : payload u = pay j v) (hz : payload z = pay j w)
    (hb : Mesh.Supported f (germ j b)) (h : Mesh.Represents (germ j b) f u)
    (hc : Mesh.Supported f (germ j c)) (k : Mesh.Represents (germ j c) f z) :
    G.EqMod (area j e b v) (area j e c w) := by
  obtain ⟨i, hi⟩ := difference_bound he b c v w
  have ht : G.Tiny (masked j e b v i - masked j e c w i) :=
    same_value (masked_eq he hu hb h i) (masked_eq he hz hc k i)
  exact tiny_of_abs_le (tiny_mul_mod ht
    (mod_add (mod_mul (mod_two _) (mod_add (mod_abs hb.1) (mod_abs hc.1))) (mesh_mod _))) hi

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open GermKit

variable {j : Stage} {G : Scale} {f : Hy ℝ → G.R}
  {e b : Sample → ℝ} {v : Sample → ℝ → ℝ}

theorem compare_choice {u : Fn} (he : Mesh.mesh = germ j e) (hu : payload u = pay j v)
    (hb : Mesh.Supported f (germ j b)) (h : Mesh.Represents (germ j b) f u)
    {c : Hy ℝ} {z : Fn} (hc : Mesh.Supported f c) (k : Mesh.Represents c f z) :
    G.EqMod (area j e b v) (Mesh.lineSum c z) := by
  obtain ⟨p, a, ha⟩ := exists_pay ((tok_payload (I := fixed ℝ) c).trans (fixedTok ℝ j))
  obtain ⟨q, w, hw⟩ := exists_pay ((tok_payload z).trans
    (arrTok (fixedTok ℝ p.stage) (fixedTok ℝ p.stage)))
  let r := p.comp q
  have ec : c = germ r.stage (fun i => a (q i)) :=
    (fixedPay ha.symm).trans (rebase q a)
  have em := he.trans (rebase r e)
  rw [ec] at hc k ⊢
  rw [rebase r b] at hb h
  rw [line_at em hw.symm, area, rebase r (fun i => Mesh.integralAt (e i) (b i) (v i))]
  exact area_eq em (payAt hu r) hw.symm hb h hc k

/-- Agreement at every real argument suffices even when the definition
selects a different support and a different representative on its ticks. -/
theorem integral_value (he : Mesh.mesh = germ j e)
    (hb : Mesh.Supported f (germ j b))
    (h : ∀ t : Hy ℝ, G.EqMod (hyMap₂ (fun g x => g x) (germ j v) t) (f t).val) :
    G.EqMod (germ j (fun i => Mesh.integralAt (e i) (b i) (v i))) (Mesh.integral f).val := by
  let u : Fn := pack (arrTok (fixedTok ℝ j) (fixedTok ℝ j)) v
  have hu : payload u = pay j v := payPack _ _
  have anyWindow (c : Hy ℝ) : Mesh.Represents c f u := by
    intro i _ _
    rw [eval_at hu]
    exact h _
  have existsWindow : ∃ c, Mesh.Supported f c := ⟨_, hb⟩
  have existsFn : ∃ w, Mesh.Represents existsWindow.choose f w :=
    ⟨u, anyWindow _⟩
  have hr := anyWindow (germ j b)
  have hm := area_mod he hu hb hr
  have eq := compare_choice he hu hb hr existsWindow.choose_spec existsFn.choose_spec
  have hz : G.Mod (Mesh.lineSum existsWindow.choose existsFn.choose) := by
    have t := mod_sub hm (mod_of_tiny (show G.Tiny
      (area j e b v - Mesh.lineSum existsWindow.choose existsFn.choose) from eq))
    rwa [sub_sub_cancel] at t
  rw [Mesh.integral, dite_eq_left existsWindow, dite_eq_left existsFn]
  exact eqMod_trans eq (res_approx hz)

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open Conjectures.Bsd

variable {G : Scale} {W : (P751.carrier G).Obj} {j : Stage}

def raw (U : W.Sub) : Z := U.zone.z

def below (u v : Z) : Prop := P v * P u = P u

theorem below_at (x y : Sample → P751.Std.Flat) :
    below (germ j x) (germ j y) ↔ ∀ᶠ k in NSA.base j, (x k).val ≤ (y k).val := by
  simp only [below, P, hyMap_germ, gmul, germ_eq]
  exact ⟨fun h => h.mono fun _ hi => (P751.Std.fixed ..).mp hi,
         fun h => h.mono fun _ hi => (P751.Std.fixed ..).mpr hi⟩

theorem raw_le (U V : W.Sub) : U ≤ V ↔ below (raw U) (raw V) := by
  rw [R12EngineLift.Sector.sub_zone_le]
  exact ⟨fun h => (P751.rep_top U.zone V.zone).mp (h ⊤),
    fun h => HXSysGlobal.Obj.subzone_top ((P751.rep_top U.zone V.zone).mpr h)⟩

theorem raw_inj {U V : W.Sub} (h : raw U = raw V) : U = V := by
  exact le_antisymm ((raw_le U V).mpr (by rw [h]; exact idem _))
    ((raw_le V U).mpr (by rw [h]; exact idem _))

def meetFlat (a b : P751.Std.Flat) : P751.Std.Flat :=
  ⟨a.val ⊓ b.val, Submodule.finiteDimensional_of_le inf_le_left⟩

theorem below_meet (z x y : Z) :
    below z (hyMap₂ meetFlat x y) ↔ below z x ∧ below z y := by
  obtain ⟨k, a, b, c, rfl, rfl, rfl⟩ := hy_triple_germ z x y
  rw [hyMap₂_germ, below_at, below_at, below_at]
  exact ⟨fun h => ⟨h.mono fun _ hi => hi.trans inf_le_left,
    h.mono fun _ hi => hi.trans inf_le_right⟩,
    fun h => (h.1.and h.2).mono fun _ hi => le_inf hi.1 hi.2⟩

theorem raw_meet (U V : W.Sub) : raw (U ⊓ V) = hyMap₂ meetFlat (raw U) (raw V) := by
  let z := hyMap₂ meetFlat (raw U) (raw V)
  have le := (below_meet z (raw U) (raw V)).mp (show below z z from idem _)
  have lo : below W.den.z z := (below_meet ..).mpr
    ⟨(raw_le ⊥ U).mp bot_le, (raw_le ⊥ V).mp bot_le⟩
  have hi : below z W.num.z := P751.order _ _ _ le.1 ((raw_le U ⊤).mp le_top)
  let T : Zone W.wire := ⟨z, P751.order _ _ _ hi W.num.sub⟩
  let D : W.Sub := ⟨T, HXSysGlobal.Obj.subzone_top ((P751.rep_top W.den T).mpr lo),
    HXSysGlobal.Obj.subzone_top ((P751.rep_top T W.num).mpr hi)⟩
  have eq : U ⊓ V = D := by
    refine le_antisymm ((raw_le _ D).mpr ?_) (le_inf ((raw_le D U).mpr le.1)
      ((raw_le D V).mpr le.2))
    exact (below_meet ..).mpr ⟨(raw_le _ U).mp inf_le_left, (raw_le _ V).mp inf_le_right⟩
  exact congrArg raw eq

theorem sub_dim (U : W.Sub) :
    G.EqMod (P751.dim (raw U) - P751.dim W.den.z) U.dim.val :=
  sub_eq (res_approx (P751.Zone.mod U.zone)) (res_approx (P751.Zone.mod W.den))

theorem rank_at {s : Sample → Surface} (hl : germ j (fun k => (s k).lo) = W.den.z)
    (U V : W.Sub) {x y : Sample → P751.Std.Flat} (hx : raw U = germ j x)
    (hy : raw V = germ j y) :
    G.EqMod (germ j (fun k => (s k).rank (x k) (y k))) (U ⊓ V).dim.val := by
  have h := sub_dim (U ⊓ V)
  rw [raw_meet, hx, hy, ← hl, hyMap₂_germ, P751.dim, hyMap_germ,
    hyMap_germ, gsub] at h
  exact h

end GridLift

open Conjectures.Bsd GridLift

theorem Reading.dim_at {G : Scale} {W : (P751.carrier G).Obj} {I : Obj.{0}}
    {X : I → R12EngineLift.Flag W} (R : Reading (I := I) X)
    {j : Stage} {s : Sample → Surface} (hs : R.s = germ j s) :
    G.EqMod (germ j (fun k => (s k).dim)) W.dim.val := by
  have h := sub_dim (⊤ : W.Sub)
  change G.EqMod (P751.dim W.num.z - P751.dim W.den.z) W.dim.val at h
  rw [← R.upper, ← R.lower, hs, P751.dim, hyMap_germ, hyMap_germ,
    hyMap_germ, hyMap_germ, gsub] at h
  exact h

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GridLift GermKit

namespace GridLift

theorem forall_at {j : Stage} {α : Type} {P : Sample → α → Prop}
    (h : ∀ (r : Reidx j) (x : Sample → α), ∀ᶠ i in NSA.base r.stage, P (r i) (x i)) :
    ∀ᶠ i in NSA.base j, ∀ x, P i x := by
  by_contra hn
  obtain ⟨r, _, hr⟩ := reindex_of_eventually (Ultrafilter.eventually_not.mpr hn)
  choose x hx using fun i => not_forall.mp (hr i)
  obtain ⟨i, hi⟩ := (h r x).exists
  exact hx i hi

theorem fun_ext {α β : Type} {x y : Hy (α → β)}
    (h : ∀ t : Hy α, hyMap₂ (fun f a => f a) x t = hyMap₂ (fun f a => f a) y t) :
    x = y := by
  obtain ⟨j, f, g, rfl, rfl⟩ := hy_pair_germ x y
  have k : ∀ᶠ i in NSA.base j, ∀ t, f i t = g i t := by
    apply forall_at
    intro r t
    have e := h (germ r.stage t)
    rw [rebase r f, rebase r g, hyMap₂_germ, hyMap₂_germ, germ_eq] at e
    exact e
  exact germ_eq.mpr (k.mono fun _ hi => funext hi)

theorem real_at {j : Stage} (t : Hy ℝ) :
    ∃ (r : Reidx j) (v : Sample → ℝ), t = germ r.stage v := by
  obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ j))
  exact ⟨r, v, fixedPay hv.symm⟩

end GridLift

namespace Reading

variable {G : Scale} {W : (P751.carrier G).Obj} {I : Obj.{0}}
  {X : I → R12EngineLift.Flag W} (R : Reading (I := I) X)
  {j : Stage} {s : Sample → Surface} {x : Sample → FlatCut}

theorem congr {i k : I} (h : X i = X k) : R.x i = R.x k := by
  apply fun_ext
  intro t
  rw [R.cut, R.cut, h]

theorem raw_zero (t : Hy ℝ) :
    raw (R12EngineLift.Flag.zeroCut W t) =
      hyMap₂ (fun f a => f a) (hyMap Surface.zero R.s) t := by
  have hg : hyMap₂ (fun f a => f a) (hyMap Surface.zero R.s) t =
      if t ≤ 0 then hyMap Surface.hi R.s else hyMap Surface.lo R.s := by
    generalize R.s = w
    obtain ⟨k, a, u, rfl, rfl⟩ := hy_pair_germ w t
    rw [hyMap_germ, hyMap₂_germ, hyMap_germ, hyMap_germ,
      show (0 : Hy ℝ) = germ k (fun _ => 0) from const_at k _]
    simp only [gle]
    split
    · rename_i h
      exact germ_eq.mpr (h.mono fun _ hi => ite_eq_left hi)
    · rename_i h
      exact germ_eq.mpr ((Ultrafilter.eventually_not.mpr h).mono fun _ hi => ite_eq_right hi)
  rw [hg, R.upper, R.lower, R12EngineLift.Flag.zeroCut]
  split <;> rfl

theorem zero (i : I) (hi : (X i).IsZero) : R.x i = hyMap Surface.zero R.s := by
  apply fun_ext
  intro t
  rw [R.cut, hi, ← R.raw_zero]
  rfl

theorem cut_at (i : I) (hx : R.x i = germ j x) (t : Sample → ℝ) :
    raw ((X i).cut (germ j t)) = germ j (fun k => x k (t k)) := by
  have h := (R.cut i (germ j t)).symm
  rw [hx, hyMap₂_germ] at h
  exact h

theorem zero_at (hs : R.s = germ j s) (t : Sample → ℝ) :
    raw (R12EngineLift.Flag.zeroCut W (germ j t)) = germ j (fun k => (s k).zero (t k)) := by
  rw [R.raw_zero, hs, hyMap_germ, hyMap₂_germ]

theorem supported (i : I) (h : W.Sub → G.R) :
    Mesh.Supported (fun t => h ((X i).cut t) - h (R12EngineLift.Flag.zeroCut W t))
      (hyMap Surface.b R.s) := by
  refine ⟨R.bounded, ?_⟩
  intro t ht
  apply sub_eq_zero.mpr
  apply congrArg h
  apply raw_inj
  rw [R.raw_zero]
  change ((X i).cut t).zone.z = _
  rw [← R.cut]
  have hf := R.fits i
  have hg := R.good
  generalize R.s = a at ht hf hg ⊢
  generalize R.x i = w at hf ⊢
  obtain ⟨k, s, f, u, rfl, rfl, rfl⟩ := hy_triple_germ a w t
  rw [hyMap_germ, gneg] at ht
  rw [hyPred₂_iff] at hf
  rw [hyPred_iff] at hg
  rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ, germ_eq]
  have hn : ∀ᶠ l in NSA.base k, ¬ (- (s l).b < u l ∧ u l ≤ (s l).b) := by
    apply Ultrafilter.eventually_not.mpr
    exact fun h => ht ⟨(hyPred₂_iff (· < ·)).mpr (h.mono fun _ h' => h'.1),
      (gle _ _).mpr (h.mono fun _ h' => h'.2)⟩
  filter_upwards [hf, hg, hn] with l hl gl nl
  have hb := gl.2.2
  unfold Surface.zero
  split
  · rename_i he
    exact hl.2.2.1 _ (le_of_not_gt fun h => nl ⟨h, he.trans hb.le⟩)
  · rename_i he
    exact hl.2.2.2 _ (lt_of_not_ge fun h => nl ⟨by linarith, h⟩)

end Reading

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GridLift

namespace Reading

variable {G : Scale} {W : (P751.carrier G).Obj} {I : Obj.{0}}
  {X : I → R12EngineLift.Flag W} (R : Reading (I := I) X)
  {j : Stage} {s : Sample → Surface} {x y : Sample → FlatCut}

theorem lift_at (i : I) (hs : R.s = germ j s) (hx : R.x i = germ j x)
    (h : W.Sub → G.R) (p : Sample → P751.Std.Flat → ℝ)
    (matchRank : ∀ (r : Reidx j) (U : W.Sub) (a : Sample → P751.Std.Flat),
      raw U = germ r.stage a → G.EqMod (germ r.stage (fun k => p (r k) (a k))) (h U).val) :
    G.EqMod (germ j (fun k => Mesh.integralAt (s k).e (s k).b
      (fun t => p k (x k t) - p k ((s k).zero t))))
      (R12EngineLift.Flag.liftCuts (X i).cut h).val := by
  have he := R.step.symm
  have hb := R.supported i h
  rw [hs, hyMap_germ] at he hb
  refine integral_value he hb ?_
  intro t
  obtain ⟨r, z, rfl⟩ := real_at (j := j) t
  have hx' := hx.trans (rebase r x)
  have hs' := hs.trans (rebase r s)
  have h1 := matchRank r _ _ (R.cut_at i hx' z)
  have h2 := matchRank r _ _ (R.zero_at hs' z)
  rw [rebase r (fun k t => p k (x k t) - p k ((s k).zero t)), hyMap₂_germ]
  have e := sub_eq h1 h2
  rw [gsub] at e
  exact e

theorem inner_at (v : I) (hs : R.s = germ j s) (hy : R.x v = germ j y)
    (U : W.Sub) {a : Sample → P751.Std.Flat} (ha : raw U = germ j a) :
    G.EqMod (germ j (fun k => (s k).inner (a k) (y k)))
      (R12EngineLift.Flag.liftCuts (X v).cut (fun V => (U ⊓ V).dim)).val := by
  refine R.lift_at v hs hy _ (fun k => (s k).rank (a k)) ?_
  intro r V c hc
  have hl := R.lower
  rw [hs, rebase r s, hyMap_germ] at hl
  exact rank_at (s := fun k => s (r k)) hl U V (ha.trans (rebase r a)) hc

theorem pair_at (u v : I) (hs : R.s = germ j s) (hx : R.x u = germ j x)
    (hy : R.x v = germ j y) :
    G.EqMod (germ j (fun k => (s k).pair (x k) (y k)))
      (R12EngineLift.Flag.pairCuts (X u).cut (X v).cut).val := by
  refine R.lift_at u hs hx
    (fun U => R12EngineLift.Flag.liftCuts (X v).cut (fun V => (U ⊓ V).dim))
    (fun k a => (s k).inner a (y k)) ?_
  intro r U a ha
  exact R.inner_at v (hs.trans (rebase r s)) (hy.trans (rebase r y)) U ha

end Reading

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd

namespace GridLift

variable {G : Scale}

theorem add_eq {x y a b : Hy ℝ} (hx : G.EqMod x a) (hy : G.EqMod y b) :
    G.EqMod (x + y) (a + b) := by
  change G.Tiny (x + y - (a + b))
  rw [add_sub_add_comm]
  exact tiny_add hx hy

theorem sq_eq {x : Hy ℝ} {a : G.R} (h : G.EqMod x a.val) : G.EqMod (x ^ 2) (a.val ^ 2) := by
  change G.Tiny (x ^ 2 - a.val ^ 2)
  rw [sq_sub_sq, mul_comm]
  exact tiny_mul_mod h (mod_add (mod_of_eq h) (mod_mem (G := G) a.property))

theorem hmax_at (j : Stage) (a : Sample → ℝ) :
    max (germ j a) 0 = germ j (fun i => max (a i) 0) := by
  by_cases h : 0 ≤ germ j a
  · rw [max_eq_left h, germ_eq]
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _, gle] at h
    exact h.mono fun _ hi => (max_eq_left hi).symm
  · have k := le_of_not_ge h
    rw [max_eq_right k, show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _, germ_eq]
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _, gle] at k
    exact k.mono fun _ hi => (max_eq_right hi).symm

theorem sqrt_square (x : Hy ℝ) : (hsqrt x) ^ 2 = max x 0 := by
  obtain ⟨j, a, rfl⟩ := hy_single_germ x
  rw [hsqrt, hyMap_germ, pow_two, gmul, hmax_at]
  apply congrArg (germ j)
  funext i
  by_cases h : 0 ≤ a i
  · rw [max_eq_left h, Real.mul_self_sqrt h]
  · rw [max_eq_right (le_of_not_ge h), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_mul]

theorem sqrt_mod {x : Hy ℝ} (h : G.Mod x) : G.Mod (hsqrt x) := by
  have hs := sqrt_square x
  have hv : max x 0 ≤ |x| := max_le (le_abs_self _) (abs_nonneg _)
  have ha : |hsqrt x| ≤ |x| + 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [abs_nonneg x, sq_nonneg (hsqrt x - 1), sq_nonneg (hsqrt x + 1)]
  obtain ⟨k, hk⟩ := mod_iff.mp (P751.mod_le (mod_add (mod_abs h) (mod_one _)) (abs_nonneg _) ha)
  exact mod_iff.mpr ⟨k, by simpa only [abs_abs] using hk⟩

theorem max_diff (x y : Hy ℝ) : max x 0 - max y 0 ≤ |x - y| := by
  apply sub_le_iff_le_add.mpr
  refine max_le ?_ (add_nonneg (abs_nonneg _) (le_max_right _ _))
  exact (sub_le_iff_le_add.mp (le_abs_self (x - y))).trans
    (add_le_add_right (le_max_left y 0) _)

theorem positive_eq {x y : Hy ℝ} (h : G.EqMod x y) :
    G.EqMod (max x 0) (max y 0) := by
  have ht : G.Tiny (x - y) := h
  have hv : |max x 0 - max y 0| ≤ |x - y| :=
    abs_sub_le_iff.mpr ⟨max_diff _ _, by rw [abs_sub_comm]; exact max_diff _ _⟩
  exact tiny_of_abs_le ht hv

theorem sqrt_residue {x : Hy ℝ} {a : G.R} (h : G.EqMod x a.val) :
    G.EqMod (max x 0) (res G (hsqrt a.val) ^ 2).val := by
  have ht := positive_eq h
  rw [← sqrt_square a.val] at ht
  have hm : G.Mod (hsqrt a.val) := sqrt_mod (mod_mem (G := G) a.property)
  have hh := sq_eq (a := res G (hsqrt a.val)) (res_approx hm)
  have he := eqMod_trans ht hh
  simp only [pow_two] at he ⊢
  exact he

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd


open GridLift

namespace Reading

variable {G : Scale} {W : (P751.carrier G).Obj} {I : Obj.{0}}
  {X : I → R12EngineLift.Flag W} (R : Reading (I := I) X)
  {j : Stage} {s : Sample → Surface} {x y : Sample → FlatCut}

theorem d2_max_at (u v : I) (hs : R.s = germ j s) (hx : R.x u = germ j x)
    (hy : R.x v = germ j y) :
    G.EqMod (germ j (fun k => max ((s k).d2 (x k) (y k)) 0)) ((X u).d (X v) ^ 2).val := by
  let z := R12EngineLift.Flag.pairCuts (X u).cut (X v).cut
  have h := R.pair_at u v hs hx hy
  have e := sub_eq (add_eq (R.pair_at u u hs hx hx) (R.pair_at v v hs hy hy)) (add_eq h h)
  rw [gadd, gadd, gsub] at e
  have he : G.EqMod (germ j (fun k => (s k).d2 (x k) (y k)))
      (R12EngineLift.Flag.pairCuts (X u).cut (X u).cut +
       R12EngineLift.Flag.pairCuts (X v).cut (X v).cut - 2 * z).val := by
    simp only [Surface.d2, two_mul]
    exact e
  rw [← hmax_at]
  exact sqrt_residue he

theorem d2_at (u v : I) (hs : R.s = germ j s) (hx : R.x u = germ j x)
    (hy : R.x v = germ j y) (nn : ∀ᶠ k in NSA.base j, 0 ≤ (s k).d2 (x k) (y k)) :
    G.EqMod (germ j (fun k => (s k).d2 (x k) (y k))) ((X u).d (X v) ^ 2).val := by
  have h := R.d2_max_at u v hs hx hy
  have e : germ j (fun k => max ((s k).d2 (x k) (y k)) 0) =
      germ j (fun k => (s k).d2 (x k) (y k)) :=
    germ_eq.mpr (nn.mono fun _ hk => max_eq_left hk)
  rwa [e] at h

end Reading

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open Conjectures.Bsd GermKit

/-- The common finite support table supplied by legality. -/
structure Grains (Q : Probe) (G : Scale) where
  grain : Q → W3.Grain G
  j : Stage
  idx : Sample → Type
  token : Q.obj.token = g j idx
  sets : ∀ i, idx i → Finset ℝ
  points : ∀ (q : Q) (r : Reidx j) (v : ∀ i, idx (r i)), payload q = pay r.stage v →
    payload (grain q).points = pay r.stage (fun i => sets (r i) (v i))

namespace Grains

variable {G : Scale} {Q : Probe}

theorem of_internal (s : Q → W3.Grain G)
    (h : IsInternal (A := Q.obj) (B := HFinset (fixed ℝ)) (fun q => (s q).points)) :
    ∃ d : Grains Q G, d.grain = s := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, a, ha⟩ := obj_single_tok Q.obj
  obtain ⟨p, t, ht⟩ := exists_pay ((tok_payload u).trans
    (arrTok ha (finsetTok (fixedTok ℝ k))))
  refine ⟨⟨s, p.stage, fun i => a (p i), atStage ha p, t, ?_⟩, rfl⟩
  intro q r v hv
  have e : (s q).points = ieval u q := congrFun hu q
  rw [e]
  exact evalPay (finsetTok (fixedTok ℝ r.stage)) (payAt (x := u) ht.symm r) hv

variable (d : Grains Q G)

abbrev Rows (i : Sample) := Σ q : d.idx i, ↥(d.sets i q)

def graph : Obj.{0} := Obj.ofToken (g d.j d.Rows)

theorem graph_token : d.graph.token = g d.j d.Rows := Obj.token_ofToken _

theorem test_graph : Testable d.graph := by
  let B (i : Sample) (q : d.idx i) := ↥(d.sets i q)
  let F (q : Q) := Obj.ofToken (ev (table d.j B) (payload q))
  refine graphTest (Q := Q) (H := G) (F := F) (b := B) d.token
    (fun q => Obj.token_ofToken _) ?_ d.graph_token
  intro q
  obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload q).trans d.token)
  have he : (F q).token = g r.stage (fun i => B (r i) (v i)) := by
    unfold F
    rw [Obj.token_ofToken, ← hv, table_pay]
  refine ⟨(finiteAt he).mpr (Eventually.of_forall fun _ => inferInstance), ?_⟩
  have h := (d.grain q).light.bound
  rw [XTR.cardPay (fixedTok ℝ r.stage) (d.points q r v hv.symm)] at h
  change G.Mod (hnatToReal (hcard (F q)))
  rw [cardAt he]
  simpa only [B, Nat.card_eq_fintype_card, Fintype.card_coe] using h

def first : Arr d.graph Q.obj :=
  pack (arrTok d.graph_token d.token) (fun _ x => x.1)

def level : Arr d.graph (fixed ℝ) :=
  pack (arrTok d.graph_token (fixedTok ℝ d.j)) (fun _ x => x.2.val)

theorem first_at {x : d.graph} (r : Reidx d.j) (v : ∀ i, d.Rows (r i))
    (hx : payload x = pay r.stage v) :
    payload (ieval d.first x) = pay r.stage (fun i => (v i).1) := by
  have he : payload d.first = pay d.j (fun i (x : d.Rows i) => x.1) := payPack _ _
  exact evalPay (atStage d.token r) (payAt he r) hx

theorem level_at {x : d.graph} (r : Reidx d.j) (v : ∀ i, d.Rows (r i))
    (hx : payload x = pay r.stage v) :
    (ieval d.level x : Hy ℝ) = germ r.stage (fun i => (v i).2.val) := by
  have he : payload d.level = pay d.j (fun i (x : d.Rows i) => x.2.val) := payPack _ _
  have hv := evalPay (fixedTok ℝ r.stage) (payAt he r) hx
  exact fixedPay hv

theorem level_mem (x : d.graph) :
    HFinset.mem (I := fixed ℝ) (ieval d.level x) (d.grain (ieval d.first x)).points := by
  obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload x).trans d.graph_token)
  have h := d.points _ r _ (d.first_at r v hv.symm)
  exact (XTR.memPay (payFixed _ (d.level_at r v hv.symm)) h).mpr
    (Eventually.of_forall fun i => (v i).2.property)

theorem locate (q : Q) (t : Hy ℝ) (ht : HFinset.mem t (d.grain q).points) :
    ∃ x : d.graph, ieval d.first x = q ∧ ieval d.level x = t := by
  obtain ⟨p, v, hv⟩ := exists_pay ((tok_payload q).trans d.token)
  obtain ⟨r, y, hy⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ p.stage))
  let w := p.comp r
  have hq := payAt (x := q) hv.symm r
  have hp := d.points q w (fun i => v (r i)) hq
  obtain ⟨u, _, hu⟩ := reindex_of_eventually ((XTR.memPay hy.symm hp).mp ht)
  let z (i : Sample) : d.Rows ((w.comp u) i) := ⟨v (r (u i)), y (u i), hu i⟩
  let x := pack (atStage d.graph_token (w.comp u)) z
  have hx : payload x = pay u.stage z := payPack _ _
  refine ⟨x, payload_inj ((d.first_at (w.comp u) z hx).trans (payAt hq u).symm), ?_⟩
  exact (d.level_at (w.comp u) z hx).trans
    ((congrArg (germEquiv ℝ).symm (g_reidx u y)).trans (fixedPay hy.symm).symm)

end Grains
end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open GermKit Conjectures.Bsd

theorem table_at {α : Type} [Nonempty α] {I : Obj.{0}}
    {j : Stage} {a : Sample → Type} (f : ∀ i, a i → α) (r : Reidx j)
    {p : I} (v : ∀ i, a (r i)) (hv : payload p = pay r.stage v) :
    P751.get (table j f) p = germ r.stage (fun i => f (r i) (v i)) := by
  rw [P751.get, hv, table_pay]
  rfl

namespace Grains

variable {Q : Probe} {G : Scale} (d : Grains Q G)

def supportCode (p : Q) : Hy (Finset ℝ) := P751.get (table d.j d.sets) p

theorem mem_code (p : Q) (t : Hy ℝ) :
    HFinset.mem (I := fixed ℝ) t (d.grain p).points ↔
      hyPred₂ (fun s y => y ∈ s) (d.supportCode p) t := by
  obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload p).trans d.token)
  obtain ⟨q, y, hy⟩ := exists_pay ((tok_payload (I := fixed ℝ) t).trans (fixedTok ℝ r.stage))
  let u := r.comp q
  have h := payAt (x := p) hv.symm q
  have e := d.points p u (fun k => v (q k)) h
  rw [XTR.memPay hy.symm e, supportCode,
    table_at d.sets u (fun k => v (q k)) h, fixedPay hy.symm]
  exact (hyPred₂_iff (fun (s : Finset ℝ) y => y ∈ s) (j := q.stage)
    (x := fun i => d.sets (r (q i)) (v (q i))) (y := y)).symm

/-- The graph table can be read as one function of the threshold per row. -/
theorem uncurry {Y : Q → Hy ℝ → Z}
    (h : Coded (I := d.graph) (fun x => Y (ieval d.first x) (ieval d.level x))) :
    ∃ y : Q → Hy FlatCut, Coded (I := Q.obj) y ∧
      ∀ (p : Q) (t : Hy ℝ), HFinset.mem (I := fixed ℝ) t (d.grain p).points →
        hyMap₂ (fun f a => f a) (y p) t = Y p t := by
  obtain ⟨u, hu⟩ := get_rep h
  let r := Reidx.grow (Stage.le_joint_left d.j (GermKit.support u))
  obtain ⟨g, hg⟩ := support_le (d := u) (j := r.stage) (Stage.le_joint_right ..)
  let F (i : Sample) (p : d.idx (r i)) : FlatCut := fun t =>
    if ht : t ∈ d.sets (r i) p then g i (D.mk (d.Rows (r i)) ⟨p, t, ht⟩)
    else P751.Std.zero
  refine ⟨fun p => P751.get (table r.stage F) p, get_code Q.obj _, ?_⟩
  intro p t ht
  obtain ⟨x, rfl, rfl⟩ := d.locate p t ht
  obtain ⟨q, v, hv⟩ := exists_pay ((tok_payload x).trans (atStage d.graph_token r))
  have hp := d.first_at (r.comp q) v hv.symm
  have hl := d.level_at (r.comp q) v hv.symm
  have hy := hu x
  rw [← hg, get_g (a := fun i => d.Rows (r i)) q v hv.symm] at hy
  change hyMap₂ (fun f a => f a) (P751.get (table r.stage F) (ieval d.first x))
    (ieval d.level x) = _
  rw [← hy, table_at F q (fun i => (v i).1) hp, hl]
  change hyMap₂ (fun f a => f a) (germ q.stage (fun i => F (q i) (v i).1))
    (germ q.stage (fun i => (v i).2.val)) = _
  rw [hyMap₂_germ]
  apply congrArg (germ q.stage)
  funext i
  exact dite_eq_left (v i).2.property

end Grains
end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift.Grains

open GermKit

variable {Q : Probe} {G : Scale} (d : Grains Q G)

/-- A single extremal graph entry bounds all score levels. -/
theorem bound : ∃ b : Hy ℝ, G.Mod b ∧ 0 < b ∧
    ∀ (p : Q) (x : Hy ℝ), HFinset.mem (I := fixed ℝ) x (d.grain p).points → |x| < b := by
  by_cases hn : Nonempty d.graph
  · obtain ⟨x⟩ := hn
    obtain ⟨r, v, _⟩ := exists_pay ((tok_payload x).trans d.graph_token)
    have hmax (i : Sample) : ∃ w : d.Rows (r i), Finite (d.Rows (r i)) →
        ∀ y : d.Rows (r i), |y.2.val| ≤ |w.2.val| := by
      by_cases h : Finite (d.Rows (r i))
      · let _ := Fintype.ofFinite (d.Rows (r i))
        obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ
          (fun z : d.Rows (r i) => |z.2.val|) ⟨v i, Finset.mem_univ _⟩
        exact ⟨w, fun _ y => hw y (Finset.mem_univ _)⟩
      · exact ⟨v i, fun he => (h he).elim⟩
    choose w hw using hmax
    let y := pack (atStage d.graph_token r) w
    let a : Hy ℝ := ieval d.level y
    have ha : G.Mod a := (d.grain (ieval d.first y)).mod (d.level_mem y)
    refine ⟨|a| + 1, mod_add (mod_abs ha) (mod_one _), add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one, ?_⟩
    intro p t ht
    obtain ⟨z, _, rfl⟩ := d.locate p t ht
    apply lt_of_le_of_lt _ (lt_add_one |a|)
    obtain ⟨q, u, hu⟩ := exists_pay ((tok_payload z).trans (atStage d.graph_token r))
    have he : a = germ q.stage (fun i => (w (q i)).2.val) :=
      (d.level_at r w (payPack _ _)).trans (rebase q _)
    rw [he, d.level_at (r.comp q) u hu.symm, gabs, gabs]
    exact (gle (j := q.stage) _ _).mpr
      (((finiteAt (atStage d.graph_token (r.comp q))).mp d.test_graph.finite).mono
        fun i hi => hw (q i) hi (u i))
  · refine ⟨1, mod_one _, zero_lt_one, ?_⟩
    intro p t ht
    obtain ⟨x, _⟩ := d.locate p t ht
    exact (hn ⟨x⟩).elim

end GridLift.Grains

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open GermKit Conjectures.Bsd

/-- Use the first support level at or above the threshold, if any. -/
def snap (s : Finset ℝ) (t : ℝ) : ℝ :=
  if h : (s.filter (t ≤ ·)).Nonempty then (s.filter (t ≤ ·)).min' h else t

theorem le_snap (s : Finset ℝ) (t : ℝ) : t ≤ snap s t := by
  unfold snap
  split
  · rename_i h
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact le_rfl

theorem snap_spec {s : Finset ℝ} {t x : ℝ} (hx : x ∈ s) (h : t ≤ x) :
    snap s t ∈ s ∧ snap s t ≤ x := by
  have hm : x ∈ s.filter (t ≤ ·) := Finset.mem_filter.mpr ⟨hx, h⟩
  have hn : (s.filter (t ≤ ·)).Nonempty := ⟨x, hm⟩
  rw [snap, dite_eq_left hn]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hn)).1, Finset.min'_le _ _ hm⟩

def extendCut (s : Finset ℝ) (p : FlatCut × P751.Std.Flat) : FlatCut :=
  fun t => if snap s t ∈ s then p.1 (snap s t) else p.2

theorem snap_order (s : Hy (Finset ℝ)) (t : Hy ℝ) : t ≤ hyMap₂ snap s t := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ s t
  rw [hyMap₂_germ, gle]
  exact Eventually.of_forall fun _ => le_snap _ _

theorem snap_upper (s : Hy (Finset ℝ)) (t x : Hy ℝ)
    (hx : hyPred₂ (fun a y => y ∈ a) s x) (h : t ≤ x) :
    hyPred₂ (fun a y => y ∈ a) s (hyMap₂ snap s t) ∧ hyMap₂ snap s t ≤ x := by
  obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := hy_triple_germ s t x
  rw [hyPred₂_iff] at hx
  rw [gle] at h
  rw [hyMap₂_germ, hyPred₂_iff, gle]
  have he := (hx.and h).mono fun _ hq => snap_spec hq.1 hq.2
  exact ⟨he.mono fun _ hi => hi.1, he.mono fun _ hi => hi.2⟩

theorem ext_formula (s : Hy (Finset ℝ)) (p : Hy (FlatCut × P751.Std.Flat)) (t : Hy ℝ) :
    hyMap₂ (fun f a => f a) (hyMap₂ extendCut s p) t =
    if hyPred₂ (fun a y => y ∈ a) s (hyMap₂ snap s t) then
      hyMap₂ (fun f a => f a) (hyMap Prod.fst p) (hyMap₂ snap s t)
    else hyMap Prod.snd p := by
  obtain ⟨j, a, b, c, rfl, rfl, rfl⟩ := hy_triple_germ s p t
  simp only [hyMap₂_germ, hyMap_germ, hyPred₂_iff]
  split
  · rename_i h
    exact germ_eq.mpr (h.mono fun _ hi => ite_eq_left hi)
  · rename_i h
    exact germ_eq.mpr ((Ultrafilter.eventually_not.mpr h).mono fun _ hi => ite_eq_right hi)

theorem ext_eval (s : Hy (Finset ℝ)) (f : Hy FlatCut) (b : Z) (t : Hy ℝ) :
    hyMap₂ (fun g a => g a) (hyMap₂ extendCut s (hyMap₂ Prod.mk f b)) t =
    if hyPred₂ (fun a y => y ∈ a) s (hyMap₂ snap s t) then
      hyMap₂ (fun g a => g a) f (hyMap₂ snap s t) else b := by
  rw [ext_formula]
  obtain ⟨j, a, c, rfl, rfl⟩ := hy_pair_germ f b
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ]

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open Conjectures.Bsd

variable {G : Scale} {W : (P751.carrier G).Obj} {Q : Probe}

theorem Grains.read (d : Grains Q G) (X : Q → R12EngineLift.Flag W)
    (gr : ∀ p, R12EngineLift.Grained (X p).cut (d.grain p))
    (hc : Coded (I := d.graph) (fun x =>
      raw ((X (ieval d.first x)).cut (ieval d.level x)))) :
    ∃ y : Q → Hy FlatCut, Coded (I := Q.obj) y ∧
      ∀ (p : Q) (t : Hy ℝ), hyMap₂ (fun f a => f a) (y p) t = raw ((X p).cut t) := by
  obtain ⟨y, hy, ey⟩ := d.uncurry (Y := fun p t => raw ((X p).cut t)) hc
  have hs : Coded (I := Q.obj) d.supportCode := get_code _ _
  refine ⟨_, hs.map₂ (hy.map₂ (Coded.const Q.obj W.den.z) Prod.mk) extendCut, ?_⟩
  intro p t
  rw [ext_eval, ← d.mem_code]
  let z := hyMap₂ snap (d.supportCode p) t
  have step (x : Hy ℝ) (hx : HFinset.mem (I := fixed ℝ) x (d.grain p).points)
      (ht : t ≤ x) : HFinset.mem (I := fixed ℝ) z (d.grain p).points ∧ z ≤ x :=
    ⟨(d.mem_code p z).mpr (snap_upper _ t x ((d.mem_code p x).mp hx) ht).1,
      (snap_upper _ t x ((d.mem_code p x).mp hx) ht).2⟩
  split
  · rename_i hz
    rw [ey p _ hz]
    exact congrArg raw (le_antisymm ((X p).antitone (snap_order _ t))
      ((gr p).le fun x hx ht => (step x hx ht).2))
  · rename_i hz
    have h : (X p).cut t = ⊥ :=
      (gr p).empty fun x hx => lt_of_not_ge fun ht => hz (step x hx ht).1
    rw [h]
    rfl

theorem graph_read (Q : Probe) (X : Q → R12EngineLift.Flag W)
    (plot : Plot (I := Q) (fun p => fun t : fixed ℝ => (X p).cut t))
    (s : Q → W3.Grain G)
    (hs : IsInternal (A := Q.obj) (B := HFinset (fixed ℝ)) (fun p => (s p).points))
    (gr : ∀ p, R12EngineLift.Grained (X p).cut (s p)) :
    ∃ (y : Q → Hy FlatCut) (b : Hy ℝ), Coded (I := Q.obj) y ∧ G.Mod b ∧ 0 < b ∧
      (∀ (p : Q) (t : Hy ℝ), hyMap₂ (fun f a => f a) (y p) t = raw ((X p).cut t)) ∧
      ∀ p, (X p).box b := by
  obtain ⟨d, rfl⟩ := Grains.of_internal s hs
  let J : Probe := ⟨d.graph, d.test_graph⟩
  have h := plot J d.first (fun i => ieval d.level i) ⟨d.level, rfl⟩
  have hc : Coded (I := d.graph) (fun i =>
      raw ((X (ieval d.first i)).cut (ieval d.level i))) :=
    (zonePlot (Q := J) (A := fun _ => W.wire)
      (fun i => ((X (ieval d.first i)).cut (ieval d.level i)).zone)).mp h
  obtain ⟨y, hy, ey⟩ := d.read X gr hc
  obtain ⟨b, hb, hp, bd⟩ := d.bound
  refine ⟨y, b, hy, hb, hp, ey, fun p => ⟨?_, ?_⟩⟩
  · intro t ht
    exact (gr p).full fun x hx => ht.trans (abs_le.mp (bd p x hx).le).1
  · intro t ht
    exact (gr p).empty fun x hx => (le_abs_self x).trans_lt ((bd p x hx).trans ht)

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace GridLift

open Conjectures.Bsd GermKit

variable {G : Scale} {W : (P751.carrier G).Obj}

theorem fields (u v : Z) (e b : Hy ℝ) :
    ∃ s : Hy Surface, hyMap Surface.lo s = u ∧ hyMap Surface.hi s = v ∧
      hyMap Surface.e s = e ∧ hyMap Surface.b s = b := by
  obtain ⟨j, w, h, k, hw, rfl, rfl⟩ := hy_triple_germ (hyMap₂ Prod.mk u v) e b
  have hu : hyMap Prod.fst (hyMap₂ Prod.mk u v) = u := by
    obtain ⟨_, _, _, rfl, rfl⟩ := hy_pair_germ u v
    rw [hyMap₂_germ, hyMap_germ]
  have hv : hyMap Prod.snd (hyMap₂ Prod.mk u v) = v := by
    obtain ⟨_, _, _, rfl, rfl⟩ := hy_pair_germ u v
    rw [hyMap₂_germ, hyMap_germ]
  rw [← hw, hyMap_germ] at hu hv
  refine ⟨germ j (fun i => (⟨(w i).1, (w i).2, h i, k i⟩ : Surface)), ?_⟩
  rw [hyMap_germ, hyMap_germ, hyMap_germ, hyMap_germ]
  exact ⟨hu, hv, rfl, rfl⟩

theorem surf_good {s : Hy Surface} (hl : hyMap Surface.lo s = W.den.z)
    (hh : hyMap Surface.hi s = W.num.z)
    (he : hyMap Surface.e s = Mesh.mesh) (hp : 0 < hyMap Surface.b s) :
    hyPred Surface.Good s := by
  have h : below (hyMap Surface.lo s) (hyMap Surface.hi s) := by
    rw [hl, hh]
    exact (raw_le (⊥ : W.Sub) ⊤).mp bot_le
  have ht : 0 < hyMap Surface.e s := he.symm ▸ mesh_pos
  obtain ⟨j, a, rfl⟩ := hy_single_germ s
  rw [hyMap_germ, hyMap_germ, below_at] at h
  rw [hyMap_germ, show (0 : Hy ℝ) = germ j (fun _ => 0) from const_at j _] at ht hp
  rw [hyPred_iff]
  exact h.and (((hyPred₂_iff (· < ·)).mp ht).and ((hyPred₂_iff (· < ·)).mp hp))

theorem implication_at {j : Stage} {α : Type} (P R : Sample → α → Prop)
    (h : ∀ (r : Reidx j) (x : Sample → α), (∀ i, P (r i) (x i)) →
      ∀ᶠ i in NSA.base r.stage, R (r i) (x i)) :
    ∀ᶠ i in NSA.base j, ∀ x, P i x → R i x := by
  by_contra hn
  obtain ⟨r, _, hr⟩ := reindex_of_eventually (Ultrafilter.eventually_not.mpr hn)
  have bad : ∀ i, ∃ x, P (r i) x ∧ ¬ R (r i) x := by
    intro i
    obtain ⟨x, hx⟩ := not_forall.mp (hr i)
    exact ⟨x, not_imp.mp hx⟩
  choose x hx hbad using bad
  obtain ⟨i, hi⟩ := (h r x hx).exists
  exact hbad i hi

theorem surf_fits {s : Hy Surface} {y : Hy FlatCut} (X : R12EngineLift.Flag W)
    (hl : hyMap Surface.lo s = W.den.z) (hh : hyMap Surface.hi s = W.num.z)
    (cut : ∀ t : Hy ℝ, hyMap₂ (fun f a => f a) y t = raw (X.cut t))
    (box : X.box (hyMap Surface.b s)) : hyPred₂ Surface.Fits s y := by
  obtain ⟨j, a, f, rfl, rfl⟩ := hy_pair_germ s y
  rw [hyMap_germ] at hl hh box
  have at_cut (r : Reidx j) (t : Sample → ℝ) :
      raw (X.cut (germ r.stage t)) = germ r.stage (fun k => f (r k) (t k)) := by
    rw [← cut, rebase r f, hyMap₂_germ]
  have bounds : ∀ᶠ k in NSA.base j, ∀ t, (a k).lo.val ≤ (f k t).val ∧
      (f k t).val ≤ (a k).hi.val := by
    apply forall_at
    intro r t
    have l := (raw_le (⊥ : W.Sub) (X.cut (germ r.stage t))).mp bot_le
    have u := (raw_le (X.cut (germ r.stage t)) (⊤ : W.Sub)).mp le_top
    change below W.den.z _ at l
    change below _ W.num.z at u
    rw [at_cut, ← hl, rebase r (fun k => (a k).lo), below_at] at l
    rw [at_cut, ← hh, rebase r (fun k => (a k).hi), below_at] at u
    exact l.and u
  have mono := implication_at (j := j) (fun _ (z : ℝ × ℝ) => z.1 ≤ z.2)
    (fun k z => (f k z.2).val ≤ (f k z.1).val) (by
      intro r t h
      have hle : germ r.stage (fun i => (t i).1) ≤ germ r.stage (fun i => (t i).2) :=
        (gle _ _).mpr (Eventually.of_forall h)
      have e := (raw_le _ _).mp (X.antitone hle)
      rw [at_cut, at_cut, below_at] at e
      exact e)
  have low := implication_at (j := j) (fun k t => t ≤ -(a k).b)
    (fun k t => f k t = (a k).hi) (by
      intro r t h
      have hle : germ r.stage t ≤ -germ j (fun k => (a k).b) := by
        rw [rebase r (fun k => (a k).b), gneg, gle]
        exact Eventually.of_forall h
      have e : raw (X.cut (germ r.stage t)) = W.num.z := congrArg raw (box.low hle)
      rw [at_cut, ← hh, rebase r (fun k => (a k).hi), germ_eq] at e
      exact e)
  have high := implication_at (j := j) (fun k t => (a k).b < t)
    (fun k t => f k t = (a k).lo) (by
      intro r t h
      have hlt : germ j (fun k => (a k).b) < germ r.stage t := by
        rw [rebase r (fun k => (a k).b)]
        exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall h)
      have e : raw (X.cut (germ r.stage t)) = W.den.z := congrArg raw (box.high hlt)
      rw [at_cut, ← hl, rebase r (fun k => (a k).lo), germ_eq] at e
      exact e)
  rw [hyPred₂_iff]
  filter_upwards [bounds, mono, low, high] with k hb hm hl' hh'
  exact ⟨hb, fun {x y} h => hm (x, y) h, hl', hh'⟩

end GridLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GridLift

variable {G : Scale} {W : (P751.carrier G).Obj} {I J : Obj.{0}}

theorem reading_on (Q : Probe) (X : Q → R12EngineLift.Flag W)
    (plot : Plot (I := Q) (fun p => fun t : fixed ℝ => (X p).cut t))
    (grain : ∃ s : Q → W3.Grain G,
      IsInternal (A := Q.obj) (B := HFinset (fixed ℝ)) (fun p => (s p).points) ∧
      ∀ p, R12EngineLift.Grained (X p).cut (s p)) :
    Nonempty (Reading (I := Q.obj) X) := by
  obtain ⟨s, hs, gr⟩ := grain
  obtain ⟨y, b, hy, hb, hp, cut, box⟩ := graph_read Q X plot s hs gr
  obtain ⟨w, hl, hh, he, hw⟩ := fields W.den.z W.num.z Mesh.mesh b
  subst b
  exact ⟨⟨w, y, hy, hl, hh, he, hb, surf_good hl hh he hp,
    fun p => surf_fits (X p) hl hh (cut p) (box p), cut⟩⟩

theorem reading_exists [t : Testable I] (X : I → R12EngineLift.Flag W)
    (legal : R12EngineLift.Flag.LegalFamily (I := I) X) :
    Nonempty (Reading (I := I) X) := by
  let Q : Probe := ⟨I, t⟩
  have h := legal Q (iid I)
  rw [show ieval (iid I) = fun i => i from funext (idEval I)] at h
  exact reading_on Q X h.1 h.2

theorem field_reading (X : I → J → R12EngineLift.Flag W)
    (legal : R12EngineLift.Flag.LegalField (I := I) (J := J) X)
    (Q : Probe) (s : Q → I) (t : Q → J)
    (hs : IsInternal (A := Q.obj) (B := I) s)
    (ht : IsInternal (A := Q.obj) (B := J) t) :
    Nonempty (Reading (I := Q.obj) (fun p => X (s p) (t p))) := by
  obtain ⟨h, g⟩ := legal Q s t hs ht
  exact reading_on Q _ h g

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GermKit

namespace Reading

variable {G : Scale} {W : (P751.carrier G).Obj} {I J : Obj.{0}}
  {X : I → R12EngineLift.Flag W} (R : Reading (I := I) X)

/-- Joint ordinary representatives over a prescribed indexing stage. -/
theorem table_over {j : Stage} {a : Sample → Type} (ha : I.token = g j a) :
    ∃ (r : Reidx j) (s : Sample → Surface) (x : ∀ k, a (r k) → FlatCut),
      R.s = germ r.stage s ∧
      (∀ (p : I) (q : Reidx r.stage) (v : ∀ k, a (r (q k))),
        payload p = pay q.stage v → R.x p = germ q.stage (fun k => x (q k) (v k))) ∧
      ∀ᶠ k in NSA.base r.stage, (s k).Good ∧ ∀ i, (s k).Fits (x k i) := by
  obtain ⟨u, hu⟩ := get_rep R.coded
  obtain ⟨p, t, ht⟩ := exists_pay ((tok_payload (I := fixed Surface) R.s).trans
    (fixedTok Surface j))
  let m := Reidx.grow (Stage.le_joint_left p.stage (GermKit.support u))
  obtain ⟨f, hf⟩ := support_le (d := u) (j := m.stage) (Stage.le_joint_right ..)
  let r := p.comp m
  let s (k : Sample) := t (m k)
  let x (k : Sample) (i : a (r k)) := f k (D.mk _ i)
  have hs : R.s = germ r.stage s := (fixedPay ht.symm).trans (GridLift.rebase m t)
  have readAt (i : I) (q : Reidx r.stage) (v : ∀ k, a (r (q k)))
      (hi : payload i = pay q.stage v) :
      R.x i = germ q.stage (fun k => x (q k) (v k)) := by
    rw [← hu i, ← hf]
    exact get_g (j := r.stage) (a := fun k => a (r k)) q v hi
  refine ⟨r, s, x, hs, readAt, ?_⟩
  have hg := R.good
  rw [hs, hyPred_iff] at hg
  apply hg.and
  refine allAt (atStage ha r) ?_
  intro i q v hi
  have h := R.fits i
  rwa [hs, GridLift.rebase q s, readAt i q v hi, hyPred₂_iff] at h

/-- Internal squared distance even before proving positivity of the finite form. -/
def distance (u v : I) : Hy ℝ :=
  hyMap₂ (fun s p => max (Surface.d2 s p.1 p.2) 0) R.s (hyMap₂ Prod.mk (R.x u) (R.x v))

theorem distance_at (u v : I) {j : Stage} {s : Sample → Surface} {x y : Sample → FlatCut}
    (hs : R.s = germ j s) (hx : R.x u = germ j x) (hy : R.x v = germ j y) :
    R.distance u v = germ j (fun k => max ((s k).d2 (x k) (y k)) 0) := by
  rw [distance, hs, hx, hy, hyMap₂_germ, hyMap₂_germ]

theorem distance_code (u v : Arr J I) :
    Coded (I := J) (fun i => R.distance (ieval u i) (ieval v i)) :=
  (Coded.const J R.s).map₂ ((R.coded.pull u).map₂ (R.coded.pull v) Prod.mk)
    (fun s p => max (Surface.d2 s p.1 p.2) 0)

theorem distance_eq (u v : I) : G.EqMod (R.distance u v) ((X u).d (X v) ^ 2).val := by
  obtain ⟨j, s, x, y, hs, hx, hy⟩ := hy_triple_germ R.s (R.x u) (R.x v)
  rw [R.distance_at u v hs.symm hx.symm hy.symm]
  exact R.d2_max_at u v hs.symm hx.symm hy.symm

theorem distance_array (u v : Arr J I) :
    ∃ f : Arr J (fixed ℝ),
      (∀ i, (ieval f i : Hy ℝ) = R.distance (ieval u i) (ieval v i)) ∧
      Approx (I := J) (fun i => (X (ieval u i)).d (X (ieval v i)) ^ 2) f := by
  obtain ⟨f, hf⟩ := (R.distance_code u v).arr
  have h (i : J) : (ieval f i : Hy ℝ) = R.distance (ieval u i) (ieval v i) :=
    (congrFun hf i).symm
  refine ⟨f, h, fun i => ?_⟩
  rw [h]
  exact R.distance_eq _ _

end Reading

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GermKit

/-- Read an entire field at a common extension of the two given index presentations.
The last clause returns a point of the reading for any two represented arguments. -/
theorem field_table {G : Scale} {W : (P751.carrier G).Obj} {I J : Obj.{0}}
    [hi : Testable I] [hj : Testable J] (X : I → J → R12EngineLift.Flag W)
    (legal : R12EngineLift.Flag.LegalField (I := I) (J := J) X)
    {j : Stage} {a b : Sample → Type} (ha : I.token = g j a) (hb : J.token = g j b) :
    ∃ (r : Reidx j) (s : Sample → Surface) (x : ∀ k, a (r k) → b (r k) → FlatCut)
      (F : ProdObj I J → R12EngineLift.Flag W) (R : Reading (I := ProdObj I J) F),
      R.s = germ r.stage s ∧
      (∀ᶠ k in NSA.base r.stage, (s k).Good ∧ ∀ i l, (s k).Fits (x k i l)) ∧
      ∀ (q : Reidx r.stage) (u : I) (v : J) (y : ∀ k, a (r (q k))) (z : ∀ k, b (r (q k))),
        payload u = pay q.stage y → payload v = pay q.stage z →
        ∃ p : ProdObj I J, F p = X u v ∧ R.x p = germ q.stage (fun k => x (q k) (y k) (z k)) := by
  have hp := prodTok ha hb
  let Q : Probe := ⟨ProdObj I J, XTR.Codec.testProd hi hj⟩
  let L := pack (arrTok hp ha) (fun _ => Prod.fst)
  let T := pack (arrTok hp hb) (fun _ => Prod.snd)
  have hL : payload L = pay j (fun k => @Prod.fst (a k) (b k)) := payPack _ _
  have hT : payload T = pay j (fun k => @Prod.snd (a k) (b k)) := payPack _ _
  obtain ⟨R⟩ := field_reading X legal Q (fun p => ieval L p) (fun p => ieval T p)
    ⟨L, rfl⟩ ⟨T, rfl⟩
  obtain ⟨r, s, x, hs, hx, hg⟩ := R.table_over hp
  refine ⟨r, s, fun k i l => x k (i, l), _, R, hs,
    hg.mono fun _ h => ⟨h.1, fun i l => h.2 (i, l)⟩, ?_⟩
  intro q u v y z hu hv
  let w (k : Sample) := (y k, z k)
  let p := pack (atStage (atStage hp r) q) w
  have hw : payload p = pay q.stage w := payPack _ _
  have h1 : ieval L p = u := payload_inj
    ((evalPay (atStage (atStage ha r) q) (payAt (payAt hL r) q) hw).trans hu.symm)
  have h2 : ieval T p = v := payload_inj
    ((evalPay (atStage (atStage hb r) q) (payAt (payAt hT r) q) hw).trans hv.symm)
  exact ⟨p, congrArg₂ X h1 h2, hx p q w hw⟩

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open GermKit

/-- A pointwise lift at all refinements computes the average at the original stage. -/
theorem mean_at {G : Scale} {I : Obj.{0}} [HFinite I] [Nonempty I]
    {j : Stage} {A : Sample → Type}
    (ha : I.token = g j A) (f : I → G.R) (b : ∀ k, A k → ℝ)
    (hb : ∀ (i : I) (q : Reidx j) (v : ∀ k, A (q k)), payload i = pay q.stage v →
      G.EqMod (germ q.stage (fun k => b (q k) (v k))) (f i).val) :
    G.EqMod (germ j (fun k => (∑' x, b k x) / Nat.card (A k))) (ravg f).val := by
  let u : Arr I (fixed ℝ) := pack (arrTok ha (fixedTok ℝ j)) b
  have hu : payload u = pay j b := payPack _ _
  have lift : Approx f u := by
    intro i
    obtain ⟨q, v, hv⟩ := exists_pay ((tok_payload i).trans ha)
    rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu q) hv.symm)]
    exact hb i q v hv.symm
  rw [← meanAt ha hu, lift.ravg_eq]
  exact res_approx lift.mean_mod

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

namespace MeanLift

variable {G : Scale} {x y : Hy ℝ} {a b : G.R}

theorem add (hx : G.EqMod x a.val) (hy : G.EqMod y b.val) :
    G.EqMod (x + y) (a + b).val :=
  GridLift.add_eq hx hy

theorem sub (hx : G.EqMod x a.val) (hy : G.EqMod y b.val) :
    G.EqMod (x - y) (a - b).val :=
  GridLift.sub_eq hx hy

theorem mul (hx : G.EqMod x a.val) (hy : G.EqMod y b.val) :
    G.EqMod (x * y) (a * b).val := by
  change G.Tiny (x * y - a.val * b.val)
  rw [show x * y - a.val * b.val = (x - a.val) * y + (y - b.val) * a.val by ring]
  exact tiny_add (tiny_mul_mod hx (GridLift.mod_of_eq hy))
    (tiny_mul_mod hy (mod_mem (G := G) a.property))

theorem pow (hx : G.EqMod x a.val) (n : ℕ) :
    G.EqMod (x ^ n) (a ^ n).val := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact eqMod_refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul ih hx

theorem not_tiny (hy : G.EqMod y b.val) (hb : ¬ G.Tiny b.val) : ¬ G.Tiny y := by
  intro ht
  apply hb
  have h := tiny_add ht (tiny_neg (show G.Tiny (y - b.val) from hy))
  rwa [← sub_eq_add_neg, sub_sub_cancel] at h

theorem inv (hy : G.EqMod y b.val) (hb : ¬ G.Tiny b.val) :
    G.EqMod y⁻¹ (b⁻¹).val := by
  have hn := not_tiny hy hb
  have ny : y ≠ 0 := fun h => hn (h.symm ▸ XTR.Reef.tiny_zero G)
  have nb : b.val ≠ 0 := fun h => hb (h.symm ▸ XTR.Reef.tiny_zero G)
  change G.Tiny (y⁻¹ - b.val⁻¹)
  have e : y⁻¹ - b.val⁻¹ = -(y - b.val) * (y⁻¹ * b.val⁻¹) := by
    calc
      _ = (b.val * b.val⁻¹) * y⁻¹ - (y * y⁻¹) * b.val⁻¹ := by
        rw [mul_inv_cancel₀ nb, mul_inv_cancel₀ ny, one_mul, one_mul]
      _ = _ := by ring
  rw [e]
  exact tiny_mul_mod (tiny_neg hy)
    (mod_mul (mod_inv_of_nontiny hn) (mod_inv_of_nontiny hb))

theorem div (hx : G.EqMod x a.val) (hy : G.EqMod y b.val) (hb : ¬ G.Tiny b.val) :
    G.EqMod (x / y) (a / b).val := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul hx (inv hy hb)

variable {j : Stage} {u v : Sample → ℝ}

theorem add_at (hu : G.EqMod (germ j u) a.val) (hv : G.EqMod (germ j v) b.val) :
    G.EqMod (germ j (fun i => u i + v i)) (a + b).val := by
  rw [← gadd]
  exact add hu hv

theorem sub_at (hu : G.EqMod (germ j u) a.val) (hv : G.EqMod (germ j v) b.val) :
    G.EqMod (germ j (fun i => u i - v i)) (a - b).val := by
  rw [← gsub]
  exact sub hu hv

theorem mul_at (hu : G.EqMod (germ j u) a.val) (hv : G.EqMod (germ j v) b.val) :
    G.EqMod (germ j (fun i => u i * v i)) (a * b).val := by
  rw [← gmul]
  exact mul hu hv

theorem div_at (hu : G.EqMod (germ j u) a.val) (hv : G.EqMod (germ j v) b.val)
    (hb : ¬ G.Tiny b.val) :
    G.EqMod (germ j (fun i => u i / v i)) (a / b).val := by
  rw [← hyMap₂_germ (· / ·) j u v]
  exact div hu hv hb

end MeanLift

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GermKit

/-- The nonnegativity input can be filled by Surface.d2_nonneg. -/
def PositiveSurface : Prop :=
  ∀ {s : Surface} {x y : FlatCut}, s.Good → s.Fits x → s.Fits y → 0 ≤ s.d2 x y

def Surface.quad (s : Surface) (x y z w : FlatCut) : ℝ :=
  s.d2 x y + s.d2 y z + s.d2 z w + s.d2 w x - s.d2 x z - s.d2 y w

namespace Reading

variable {G : Scale} {W : (P751.carrier G).Obj} {I J : Obj.{0}}
  {X : I → R12EngineLift.Flag W} (R : Reading (I := I) X)
  {j : Stage} {A : Sample → Type} {s : Sample → Surface}

theorem d2_of (nn : PositiveSurface) (u v : I)
    {x y : Sample → FlatCut} (hs : R.s = germ j s)
    (hx : R.x u = germ j x) (hy : R.x v = germ j y) :
    G.EqMod (germ j (fun k => (s k).d2 (x k) (y k))) ((X u).d (X v) ^ 2).val := by
  have hg := R.good
  have hu := R.fits u
  have hv := R.fits v
  rw [hs, hyPred_iff] at hg
  rw [hs, hx, hyPred₂_iff] at hu
  rw [hs, hy, hyPred₂_iff] at hv
  apply R.d2_at u v hs hx hy
  filter_upwards [hg, hu, hv] with k h a b
  exact nn h a b

/-- A row can include any varying or transformed input to the field. -/
def RowAt (_ha : J.token = g j A) (f : J → R12EngineLift.Flag W)
    (x : ∀ k, A k → FlatCut) : Prop :=
  ∀ (i : J) (q : Reidx j) (v : ∀ k, A (q k)), payload i = pay q.stage v →
    ∃ p : I, X p = f i ∧ R.x p = germ q.stage (fun k => x (q k) (v k))

variable {f h l m : J → R12EngineLift.Flag W} {x y z w : ∀ k, A k → FlatCut}

theorem row_distance (nn : PositiveSurface) (ha : J.token = g j A) (hs : R.s = germ j s)
    (hx : R.RowAt ha f x) (hy : R.RowAt ha h y)
    (i : J) (q : Reidx j) (v : ∀ k, A (q k)) (hi : payload i = pay q.stage v) :
    G.EqMod (germ q.stage (fun k => (s (q k)).d2 (x (q k) (v k)) (y (q k) (v k))))
      ((f i).d (h i) ^ 2).val := by
  obtain ⟨a, ea, ax⟩ := hx i q v hi
  obtain ⟨b, eb, by'⟩ := hy i q v hi
  rw [← ea, ← eb]
  exact R.d2_of nn a b (hs.trans (GridLift.rebase q s)) ax by'

variable [HFinite J] [Nonempty J]

theorem pairavg (nn : PositiveSurface) (ha : J.token = g j A) (hs : R.s = germ j s)
    (hx : R.RowAt ha f x) (hy : R.RowAt ha h y) :
    G.EqMod (germ j (fun k => (∑' i, (s k).d2 (x k i) (y k i)) / Nat.card (A k)))
      (ravg (I := J) (fun i => (f i).d (h i) ^ 2)).val :=
  mean_at ha _ (fun k i => (s k).d2 (x k i) (y k i)) (R.row_distance nn ha hs hx hy)

theorem quadavg (nn : PositiveSurface) (ha : J.token = g j A) (hs : R.s = germ j s)
    (hx : R.RowAt ha f x) (hy : R.RowAt ha h y) (hz : R.RowAt ha l z) (hw : R.RowAt ha m w) :
    G.EqMod (germ j (fun k =>
      (∑' i, (s k).quad (x k i) (y k i) (z k i) (w k i)) / Nat.card (A k)))
      (ravg (I := J) (fun i => (f i).quadGap (h i) (l i) (m i))).val := by
  refine mean_at ha _ (fun k i => (s k).quad (x k i) (y k i) (z k i) (w k i)) ?_
  intro i q v hi
  have xy := R.row_distance nn ha hs hx hy i q v hi
  have yz := R.row_distance nn ha hs hy hz i q v hi
  have zw := R.row_distance nn ha hs hz hw i q v hi
  have wx := R.row_distance nn ha hs hw hx i q v hi
  have xz := R.row_distance nn ha hs hx hz i q v hi
  have yw := R.row_distance nn ha hs hy hw i q v hi
  exact MeanLift.sub_at (MeanLift.sub_at
    (MeanLift.add_at (MeanLift.add_at (MeanLift.add_at xy yz) zw) wx) xz) yw

end Reading

end ReefObstruction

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

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift (Flag)

namespace ReefObstruction

open Conjectures.Bsd GermKit

namespace Reading.RowAt

variable {G : Scale} {W : (P751.carrier G).Obj} {I J K : Obj.{0}}
  {X : I → R12EngineLift.Flag W} {R : Reading (I := I) X}
  {j : Stage} {A B : Sample → Type} {s : Sample → Surface}
  {ha : J.token = g j A} {f : J → R12EngineLift.Flag W} {x : ∀ k, A k → FlatCut}

theorem reindex (row : R.RowAt ha f x) (q : Reidx j) :
    R.RowAt (atStage ha q) f (fun k => x (q k)) := by
  intro i r v hi
  exact row i (q.comp r) v hi

theorem zero (row : R.RowAt ha f x) (hs : R.s = germ j s)
    (hz : ∀ i, (f i).IsZero) :
    R.RowAt ha f (fun k _ => (s k).zero) := by
  intro i q v hi
  obtain ⟨p, hp, _⟩ := row i q v hi
  refine ⟨p, hp, ?_⟩
  have h : (X p).IsZero := hp.symm ▸ hz i
  rw [R.zero p h, hs, GridLift.rebase q s, hyMap_germ]

/-- Change the averaging variable by a represented map of sample sets. -/
theorem pull (row : R.RowAt ha f x) (hb : K.token = g j B)
    (u : K → J) (m : ∀ k, B k → A k)
    (hu : ∀ (i : K) (q : Reidx j) (v : ∀ k, B (q k)), payload i = pay q.stage v →
      payload (u i) = pay q.stage (fun k => m (q k) (v k))) :
    R.RowAt hb (fun i => f (u i)) (fun k t => x k (m k t)) := by
  intro i q v hi
  exact row (u i) q _ (hu i q v hi)

theorem pull_arr (row : R.RowAt ha f x) (hb : K.token = g j B)
    (u : Arr K J) (m : ∀ k, B k → A k) (hu : payload u = pay j m) :
    R.RowAt hb (fun i => f (ieval u i)) (fun k t => x k (m k t)) :=
  row.pull hb (fun i => ieval u i) m
    (fun _ q _ hi => evalPay (atStage ha q) (payAt hu q) hi)

end Reading.RowAt

end ReefObstruction

end
