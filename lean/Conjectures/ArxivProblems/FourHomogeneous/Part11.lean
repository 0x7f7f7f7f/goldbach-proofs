import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- SplitArm -/
section
/-! Cut a single arm at an internal vertex. The two shorter lines are
realized independently, leaving only the colour count there open. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x y v : V} {l m : List V}
  {f g : V → Hue} {r : V → V → Hue} {a b d : Hue}

theorem splitArm_head (l m : List V) (v y : V) :
    (l ++ v :: m).headD y = l.headD v := by
  cases l <;> rfl

theorem splitArm_last (l m : List V) (v x : V) :
    (l ++ v :: m).reverse.headD x = m.reverse.headD v := by
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
    splitArm_head]

private theorem splitArm_head_mem (l : List V) (v : V) : l.headD v = v ∨ l.headD v ∈ l := by
  cases l with
  | nil => exact .inl rfl
  | cons _ _ => exact .inr (List.mem_cons_self ..)

variable [DecidableEq V]

theorem InteriorFit.congr_line (h : G.InteriorFit l f) (p : G.Line y x l)
    (hx : g x = f x) (hy : g y = f y) (hl : ∀ z ∈ l, g z = f z) :
    G.InteriorFit l g := by
  intro z hz
  have nb (w : V) (hw : w ∈ G.nb z) : g w = f w := by
    have hh := p.nb_subset hz hw
    simp only [mem_insert,List.mem_toFinset] at hh
    rcases hh with rfl | rfl | hh
    · exact hx
    · exact hy
    · exact hl w hh
  rw [hl z hz,image_congr nb]
  refine ⟨?_,(h z hz).2⟩
  intro w hw
  rw [nb w hw]
  exact (h z hz).1 w hw

theorem Arm.realize_split (p : G.Arm x y (l ++ v :: m))
    (ha : a ≠ topHue)
    (hL : ArmFit l.length (f x) (r x (l.headD v)) a b)
    (hR : ArmFit m.length a d (f y) (r y (m.reverse.headD v))) :
    ∃ k : V → Hue, (∀ z, z ∉ l ++ v :: m → k z = f z) ∧
      k (l.headD v) = r x (l.headD v) ∧ k (m.reverse.headD v) = r y (m.reverse.headD v) ∧
      k v = a ∧ ∀ z ∈ l ++ v :: m, (∀ w ∈ G.nb z, k z ≠ k w) ∧ k z ≠ topHue ∧
        (z ≠ v → G.Local k z) := by
  obtain ⟨pL,nb,_,pR⟩ := p.line.split_at
  obtain ⟨hxl,hxv,hxm⟩ := by
    simpa only [List.mem_append,List.mem_cons,not_or] using p.left_notMem
  obtain ⟨hyl,hyv,_⟩ := by
    simpa only [List.mem_append,List.mem_cons,not_or] using p.right_notMem
  have hs := List.nodup_append.mp p.nodup
  have hvm := (List.nodup_cons.mp hs.2.1).1
  have hvl : v ∉ l := fun hv => hs.2.2 v hv v (List.mem_cons_self ..) rfl
  have hlm (z : V) (hz : z ∈ l) : z ∉ m :=
    fun e => hs.2.2 z hz z (List.mem_cons_of_mem _ e) rfl
  have ndL : (x :: (l ++ [v])).Nodup := by
    rw [List.nodup_cons,List.nodup_append]
    exact ⟨by simp [hxl,hxv],hs.1,by simp,fun z hz w e h => hvl (h.trans (List.mem_singleton.mp e) ▸ hz)⟩
  have ndR : (v :: (m ++ [y])).Nodup := by
    have h := (List.nodup_cons.mp p.2.2.1).2
    rw [List.append_assoc,List.cons_append] at h
    exact (List.nodup_append.mp h).2.1
  let c := Function.update f v a
  have hcx : c x = f x := Function.update_of_ne hxv _ _
  have hcy : c y = f y := Function.update_of_ne hyv _ _
  have hcv : c v = a := Function.update_self _ _ _
  have fitL : ArmFit l.length (c x) (r x (l.headD v)) (c v) b := by
    rw [hcx,hcv]
    exact hL
  obtain ⟨g,hg,gl,gb,gi⟩ := pL.realize ndL fitL
  have gv := (hg v hvl).trans hcv
  have gy := (hg y hyl).trans hcy
  have fitR : ArmFit m.length (g v) d (g y) (r y (m.reverse.headD v)) := by
    rw [gv,gy]
    exact hR
  obtain ⟨k,hk,kd,kr,ki⟩ := pR.realize ndR fitR
  have kv := (hk v hvm).trans gv
  have hke (z : V) (hz : z = v ∨ z ∈ l) : k z = g z := by
    rcases hz with rfl | hz
    · exact hk _ hvm
    · exact hk _ (hlm _ hz)
  have hi := gi.congr_line pL (hk x hxm) (hk v hvm) (fun z hz => hk z (hlm z hz))
  refine ⟨k,?_,(hke _ (splitArm_head_mem l v)).trans gl,kr,kv,?_⟩
  · intro z hz
    simp only [List.mem_append,List.mem_cons,not_or] at hz
    rw [hk z hz.2.2,hg z hz.1]
    exact Function.update_of_ne hz.2.1 _ _
  · intro z hz
    by_cases e : z = v
    · subst z
      refine ⟨?_,kv ▸ ha,fun h => (h rfl).elim⟩
      intro w hw
      rw [nb,mem_insert,mem_singleton] at hw
      rw [kv]
      rcases hw with rfl | rfl
      · have he : l.reverse.headD x ∉ m := by
          rcases splitArm_head_mem l.reverse x with e | e
          · rw [e]; exact hxm
          · exact hlm _ (List.mem_reverse.mp e)
        rw [hk _ he,gb]
        exact hL.2.1
      · rw [kd]
        exact hR.1
    have h : (∀ w ∈ G.nb z, k z ≠ k w) ∧ k z ≠ topHue ∧
        (insert topHue ((G.nb z).image k)).card = 2 := by
      rcases List.mem_append.mp hz with h | h
      · exact hi z h
      · exact ki z ((List.mem_cons.mp h).resolve_left e)
    refine ⟨h.1,h.2.1,fun _ => ?_⟩
    rw [Local,p.degree hz,ite_eq_right (by decide : 2 ≠ 3)]
    exact h.2

end Chroma.Frame
end

/- SoftArm -/
section
/-! The usual skeleton argument, with one marked vertex set aside.
Its virtual neighbour will be chosen after all genuine edges are coloured. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x y v : V} {l m : List V}
  {f : V → Hue} {r : V → V → Hue} {a b d : Hue}

/-- Paint every arm not passing through the distinguished port. -/
theorem paint_away (v : V)
    (hf : ∀ ⦃u w : V⦄ ⦃s : List V⦄, G.Arm u w s → v ∉ s →
      ArmFit s.length (f u) (r u (s.headD w)) (f w) (r w (s.reverse.headD u))) :
    ∃ g : V → Hue, (∀ z ∈ G.joints, g z = f z) ∧
      ∀ ⦃u w : V⦄ ⦃s : List V⦄, G.Arm u w s → v ∉ s → G.ArmPaint r g u w s := by
  have each (S : Finset V) :
      ∃ g : V → Hue, (∀ z ∈ G.joints, g z = f z) ∧
        ∀ ⦃u w : V⦄ ⦃s : List V⦄, G.Arm u w s → v ∉ s →
          ∀ t ∈ s, t ∈ S → G.ArmPaint r g u w s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f,fun _ _ => rfl,fun _ _ _ _ _ _ _ e => (notMem_empty _ e).elim⟩
    | @insert t S _ ih =>
      obtain ⟨g,hg,hS⟩ := ih
      by_cases ht : ∃ x y l, G.Arm x y l ∧ v ∉ l ∧ t ∈ l
      · obtain ⟨x,y,l,p,hv,ht⟩ := ht
        have fit := hf p hv
        rw [← hg x p.left_joint,← hg y p.right_joint] at fit
        obtain ⟨k,hk,hb,hd,hi⟩ := p.realize fit
        have hp : G.ArmPaint r k x y l := ⟨hb,hd,hi⟩
        have hj (z : V) (hz : z ∈ G.joints) : k z = g z := by
          apply hk z
          intro he
          have := p.degree he
          have := (mem_filter.mp hz).2
          omega
        refine ⟨k,fun z hz => (hj z hz).trans (hg z hz),?_⟩
        intro u w s q he z hz hz'
        by_cases hov : ∃ b, b ∈ s ∧ b ∈ l
        · obtain ⟨b,hbs,hbl⟩ := hov
          rcases q.overlap p hbs hbl with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,e⟩
          · exact hp
          · rw [e]
            exact hp.reverse
        have hne : z ≠ t := fun e => hov ⟨z,hz,e.symm ▸ ht⟩
        have hq := hS q he z hz ((mem_insert.mp hz').resolve_left hne)
        exact hq.congr q (hj u q.left_joint) (hj w q.right_joint)
          (fun b hb => hk b (fun e => hov ⟨b,hb,e⟩))
      · refine ⟨g,hg,?_⟩
        intro u w s q he z hz hz'
        have hne : z ≠ t := fun e => ht ⟨u,w,s,q,he,e ▸ hz⟩
        exact hS q he z hz ((mem_insert.mp hz').resolve_left hne)
  obtain ⟨g,hg,hS⟩ := each G.verts
  refine ⟨g,hg,?_⟩
  intro u w s q he
  cases s with
  | nil =>
    obtain ⟨_,hu,hw⟩ := armFit_zero.mp (hf q he)
    exact ⟨(hg w q.right_joint).trans hw.symm,(hg u q.left_joint).trans hu,
      fun _ hz => (List.not_mem_nil hz).elim⟩
  | cons t s =>
    have ht : t ∈ t :: s := List.mem_cons_self ..
    exact hS q he t ht (q.in_verts ht)

/-- The two halves of a split arm prescribe the same finite colour at the
port. All other arms and all joints retain their ordinary conditions. -/
theorem Arm.soft_of_split (p : G.Arm x y (l ++ v :: m))
    (hl : G.Linked 2) (hs : 3 ≤ G.verts.card)
    (hj : ∀ z ∈ G.joints, ((G.nb z).image (r z)).card = 2)
    (hf : ∀ ⦃u w : V⦄ ⦃s : List V⦄, G.Arm u w s → v ∉ s →
      ArmFit s.length (f u) (r u (s.headD w)) (f w) (r w (s.reverse.headD u)))
    (ha : a ≠ topHue)
    (hL : ArmFit l.length (f x) (r x (l.headD v)) a b)
    (hR : ArmFit m.length a d (f y) (r y (m.reverse.headD v))) :
    G.Soft v := by
  have hv : v ∈ l ++ v :: m := List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨g,hg,haway⟩ := paint_away v hf
  have fitL := hL
  have fitR := hR
  rw [← hg x p.left_joint] at fitL
  rw [← hg y p.right_joint] at fitR
  obtain ⟨k,hk,kL,kR,kv,ki⟩ := p.realize_split ha fitL fitR
  have kj (z : V) (hz : z ∈ G.joints) : k z = g z := by
    apply hk z
    intro he
    have := p.degree he
    have := (mem_filter.mp hz).2
    omega
  have ordinary {u w : V} {s : List V} (q : G.Arm u w s) (he : v ∉ s) :
      G.ArmPaint r k u w s := by
    apply (haway q he).congr q (kj u q.left_joint) (kj w q.right_joint)
    intro z hz
    apply hk z
    intro hz'
    rcases q.overlap p hz hz' with ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact he (e.symm ▸ hv)
    · exact he (e.symm ▸ List.mem_reverse.mpr hv)
  have exit (z : V) (hz : z ∈ G.joints) (t : V) (ht : t ∈ G.nb z) :
      k t = r z t ∧ k z ≠ k t := by
    obtain ⟨w,s,q,rfl⟩ := arm_of_exit hl hs (mem_filter.mp hz).2 ht
    rw [kj z hz,hg z hz]
    by_cases he : v ∈ s
    · rcases q.overlap p he hv with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩
      · rw [e,splitArm_head,kL]
        exact ⟨rfl,hL.1⟩
      · rw [e,splitArm_last,kR]
        exact ⟨rfl,hR.2.1⟩
    · rw [(ordinary q he).1]
      exact ⟨rfl,(hf q he).1⟩
  have inside (z : V) (hz : z ∈ G.verts) (he : z ∉ G.joints) :
      (∀ t ∈ G.nb z, k z ≠ k t) ∧ (z ≠ v → G.Local k z) := by
    by_cases hm : z ∈ l ++ v :: m
    · exact ⟨(ki z hm).1,(ki z hm).2.2⟩
    obtain ⟨u,w,s,q,hz'⟩ := (joint_or_arm hl hs ⟨x,p.left_joint⟩ hz).resolve_left he
    have hvs : v ∉ s := by
      intro e
      rcases q.overlap p e hv with ⟨_,_,h⟩ | ⟨_,_,h⟩
      · exact hm (h ▸ hz')
      · rw [h] at hz'
        exact hm (List.mem_reverse.mp hz')
    have hi := (ordinary q hvs).2.2 z hz'
    refine ⟨hi.1,fun _ => ?_⟩
    rw [Local,q.degree hz',ite_eq_right (by decide : 2 ≠ 3)]
    exact hi.2
  apply soft_of_proper (c := k) _ (kv ▸ ha) _ (p.degree hv).le
  · intro z t ht
    by_cases hz : z ∈ G.joints
    · exact (exit z hz t ht).2
    · exact (inside z (G.src ht) hz).1 t ht
  · intro z hz hne
    by_cases he : z ∈ G.joints
    · rw [Local,ite_eq_left (mem_filter.mp he).2,image_congr (fun t ht => (exit z he t ht).1)]
      exact hj z he
    · exact (inside z hz he).2 hne

end Chroma.Frame
end

/- ThetaBasic -/
section
/-! Classification for the two-joint skeleton. The only obstruction has
one real edge and two arms of strictly positive even width. -/
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {x y a : V}

def Theta : Prop :=
  G.joints.card = 2 ∧ ∃ x ∈ G.joints, ∃ a ∈ G.nb x, R.width x a = 0 ∧
    ∀ b ∈ G.nb x, b ≠ a → 0 < R.width x b ∧ Even (R.width x b)

theorem pair_sides {u w : V} {s : List V} (hj : G.joints = {x,y}) (p : G.Arm u w s) :
    (u = x ∧ w = y) ∨ (u = y ∧ w = x) := by
  have hu := p.left_joint
  have hw := p.right_joint
  rw [hj,mem_insert,mem_singleton] at hu hw
  rcases hu with e | e
  · exact .inl ⟨e,hw.resolve_left (fun h => p.ne (e.trans h.symm))⟩
  · exact .inr ⟨e,hw.resolve_right (fun h => p.ne (e.trans h.symm))⟩

theorem pair_dst (hj : G.joints = {x,y}) (ha : a ∈ G.nb x) : R.dst x a = y := by
  have hx : x ∈ G.joints := by rw [hj]; simp
  have he := R.dst_joint hx ha
  rw [hj,mem_insert,mem_singleton] at he
  exact he.resolve_left (R.arm hx ha).ne.symm

theorem pair_back (hj : G.joints = {x,y}) (ha : a ∈ G.nb x) :
    R.back x a ∈ G.nb y ∧ R.back y (R.back x a) = a ∧
      R.width y (R.back x a) = R.width x a := by
  have hx : x ∈ G.joints := by rw [hj]; simp
  rw [← R.pair_dst hj ha]
  exact ⟨R.back_mem hx ha,R.back_back hx ha,R.width_back hx ha⟩

theorem pair_zero (hj : G.joints = {x,y}) (ha : a ∈ G.nb x) : R.width x a = 0 ↔ a = y := by
  have hx : x ∈ G.joints := by rw [hj]; simp
  have hy : y ∈ G.joints := by rw [hj]; simp
  constructor
  · intro he
    have h := R.head hx ha
    rw [List.length_eq_zero_iff.mp he,List.headD_nil,R.pair_dst hj ha] at h
    exact h.symm
  · intro he
    subst a
    have q : G.Arm x y [] := ⟨mem_joints.mp hx,mem_joints.mp hy,by simp [G.ne ha],ha⟩
    exact congrArg List.length (R.of_arm q).2

theorem pair_back_image (hj : G.joints = {x,y}) : (G.nb y).image (R.back y) = G.nb x := by
  have hj' : G.joints = {y,x} := hj.trans (pair_comm _ _)
  ext a
  rw [mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (R.pair_back hj' hb).1
  · intro ha
    exact ⟨_,(R.pair_back hj ha).1,(R.pair_back hj ha).2.1⟩

/-- The description of the obstruction is independent of the chosen endpoint. -/
theorem theta_out (ht : R.Theta) (hj : G.joints = {x,y}) :
    y ∈ G.nb x ∧ ∀ b ∈ G.nb x, Even (R.width x b) := by
  obtain ⟨_,u,hu,a,ha,hz,he⟩ := ht
  have all (b : V) (hb : b ∈ G.nb u) : Even (R.width u b) := by
    by_cases e : b = a
    · rw [e,hz]; exact Nat.even_iff.mpr rfl
    · exact (he b hb e).2
  rw [hj,mem_insert,mem_singleton] at hu
  rcases hu with h | h <;> subst u
  · exact ⟨(R.pair_zero hj ha).mp hz ▸ ha,all⟩
  · have hj' := hj.trans (pair_comm _ _)
    have hx : x ∈ G.nb y := (R.pair_zero hj' ha).mp hz ▸ ha
    refine ⟨G.symm hx,fun b hb => ?_⟩
    rw [← (R.pair_back hj hb).2.2]
    exact all _ (R.pair_back hj hb).1

private theorem theta_needs_top {f : V → Hue} (ht : R.Theta) (hj : G.joints = {x,y})
    (hf : G.Marked f) : f y = topHue := by
  by_contra hn
  have hx : x ∈ G.joints := by rw [hj]; simp
  have e (a : V) (ha : a ∈ G.nb x) : f a = f y := by
    by_cases hz : R.width x a = 0
    · exact congrArg f ((R.pair_zero hj ha).mp hz)
    have h := (R.arm hx ha).fit hf
    rw [R.head hx ha,R.pair_dst hj ha] at h
    have he := Nat.even_iff.mp ((R.theta_out ht hj).2 a ha)
    obtain ⟨_,_,_,_,_,_,hy⟩ := (armFit_even (Nat.pos_of_ne_zero hz) he).mp h
    exact (hy.resolve_right hn).symm
  have hc := hf.valid.2 x (mem_filter.mp hx).1 (mem_joints.mp hx)
  have hs : (G.nb x).image f ⊆ {f y} := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_singleton.mpr (e a ha)
  have hm := card_le_card hs
  rw [hc,card_singleton] at hm
  omega

theorem theta_not_filled (ht : R.Theta) : ¬G.Filled := by
  rintro ⟨f,hf⟩
  obtain ⟨x,y,_,hj⟩ := card_eq_two.mp ht.1
  have hy := R.theta_needs_top ht hj hf
  have hx := R.theta_needs_top ht (hj.trans (pair_comm _ _)) hf
  exact hf.1 (R.theta_out ht hj).1 (hx.trans hy.symm)

theorem filled_iff_not_theta (hl : G.Linked 2) (hs : 3 ≤ G.verts.card)
    (hj : G.joints.card = 2) : G.Filled ↔ ¬R.Theta := by
  refine ⟨fun h ht => R.theta_not_filled ht h,fun ht => ?_⟩
  obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp hj
  have e' := e.trans (pair_comm _ _)
  have hx : x ∈ G.joints := by rw [e]; simp
  have hcard : 1 < (G.nb x).card := by rw [mem_joints.mp hx]; decide
  have hodd : (∃ a ∈ G.nb x, R.width x a = 0) → ∃ a ∈ G.nb x, R.width x a % 2 = 1 := by
    rintro ⟨a,ha,hz⟩
    by_contra hn
    refine ht ⟨hj,x,hx,a,ha,hz,?_⟩
    intro b hb hne
    have he : R.width x b ≠ 0 := fun h =>
      hne (((R.pair_zero e hb).mp h).trans ((R.pair_zero e ha).mp hz).symm)
    have hm : R.width x b % 2 ≠ 1 := fun h => hn ⟨b,hb,h⟩
    exact ⟨Nat.pos_of_ne_zero he,Nat.even_iff.mpr (by omega)⟩
  obtain ⟨c,d,u,w,hu,hw,hfit⟩ := pair_hues (R.width x) hcard hodd
  let f : V → Hue := fun z => if z = x then c else d
  let r : V → V → Hue := fun z => if z = x then u else w ∘ R.back y
  have fx : f x = c := ite_eq_left rfl
  have fy : f y = d := ite_eq_right hxy.symm
  have rx : r x = u := ite_eq_left rfl
  have ry : r y = w ∘ R.back y := ite_eq_right hxy.symm
  refine (filled_iff_skelFit hl hs ⟨x,hx⟩).mpr ⟨f,r,(skelFit_iff_exits hl hs).mpr ⟨?_,?_⟩⟩
  · intro z hz
    rw [e,mem_insert,mem_singleton] at hz
    rcases hz with h | h <;> subst z
    · rw [rx]; exact hu
    · rw [ry,← image_image,R.pair_back_image e]; exact hw
  · intro z hz a ha
    refine ⟨_,_,R.arm hz ha,R.head hz ha,armFitB_iff.mpr (armFit_rep.mpr ?_)⟩
    change ArmFit (R.width z a) (f z) (r z a) (f (R.dst z a)) (r (R.dst z a) (R.back z a))
    rw [e,mem_insert,mem_singleton] at hz
    rcases hz with h | h <;> subst z
    · rw [R.pair_dst e ha,fx,fy,rx,ry,Function.comp_apply,(R.pair_back e ha).2.1]
      exact hfit a ha
    · rw [R.pair_dst e' ha,fx,fy,rx,ry,Function.comp_apply,← (R.pair_back e' ha).2.2]
      exact (hfit _ (R.pair_back e' ha).1).symm

end Chroma.Frame.Routes
end

/- BoardSoft -/
section
/-! Transport of split assignments. Each true division of a path gives a
pair of reduced lengths. The sum with one extra vertex has the same
representative before and after reduction of the two lengths. -/
namespace Chroma.Board
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {v p : ℕ → V} {P : Board} {idx x k l m : ℕ} {z : V}

theorem HasWord.split_lift (hw : P.HasWord idx x)
    (hs : (P.withCode idx x).SplitSolved k (armRep l) (armRep m)) :
    P.SplitSolved k l m := by
  obtain ⟨f,r,a,b,d,hr,he,ha,hL,hR⟩ := hs
  refine ⟨f,r,a,b,d,hr,?_,ha,armFit_rep.mp hL,armFit_rep.mp hR⟩
  intro j hj h₁ h₂
  apply armFit_rep.mp
  rw [hw j hj]
  exact he j hj h₁ h₂

namespace Chart
variable (h : P.Chart R v p)
include h

theorem path_mate (hk : k < 3*P.size) :
    R.path (v (P.mate k/3)) (p (P.mate k)) = (R.path (v (k/3)) (p k)).reverse := by
  rw [← h.dst k hk,← h.back k hk]
  exact (R.undo (h.joint (by omega)) (h.port_mem hk)).2

theorem arm_index {u w : V} {s : List V} (q : G.Arm u w s) :
    ∃ j < 3*P.size, v (j/3) = u ∧ p j = s.headD w ∧ v (P.mate j/3) = w ∧
      p (P.mate j) = s.reverse.headD u ∧ P.span j = s.length := by
  obtain ⟨j,hj,hu,ha⟩ := h.port_exists q.left_joint q.head_mem
  obtain ⟨hd,ht⟩ := R.of_arm q
  refine ⟨j,hj,hu,ha,?_,?_,?_⟩
  · rw [← h.dst _ hj,hu,ha,hd]
  · rw [← h.back _ hj,hu,ha,Frame.Routes.back,ht]
  · rw [← h.width _ hj,hu,ha,Frame.Routes.width,ht]

/-- Realize a split assignment for a specified internal point. -/
theorem soft_of_split {L M : List V} (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hk : k < 3*P.size) (ht : R.path (v (k/3)) (p k) = L ++ z :: M)
    (hs : P.SplitSolved k L.length M.length) : G.Soft z := by
  obtain ⟨f,r,a,b,d,hr,he,ha,hL,hR⟩ := hs
  let F := f ∘ Function.invFunOn v (↑(range P.size) : Set ℕ)
  let W := Function.invFunOn (fun j => (v (j/3),p j)) (↑(range (3*P.size)) : Set ℕ)
  let Q := fun u t => r (W (u,t))
  have hF : ∀ i < P.size, F (v i) = f i :=
    fun _ hi => congrArg f (h.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have hQ : ∀ j < 3*P.size, Q (v (j/3)) (p j) = r j :=
    fun _ hj => congrArg r (h.exits_inj.leftInvOn_invFunOn (mem_range.mpr hj))
  have hx := h.joint (i := k/3) (by omega)
  have q := R.arm hx (h.port_mem hk)
  have qL := R.head hx (h.port_mem hk)
  have qR := h.back k hk
  rw [ht,h.dst k hk] at q
  rw [ht,Frame.splitArm_head] at qL
  rw [Frame.Routes.back,ht,Frame.splitArm_last] at qR
  refine q.soft_of_split (f := F) (r := Q) (a := a) (b := b) (d := d) hl hn ?_ ?_ ha ?_ ?_
  · intro u hu
    rw [← h.verts] at hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    replace hi := mem_range.mp hi
    have e (j : ℕ) (hj : j < 3) : Q (v i) (p (3*i+j)) = r (3*i+j) := by
      have t := hQ (3*i+j) (by omega)
      rwa [show (3*i+j)/3 = i by omega] at t
    rw [h.row i hi,image_insert,image_insert,image_singleton,e 1 (by decide),e 2 (by decide),
      show Q (v i) (p (3*i)) = r (3*i) from e 0 (by decide)]
    exact hr i hi
  · intro u w s g hz
    obtain ⟨j,hj,hu,hp,hw,hb,hs⟩ := h.arm_index g
    have haway : z ∉ R.path (v (j/3)) (p j) := by rw [hu,hp,(R.of_arm g).2]; exact hz
    have hhere : z ∈ R.path (v (k/3)) (p k) := by rw [ht]; simp
    have h₁ : j ≠ k := fun eq => haway (eq.symm ▸ hhere)
    have h₂ : j ≠ P.mate k := by
      intro eq
      rw [eq,h.path_mate hk] at haway
      exact haway (List.mem_reverse.mpr hhere)
    have hj' := h.bound j hj
    have t := he j hj h₁ h₂
    rw [← hF (j/3) (by omega),← hQ j hj,← hF (P.mate j/3) (by omega),← hQ _ hj',
      hu,hp,hw,hb,hs] at t
    exact t
  · rw [qL,hF _ (by omega),hQ k hk]
    exact hL
  · have hk' := h.bound k hk
    rw [qR,hF _ (by omega),hQ _ hk']
    exact hR

theorem soft_of_word (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hw : P.HasWord idx x) (hs : (P.withCode idx x).SplitAll)
    (hk : k < 3*P.size) (hz : z ∈ R.path (v (k/3)) (p k)) : G.Soft z := by
  have oriented (j : ℕ) (hj : j < 3*P.size) (ho : j < P.mate j)
      (he : z ∈ R.path (v (j/3)) (p j)) : G.Soft z := by
    obtain ⟨L,M,ht⟩ := List.append_of_mem he
    have eq : P.span j = L.length + 1 + M.length := by
      rw [← h.width j hj,Frame.Routes.width,ht,List.length_append,List.length_cons]
      omega
    have hh : armRep (armRep L.length + 1 + armRep M.length) = (P.withCode idx x).span j := by
      rw [split_rep,← eq,hw j hj]
      rfl
    exact h.soft_of_split hl hn hj ht
      (hw.split_lift (hs j hj ho _ (armRep_lt _) _ (armRep_lt _) hh))
  rcases lt_trichotomy k (P.mate k) with he|he|he
  · exact oriented k hk he hz
  · exact (h.mate_ne hk (congrArg (fun j => j/3) he.symm)).elim
  · refine oriented (P.mate k) (h.bound k hk) ?_ ?_
    · rw [h.mate_mate hk]
      exact he
    · rw [h.path_mate hk]
      exact List.mem_reverse.mpr hz

theorem softAll_of_word (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hw : P.HasWord idx x) (hs : (P.withCode idx x).SplitAll) : G.SoftAll := by
  intro z hz hd
  have hne : z ∉ G.joints := fun he => by have := Frame.mem_joints.mp he; omega
  obtain ⟨u,w,s,q,hz'⟩ := (Frame.joint_or_arm hl hn hj hz).resolve_left hne
  obtain ⟨k,hk,hu,ha⟩ := h.port_exists q.left_joint q.head_mem
  apply h.soft_of_word hl hn hw hs hk
  rw [hu,ha,(R.of_arm q).2]
  exact hz'

end Chart

theorem InstanceOf.softAll (h : InstanceOf R P idx x)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hs : (P.withCode idx x).SplitAll) : G.SoftAll := by
  obtain ⟨w,⟨v,p,h⟩,hw⟩ := h
  exact h.softAll_of_word hl hn hj hw hs

theorem Among.softAll {xs : List ℕ} (h : Among R P idx xs)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hs : ∀ x ∈ xs, (P.withCode idx x).SplitAll) : G.SoftAll := by
  obtain ⟨x,hx,h⟩ := h
  exact h.softAll hl hn hj (hs x hx)

end Chroma.Board
end

/- ThetaSoft -/
section
/-! For a port of the obstructing theta, orient its arm so the port is at
an even position. The earlier odd positions use 1 instead of 0. -/
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {x y v : V} {l m : List V}

theorem theta_pair (ht : R.Theta) (p : G.Arm x y l) : G.joints = {x,y} := by
  have hu : ({x,y} : Finset V) ⊆ G.joints := by
    intro z hz
    rw [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact p.left_joint
    · exact p.right_joint
  exact (eq_of_subset_of_card_le hu (by rw [ht.1,card_pair p.ne])).symm

theorem theta_even (ht : R.Theta) (p : G.Arm x y l) : l.length % 2 = 0 := by
  have h := (R.theta_out ht (R.theta_pair ht p)).2 _ p.head_mem
  rw [width,(R.of_arm p).2] at h
  exact Nat.even_iff.mp h

private theorem theta_head_ne (p : G.Arm x y l) (h : l ≠ []) : l.headD y ≠ y := by
  cases l with
  | nil => exact (h rfl).elim
  | cons z l =>
    intro he
    change z = y at he
    exact p.right_notMem (List.mem_cons.mpr (.inl he.symm))

private theorem theta_soft_at (hl : G.Linked 2) (hs : 3 ≤ G.verts.card)
    (ht : R.Theta) (p : G.Arm x y (l ++ v :: m)) (ho : l.length % 2 = 1) :
    G.Soft v := by
  have hj := R.theta_pair ht p
  have hv : v ∈ l ++ v :: m := List.mem_append_right _ (List.mem_cons_self ..)
  have hne : l ++ v :: m ≠ [] := List.ne_nil_of_mem hv
  have hu := p.head_mem
  have hw := p.reverse.head_mem
  have huy := theta_head_ne p hne
  have hwx := theta_head_ne p.reverse (List.ne_nil_of_mem (List.mem_reverse.mpr hv))
  rw [splitArm_head] at hu huy
  rw [splitArm_last] at hw hwx
  have hy := (R.theta_out ht hj).1
  let f : V → Hue := fun z => if z = x then topHue else 0
  let r : V → V → Hue := fun z t => if z = x then
    (if t = l.headD v then 1 else 0) else (if t = x then topHue else 2)
  have fx : f x = topHue := ite_eq_left rfl
  have fy : f y = 0 := ite_eq_right p.ne.symm
  have rx (t : V) : r x t = (if t = l.headD v then 1 else 0) := ite_eq_left rfl
  have ry (t : V) : r y t = (if t = x then topHue else 2) := ite_eq_right p.ne.symm
  have side {s : List V} (q : G.Arm x y s) (he : v ∉ s) :
      ArmFit s.length (f x) (r x (s.headD y)) (f y) (r y (s.reverse.headD x)) := by
    have hdiff : s.headD y ≠ l.headD v := by
      intro h
      have eq := (q.unique p (h.trans (splitArm_head l m v y).symm)).2
      exact he (eq.symm ▸ hv)
    rw [fx,fy,rx,ry,ite_eq_right hdiff]
    by_cases h : s = []
    · subst s
      rw [List.reverse_nil,List.headD_nil,ite_eq_left rfl,List.length_nil]
      decide
    have hrev : s.reverse ≠ [] := fun e => h (List.reverse_eq_nil_iff.mp e)
    rw [ite_eq_right (theta_head_ne q.reverse hrev)]
    exact ArmFit.extend_even (by decide) (List.length_pos_iff.mpr h) (R.theta_even ht q)
  refine p.soft_of_split (f := f) (r := r) (a := 2) (b := 1) (d := 0)
    hl hs ?_ ?_ (by decide) ?_ ?_
  · intro z hz
    rw [hj,mem_insert,mem_singleton] at hz
    rcases hz with h | h <;> subst z
    · rw [image_congr (fun t _ => rx t)]
      exact pair_sight _ ⟨_,hu,rfl⟩ ⟨_,hy,huy.symm⟩ (by decide)
    · rw [image_congr (fun t _ => ry t)]
      exact pair_sight _ ⟨_,G.symm hy,rfl⟩ ⟨_,hw,hwx⟩ (by decide)
  · intro u w s q he
    rcases pair_sides hj q with ⟨h,k⟩ | ⟨h,k⟩ <;> subst u <;> subst w
    · exact side q he
    · have hq := (side q.reverse (fun e => he (List.mem_reverse.mp e))).symm
      rw [List.length_reverse,List.reverse_reverse] at hq
      exact hq
  · rw [fx,rx,ite_eq_left rfl]
    exact ArmFit.extend_odd (by decide) ho
  · rw [fy,ry,ite_eq_right hwx]
    have h := R.theta_even ht p
    rw [List.length_append,List.length_cons] at h
    by_cases hz : m.length = 0
    · rw [hz]; decide
    exact ArmFit.extend_even (by decide) (by omega) (by omega)

theorem theta_softAll (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) (ht : R.Theta) :
    G.SoftAll := by
  intro v hv hd
  have hn : G.joints.Nonempty := card_pos.mp (by rw [ht.1]; decide)
  have hne : v ∉ G.joints := fun e => by have := mem_joints.mp e; omega
  obtain ⟨x,y,s,p,hv'⟩ := (joint_or_arm hl hs hn hv).resolve_left hne
  obtain ⟨l,m,rfl⟩ := List.append_of_mem hv'
  by_cases h : l.length % 2 = 1
  · exact R.theta_soft_at hl hs ht p h
  have he := R.theta_even ht p
  rw [List.length_append,List.length_cons] at he
  have q := p.reverse
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at q
  exact R.theta_soft_at hl hs ht q (by rw [List.length_reverse]; omega)

end Chroma.Frame.Routes
end

/- BoardTemplate -/
section
/-! A numbering of the simple core suffices to reconstruct the ordered exits
of every link, and leaves only the lengths of the links to be determined. -/
namespace Chroma.Board
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {v : ℕ → V}

def Labels (Q : Board) (G : Frame V) : Prop :=
  ∃ v : ℕ → V, (range Q.size).image v = G.verts ∧
    Set.InjOn v (↑(range Q.size) : Set ℕ) ∧
    ∀ i < Q.size, G.nb (v i) =
      {v (Q.mate (3*i)/3),v (Q.mate (3*i+1)/3),v (Q.mate (3*i+2)/3)}

private theorem template_dst (Q : Board)
    (hr : ∀ i < Q.size, G.nb (v i) =
      {v (Q.mate (3*i)/3),v (Q.mate (3*i+1)/3),v (Q.mate (3*i+2)/3)})
    (k : ℕ) (hk : k < 3*Q.size) :
    v (Q.mate k / 3) ∈ G.nb (v (k/3)) := by
  rw [hr _ (by omega),mem_insert,mem_insert,mem_singleton]
  have e : k = 3*(k/3) ∨ k = 3*(k/3)+1 ∨ k = 3*(k/3)+2 := by omega
  exact e.imp (congrArg (fun j => v (Q.mate j/3)))
    (Or.imp (congrArg (fun j => v (Q.mate j/3))) (congrArg (fun j => v (Q.mate j/3))))

theorem chart_of_core (Q : Board) (R : G.Routes) (hs : R.Simple)
    (hv : (range Q.size).image v = G.joints)
    (hi : Set.InjOn v (↑(range Q.size) : Set ℕ))
    (hm : ∀ k < 3*Q.size, Q.mate k < 3*Q.size ∧ Q.mate (Q.mate k) = k)
    (hr : ∀ i < Q.size, R.core.nb (v i) =
      {v (Q.mate (3*i)/3),v (Q.mate (3*i+1)/3),v (Q.mate (3*i+2)/3)}) :
    ∃ p w, ({Q with span := w} : Board).Chart R v p := by
  have joint (i : ℕ) (he : i < Q.size) : v i ∈ G.joints := by
    rw [← hv]
    exact mem_image_of_mem v (mem_range.mpr he)
  have each : ∀ k : ℕ, ∃ a : V, k < 3*Q.size →
      a ∈ G.nb (v (k/3)) ∧ R.dst (v (k/3)) a = v (Q.mate k/3) := by
    intro k
    by_cases hk : k < 3*Q.size
    · obtain ⟨_,a,ha⟩ := R.core_mem.mp (template_dst Q hr k hk)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨v 0,fun h => (hk h).elim⟩
  choose p hp using each
  refine ⟨p,fun k => R.width (v (k/3)) (p k),hv,hi,?_,fun k hk => (hm k hk).1,
    fun k hk => (hp k hk).2,?_,fun _ _ => rfl⟩
  · intro i h
    change i < Q.size at h
    have t (j : ℕ) (hj : j < 3) : p (3*i+j) ∈ G.nb (v i) ∧
        R.dst (v i) (p (3*i+j)) = v (Q.mate (3*i+j)/3) := by
      have e := hp (3*i+j) (by omega)
      rwa [show (3*i+j)/3 = i by omega] at e
    obtain ⟨h0,e0⟩ := t 0 (by decide)
    obtain ⟨h1,e1⟩ := t 1 (by decide)
    obtain ⟨h2,e2⟩ := t 2 (by decide)
    ext a
    rw [mem_insert,mem_insert,mem_singleton]
    constructor
    · intro ha
      have hd := mem_image_of_mem (R.dst (v i)) ha
      rw [← R.core_nb (joint i h),hr i h,mem_insert,mem_insert,mem_singleton] at hd
      rcases hd with e|e|e
      · exact .inl (hs _ (joint i h) ha h0 (e.trans e0.symm))
      · exact .inr (.inl (hs _ (joint i h) ha h1 (e.trans e1.symm)))
      · exact .inr (.inr (hs _ (joint i h) ha h2 (e.trans e2.symm)))
    · rintro (rfl|rfl|rfl) <;> assumption
  · intro k hk
    change k < 3*Q.size at hk
    obtain ⟨hl,hm'⟩ := hm k hk
    obtain ⟨ha,hd⟩ := hp k hk
    have hx := joint (k/3) (by omega)
    have hb := R.back_mem hx ha
    have hu := (R.undo hx ha).1
    rw [hd] at hb hu
    apply hs _ (joint (Q.mate k/3) (by omega)) hb (hp _ hl).1
    rw [hu,(hp _ hl).2,hm']

theorem Labels.occurs {Q : Board} {R : G.Routes} (h : Q.Labels R.core) (hs : R.Simple)
    (hm : ∀ k < 3*Q.size, Q.mate k < 3*Q.size ∧ Q.mate (Q.mate k) = k) :
    ∃ w, ({Q with span := w} : Board).Occurs R := by
  obtain ⟨v,hv,hi,hr⟩ := h
  obtain ⟨p,w,h⟩ := chart_of_core Q R hs hv hi hm hr
  exact ⟨w,v,p,h⟩

end Chroma.Board
end

/- BoardSmallCore -/
section
/-! A simple cubic frame on four or six vertices has one of three numbered
forms. On six vertices choose x and its two non-neighbours d and e.
The missing edge de gives a complete bipartite graph. If de is an edge,
d and e each miss one of the neighbours of x, forcing the two triangles. -/
namespace Chroma.Board
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x a b c d e : V}

namespace SmallCore

theorem full (ha : a ∈ G.nb x) (hb : b ∈ G.nb x) (hc : c ∈ G.nb x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : G.nb x = {a,b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [mem_insert,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc]
    exact G.bound x

theorem inside_three (hc : G.Cubic) (hx : x ∈ G.verts)
    (ht : G.nb x ⊆ {a,b,c}) : G.nb x = {a,b,c} := by
  apply eq_of_subset_of_card_le ht
  rw [hc _ hx]
  have h₁ := card_insert_le a ({b,c} : Finset V)
  have h₂ := card_insert_le b ({c} : Finset V)
  rw [card_singleton] at h₂
  omega

theorem four_row (hc : G.Cubic) (ht : G.verts = {x,a,b,c}) : G.nb x = {a,b,c} := by
  apply inside_three hc (by rw [ht]; simp)
  intro y hy
  have h := G.sub hy
  rw [ht,mem_insert] at h
  exact h.resolve_left (G.ne hy).symm

structure SixStar (G : Frame V) (x d e : V) : Prop where
  hx : x ∈ G.verts
  hd : d ∈ G.verts
  he : e ∈ G.verts
  xd : x ≠ d
  xe : x ≠ e
  de : d ≠ e
  nd : d ∉ G.nb x
  ne : e ∉ G.nb x
  cover : G.verts = insert x (insert d (insert e (G.nb x)))

theorem six_star (hc : G.Cubic) (hn : G.verts.card = 6) : ∃ x d e, SixStar G x d e := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < G.verts.card by omega)
  have hs : insert x (G.nb x) ⊆ G.verts := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact hx
    · exact G.sub h
  have hpair : (G.verts \ insert x (G.nb x)).card = 2 := by
    rw [card_sdiff_of_subset hs,card_insert_of_notMem (G.loop x),hc x hx,hn]
  obtain ⟨d,e,hde,hpair⟩ := card_eq_two.mp hpair
  have h (y : V) (hy : y ∈ ({d,e} : Finset V)) : y ∈ G.verts ∧ x ≠ y ∧ y ∉ G.nb x := by
    rw [← hpair,mem_sdiff,mem_insert,not_or] at hy
    exact ⟨hy.1,Ne.symm hy.2.1,hy.2.2⟩
  obtain ⟨hd,hxd,nd⟩ := h d (by simp)
  obtain ⟨he,hxe,ne⟩ := h e (by simp)
  refine ⟨x,d,e,hx,hd,he,hxd,hxe,hde,nd,ne,?_⟩
  calc
    G.verts = insert x (G.nb x) ∪ {d,e} := by rw [← hpair,union_sdiff_of_subset hs]
    _ = _ := by
      ext
      simp only [mem_union,mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]

structure Miss (G : Frame V) (x d b : V) : Prop where
  mem : b ∈ G.nb x
  absent : b ∉ G.nb d
  other : ∀ y ∈ G.nb x, y ≠ b → y ∈ G.nb d

namespace SixStar
variable (s : SixStar G x d e)
include s

theorem flip : SixStar G x e d :=
  ⟨s.hx,s.he,s.hd,s.xe,s.xd,s.de.symm,s.ne,s.nd,
    s.cover.trans (by rw [insert_comm d e])⟩

theorem ends : G.nb d ⊆ insert e (G.nb x) := by
  intro y hy
  have h := G.sub hy
  rw [s.cover,mem_insert,mem_insert] at h
  rcases h with rfl|rfl|h
  · exact (s.nd (G.symm hy)).elim
  · exact (G.loop _ hy).elim
  · exact h

theorem apart (hc : G.Cubic) (he : e ∉ G.nb d) : G.nb d = G.nb x := by
  apply eq_of_subset_of_card_le _ (by rw [hc _ s.hx,hc _ s.hd])
  intro y hy
  exact (mem_insert.mp (s.ends hy)).resolve_left (fun h => he (h ▸ hy))

theorem one_miss (hc : G.Cubic) (he : e ∈ G.nb d) : ∃ b, Miss G x d b := by
  have hn : ¬ G.nb x ⊆ G.nb d := by
    intro h
    have ht := eq_of_subset_of_card_le h (by rw [hc _ s.hd,hc _ s.hx])
    exact s.ne (ht.symm ▸ he)
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hn
  have hd : G.nb d = insert e ((G.nb x).erase b) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      rw [mem_insert,mem_erase]
      exact (mem_insert.mp (s.ends hy)).imp id (fun h => ⟨fun eq => hb' (eq ▸ hy),h⟩)
    · rw [card_insert_of_notMem (fun h => s.ne (mem_of_mem_erase h)),
        card_erase_of_mem hb,hc _ s.hx,hc _ s.hd]
  refine ⟨b,hb,hb',fun y hy hne => ?_⟩
  rw [hd]
  exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hne,hy⟩))

theorem middle (ha : a ∈ G.nb x) (hd : a ∈ G.nb d) (he : a ∈ G.nb e) :
    G.nb a = {x,d,e} :=
  full (G.symm ha) (G.symm hd) (G.symm he) s.xd s.xe s.de

/-- A neighbour of x not missed at either outer vertex already has degree three.
Hence the exit missing at e can only be adjacent to x, d and the exit missing at d. -/
theorem side (hc : G.Cubic) (ha : Miss G x e a) (hb : Miss G x d b) :
    G.nb a = {x,b,d} := by
  apply inside_three hc (G.sub ha.mem)
  intro y hy
  have h := G.sub hy
  rw [s.cover,mem_insert,mem_insert,mem_insert] at h
  rw [mem_insert,mem_insert,mem_singleton]
  rcases h with rfl|rfl|rfl|h
  · exact .inl rfl
  · exact .inr (.inr rfl)
  · exact (ha.absent (G.symm hy)).elim
  · by_cases he : y = b
    · exact .inr (.inl he)
    have hn := s.middle h (hb.other y h he) (ha.other y h (G.ne hy).symm)
    have hm := G.symm hy
    rw [hn,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact (G.loop _ ha.mem).elim
    · exact (s.nd ha.mem).elim
    · exact (s.ne ha.mem).elim

theorem cross_labels (hc : G.Cubic) (hn : G.verts.card = 6) (he : e ∉ G.nb d) :
    crossSix.Labels G := by
  have hd := s.apart hc he
  have he' := s.flip.apart hc (fun h => he (G.symm h))
  obtain ⟨a,b,c,_,_,_,hx⟩ := card_eq_three.mp (hc x s.hx)
  have hm (z : V) (hz : z ∈ G.nb x) : G.nb z = {x,d,e} :=
    s.middle hz (hd.symm ▸ hz) (he'.symm ▸ hz)
  let v := fun i : ℕ => ([x,d,e,a,b,c][i]?).getD x
  have hv : (range crossSix.size).image v = G.verts := by
    rw [show range crossSix.size = {0,1,2,3,4,5} by decide,image_insert,image_insert,
      image_insert,image_insert,image_insert,image_singleton]
    change ({x,d,e,a,b,c} : Finset V) = G.verts
    rw [s.cover,hx]
  refine ⟨v,hv,card_image_iff.mp (by rw [hv,card_range,hn]; decide),?_⟩
  intro i hi
  change i < 6 at hi
  interval_cases i
  · exact hx
  · exact hd.trans hx
  · exact he'.trans hx
  · exact hm a (by rw [hx]; simp)
  · exact hm b (by rw [hx]; simp)
  · exact hm c (by rw [hx]; simp)

theorem prism_labels (hc : G.Cubic) (hn : G.verts.card = 6) (he : e ∈ G.nb d) :
    prism.Labels G := by
  obtain ⟨a,ha⟩ := s.flip.one_miss hc (G.symm he)
  obtain ⟨b,hb⟩ := s.one_miss hc he
  have hA := s.side hc ha hb
  have hB := s.flip.side hc hb ha
  have hab : a ≠ b := G.ne (show b ∈ G.nb a by rw [hA]; simp)
  have ht : ¬ G.nb x ⊆ {a,b} := by
    intro h
    have hh := card_le_card h
    rw [hc _ s.hx,card_pair hab] at hh
    omega
  obtain ⟨c,hc',h⟩ := not_subset.mp ht
  rw [mem_insert,mem_singleton,not_or] at h
  have hca : c ≠ a := h.1
  have hcb : c ≠ b := h.2
  have hx := full ha.mem hb.mem hc' hab hca.symm hcb.symm
  have hC := s.middle hc' (hb.other c hc' hcb) (ha.other c hc' hca)
  have hD := full (hb.other a ha.mem hab) (hb.other c hc' hcb) he hca.symm
    (fun eq => s.ne (eq ▸ ha.mem)) (fun eq => s.ne (eq ▸ hc'))
  have hE := full (ha.other b hb.mem hab.symm) (ha.other c hc' hca) (G.symm he) hcb.symm
    (fun eq => s.nd (eq ▸ hb.mem)) (fun eq => s.nd (eq ▸ hc'))
  let v := fun i : ℕ => ([x,a,b,c,d,e][i]?).getD x
  have hv : (range prism.size).image v = G.verts := by
    rw [show range prism.size = {0,1,2,3,4,5} by decide,image_insert,image_insert,
      image_insert,image_insert,image_insert,image_singleton]
    change ({x,a,b,c,d,e} : Finset V) = G.verts
    rw [s.cover,hx]
    ext
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  refine ⟨v,hv,card_image_iff.mp (by rw [hv,card_range,hn]; decide),?_⟩
  intro i hi
  change i < 6 at hi
  interval_cases i
  · exact hx
  · exact hA
  · exact hB
  · exact hC
  · exact hD
  · exact hE

end SixStar

end SmallCore

open SmallCore

theorem tetra_labels (hc : G.Cubic) (hn : G.verts.card = 4) : tetra.Labels G := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < G.verts.card by omega)
  obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp (hc _ hx)
  have ht : insert x (G.nb x) = G.verts := by
    apply eq_of_subset_of_card_le
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx
      · exact G.sub h
    · rw [hn,card_insert_of_notMem (G.loop x),hc x hx]
  rw [he] at ht
  let v := fun i : ℕ => ([x,a,b,c][i]?).getD x
  have hv : (range tetra.size).image v = G.verts := by
    rw [show range tetra.size = {0,1,2,3} by decide,image_insert,image_insert,
      image_insert,image_singleton]
    exact ht
  refine ⟨v,hv,card_image_iff.mp (by rw [hv,card_range,hn]; decide),?_⟩
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact he
  · exact four_row hc (ht.symm.trans (insert_comm x a _))
  · exact four_row hc (ht.symm.trans (show ({x,a,b,c} : Finset V) = {b,x,a,c} by
      rw [insert_comm a b,insert_comm x b]))
  · exact four_row hc (ht.symm.trans (show ({x,a,b,c} : Finset V) = {c,x,a,b} by
      rw [pair_comm b c,insert_comm a c,insert_comm x c]))

theorem six_labels (hc : G.Cubic) (hn : G.verts.card = 6) :
    crossSix.Labels G ∨ prism.Labels G := by
  obtain ⟨x,d,e,s⟩ := six_star hc hn
  by_cases he : e ∈ G.nb d
  · exact .inr (s.prism_labels hc hn he)
  · exact .inl (s.cross_labels hc hn he)

theorem tetra_occurs (R : G.Routes) (hs : R.Simple) (hn : G.joints.card = 4) :
    ∃ w, ({tetra with span := w} : Board).Occurs R :=
  (tetra_labels (R.core_cubic hs) hn).occurs hs (by decide)

theorem six_occurs (R : G.Routes) (hs : R.Simple) (hn : G.joints.card = 6) :
    (∃ w, ({crossSix with span := w} : Board).Occurs R) ∨
    ∃ w, ({prism with span := w} : Board).Occurs R := by
  rcases six_labels (R.core_cubic hs) hn with h|h
  · exact .inl (h.occurs hs (by decide))
  · exact .inr (h.occurs hs (by decide))

end Chroma.Board
end

/- SmallObstruction -/
section
namespace Chroma.Board
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}

theorem tetra_obstruction (R : G.Routes) (hs : R.Simple) (h4 : G.joints.card = 4)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hb : ¬ G.Filled) :
    Among R tetra tetraIndex tetraBad := by
  obtain ⟨w,v,p,h⟩ := tetra_occurs R hs h4
  obtain ⟨x,hx,hw⟩ := chart_filter tetra w h tetra_index tetra_test hl hn
    (card_pos.mp (by omega)) hb
  exact ⟨x,hx,w,⟨v,p,h⟩,hw⟩

theorem crossSix_filled (R : G.Routes)
    (ht : ∃ w, ({crossSix with span := w} : Board).Occurs R)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) : G.Filled := by
  obtain ⟨w,v,p,h⟩ := ht
  have hj : G.joints.Nonempty :=
    ⟨v 0,h.joint (show 0 < 6 by decide)⟩
  by_contra hb
  obtain ⟨x,hx,_⟩ := chart_filter crossSix w h crossSix_index crossSix_test hl hn hj hb
  exact List.not_mem_nil hx

theorem six_obstruction (R : G.Routes) (hs : R.Simple) (h6 : G.joints.card = 6)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hb : ¬ G.Filled) :
    Among R prism prismIndex prismBad := by
  rcases six_occurs R hs h6 with h|⟨w,v,p,h⟩
  · exact (hb (crossSix_filled R h hl hn)).elim
  obtain ⟨x,hx,hw⟩ := chart_filter prism w h prism_index prism_test hl hn
    (card_pos.mp (by omega)) hb
  exact ⟨x,hx,w,⟨v,p,h⟩,hw⟩

theorem tetra_cases (R : G.Routes) (h : Among R tetra tetraIndex tetraBad) :
    InstanceOf R tetra tetraIndex 0 ∨ Among R tetra tetraIndex twoShort ∨
      Among R tetra tetraIndex fourShort := by
  have he : ∀ n ∈ tetraBad, n = 0 ∨ n ∈ twoShort ∨ n ∈ fourShort := by decide +kernel
  obtain ⟨x,hx,hf⟩ := h
  rcases he _ hx with rfl|ha|ha
  · exact .inl hf
  · exact .inr (.inl ⟨x,ha,hf⟩)
  · exact .inr (.inr ⟨x,ha,hf⟩)

theorem prism_cases (R : G.Routes) (h : Among R prism prismIndex prismBad) :
    Among R prism prismIndex monoSide ∨ Among R prism prismIndex rung := by
  have he : ∀ n ∈ prismBad, n ∈ monoSide ∨ n ∈ rung := by decide +kernel
  obtain ⟨x,hx,hf⟩ := h
  rcases he _ hx with ha|ha
  · exact .inl ⟨x,ha,hf⟩
  · exact .inr ⟨x,ha,hf⟩

end Chroma.Board
end

/- PrismEdge -/
section
namespace Chroma.Frame.Routes
open Finset Board

/-- In every exceptional word, a positive even arm joins the two
triangles of the prism. Its ends have disjoint sets of neighbours. -/
private theorem prism_even_separated :
    ∀ w ∈ prismBad, ∀ k < 3*prism.size, bitPair w (dataIx prismIndex k) = 2 →
    ∀ i < 3*prism.size, i/3 = k/3 →
    ∀ j < 3*prism.size, j/3 = prism.mate k/3 → prism.mate i/3 ≠ prism.mate j/3 := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V}

theorem six_filled_triangle (R : G.Routes) (hs : R.Simple) (h6 : G.joints.card = 6)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) {x y z : V} {l : List V}
    (p : G.Arm x y l) (hm : l.length = 2) (hx : z ∈ R.core.nb x)
    (hy : z ∈ R.core.nb y) : G.Filled := by
  by_contra hb
  obtain ⟨w,hw,d,⟨v,q,h⟩,hd⟩ := six_obstruction R hs h6 hl hn hb
  obtain ⟨_,a⟩ := R.core_mem_iff_arm.mp hx
  obtain ⟨_,b⟩ := R.core_mem_iff_arm.mp hy
  obtain ⟨k,hk,kx,_,ky,_,km⟩ := h.arm_index p
  obtain ⟨i,hi,ix,_,iz,_⟩ := h.arm_index a
  obtain ⟨j,hj,jy,_,jz,_⟩ := h.arm_index b
  have he : bitPair w (dataIx prismIndex k) = 2 := by
    rw [← hd k hk,km,hm]
    rfl
  have row {s t : ℕ} (hs : s < 3*prism.size) (ht : t < 3*prism.size)
      (e : v (s/3) = v (t/3)) : s/3 = t/3 :=
    h.inj (mem_range.mpr (show s/3 < prism.size by omega))
      (mem_range.mpr (show t/3 < prism.size by omega)) e
  exact prism_even_separated w hw k hk he i hi (row hi hk (ix.trans kx.symm)) j hj
    (row hj (h.bound k hk) (jy.trans ky.symm))
    (row (h.bound i hi) (h.bound j hj) (iz.trans jz.symm))

end Chroma.Frame.Routes
end

/- OSRules -/
section
namespace Chroma.OS

def laws0 : List Law := [
  ⟨0,[],64,[11,3584]⟩]

def laws1 : List Law := [
  ⟨196,[0],25,[28672]⟩,
  ⟨336,[0],7,[19968]⟩,
  ⟨1568,[0],26624,[85]⟩,
  ⟨2688,[0],21504,[11]⟩,
  ⟨47,[0,2,9,14,35,36],3024,[28672]⟩,
  ⟨59,[0,3,8,26,41,48],196,[28672]⟩,
  ⟨29952,[0,1280,4096,13312,20736,24576],2688,[11]⟩,
  ⟨30976,[0,2304,8192,14336,20480,24832],1764,[11]⟩]

def laws2 : List Law := [
  ⟨196,[0],42,[25344]⟩,
  ⟨784,[0],31808,[166]⟩,
  ⟨3136,[0],29456,[11]⟩,
  ⟨4256,[0],7,[3840]⟩,
  ⟨28672,[0],3920,[11]⟩,
  ⟨31,[0,1,10,13,19,20],4256,[27648]⟩,
  ⟨59,[0,3,8,26,41,48],196,[27648]⟩]

def laws3 : List Law := [
  ⟨784,[0],28714,[1216]⟩,
  ⟨4384,[0],18969,[1216]⟩,
  ⟨18944,[0],13728,[11]⟩,
  ⟨28672,[0],3920,[11]⟩,
  ⟨31,[0,1,10,13,19,20],4384,[27648]⟩,
  ⟨47,[0,2,9,14,35,36],784,[27648]⟩,
  ⟨3268,[0,64,1092,1152,2052,2240],28672,[312]⟩,
  ⟨9412,[0,128,1088,1156,8196,8384],18944,[312]⟩]

def laws4 : List Law := [
  ⟨196,[0],0,[21048]⟩,
  ⟨784,[0],28672,[1126]⟩,
  ⟨3136,[0],28672,[11]⟩,
  ⟨5152,[0],18944,[405]⟩,
  ⟨8576,[0],18944,[11]⟩,
  ⟨18944,[0],13728,[11]⟩,
  ⟨28672,[0],3920,[11]⟩,
  ⟨31,[0,1,10,13,19,20],8576,[23552]⟩,
  ⟨47,[0,2,9,14,35,36],3136,[25344]⟩,
  ⟨59,[0,3,8,26,41,48],0,[26816]⟩]

def laws5 : List Law := [
  ⟨784,[0],0,[10406]⟩,
  ⟨31,[0,1,10,13,19,20],1344,[28672]⟩,
  ⟨47,[0,2,9,14,35,36],0,[20224]⟩,
  ⟨59,[0,3,8,26,41,48],20992,[1216]⟩,
  ⟨1476,[0,64,260,448,1092,1152],25,[28672]⟩,
  ⟨3268,[0,128,1088,1156,2052,2240],0,[4664]⟩,
  ⟨3520,[0,192,1024,1408,2304,3136],20992,[11]⟩,
  ⟨29216,[0,544,4096,12800,20512,24576],25,[1216]⟩,
  ⟨30752,[0,2080,8192,14336,20480,24608],0,[341]⟩,
  ⟨31232,[0,2560,12288,16384,22528,25088],1344,[11]⟩]

def laws6 : List Law := [
  ⟨7,[0],4920,[27648]⟩,
  ⟨25,[0],486,[27648]⟩,
  ⟨98,[0],25,[22912]⟩,
  ⟨388,[0],25,[25184]⟩,
  ⟨552,[0],7,[13696]⟩,
  ⟨3200,[0],28672,[43]⟩,
  ⟨4368,[0],7,[3680]⟩,
  ⟨9280,[0],18944,[277]⟩,
  ⟨18944,[0],9280,[277]⟩,
  ⟨28672,[0],3200,[43]⟩]

def laws7 : List Law := [
  ⟨7,[0],6360,[26112]⟩,
  ⟨25,[0],486,[26112]⟩,
  ⟨98,[0],3609,[20864]⟩,
  ⟨388,[0],28697,[2656]⟩,
  ⟨3584,[0],28770,[141]⟩,
  ⟨4232,[0],17671,[2656]⟩,
  ⟨8736,[0],19792,[141]⟩,
  ⟨17664,[0],12968,[83]⟩,
  ⟨28672,[0],3972,[83]⟩,
  ⟨2128,[0],8743,[20864]⟩]

def laws8 : List Law := [
  ⟨7,[0],19736,[12928]⟩,
  ⟨98,[0],14208,[18456]⟩,
  ⟨896,[0],13410,[2061]⟩,
  ⟨3080,[0],16663,[736]⟩,
  ⟨13312,[0],994,[16405]⟩,
  ⟨16656,[0],3087,[12384]⟩]

def laws9 : List Law := [
  ⟨7,[0],4088,[28672]⟩,
  ⟨25,[0],2662,[28672]⟩,
  ⟨98,[0],2589,[28672]⟩,
  ⟨168,[0],7,[20224]⟩,
  ⟨784,[0],7,[9440]⟩,
  ⟨3136,[0],7,[4504]⟩,
  ⟨2564,[0],123,[28672]⟩,
  ⟨29056,[0,384,4096,12544,20608,24576],25,[2118]⟩,
  ⟨29824,[0,1152,8192,13312,20480,24704],98,[533]⟩,
  ⟨29952,[0,1280,12288,16384,21504,24832],2564,[43]⟩]

def laws10 : List Law := [
  ⟨7,[0],392,[13824]⟩,
  ⟨25,[0],16644,[11360]⟩,
  ⟨98,[0],0,[28952]⟩,
  ⟨392,[0],7,[13824]⟩,
  ⟨1568,[0],14336,[269]⟩,
  ⟨2240,[0],0,[17941]⟩,
  ⟨4624,[0],25600,[454]⟩,
  ⟨25600,[0],4624,[203]⟩,
  ⟨14336,[0],1568,[269]⟩,
  ⟨16644,[0],25,[6752]⟩]

def laws11 : List Law := [
  ⟨7,[0],16656,[7168]⟩,
  ⟨25,[0],24580,[224]⟩,
  ⟨16656,[0],7,[7168]⟩,
  ⟨24580,[0],25,[224]⟩,
  ⟨482,[0,32,162,192,258,352],24605,[7168]⟩,
  ⟨738,[0,64,160,194,514,608],0,[25624]⟩,
  ⟨992,[0,96,128,448,672,768],0,[9229]⟩,
  ⟨15368,[0,1024,5128,6144,8200,11264],16663,[224]⟩,
  ⟨7688,[0,520,2048,3584,5120,6152],0,[16678]⟩,
  ⟨15872,[0,3072,4096,5632,8704,14336],0,[307]⟩]

def laws12 : List Law := [
  ⟨98,[0],0,[19224]⟩,
  ⟨896,[0],0,[10315]⟩,
  ⟨3080,[0],0,[4934]⟩,
  ⟨31,[0,1,10,13,19,20],1184,[28672]⟩,
  ⟨535,[0,4,17,22,514,517],1184,[28672]⟩,
  ⟨541,[0,5,16,28,520,529],1184,[28672]⟩,
  ⟨28992,[0,320,4096,12544,20544,24576],1184,[21]⟩,
  ⟨30784,[0,2112,8192,14336,20480,24640],1184,[21]⟩,
  ⟨30976,[0,2304,12288,16384,22528,24832],1184,[21]⟩]

def laws13 : List Law := [
  ⟨7,[0],0,[30912]⟩,
  ⟨25,[0],0,[10144]⟩,
  ⟨224,[0],0,[10507]⟩,
  ⟨770,[0],0,[3192]⟩,
  ⟨1060,[0],0,[21272]⟩,
  ⟨6152,[0],0,[16742]⟩,
  ⟨11264,[0],0,[723]⟩,
  ⟨24832,[0],0,[4269]⟩,
  ⟨16464,[0],0,[7686]⟩,
  ⟨4736,[0],0,[25621]⟩]

def laws14 : List Law := [
  ⟨7,[0],4344,[26112]⟩,
  ⟨25,[0],2502,[26112]⟩,
  ⟨104,[0],3591,[20864]⟩,
  ⟨386,[0],28697,[2656]⟩,
  ⟨3584,[0],28776,[147]⟩,
  ⟨4240,[0],17671,[2656]⟩,
  ⟨8736,[0],19780,[147]⟩,
  ⟨17664,[0],12976,[77]⟩,
  ⟨28672,[0],3970,[77]⟩,
  ⟨2116,[0],8761,[20864]⟩]

def laws15 : List Law := [
  ⟨196,[0],25,[126976,159744,229376]⟩,
  ⟨336,[0],7,[85504,183808,229376]⟩,
  ⟨1568,[0],0,[85,229376]⟩,
  ⟨2688,[0],0,[11,159744]⟩,
  ⟨12544,[0],212992,[11,678,685]⟩,
  ⟨21504,[0],172032,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],3024,[126976,159744,229376]⟩,
  ⟨59,[0,3,8,26,41,48],196,[126976,159744,229376]⟩,
  ⟨239616,[0,10240,32768,106496,165888,196608],21504,[11,85,94]⟩,
  ⟨247808,[0,18432,65536,114688,163840,198656],14112,[11,85,94]⟩]

def laws16 : List Law := [
  ⟨196,[0],25,[110592,184320,221184]⟩,
  ⟨336,[0],7,[28160,200192,221184]⟩,
  ⟨1568,[0],0,[85,184320]⟩,
  ⟨2688,[0],0,[11,110592]⟩,
  ⟨37120,[0],224256,[11,678,685]⟩,
  ⟨74752,[0],186624,[11,85,94]⟩,
  ⟨149504,[0],111872,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],3024,[110592,184320,221184]⟩,
  ⟨59,[0,3,8,26,41,48],196,[110592,184320,221184]⟩]

def laws17 : List Law := [
  ⟨196,[0],35097,[9728,214528,221184]⟩,
  ⟨336,[0],6279,[9728,214528,221184]⟩,
  ⟨6272,[0],229712,[11,9728]⟩,
  ⟨35072,[0],151748,[11,9728]⟩,
  ⟨151552,[0],109824,[11,85,94]⟩,
  ⟨229376,[0],31360,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],336,[129024,169984,221184]⟩,
  ⟨59,[0,3,8,26,41,48],196,[129024,169984,221184]⟩,
  ⟨26144,[0,512,8736,9216,16416,17920],229376,[85,2453,2496]⟩,
  ⟨75296,[0,1024,8704,9248,65568,67072],151552,[85,2453,2496]⟩]

def laws18 : List Law := [
  ⟨196,[0],25,[124416,157184,229376]⟩,
  ⟨336,[0],7,[7680,157184,161792]⟩,
  ⟨1568,[0],6272,[85,229376]⟩,
  ⟨6272,[0],1568,[11,229376]⟩,
  ⟨10752,[0],21504,[11,85,94]⟩,
  ⟨21504,[0],10752,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],336,[129024,161792,229376]⟩,
  ⟨59,[0,3,8,26,41,48],196,[129024,161792,229376]⟩,
  ⟨237824,[0,8448,32768,106496,164096,196608],0,[11,5286,5293]⟩,
  ⟨246016,[0,16640,65536,114688,163840,196864],0,[11,2726,2733]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],7840,[11,85,94]⟩]

def laws19 : List Law := [
  ⟨196,[0],25,[9728,229376]⟩,
  ⟨336,[0],7,[9728,155136,161792]⟩,
  ⟨6272,[0],0,[11,83251,83256]⟩,
  ⟨47,[0,2,9,14,35,36],336,[129024,161792,229376]⟩,
  ⟨59,[0,3,8,26,41,48],196,[129024,161792,229376]⟩,
  ⟨11808,[0,512,2080,3584,8736,9216],0,[85,229376]⟩,
  ⟨26144,[0,1024,8704,9248,16416,17920],0,[85,37269,37312]⟩,
  ⟨28160,[0,1536,8192,11264,18432,25088],167936,[11,85,94]⟩,
  ⟨233728,[0,4352,32768,102400,164096,196608],196,[11,9728]⟩,
  ⟨246016,[0,16640,65536,114688,163840,196864],0,[11,2726,2733]⟩,
  ⟨249856,[0,20480,98304,131072,180224,200704],10752,[11,85,94]⟩]

def laws20 : List Law := [
  ⟨196,[0],25,[22528,210944,221184]⟩,
  ⟨336,[0],7,[22528,169472,183808]⟩,
  ⟨1568,[0],0,[85,221184]⟩,
  ⟨33920,[0],0,[11,22528]⟩,
  ⟨73984,[0],151552,[11,1190,1197]⟩,
  ⟨229376,[0],26624,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],34256,[22528,210944,221184]⟩,
  ⟨59,[0,3,8,26,41,48],196,[22528,210944,221184]⟩,
  ⟨31232,[0,2048,8704,14336,18944,20480],229376,[11,85,94]⟩,
  ⟨154112,[0,4096,18432,20992,131584,137216],107904,[11,85,94]⟩]

def laws21 : List Law := [
  ⟨196,[0],0,[9784,214584,221184]⟩,
  ⟨784,[0],0,[2214,181414,183296]⟩,
  ⟨3104,[0],0,[341,201301,201472]⟩,
  ⟨4416,[0],0,[11,109568]⟩,
  ⟨25600,[0],229376,[11,341,350]⟩,
  ⟨34944,[0],0,[11,29440]⟩,
  ⟨74240,[0],151552,[11,2214,2221]⟩,
  ⟨151552,[0],74240,[11,2214,2221]⟩,
  ⟨229376,[0],25600,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],4416,[109568,183296,221184]⟩,
  ⟨47,[0,2,9,14,35,36],34944,[29440,201472,221184]⟩,
  ⟨59,[0,3,8,26,41,48],0,[127168,168128,221184]⟩]

def laws22 : List Law := [
  ⟨196,[0],17689,[47104,210944,229376]⟩,
  ⟨336,[0],1671,[47104,210944,229376]⟩,
  ⟨1664,[0],336,[11,229376]⟩,
  ⟨6176,[0],172032,[85,1429,1472]⟩,
  ⟨10752,[0],102400,[11,85,94]⟩,
  ⟨17664,[0],196,[11,47104]⟩,
  ⟨47,[0,2,9,14,35,36],336,[124416,157184,229376]⟩,
  ⟨59,[0,3,8,26,41,48],196,[124416,157184,229376]⟩,
  ⟨249856,[0,20480,65536,114688,163840,200704],10752,[11,85,94]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],7840,[11,85,94]⟩]

def laws23 : List Law := [
  ⟨196,[0],34073,[30720,202752,221184]⟩,
  ⟨336,[0],1671,[30720,202752,221184]⟩,
  ⟨1664,[0],336,[11,202752]⟩,
  ⟨6176,[0],254464,[85,1429,1472]⟩,
  ⟨25088,[0],235552,[11,85,94]⟩,
  ⟨34048,[0],196,[11,30720]⟩,
  ⟨229376,[0],31264,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],336,[108032,181760,221184]⟩,
  ⟨59,[0,3,8,26,41,48],196,[108032,181760,221184]⟩]

def laws24 : List Law := [
  ⟨196,[0],25,[129024,161792,229376]⟩,
  ⟨336,[0],7,[9728,155136,161792]⟩,
  ⟨6176,[0],0,[85,83349,83392]⟩,
  ⟨47,[0,2,9,14,35,36],336,[9728,229376]⟩,
  ⟨59,[0,3,8,26,41,48],196,[9728,229376]⟩,
  ⟨11904,[0,512,2176,3584,8832,9216],0,[11,229376]⟩,
  ⟨26240,[0,1024,8704,9344,16512,17920],0,[11,37171,37176]⟩,
  ⟨28160,[0,1536,8192,11264,18432,25088],167936,[11,85,94]⟩,
  ⟨233728,[0,4352,32768,102400,164096,196608],0,[11,9728]⟩,
  ⟨246016,[0,16640,65536,114688,163840,196864],0,[11,2726,2733]⟩,
  ⟨249856,[0,20480,98304,131072,180224,200704],10752,[11,85,94]⟩]

def laws25 : List Law := [
  ⟨196,[0],0,[100920,168504,202752]⟩,
  ⟨6176,[0],254080,[341,1621,1792]⟩,
  ⟨24704,[0],235552,[11,1792]⟩,
  ⟨229376,[0],30880,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],1344,[30720,202752,221184]⟩,
  ⟨47,[0,2,9,14,35,36],0,[1792,221184]⟩,
  ⟨59,[0,3,8,26,41,48],0,[107712,181440,221184]⟩,
  ⟨1872,[0,80,256,832,1296,1536],7,[30720,202752,221184]⟩,
  ⟨34576,[0,512,1280,1552,32784,33536],0,[10406,20646,30720]⟩,
  ⟨34624,[0,768,1024,1600,32832,34048],0,[11,30720]⟩]

def laws26 : List Law := [
  ⟨196,[0],74752,[2616,168504,169984]⟩,
  ⟨784,[0],0,[20646,209062,221184]⟩,
  ⟨1344,[0],24704,[11,169984]⟩,
  ⟨6176,[0],229376,[341,9408,9621]⟩,
  ⟨24704,[0],230720,[11,2611,2616]⟩,
  ⟨35328,[0],151552,[11,9408]⟩,
  ⟨74752,[0],151748,[11,2611,2616]⟩,
  ⟨151552,[0],110080,[11,341,350]⟩,
  ⟨229376,[0],30880,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],1344,[129024,169984,221184]⟩,
  ⟨47,[0,2,9,14,35,36],0,[100096,190208,221184]⟩,
  ⟨59,[0,3,8,26,41,48],35328,[9408,214208,221184]⟩]

def laws27 : List Law := [
  ⟨196,[0],0,[100920,168504,202752]⟩,
  ⟨784,[0],0,[20646,202752,215206]⟩,
  ⟨1344,[0],0,[11,188416]⟩,
  ⟨6176,[0],229376,[341,8853,9152]⟩,
  ⟨24704,[0],229376,[11,3379,3384]⟩,
  ⟨41472,[0],151552,[11,3174,3181]⟩,
  ⟨68608,[0],151552,[11,8853,8862]⟩,
  ⟨151552,[0],110080,[11,341,350]⟩,
  ⟨229376,[0],30880,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],1344,[129024,188416,202752]⟩,
  ⟨47,[0,2,9,14,35,36],0,[100096,188416,222976]⟩,
  ⟨59,[0,3,8,26,41,48],0,[107712,188416,214208]⟩]

def laws28 : List Law := [
  ⟨196,[0],0,[86584,184888,229376]⟩,
  ⟨784,[0],0,[1126,229376]⟩,
  ⟨3136,[0],0,[11,229376]⟩,
  ⟨5152,[0],0,[405,156309,156416]⟩,
  ⟨8576,[0],0,[11,89088]⟩,
  ⟨18944,[0],0,[11,45222,45229]⟩,
  ⟨31,[0,1,10,13,19,20],8576,[89088,187392,229376]⟩,
  ⟨47,[0,2,9,14,35,36],3136,[123648,156416,229376]⟩,
  ⟨59,[0,3,8,26,41,48],0,[125120,157888,229376]⟩,
  ⟨241664,[0,12288,32768,106496,167936,196608],0,[11,2645,2654]⟩,
  ⟨249856,[0,20480,65536,114688,163840,200704],3136,[11,405,414]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],784,[11,1126,1133]⟩]

def laws29 : List Law := [
  ⟨196,[0],3328,[8760,213560,221184]⟩,
  ⟨784,[0],0,[20582,168128,180390]⟩,
  ⟨3328,[0],196,[11,221184]⟩,
  ⟨5184,[0],34944,[11,8755,8760]⟩,
  ⟨24608,[0],229376,[1365,2453,3264]⟩,
  ⟨34944,[0],5184,[11,8755,8760]⟩,
  ⟨74240,[0],151552,[11,3264]⟩,
  ⟨151552,[0],74240,[11,2453,2462]⟩,
  ⟨229376,[0],24608,[11,1365,1374]⟩,
  ⟨31,[0,1,10,13,19,20],0,[130048,171008,221184]⟩,
  ⟨47,[0,2,9,14,35,36],0,[101120,171008,202496]⟩,
  ⟨59,[0,3,8,26,41,48],74240,[3264,168128,171008]⟩]

def laws30 : List Law := [
  ⟨196,[0],0,[21248,164408,184632]⟩,
  ⟨784,[0],21504,[2150,98470,100544]⟩,
  ⟨3136,[0],0,[11,205568]⟩,
  ⟨12544,[0],147968,[11,2150,2157]⟩,
  ⟨21504,[0],784,[11,98470,98477]⟩,
  ⟨34848,[0],0,[8597,21248,29333]⟩,
  ⟨73856,[0],0,[11,20019,20024]⟩,
  ⟨147968,[0],12544,[11,2150,2157]⟩,
  ⟨229376,[0],0,[11,5461,5470]⟩,
  ⟨31,[0,1,10,13,19,20],0,[113664,183296,225280]⟩,
  ⟨47,[0,2,9,14,35,36],3136,[21248,205568,225280]⟩,
  ⟨59,[0,3,8,26,41,48],0,[13504,214208,225280]⟩]

def laws31 : List Law := [
  ⟨98,[0],0,[98968,168344,201472]⟩,
  ⟨784,[0],0,[2214,180422,182368]⟩,
  ⟨3104,[0],0,[13,221184]⟩,
  ⟨5376,[0],0,[13,106694,106699]⟩,
  ⟨24640,[0],229376,[13,3477,3480]⟩,
  ⟨34944,[0],0,[8787,20819,29440]⟩,
  ⟨74240,[0],151552,[13,2214,2219]⟩,
  ⟨151552,[0],74240,[13,2214,2219]⟩,
  ⟨229376,[0],24640,[13,1331,1342]⟩,
  ⟨31,[0,1,11,12,18,21],0,[130048,171008,221184]⟩,
  ⟨143,[0,4,9,14,130,133],3104,[29440,201472,221184]⟩,
  ⟨157,[0,5,8,28,137,144],0,[21600,210016,221184]⟩]

def laws32 : List Law := [
  ⟨98,[0],149504,[4864,98968,102808]⟩,
  ⟨3104,[0],24640,[13,98965,98968]⟩,
  ⟨24640,[0],232480,[13,4864]⟩,
  ⟨73856,[0],149504,[1331,4864,5683]⟩,
  ⟨149504,[0],73954,[13,4864]⟩,
  ⟨229376,[0],24640,[13,1331,1342]⟩,
  ⟨31,[0,1,11,12,18,21],0,[130048,171008,221184]⟩,
  ⟨143,[0,4,9,14,130,133],24640,[4864,167680,171008]⟩,
  ⟨157,[0,5,8,28,137,144],0,[18528,171008,185440]⟩,
  ⟨5904,[0,256,1040,1792,4368,4608],0,[8390,213190,221184]⟩,
  ⟨37648,[0,512,4352,4624,32784,33536],0,[8390,18528,26790]⟩,
  ⟨38656,[0,768,4096,5632,33792,37120],149504,[13,8390,8395]⟩]

def laws33 : List Law := [
  ⟨98,[0],0,[102808,168704,197272]⟩,
  ⟨784,[0],0,[8390,100518,108640]⟩,
  ⟨24640,[0],229376,[13,7168]⟩,
  ⟨73856,[0],147968,[1331,6451,7168]⟩,
  ⟨147968,[0],73856,[13,7168]⟩,
  ⟨229376,[0],24640,[13,1331,1342]⟩,
  ⟨31,[0,1,11,12,18,21],0,[7168,221184]⟩,
  ⟨143,[0,4,9,14,130,133],24640,[7168,167680,168704]⟩,
  ⟨157,[0,5,8,28,137,144],0,[7168,182368,185440]⟩,
  ⟨7456,[0,288,1024,3328,5152,6144],0,[13,221184]⟩,
  ⟨39968,[0,2048,5120,6176,32800,35840],0,[13,25237,25240]⟩,
  ⟨40192,[0,3072,4096,6400,33024,37888],147968,[13,8390,8395]⟩]

def laws34 : List Law := [
  ⟨7,[0],648,[130048,171008,221184]⟩,
  ⟨25,[0],388,[110688,184416,221184]⟩,
  ⟨98,[0],0,[99200,166296,199192]⟩,
  ⟨388,[0],25,[19552,207968,221184]⟩,
  ⟨648,[0],7,[19552,171008,184416]⟩,
  ⟨3088,[0],0,[8902,99200,106822]⟩,
  ⟨5152,[0],0,[141,221184]⟩,
  ⟨24640,[0],229376,[141,5397,5528]⟩,
  ⟨37120,[0],0,[8779,18515,27160]⟩,
  ⟨74240,[0],149504,[1075,4390,5397]⟩,
  ⟨149504,[0],74240,[141,4390,4523]⟩,
  ⟨229376,[0],24640,[141,1075,1214]⟩]

def laws35 : List Law := [
  ⟨7,[0],648,[130048,171008,221184]⟩,
  ⟨25,[0],388,[110688,184416,221184]⟩,
  ⟨98,[0],0,[99200,166424,199064]⟩,
  ⟨388,[0],25,[19552,171008,184416]⟩,
  ⟨648,[0],7,[19552,207968,221184]⟩,
  ⟨3088,[0],0,[8518,99200,107206]⟩,
  ⟨5152,[0],0,[141,221184]⟩,
  ⟨24640,[0],229376,[141,5656,5781]⟩,
  ⟨37376,[0],0,[8518,18515,26901]⟩,
  ⟨73984,[0],149504,[1075,4651,5656]⟩,
  ⟨149504,[0],73984,[141,4651,4774]⟩,
  ⟨229376,[0],24640,[141,1075,1214]⟩]

def laws36 : List Law := [
  ⟨25,[0],3328,[53472,90336,110592]⟩,
  ⟨776,[0],133136,[38,90310,90336]⟩,
  ⟨3328,[0],25,[38,110592]⟩,
  ⟨12352,[0],114688,[1421,2328,3221]⟩,
  ⟨17536,[0],0,[4683,139347,143896]⟩,
  ⟨37376,[0],204800,[38,3221,3251]⟩,
  ⟨204800,[0],37376,[38,1421,1451]⟩,
  ⟨114688,[0],12352,[38,2328]⟩,
  ⟨133136,[0],776,[38,53446,53472]⟩,
  ⟨103,[0,2,35,36,65,70],0,[50944,216064,232192]⟩,
  ⟨167,[0,4,34,37,129,134],0,[110592,146176,232192]⟩,
  ⟨230,[0,6,32,100,162,192],0,[2328,229912,232192]⟩]

def laws37 : List Law := [
  ⟨7,[0],6360,[124416,157184,229376]⟩,
  ⟨25,[0],486,[124416,157184,229376]⟩,
  ⟨98,[0],3609,[86400,184704,229376]⟩,
  ⟨388,[0],25,[2656,229376]⟩,
  ⟨3584,[0],98,[141,229376]⟩,
  ⟨4232,[0],7,[2656,157184,158816]⟩,
  ⟨8736,[0],2128,[141,86285,86400]⟩,
  ⟨17664,[0],0,[83,45099,45176]⟩,
  ⟨2128,[0],8743,[86400,184704,229376]⟩,
  ⟨241664,[0,12288,32768,106496,167936,196608],0,[83,3349,3398]⟩,
  ⟨249856,[0,20480,65536,114688,163840,200704],388,[83,2611,2656]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],3584,[83,141,222]⟩]

def laws38 : List Law := [
  ⟨6400,[0],0,[38,229376]⟩,
  ⟨10304,[0],0,[152,83477,83597]⟩,
  ⟨20992,[0],0,[152,42067,42187]⟩,
  ⟨103,[0,2,35,36,65,70],0,[87424,185728,229376]⟩,
  ⟨551,[0,4,34,37,513,518],0,[44416,208256,229376]⟩,
  ⟨409,[0,8,137,144,257,280],0,[123488,156256,229376]⟩,
  ⟨1177,[0,16,136,145,1025,1048],0,[6752,156256,161792]⟩,
  ⟨614,[0,6,32,100,546,576],6400,[152,229376]⟩,
  ⟨1432,[0,24,128,400,1160,1280],0,[38,156230,156256]⟩,
  ⟨238592,[0,9216,32768,106496,164864,196608],0,[38,4877,4907]⟩,
  ⟨246784,[0,17408,65536,114688,163840,197632],0,[38,2379,2413]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],6400,[38,152]⟩]

def laws39 : List Law := [
  ⟨25,[0],10496,[83552,181856,229376]⟩,
  ⟨392,[0],6160,[38,229376]⟩,
  ⟨1216,[0],0,[4629,158229,161792]⟩,
  ⟨6160,[0],392,[38,229376]⟩,
  ⟨10496,[0],25,[38,83526,83552]⟩,
  ⟨20992,[0],0,[203,42315,42368]⟩,
  ⟨103,[0,2,35,36,65,70],392,[129024,161792,229376]⟩,
  ⟨551,[0,4,34,37,513,518],6160,[42368,206208,229376]⟩,
  ⟨614,[0,6,32,100,546,576],0,[2328,229376]⟩,
  ⟨238592,[0,9216,32768,106496,164864,196608],392,[38,4629,4659]⟩,
  ⟨246784,[0,17408,65536,114688,163840,197632],0,[38,2328]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],6160,[38,203,237]⟩]

def laws40 : List Law := [
  ⟨98,[0],896,[87064,185368,229376]⟩,
  ⟨896,[0],19554,[21,229376]⟩,
  ⟨1160,[0],2336,[45126,208966,229376]⟩,
  ⟨2336,[0],9928,[21,229376]⟩,
  ⟨8768,[0],2336,[21,87053,87064]⟩,
  ⟨19456,[0],896,[21,45126,45139]⟩,
  ⟨31,[0,1,10,13,19,20],0,[125696,158464,229376]⟩,
  ⟨4119,[0,4,17,22,4098,4101],0,[3456,157312,158464]⟩,
  ⟨4125,[0,5,16,28,4104,4113],0,[864,157792,158464]⟩,
  ⟨241664,[0,12288,32768,106496,167936,196608],0,[427,3115,3456]⟩,
  ⟨249856,[0,20480,65536,114688,163840,200704],0,[427,715,864]⟩,
  ⟨253952,[0,24576,98304,131072,180224,204800],0,[21,427,446]⟩]

def laws41 : List Law := [
  ⟨7,[0],131344,[11776,99840,108544]⟩,
  ⟨25,[0],135172,[224,108544]⟩,
  ⟨1544,[0],129024,[224,131366,131526]⟩,
  ⟨14336,[0],116232,[224,307,467]⟩,
  ⟨114688,[0],15880,[307,131093,131366]⟩,
  ⟨131344,[0],7,[11776,99840,108544]⟩,
  ⟨135172,[0],25,[224,99840]⟩,
  ⟨482,[0,32,162,192,258,352],135197,[11776,99840,108544]⟩,
  ⟨16610,[0,64,160,194,16386,16480],0,[11776,137752,144408]⟩,
  ⟨16864,[0,96,128,448,16544,16640],0,[6669,11776,13325]⟩]

def laws42 : List Law := [
  ⟨25,[0],0,[14336,114784]⟩,
  ⟨392,[0],0,[70,173568]⟩,
  ⟨1552,[0],0,[70,151936]⟩,
  ⟨16672,[0],0,[14336,66581]⟩,
  ⟨99328,[0],0,[299,14336]⟩,
  ⟨180224,[0],0,[70,2712]⟩,
  ⟨103,[0,2,33,38,67,68],392,[14336,171520,173568]⟩,
  ⟨65607,[0,4,66,69,65537,65542],1552,[14336,151936,158080]⟩,
  ⟨65638,[0,6,64,100,65568,65602],180224,[2712,12952,14336]⟩,
  ⟨14976,[0,640,2048,6656,10368,12288],25,[70,114726,114784]⟩,
  ⟨145536,[0,4096,10240,12416,131200,137216],16672,[70,66581,66643]⟩,
  ⟨145920,[0,6144,8192,12800,131584,141312],99328,[70,299,365]⟩]

def laws43 : List Law := [
  ⟨25,[0],132198,[55296,92160,110592]⟩,
  ⟨98,[0],132125,[13184,99200,110592]⟩,
  ⟨392,[0],0,[92160,131142]⟩,
  ⟨1664,[0],0,[83,55296]⟩,
  ⟨18464,[0],111360,[1165,131093,132248]⟩,
  ⟨37120,[0],92704,[83,131093,131142]⟩,
  ⟨74240,[0],55584,[83,131093,131142]⟩,
  ⟨132100,[0],123,[55296,92160,110592]⟩]

def laws44 : List Law := [
  ⟨7,[0],0,[25056,76896,85376]⟩,
  ⟨90112,[0],0,[845,6219,6918]⟩,
  ⟨2368,[0],0,[57365,204819,245766]⟩,
  ⟨121,[0,8,41,48,65,88],0,[33408,136192]⟩,
  ⟨8249,[0,16,40,49,8193,8216],0,[33408,136192]⟩,
  ⟨8312,[0,24,32,112,8232,8256],0,[33408,136192]⟩,
  ⟨50048,[0,128,16640,17024,33152,33280],0,[56,136192]⟩,
  ⟨33668,[0,260,512,644,32896,33536],0,[56,136192]⟩,
  ⟨203776,[0,1024,67584,70656,134144,135168],0,[56,33408]⟩,
  ⟨138242,[0,2050,4096,5122,132096,137216],0,[56,33408]⟩,
  ⟨49796,[0,640,16388,32768,32900,49664],0,[56,136192]⟩,
  ⟨201730,[0,5120,65538,131072,132098,200704],0,[56,33408]⟩]

def laws45 : List Law := [
  ⟨196,[0],25,[77824,978944,1032192]⟩,
  ⟨336,[0],7,[298496,740864,1032192]⟩,
  ⟨1568,[0],0,[85,77824,1835008]⟩,
  ⟨2688,[0],0,[77824,1241088,1294336]⟩,
  ⟨50176,[0],0,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],3024,[77824,978944,1032192]⟩,
  ⟨59,[0,3,8,26,41,48],196,[77824,978944,1032192]⟩,
  ⟨94464,[0,4096,16640,28672,69888,73728],0,[11,678,685]⟩,
  ⟨209152,[0,8192,69632,73984,131328,143360],0,[11,678,685]⟩,
  ⟨225280,[0,12288,65536,90112,147456,200704],1343488,[11,85,94]⟩,
  ⟨1869824,[0,34816,262144,819200,1312768,1572864],1568,[11,85,94]⟩,
  ⟨1968128,[0,133120,524288,917504,1310720,1574912],0,[11,85,94]⟩,
  ⟨1998848,[0,163840,786432,1048576,1441792,1605632],86016,[11,85,94]⟩]

def laws46 : List Law := [
  ⟨196,[0],35097,[9728,1000960,1007616]⟩,
  ⟨336,[0],6279,[9728,1000960,1007616]⟩,
  ⟨6272,[0],336,[11,9728,1835008]⟩,
  ⟨35072,[0],196,[9728,1263104,1269760]⟩,
  ⟨151552,[0],0,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],336,[391168,694272,1007616]⟩,
  ⟨59,[0,3,8,26,41,48],196,[391168,694272,1007616]⟩,
  ⟨26144,[0,512,8736,9216,16416,17920],0,[85,2453,2496]⟩,
  ⟨75296,[0,1024,8704,9248,65568,67072],0,[85,2453,2496]⟩,
  ⟨91648,[0,1536,8192,25600,74240,81920],1703936,[11,85,94]⟩,
  ⟨1933312,[0,98304,262144,851968,1343488,1572864],0,[11,85,94]⟩,
  ⟨1998848,[0,163840,524288,917504,1310720,1605632],6272,[11,85,94]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],25088,[11,85,94]⟩]

def laws47 : List Law := [
  ⟨196,[0],25,[155648,894464,1033728]⟩,
  ⟨336,[0],7,[71680,1636352,1695744]⟩,
  ⟨1568,[0],0,[71680,1742848,1802240]⟩,
  ⟨263424,[0],0,[11,71680,155648]⟩,
  ⟨1835008,[0],0,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],336,[71680,1636352,1695744]⟩,
  ⟨59,[0,3,8,26,41,48],263620,[71680,1636352,1695744]⟩,
  ⟨104576,[0,2048,32896,38912,67712,69632],0,[11,1331,1336]⟩,
  ⟨596096,[0,4096,67584,69760,524416,530432],0,[11,1331,1336]⟩,
  ⟨188928,[0,8192,33280,57344,139776,147456],0,[11,85,94]⟩,
  ⟨1204736,[0,16384,139264,147968,1049088,1073152],263424,[11,85,94]⟩,
  ⟨628736,[0,6144,65536,102400,557056,591872],1196032,[11,85,94]⟩,
  ⟨1236992,[0,24576,131072,180224,1081344,1187840],593920,[11,85,94]⟩]

def laws48 : List Law := [
  ⟨196,[0],25,[17920,927232,942080]⟩,
  ⟨336,[0],7,[17920,1621504,1636352]⟩,
  ⟨172032,[0],0,[11,85,94]⟩,
  ⟨393472,[0],0,[11,17920,71680]⟩,
  ⟨1835008,[0],0,[11,85,94]⟩,
  ⟨47,[0,2,9,14,35,36],336,[71680,1480704,1540096]⟩,
  ⟨59,[0,3,8,26,41,48],196,[71680,1480704,1540096]⟩,
  ⟨26144,[0,512,8224,9728,16928,17408],0,[85,1315221,1315264]⟩,
  ⟨542240,[0,1024,16896,17440,524320,525824],0,[85,166293,166336]⟩,
  ⟨104576,[0,2048,32896,38912,67712,69632],0,[11,787763,787768]⟩,
  ⟨1120384,[0,4096,67584,69760,1048704,1054720],0,[11,140083,140088]⟩,
  ⟨550400,[0,1536,16384,25600,532480,541184],393472,[11,85,94]⟩,
  ⟨1153024,[0,6144,65536,102400,1081344,1116160],393472,[11,85,94]⟩]

def laws49 : List Law := [
  ⟨196,[0],544768,[2616,1377848,1379328]⟩,
  ⟨784,[0],0,[42150,205990,229376]⟩,
  ⟨3104,[0],0,[341,20672,20885]⟩,
  ⟨4416,[0],24704,[229376,1379328,1477632]⟩,
  ⟨24704,[0],4416,[11,2611,2616]⟩,
  ⟨264704,[0],0,[11,20672,229376]⟩,
  ⟨544768,[0],196,[11,2611,2616]⟩,
  ⟨1835008,[0],0,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],4416,[229376,846848,1010688]⟩,
  ⟨47,[0,2,9,14,35,36],0,[229376,1438464,1471232]⟩,
  ⟨59,[0,3,8,26,41,48],264704,[20672,1683648,1695744]⟩,
  ⟨238592,[0,9216,32768,106496,164864,196608],0,[11,341,350]⟩,
  ⟨1278976,[0,65536,163840,197632,1049600,1146880],264704,[11,341,350]⟩,
  ⟨1286144,[0,98304,131072,204800,1056768,1212416],544768,[11,341,350]⟩]

def laws50 : List Law := [
  ⟨196,[0],0,[68608,789048,853560]⟩,
  ⟨1835008,[0],0,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],4416,[68608,1633280,1695744]⟩,
  ⟨47,[0,2,9,14,35,36],0,[155648,1695744,1802240]⟩,
  ⟨59,[0,3,8,26,41,48],0,[155648,897216,1036480]⟩,
  ⟨4944,[0,80,256,832,4368,4608],7,[68608,1633280,1695744]⟩,
  ⟨267024,[0,512,4352,4624,262160,262912],0,[42150,68608,108710]⟩,
  ⟨101408,[0,1024,32800,35840,66592,67584],0,[341,4693,4864]⟩,
  ⟨592928,[0,2048,66560,67616,524320,527360],0,[341,4693,4864]⟩,
  ⟨267072,[0,768,4096,4672,262208,266496],0,[11,68608,155648]⟩,
  ⟨188544,[0,8192,32896,57344,139392,147456],0,[11,789043,789048]⟩,
  ⟨1204352,[0,16384,139264,147584,1048704,1073152],0,[11,4864,68608]⟩,
  ⟨625664,[0,3072,65536,100352,557056,590848],1196032,[11,341,350]⟩,
  ⟨1236992,[0,24576,131072,180224,1081344,1187840],591872,[11,341,350]⟩]

def laws51 : List Law := [
  ⟨196,[0],282624,[68608,165432,231992]⟩,
  ⟨784,[0],0,[42150,68608,108710]⟩,
  ⟨4416,[0],24704,[68608,1739776,1802240]⟩,
  ⟨24704,[0],4416,[11,1575475,1575480]⟩,
  ⟨172032,[0],0,[11,341,350]⟩,
  ⟨282624,[0],196,[11,165427,165432]⟩,
  ⟨655872,[0],0,[11,20672,68608]⟩,
  ⟨1835008,[0],0,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],4416,[68608,1371136,1433600]⟩,
  ⟨47,[0,2,9,14,35,36],0,[160512,791296,942080]⟩,
  ⟨59,[0,3,8,26,41,48],0,[20672,929984,942080]⟩,
  ⟨101408,[0,1024,32800,35840,66592,67584],0,[341,20672,20885]⟩,
  ⟨1117216,[0,2048,66560,67616,1048608,1051648],0,[341,20672,20885]⟩,
  ⟨1149952,[0,3072,65536,100352,1081344,1115136],655872,[11,341,350]⟩]

def laws52 : List Law := [
  ⟨196,[0],0,[134144,789048,919096]⟩,
  ⟨784,[0],0,[5222,134144,137318]⟩,
  ⟨12352,[0],0,[11,1624371,1624376]⟩,
  ⟨270848,[0],0,[11,114688,134144]⟩,
  ⟨1835008,[0],0,[11,5222,5229]⟩,
  ⟨31,[0,1,10,13,19,20],0,[134144,801792,929792]⟩,
  ⟨47,[0,2,9,14,35,36],0,[114688,1360640,1377024]⟩,
  ⟨59,[0,3,8,26,41,48],0,[114688,1351872,1401024]⟩,
  ⟨138272,[0,1024,4128,7168,132128,133120],0,[16789,98709,114688]⟩,
  ⟨658464,[0,2048,132096,133152,524320,527360],0,[8789,16789,25536]⟩,
  ⟨115072,[0,384,16384,49408,82048,98304],0,[134144,801792,929792]⟩,
  ⟨1163392,[0,32768,81920,98432,1048704,1097728],0,[11,13875,13880]⟩,
  ⟨1163520,[0,49152,65536,98560,1048832,1130496],270848,[11,5222,5229]⟩,
  ⟨662528,[0,3072,131072,137216,528384,656384],270848,[11,16789,16798]⟩]

def laws53 : List Law := [
  ⟨784,[0],0,[8384,399462,407718]⟩,
  ⟨98816,[0],917504,[11,8384,19456]⟩,
  ⟨299008,[0],1638400,[11,1331,1336]⟩,
  ⟨1638400,[0],299008,[11,1331,1336]⟩,
  ⟨917504,[0],98816,[11,1331,1336]⟩,
  ⟨31,[0,1,10,13,19,20],0,[884736,1159168,1847296]⟩,
  ⟨47,[0,2,9,14,35,36],0,[443136,738048,884736]⟩,
  ⟨59,[0,3,8,26,41,48],17664,[8384,1151168,1159168]⟩,
  ⟨12484,[0,64,4100,4288,8260,8320],0,[1336,18744,19456]⟩,
  ⟨1056964,[0,128,8256,8324,1048580,1048768],0,[1336,18744,19456]⟩,
  ⟨19744,[0,288,1024,3328,17440,18432],25,[8384,1151168,1159168]⟩,
  ⟨150560,[0,2048,17408,18464,131104,134144],0,[8384,37461,45717]⟩,
  ⟨1061056,[0,192,8192,12416,1052672,1056832],1016320,[11,1331,1336]⟩,
  ⟨150784,[0,3072,16384,18688,131328,148480],0,[8384,1151168,1159168]⟩]

def laws54 : List Law := [
  ⟨196,[0],503808,[1336,17152,17976]⟩,
  ⟨3104,[0],0,[69824,270528,339968]⟩,
  ⟨102400,[0],401604,[11,1331,1336]⟩,
  ⟨401408,[0],102596,[11,1331,1336]⟩,
  ⟨1083392,[0],0,[11,17152,270528]⟩,
  ⟨1703936,[0],0,[11,1331,1336]⟩,
  ⟨31,[0,1,10,13,19,20],0,[339968,719872,1035264]⟩,
  ⟨47,[0,2,9,14,35,36],0,[339968,1224704,1540096]⟩,
  ⟨59,[0,3,8,26,41,48],17664,[69824,270528,339968]⟩,
  ⟨18192,[0,256,1040,1792,16656,16896],42,[69824,270528,339968]⟩,
  ⟨541456,[0,512,16640,16912,524304,525056],0,[39014,69824,100518]⟩,
  ⟨542464,[0,768,16384,17920,525312,540928],1083392,[69824,270528,339968]⟩]

def laws55 : List Law := [
  ⟨196,[0],0,[352824,696888,1032192]⟩,
  ⟨784,[0],167936,[1126,338022,338944]⟩,
  ⟨3136,[0],0,[11,37632,1835008]⟩,
  ⟨4480,[0],49664,[338944,1649664,1835008]⟩,
  ⟨9248,[0],0,[405,37525,37632]⟩,
  ⟨49664,[0],4480,[11,1126,1133]⟩,
  ⟨83968,[0],0,[11,405,414]⟩,
  ⟨167936,[0],784,[11,1126,1133]⟩,
  ⟨31,[0,1,10,13,19,20],4480,[338944,715776,1032192]⟩,
  ⟨47,[0,2,9,14,35,36],3136,[37632,1004288,1032192]⟩,
  ⟨59,[0,3,8,26,41,48],0,[55488,989376,1032192]⟩,
  ⟨1908736,[0,73728,262144,851968,1318912,1572864],3136,[11,405,414]⟩,
  ⟨1974272,[0,139264,524288,917504,1310720,1581056],0,[11,405,414]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],49664,[11,405,414]⟩]

def laws56 : List Law := [
  ⟨784,[0],167936,[2240,336038,338022]⟩,
  ⟨5376,[0],49664,[11,336038,336045]⟩,
  ⟨49664,[0],5376,[11,2240,1835008]⟩,
  ⟨81952,[0],0,[1365,2240,3477]⟩,
  ⟨167936,[0],784,[11,336038,336045]⟩,
  ⟨31,[0,1,10,13,19,20],0,[392192,670720,1032192]⟩,
  ⟨47,[0,2,9,14,35,36],0,[37632,670720,700160]⟩,
  ⟨59,[0,3,8,26,41,48],49664,[2240,668864,670720]⟩,
  ⟨3268,[0,64,1028,1216,2116,2176],0,[16952,1016376,1032192]⟩,
  ⟨10436,[0,128,2112,2180,8196,8384],0,[16952,37632,53560]⟩,
  ⟨11456,[0,192,2048,3200,9216,10304],0,[11,16947,16952]⟩,
  ⟨1908736,[0,73728,262144,851968,1318912,1572864],0,[11,1365,1374]⟩,
  ⟨1974272,[0,139264,524288,917504,1310720,1581056],0,[11,1365,1374]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],49664,[11,1365,1374]⟩]

def laws57 : List Law := [
  ⟨196,[0],0,[336440,668416,987448]⟩,
  ⟨784,[0],3136,[16550,1015974,1032192]⟩,
  ⟨3136,[0],784,[1032192,1294336,1835008]⟩,
  ⟨5376,[0],10752,[11,16550,16557]⟩,
  ⟨10752,[0],5376,[11,16550,16557]⟩,
  ⟨49280,[0],0,[11,3840,1835008]⟩,
  ⟨81952,[0],0,[1365,2645,3840]⟩,
  ⟨167936,[0],0,[11,2645,2654]⟩,
  ⟨31,[0,1,10,13,19,20],0,[392192,670720,1032192]⟩,
  ⟨47,[0,2,9,14,35,36],49280,[3840,668416,670720]⟩,
  ⟨59,[0,3,8,26,41,48],0,[38080,670720,698560]⟩,
  ⟨1908736,[0,73728,262144,851968,1318912,1572864],0,[11,1365,1374]⟩,
  ⟨1974272,[0,139264,524288,917504,1310720,1581056],0,[11,1365,1374]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],49280,[11,1365,1374]⟩]

def laws58 : List Law := [
  ⟨7168,[0],155648,[11,704,1835008]⟩,
  ⟨9232,[0],18688,[704,360614,361062]⟩,
  ⟨18688,[0],9232,[11,360614,360621]⟩,
  ⟨69664,[0],0,[704,24917,25493]⟩,
  ⟨155648,[0],7168,[11,360614,360621]⟩,
  ⟨31,[0,1,10,13,19,20],0,[367360,705280,1005568]⟩,
  ⟨47,[0,2,9,14,35,36],0,[27648,700160,705280]⟩,
  ⟨59,[0,3,8,26,41,48],7168,[704,704960,705280]⟩,
  ⟨964,[0,64,260,448,580,640],0,[5176,991288,996352]⟩,
  ⟨33476,[0,128,576,644,32772,32960],0,[5176,27648,30776]⟩,
  ⟨33728,[0,192,512,896,33024,33344],0,[11,5171,5176]⟩,
  ⟨1933312,[0,98304,262144,851968,1343488,1572864],0,[11,3413,3422]⟩,
  ⟨1998848,[0,163840,524288,917504,1310720,1605632],0,[11,3413,3422]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],0,[11,3413,3422]⟩]

def laws59 : List Law := [
  ⟨98,[0],25,[56320,990208,1032192]⟩,
  ⟨8272,[0],7,[1792,56064,56320]⟩,
  ⟨49280,[0],0,[83,1792,1835008]⟩,
  ⟨83968,[0],0,[13,83,94]⟩,
  ⟨167936,[0],0,[13,83,94]⟩,
  ⟨143,[0,4,9,14,130,133],8272,[1792,989952,990208]⟩,
  ⟨157,[0,5,8,28,137,144],98,[1792,989952,990208]⟩,
  ⟨3872,[0,256,1312,1536,2080,2816],0,[13,696469,696472]⟩,
  ⟨5920,[0,512,1280,1568,4128,4864],0,[13,352405,352408]⟩,
  ⟨7936,[0,768,1024,3584,5376,6144],49280,[13,83,94]⟩,
  ⟨1908736,[0,73728,262144,851968,1318912,1572864],0,[13,37542,37547]⟩,
  ⟨1974272,[0,139264,524288,917504,1310720,1581056],0,[13,18854,18859]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],49280,[13,83,94]⟩]

def laws60 : List Law := [
  ⟨98,[0],0,[336024,670720,990360]⟩,
  ⟨10256,[0],0,[16582,37472,53926]⟩,
  ⟨49216,[0],0,[13,1792,1835008]⟩,
  ⟨82048,[0],0,[1792,2355,3635]⟩,
  ⟨167936,[0],0,[13,2355,2366]⟩,
  ⟨31,[0,1,11,12,18,21],0,[1032192,1294336,1835008]⟩,
  ⟨143,[0,4,9,14,130,133],49216,[1792,670464,670720]⟩,
  ⟨157,[0,5,8,28,137,144],0,[1792,37472,38240]⟩,
  ⟨3872,[0,256,1312,1536,2080,2816],0,[1032192,1294336,1835008]⟩,
  ⟨5920,[0,512,1280,1568,4128,4864],49216,[13,336021,336024]⟩,
  ⟨7936,[0,768,1024,3584,5376,6144],0,[13,16582,16587]⟩,
  ⟨1908736,[0,73728,262144,851968,1318912,1572864],0,[1792,37472,38240]⟩,
  ⟨1974272,[0,139264,524288,917504,1310720,1581056],0,[13,16582,16587]⟩,
  ⟨2031616,[0,196608,786432,1048576,1441792,1638400],49216,[13,2355,2366]⟩]

def laws61 : List Law := [
  ⟨448,[0],279040,[11,1583155,1583160]⟩,
  ⟨580,[0],17536,[104504,143360,239672]⟩,
  ⟨3088,[0],0,[37222,143360,172390]⟩,
  ⟨17536,[0],580,[143360,1683456,1802240]⟩,
  ⟨98560,[0],0,[11,17941,17950]⟩,
  ⟨279040,[0],448,[11,104499,104504]⟩,
  ⟨591872,[0],0,[11,17088,143360]⟩,
  ⟨1835008,[0],0,[11,1237,1246]⟩,
  ⟨31,[0,1,10,13,19,20],0,[143360,1372544,1491328]⟩,
  ⟨47,[0,2,9,14,35,36],0,[68992,805888,868736]⟩,
  ⟨59,[0,3,8,26,41,48],0,[17088,852800,868736]⟩,
  ⟨176160,[0,4096,32800,45056,135200,139264],0,[1237,17088,17941]⟩,
  ⟨1191968,[0,8192,135168,139296,1048608,1060864],0,[1237,17088,17941]⟩,
  ⟨1224704,[0,12288,131072,172032,1081344,1183744],591872,[11,1237,1246]⟩]

def laws62 : List Law := [
  ⟨98,[0],201600,[35864,289792,319512]⟩,
  ⟨896,[0],200802,[21,319501,319512]⟩,
  ⟨3200,[0],0,[21,135264,1835008]⟩,
  ⟨9224,[0],0,[864,135264,135936]⟩,
  ⟨51200,[0],0,[864,135264,135936]⟩,
  ⟨200704,[0],994,[21,35853,35864]⟩,
  ⟨31,[0,1,10,13,19,20],0,[135936,874880,1002112]⟩,
  ⟨32791,[0,4,17,22,32770,32773],0,[135936,603520,730752]⟩,
  ⟨32797,[0,5,16,28,32776,32785],3200,[864,135264,135936]⟩,
  ⟨1859584,[0,24576,262144,802816,1318912,1572864],3200,[864,135264,135936]⟩,
  ⟨1908736,[0,73728,524288,851968,1310720,1581056],0,[21,35238,35251]⟩,
  ⟨1916928,[0,81920,786432,1048576,1376256,1589248],0,[21,1451,1470]⟩]

def laws63 : List Law := [
  ⟨770,[0],0,[265336,754712,1017952]⟩,
  ⟨65616,[0],0,[269830,673030,940800]⟩,
  ⟨31,[0,1,11,12,18,21],0,[4256,57344,1835008]⟩,
  ⟨1039,[0,4,9,14,1026,1029],0,[4256,1271904,1276096]⟩,
  ⟨1053,[0,5,8,28,1033,1040],0,[4256,1199008,1202944]⟩,
  ⟨6368,[0,32,2112,2208,4192,4224],0,[13,673030,673035]⟩,
  ⟨4832,[0,128,576,672,4128,4288],0,[13,57344,1835008]⟩,
  ⟨6816,[0,160,2560,4096,4640,6272],0,[13,746517,746520]⟩,
  ⟨123136,[0,8192,41216,49152,65792,90112],0,[13,4256,1835008]⟩,
  ⟨188672,[0,16384,40960,49408,131328,155648],0,[13,265333,265336]⟩,
  ⟨253952,[0,24576,32768,114688,172032,196608],0,[13,265894,265899]⟩,
  ⟨1838080,[0,3072,262144,788480,1311744,1572864],0,[723,74003,74688]⟩,
  ⟨1967104,[0,132096,524288,917504,1310720,1573888],0,[723,4256,4723]⟩,
  ⟨1968128,[0,133120,786432,1048576,1441792,1574912],0,[13,723,734]⟩]

def laws64 : List Law := [
  ⟨196,[0],0,[155648,2704952,2827832]⟩,
  ⟨3104,[0],0,[341,4693,4864]⟩,
  ⟨34944,[0],0,[11,4864,155648,14680064]⟩,
  ⟨1343488,[0],0,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],4416,[155648,306176,445440]⟩,
  ⟨47,[0,2,9,14,35,36],34944,[155648,8151040,8257536]⟩,
  ⟨59,[0,3,8,26,41,48],0,[155648,3010752,3117248]⟩,
  ⟨4944,[0,80,256,832,4368,4608],7,[155648,306176,445440]⟩,
  ⟨70416,[0,512,4352,4624,65552,66304],0,[2214,304294,306176]⟩,
  ⟨70464,[0,768,4096,4672,65600,69888],0,[155648,306176,445440]⟩,
  ⟨418816,[0,8192,140288,147456,263168,286720],34944,[11,341,350]⟩,
  ⟨680960,[0,16384,139264,148480,525312,548864],0,[11,341,350]⟩,
  ⟨942080,[0,24576,131072,409600,663552,786432],13631488,[11,341,350]⟩,
  ⟨15269888,[0,589824,2097152,6815744,10551296,12582912],0,[11,341,350]⟩,
  ⟨15794176,[0,1114112,4194304,7340032,10485760,12648448],0,[11,341,350]⟩,
  ⟨16252928,[0,1572864,6291456,8388608,11534336,13107200],401408,[11,341,350]⟩]

def laws65 : List Law := [
  ⟨784,[0],0,[11264,2704550,2713766]⟩,
  ⟨393728,[0],0,[11,4288,11264,14680064]⟩,
  ⟨671744,[0],0,[11,341,350]⟩,
  ⟨1343488,[0],0,[11,341,350]⟩,
  ⟨31,[0,1,10,13,19,20],4416,[11264,445440,450560]⟩,
  ⟨47,[0,2,9,14,35,36],0,[450560,2822912,3011328]⟩,
  ⟨59,[0,3,8,26,41,48],0,[450560,7921664,8257536]⟩,
  ⟨4548,[0,64,260,448,4164,4224],25,[11264,445440,450560]⟩,
  ⟨69828,[0,128,4160,4228,65540,65728],0,[11264,149048,158264]⟩,
  ⟨27680,[0,1024,9248,10240,16416,19456],0,[341,4288,4501]⟩,
  ⟨44064,[0,2048,9216,10272,32800,35840],0,[341,4288,4501]⟩,
  ⟨70080,[0,192,4096,4480,65792,69696],0,[11264,445440,450560]⟩,
  ⟨60416,[0,3072,8192,26624,41984,49152],393728,[11,341,350]⟩,
  ⟨15269888,[0,589824,2097152,6815744,10551296,12582912],0,[11,341,350]⟩,
  ⟨15794176,[0,1114112,4194304,7340032,10485760,12648448],0,[11,341,350]⟩,
  ⟨16252928,[0,1572864,6291456,8388608,11534336,13107200],393728,[11,341,350]⟩]

def laws66 : List Law := [
  ⟨784,[0],0,[2240,2195622,2197606]⟩,
  ⟨12544,[0],0,[11,2240,917504,14680064]⟩,
  ⟨21504,[0],0,[11,2195622,2195629]⟩,
  ⟨40992,[0],0,[2240,149077,151189]⟩,
  ⟨31,[0,1,10,13,19,20],0,[917504,5697536,5828608]⟩,
  ⟨47,[0,2,9,14,35,36],0,[152320,807680,917504]⟩,
  ⟨59,[0,3,8,26,41,48],12544,[2240,7816384,7818240]⟩,
  ⟨3268,[0,64,1028,1216,2116,2176],0,[8504,5538360,5546752]⟩,
  ⟨67780,[0,128,2112,2180,65540,65728],0,[8504,152320,160312]⟩,
  ⟨68800,[0,192,2048,3200,66560,67648],0,[11,8499,8504]⟩,
  ⟨934400,[0,16896,131072,409600,655872,786432],12544,[11,2195622,2195629]⟩,
  ⟨1966592,[0,262144,655360,786944,1049088,1441792],0,[11,13414,13421]⟩,
  ⟨1982464,[0,393216,524288,802816,1064960,1703936],0,[11,8499,8504]⟩,
  ⟨14778368,[0,98304,2097152,6356992,10518528,12582912],0,[11,5461,5470]⟩,
  ⟨15761408,[0,1081344,4194304,7340032,10485760,12615680],0,[11,5461,5470]⟩,
  ⟨15794176,[0,1114112,6291456,8388608,11534336,12648448],0,[11,5461,5470]⟩]

def laws67 : List Law := [
  ⟨784,[0],0,[16576,2687142,2703462]⟩,
  ⟨393728,[0],0,[11,11264,16576,14680064]⟩,
  ⟨655392,[0],0,[5461,11264,14677]⟩,
  ⟨1343488,[0],0,[11,5461,5470]⟩,
  ⟨31,[0,1,10,13,19,20],0,[11264,3136512,3141632]⟩,
  ⟨47,[0,2,9,14,35,36],0,[11264,297728,304896]⟩,
  ⟨59,[0,3,8,26,41,48],393728,[11264,5348544,5353664]⟩,
  ⟨20676,[0,64,4100,4288,16452,16512],0,[131640,297728,428344]⟩,
  ⟨82116,[0,128,16448,16516,65540,65728],0,[11264,297728,304896]⟩,
  ⟨15616,[0,1024,4352,7168,9472,10240],0,[11,2687142,2687149]⟩,
  ⟨44288,[0,2048,9216,10496,33024,35840],393728,[11,2687142,2687149]⟩,
  ⟨48128,[0,3072,8192,14336,36864,41984],0,[11,131635,131640]⟩,
  ⟨86208,[0,192,16384,20608,69632,81984],0,[11,131635,131640]⟩,
  ⟨15269888,[0,589824,2097152,6815744,10551296,12582912],0,[11,5461,5470]⟩,
  ⟨15794176,[0,1114112,4194304,7340032,10485760,12648448],0,[11,5461,5470]⟩,
  ⟨16252928,[0,1572864,6291456,8388608,11534336,13107200],393728,[11,5461,5470]⟩]

def ruleBook : List (Core × ℕ × List Law) := [
  (ringCore0,64,laws0),(ringCore1,0,laws1),(ringCore2,0,laws2),(ringCore3,0,laws3),
  (ringCore4,0,laws4),(ringCore5,0,laws5),(ringCore6,0,laws6),(ringCore7,0,laws7),
  (ringCore8,0,laws8),(ringCore9,0,laws9),(ringCore10,0,laws10),(ringCore11,0,laws11),
  (ringCore12,0,laws12),(ringCore13,0,laws13),(ringCore14,0,laws14),(ringCore15,0,laws15),
  (ringCore16,0,laws16),(ringCore17,0,laws17),(ringCore18,0,laws18),(ringCore19,0,laws19),
  (ringCore20,0,laws20),(ringCore21,0,laws21),(ringCore22,0,laws22),(ringCore23,0,laws23),
  (ringCore24,0,laws24),(ringCore25,0,laws25),(ringCore26,0,laws26),(ringCore27,0,laws27),
  (ringCore28,0,laws28),(ringCore29,0,laws29),(ringCore30,0,laws30),(ringCore31,0,laws31),
  (ringCore32,0,laws32),(ringCore33,0,laws33),(ringCore34,0,laws34),(ringCore35,0,laws35),
  (ringCore36,0,laws36),(ringCore37,0,laws37),(ringCore38,0,laws38),(ringCore39,0,laws39),
  (ringCore40,0,laws40),(ringCore41,0,laws41),(ringCore42,0,laws42),(ringCore43,0,laws43),
  (ringCore44,0,laws44),(ringCore45,0,laws45),(ringCore46,0,laws46),(ringCore47,0,laws47),
  (ringCore48,0,laws48),(ringCore49,0,laws49),(ringCore50,0,laws50),(ringCore51,0,laws51),
  (ringCore52,0,laws52),(ringCore53,0,laws53),(ringCore54,0,laws54),(ringCore55,0,laws55),
  (ringCore56,0,laws56),(ringCore57,0,laws57),(ringCore58,0,laws58),(ringCore59,0,laws59),
  (ringCore60,0,laws60),(ringCore61,0,laws61),(ringCore62,0,laws62),(ringCore63,0,laws63),
  (ringCore64,0,laws64),(ringCore65,0,laws65),(ringCore66,0,laws66),(ringCore67,0,laws67)]

end Chroma.OS
end

/- RouteSplice -/
section
/-! Joining the two shores in the marked two-arm cut argument. Joint
colours and sightings suffice. Each arm internal to a shore keeps its old
colour data, while a crossing arm uses the two prescribed front colours. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y u v a b : V}
  {l : List V} {f : V → Hue}

private theorem line_fit_inside {H : Frame V} (p : G.Line v u l)
    (hc : H.Proper f) (hu : l.headD v ∈ H.nb u)
    (h : ∀ w ∈ l, H.nb w = G.nb w ∧ H.Local f w) :
    ArmFit l.length (f u) (f (l.headD v)) (f v) (f (l.reverse.headD u)) := by
  induction l generalizing u with
  | nil => exact armFit_zero.mpr ⟨hc hu,rfl,rfl⟩
  | cons w l ih =>
    obtain ⟨_,hw,hne,p⟩ := p
    obtain ⟨hn,hl⟩ := h w (List.mem_cons_self ..)
    rw [Local,hn,hw,card_pair hne,ite_eq_right (by decide : 2 ≠ 3),
      image_insert,image_singleton] at hl
    have he : (w :: l).reverse.headD u = l.reverse.headD w := by
      rw [List.reverse_cons]
      cases l.reverse <;> rfl
    rw [List.length_cons,armFit_succ,he]
    refine ⟨hc hu,hl.1,f (l.headD v),hl.2,ih p ?_ ?_⟩
    · change l.headD v ∈ H.nb w
      rw [hn,hw]
      exact mem_insert.mpr (.inr (mem_singleton_self _))
    · exact fun i hi => h i (List.mem_cons_of_mem _ hi)

namespace Routes
variable {R : G.Routes} {S : Finset V} {k : V → Hue}

private def row (R : G.Routes) (S : Finset V) (f k : V → Hue) (u c : V) :=
  if c ∈ R.zone S then f c else k u

private theorem row_image (R : G.Routes) (S : Finset V) (f k : V → Hue) (u : V) :
    ((G.restrict (R.zone S)).nb u).image (R.row S f k u) =
      ((G.restrict (R.zone S)).nb u).image f :=
  image_congr fun _ hw => ite_eq_left (G.restrict_mem.mp hw).2.2

namespace TwoCut
variable (h : R.TwoCut S x y a b)
include h

private theorem row_port (hf : (G.restrict (R.zone S)).Front f x (k x)) :
    ((G.nb x).image (R.row S f k x)).card = 2 := by
  have he : R.row S f k x a = k x := ite_eq_right h.first_out
  have ho := hf.2
  rw [ite_eq_left h.port_card] at ho
  rw [h.port_nb,image_insert,he,row_image]
  exact ho

private theorem row_card (hf : (G.restrict (R.zone S)).BiRooted f x y (k x) (k y))
    (hu : u ∈ S) : ((G.nb u).image (R.row S f k u)).card = 2 := by
  by_cases hx : u = x
  · subst u
    exact h.row_port hf.left
  by_cases hy : u = y
  · subst u
    exact h.swap.row_port hf.right
  have hv := R.zone_in hu
  have he := hf.rest u (mem_inter.mpr ⟨R.zone_sub h.sub hv,hv⟩) hx hy
  have hn := h.off_nb hu hx hy
  have hd : ((G.restrict (R.zone S)).nb u).card = 3 := by
    rw [hn,mem_joints.mp (h.sub hu)]
  rw [Local,ite_eq_left hd] at he
  rw [← hn,row_image]
  exact he

private theorem row_inside {s t : Hue}
    (hf : (G.restrict (R.zone S)).BiRooted f x y s t)
    (p : G.Arm u v l) (hu : u ∈ S) (hv : v ∈ S) :
    ArmFit l.length (f u) (R.row S f k u (l.headD v))
      (f v) (R.row S f k v (l.reverse.headD u)) := by
  have hstart : l.headD v ∈ R.zone S :=
    (R.zone_touch h.sub hu p.head_mem).mpr (by rw [(R.of_arm p).1]; exact hv)
  have hend : l.reverse.headD u ∈ R.zone S :=
    (R.zone_touch h.sub hv p.reverse.head_mem).mpr (by rw [(R.of_arm p.reverse).1]; exact hu)
  rw [row,row,ite_eq_left hstart,ite_eq_left hend]
  refine line_fit_inside p.2.2.2 hf.proper
    (G.restrict_mem.mpr ⟨R.zone_in hu,p.head_mem,hstart⟩) ?_
  intro w hw
  have hw' : w ∈ R.zone S := by
    refine R.zone_mem.mpr (.inr ⟨u,hu,_,p.head_mem,?_,?_⟩)
    · rw [(R.of_arm p).1]
      exact hv
    · rw [(R.of_arm p).2]
      exact hw
  have hnot : w ∉ S := by
    intro e
    have hd := p.degree hw
    rw [mem_joints.mp (h.sub e)] at hd
    contradiction
  refine ⟨?_,hf.rest w (mem_inter.mpr ⟨p.in_verts hw,hw'⟩)
    (fun e => hnot (e.symm ▸ h.left)) (fun e => hnot (e.symm ▸ h.right))⟩
  rw [G.restrict_nb hw',inter_eq_left.mpr (R.zone_inside h.sub hw' hnot)]

private theorem row_cross {d q : V → Hue}
    (h₁ : ArmFit (R.width x a) (f x) (k x) (d (R.dst x a)) (q (R.dst x a)))
    (h₂ : ArmFit (R.width y b) (f y) (k y) (d (R.dst y b)) (q (R.dst y b)))
    (p : G.Arm u v l) (hu : u ∈ S) (hv : v ∈ G.joints \ S) :
    ArmFit l.length (f u) (R.row S f k u (l.headD v))
      (d v) (R.row (G.joints \ S) d q v (l.reverse.headD u)) := by
  have hd : R.dst u (l.headD v) ∉ S := by
    rw [(R.of_arm p).1]
    exact (mem_sdiff.mp hv).2
  have hstart : l.headD v ∉ R.zone S :=
    fun e => hd ((R.zone_touch h.sub hu p.head_mem).mp e)
  have hend : l.reverse.headD u ∉ R.zone (G.joints \ S) := by
    intro e
    have he := (R.zone_touch sdiff_subset hv p.reverse.head_mem).mp e
    rw [(R.of_arm p.reverse).1] at he
    exact (mem_sdiff.mp he).2 hu
  rw [row,row,ite_eq_right hstart,ite_eq_right hend]
  rcases h.only hu p.head_mem hd with ⟨rfl,ha⟩ | ⟨rfl,hb⟩
  · rw [← ha,width,(R.of_arm p).2,(R.of_arm p).1] at h₁
    exact h₁
  · rw [← hb,width,(R.of_arm p).2,(R.of_arm p).1] at h₂
    exact h₂

/-- A pair of joint colourings with compatible fronts along the crossing arms
suffices to fill the whole frame. -/
theorem glue (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    {d : V → Hue} {s t p q : Hue}
    (hX : (G.restrict (R.zone S)).BiRooted f x y s t)
    (hZ : (G.restrict (R.zone (G.joints \ S))).BiRooted d (R.dst x a) (R.dst y b) p q)
    (h₁ : ArmFit (R.width x a) (f x) s (d (R.dst x a)) p)
    (h₂ : ArmFit (R.width y b) (f y) t (d (R.dst y b)) q) : G.Filled := by
  let T := G.joints \ S
  let k : V → Hue := fun i => if i = x then s else t
  let j : V → Hue := fun i => if i = R.dst x a then p else q
  let c : V → Hue := fun i => if i ∈ S then f i else d i
  let r : V → V → Hue := fun i => if i ∈ S then R.row S f k i else R.row T d j i
  have cs (i : V) (hi : i ∈ S) : c i = f i := ite_eq_left hi
  have ct (i : V) (hi : i ∈ T) : c i = d i := ite_eq_right (mem_sdiff.mp hi).2
  have rs (i : V) (hi : i ∈ S) : r i = R.row S f k i := ite_eq_left hi
  have rt (i : V) (hi : i ∈ T) : r i = R.row T d j i := ite_eq_right (mem_sdiff.mp hi).2
  have cross {u v : V} {l : List V} (e : G.Arm u v l) (hu : u ∈ S) (hv : v ∈ T) :
      ArmFit l.length (c u) (r u (l.headD v)) (c v) (r v (l.reverse.headD u)) := by
    rw [cs u hu,rs u hu,ct v hv,rt v hv]
    refine h.row_cross ?_ ?_ e hu hv
    · simpa only [k,j,ite_true] using h₁
    · simpa only [k,j,ite_eq_right h.src_ne.symm,ite_eq_right h.dst_ne.symm] using h₂
  refine (filled_iff_skelFit hl hn ⟨x,h.sub h.left⟩).mpr ⟨c,r,?_,?_⟩
  · intro u hu
    by_cases hs : u ∈ S
    · rw [rs u hs]
      exact h.row_card (by simpa [k,h.src_ne.symm] using hX) hs
    · have ht : u ∈ T := mem_sdiff.mpr ⟨hu,hs⟩
      rw [rt u ht]
      exact h.reverse.row_card (by simpa [j,h.dst_ne.symm] using hZ) ht
  · intro u v l e
    by_cases hs : u ∈ S
    · by_cases hv : v ∈ S
      · rw [cs u hs,rs u hs,cs v hv,rs v hv]
        exact h.row_inside hX e hs hv
      · exact cross e hs (mem_sdiff.mpr ⟨e.right_joint,hv⟩)
    · have ht : u ∈ T := mem_sdiff.mpr ⟨e.left_joint,hs⟩
      by_cases hv : v ∈ S
      · have he := (cross e.reverse hv ht).symm
        rwa [List.length_reverse,List.reverse_reverse] at he
      · have hv' : v ∈ T := mem_sdiff.mpr ⟨e.right_joint,hv⟩
        rw [ct u ht,rt u ht,ct v hv',rt v hv']
        exact h.reverse.row_inside hZ e ht hv'

theorem filled (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hX : (G.restrict ((R.zone S).erase x)).Filled)
    (hZ : (G.restrict ((R.zone (G.joints \ S)).erase (R.dst y b))).Filled) : G.Filled := by
  obtain ⟨_,_,_,_,_,_,hf,hd,h₁,h₂⟩ := erase_pair_birooted h.port_card h.swap.port_card
    h.reverse.port_card h.reverse.swap.port_card h.src_ne h.dst_ne (R.width x a) (R.width y b) hX hZ
  exact h.glue hl hn hf hd h₁ h₂

end TwoCut

theorem filled_splice (R : G.Routes) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    {S : Finset V} (hs : S ⊆ G.joints) (hc : R.crossing S = 2)
    {x y a b : V} (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ G.nb x) (hb : b ∈ G.nb y)
    (hz : R.dst x a ∉ S) (hw : R.dst y b ∉ S) (hxy : x ≠ y) (hzw : R.dst x a ≠ R.dst y b)
    (hX : (G.restrict ((R.zone S).erase x)).Filled)
    (hZ : (G.restrict ((R.zone (G.joints \ S)).erase (R.dst y b))).Filled) : G.Filled :=
  (show R.TwoCut S x y a b from ⟨hs,hc,hx,hy,ha,hb,hz,hw,hxy,hzw⟩).filled hl hn hX hZ

end Routes
end Chroma.Frame
end

/- BoardSplitTable -/
section
/-! A split certificate is selected by the lower port number and the parity
of the first length. Its low 6 bits give the marked point and its neighbours,
the next 12 give joint colours, and the higher bits give exit colours.
The same certificate is tested afresh for every compatible pair of lengths. -/
namespace Chroma.Board

def splitChecks (P : Board) (row : List (ℕ × ℕ)) : Bool :=
  everyIndex (fun k => !(decide (k < P.mate k)) ||
    everyIndex (fun l =>
      let w := (row.lookup (2*k + l % 2)).getD 0
      everyIndex (fun m => !(armRep (l+1+m) == P.span k) ||
        P.verifySplit k l m (w >>> 6) (w >>> 18) w) 4) 4) (3*P.size)

theorem splitChecks_sound (P : Board) (row : List (ℕ × ℕ)) (h : P.splitChecks row = true) :
    P.SplitAll := by
  intro k hk hkj l hl m hm hs
  have e := (everyIndex_iff _ _).mp h k hk
  simp only [hkj,decide_true,Bool.not_true,Bool.false_or] at e
  have u := (everyIndex_iff _ _).mp ((everyIndex_iff _ _).mp e l hl) m hm
  simp only [hs,beq_self_eq_true,Bool.not_true,Bool.false_or] at u
  exact P.split_of_verify k l m _ _ _ u

theorem splitTable_sound {P : Board} {idx : ℕ} {xs : List ℕ}
    (ts : List (ℕ × List (ℕ × ℕ)))
    (h : xs.all (fun x => (P.withCode idx x).splitChecks ((ts.lookup x).getD [])) = true) :
    ∀ x ∈ xs, (P.withCode idx x).SplitAll := by
  intro x hx
  exact splitChecks_sound _ _ (List.all_eq_true.mp h x hx)

-- Verified rows
theorem split_four : ∀ x ∈ fourShort, (tetra.withCode tetraIndex x).SplitAll := by
  exact splitTable_sound
    [(340,[(2,1230648915218),(4,4004529839378),(8,131137286406),(10,3987349966086)]),
     (1105,[(0,353166177554),(4,142115085330),(8,78288270354),(16,73911254076)]),
     (1285,[(0,1123182719250),(2,277409707026),(10,551607082002),(16,276452097084)])]
    (by decide +kernel)

theorem split_rung : ∀ x ∈ rung, (prism.withCode prismIndex x).SplitAll := by
  exact splitTable_sound
    [(96,[(4,15647047708761377),(5,1572344721446168),(8,4359585154285373)]),
     (516,[(2,14427741635071229),(10,16651834304556324),(11,1290867996758281)]),
     (2049,[(0,4731713142342653),(16,3077546024838948),(17,10432751083230217)]),
     (6144,[(16,11562744132446488),(17,15101247761079585),(20,17192244007468349)]),
     (16896,[(10,2913727429286180),(11,12233737818717473),(22,1676819738605373)]),
     (65568,[(4,10858918710614305),(5,12284573848497444),(28,4859690921215229)])]
    (by decide +kernel)

theorem split_two : ∀ x ∈ twoShort, (tetra.withCode tetraIndex x).SplitAll := by
  exact splitTable_sound
    [(5,[(0,315186749714),(2,1136650363922)]),
     (17,[(0,2547090196754),(4,1203234153505)]),
     (20,[(2,2616852744481),(4,384943005985)]),
     (65,[(0,1409329669394),(8,1143158875154)]),
     (68,[(2,1411444385042),(8,319582118150)]),
     (257,[(0,2220672686354),(10,1409128342561)]),
     (272,[(4,2358082017554),(10,2822471158022)]),
     (320,[(8,2766502369572),(10,1142605227300)]),
     (1028,[(2,280927414561),(16,1398559482145)]),
     (1040,[(4,348570003745),(16,1533448292617)]),
     (1088,[(8,1392117033252),(16,284148639012)]),
     (1280,[(10,1121131440420),(16,554728429848)])]
    (by decide +kernel)

end Chroma.Board
end

/- PortCheck -/
section
/-! Check a cut arm with prescribed top or finite colour at the port.
The test considers each eligible pair of reduced lengths afresh. -/
namespace Chroma.Board
open Finset

def portHue (b : Bool) (a : Hue) : Prop := if b then a = topHue else a ≠ topHue

def PortFits (P : Board) (h : Bool) (k l m : ℕ) (f r : ℕ → Hue) (a b d : Hue) : Prop :=
  (∀ i < P.size, ({r (3*i),r (3*i+1),r (3*i+2)} : Finset Hue).card = 2) ∧
  (∀ j < 3*P.size, j ≠ k → j ≠ P.mate k →
    ArmFit (P.span j) (f (j/3)) (r j) (f (P.mate j/3)) (r (P.mate j))) ∧
  portHue h a ∧ ArmFit l (f (k/3)) (r k) a b ∧
  ArmFit m a d (f (P.mate k/3)) (r (P.mate k))

def PortSolved (P : Board) (h : Bool) (k l m : ℕ) : Prop :=
  ∃ f r a b d, P.PortFits h k l m f r a b d

def PortAll (P : Board) (h : Bool) : Prop :=
  ∀ k < 3*P.size, k < P.mate k → ∀ l < 4, ∀ m < 4,
    armRep (l+1+m) = P.span k → P.PortSolved h k l m

def verifyPort (P : Board) (h : Bool) (k l m c r t : ℕ) : Bool :=
  everyIndex (fun i => mixB (bitPair r (3*i)) (bitPair r (3*i+1))
    (bitPair r (3*i+2))) P.size &&
  everyIndex (fun j => (j == k || j == P.mate k) ||
    fastFit (P.span j) (bitPair c (j/3)) (bitPair r j)
      (bitPair c (P.mate j/3)) (bitPair r (P.mate j))) (3*P.size) &&
  ((bitPair t 0 == 3) == h) &&
  fastFit l (bitPair c (k/3)) (bitPair r k) (bitPair t 0) (bitPair t 1) &&
  fastFit m (bitPair t 0) (bitPair t 2) (bitPair c (P.mate k/3)) (bitPair r (P.mate k))

theorem verifyPort_sound (P : Board) (h : Bool) (k l m c r t : ℕ)
    (hv : P.verifyPort h k l m c r t = true) :
    P.PortFits h k l m (pickHue c) (pickHue r) (pickHue t 0) (pickHue t 1) (pickHue t 2) := by
  simp only [verifyPort,Bool.and_eq_true,everyIndex_iff,and_assoc] at hv
  obtain ⟨hr,he,ha,hL,hR⟩ := hv
  refine ⟨fun i hi => (mixB_iff _ _ _).mp (hr i hi),?_,?_,
    (fastFit_iff _ _ _ _ _).mp hL,(fastFit_iff _ _ _ _ _).mp hR⟩
  · intro j hj hk hm
    have e := he j hj
    rw [Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at e
    exact (fastFit_iff _ _ _ _ _).mp (e.resolve_left (fun h => h.elim hk hm))
  · rw [beq_iff_eq] at ha
    cases h
    · intro e
      have ht : bitPair t 0 = 3 := congrArg Fin.val e
      simp [ht] at ha
    · exact Fin.ext (beq_iff_eq.mp ha)

def portChecks (P : Board) (h : Bool) (row : List (ℕ × ℕ)) : Bool :=
  everyIndex (fun k => !(decide (k < P.mate k)) ||
    everyIndex (fun l => everyIndex (fun m =>
      let key := if h then 8*k+(if l = 0 then 0 else 4)+(if m = 0 then 0 else 2)+l % 2
        else 2*k+l % 2
      let w := (row.lookup key).getD 0
      !(armRep (l+1+m) == P.span k) || P.verifyPort h k l m (w >>> 6) (w >>> 18) w) 4) 4)
    (3*P.size)

theorem portChecks_sound (P : Board) (h : Bool) (row : List (ℕ × ℕ))
    (hv : P.portChecks h row = true) : P.PortAll h := by
  intro k hk hkj l hl m hm hs
  have e := (everyIndex_iff _ _).mp hv k hk
  simp only [hkj,decide_true,Bool.not_true,Bool.false_or] at e
  have u := (everyIndex_iff _ _).mp ((everyIndex_iff _ _).mp e l hl) m hm
  simp only [hs,beq_self_eq_true,Bool.not_true,Bool.false_or] at u
  exact ⟨_,_,_,_,_,P.verifyPort_sound h k l m _ _ _ u⟩

theorem portTable_sound {P : Board} {idx : ℕ} {xs : List ℕ} {h : Bool}
    (ts : List (ℕ × List (ℕ × ℕ)))
    (hv : xs.all (fun x => (P.withCode idx x).portChecks h ((ts.lookup x).getD [])) = true) :
    ∀ x ∈ xs, (P.withCode idx x).PortAll h := by
  intro x hx
  exact portChecks_sound _ _ _ (List.all_eq_true.mp hv x hx)

end Chroma.Board
end

/- CrossUnion -/
section
/-! Joining two disjoint sets of joints cancels the arms between them
in both directions. -/
namespace Chroma.Frame.Routes
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {D E : Finset V} {x y a b : V}

private def intoCount (D E : Finset V) : ℕ :=
  (D.sigma fun i => (G.nb i).filter fun q => R.dst i q ∈ E).card

private theorem into_pos (hx : x ∈ D) (ha : a ∈ G.nb x) (he : R.dst x a ∈ E) :
    1 ≤ R.intoCount D E :=
  card_pos.mpr ⟨⟨x,a⟩,mem_sigma.mpr ⟨hx,mem_filter.mpr ⟨ha,he⟩⟩⟩

private theorem into_two (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (ha : a ∈ G.nb x) (hb : b ∈ G.nb y) (he : R.dst x a ∈ E) (hf : R.dst y b ∈ E) :
    2 ≤ R.intoCount D E :=
  one_lt_card_iff.mpr ⟨⟨x,a⟩,⟨y,b⟩,mem_sigma.mpr ⟨hx,mem_filter.mpr ⟨ha,he⟩⟩,
    mem_sigma.mpr ⟨hy,mem_filter.mpr ⟨hb,hf⟩⟩,fun e => hne (congrArg Sigma.fst e)⟩

private theorem into_split (h : Disjoint D E) :
    R.crossing D = (∑ i ∈ D, ((G.nb i).filter fun q => R.dst i q ∉ D ∪ E).card) +
      R.intoCount D E := by
  rw [intoCount,card_sigma,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : Disjoint ((G.nb i).filter fun q => R.dst i q ∉ D ∪ E)
      ((G.nb i).filter fun q => R.dst i q ∈ E) :=
    disjoint_left.mpr fun q hq he => (mem_filter.mp hq).2 (mem_union_right _ (mem_filter.mp he).2)
  rw [← card_union_of_disjoint hd]
  congr 1
  ext q
  simp only [mem_filter,mem_union]
  constructor
  · rintro ⟨hq,hn⟩
    by_cases he : R.dst i q ∈ E
    · exact .inr ⟨hq,he⟩
    · exact .inl ⟨hq,not_or.mpr ⟨hn,he⟩⟩
  · rintro (⟨hq,hn⟩|⟨hq,he⟩)
    · exact ⟨hq,fun e => hn (.inl e)⟩
    · exact ⟨hq,fun e => disjoint_left.mp h e he⟩

private theorem into_union (h : Disjoint D E) :
    R.crossing (D ∪ E) + R.intoCount D E + R.intoCount E D = R.crossing D + R.crossing E := by
  rw [R.into_split h,R.into_split h.symm,union_comm E D]
  unfold crossing
  rw [sum_union h]
  omega

theorem union_bound_of_arm (h : Disjoint D E) (hs : D ⊆ G.joints)
    (hx : x ∈ D) (ha : a ∈ G.nb x) (he : R.dst x a ∈ E) :
    R.crossing (D ∪ E) + 2 ≤ R.crossing D + R.crossing E := by
  have h₁ := R.into_pos hx ha he
  have h₂ := R.into_pos he (R.back_mem (hs hx) ha) (by rwa [(R.undo (hs hx) ha).1] :
    R.dst (R.dst x a) (R.back x a) ∈ D)
  rw [← R.into_union h]
  omega

theorem TwoCut.miss_three {R : G.Routes} (hc : R.TwoCut D x y a b) (hl : R.Stable 2)
    (h : Disjoint D E) (hs : D ∪ E ⊂ G.joints) (he : R.crossing E = 3) :
    R.dst x a ∉ E ∨ R.dst y b ∉ E := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := hn
  have h₁ := R.into_two hc.left hc.right hc.src_ne hc.first hc.second ha hb
  have hx := hc.sub hc.left
  have hy := hc.sub hc.right
  have h₂ := R.into_two ha hb hc.dst_ne (R.back_mem hx hc.first) (R.back_mem hy hc.second)
    (by rw [(R.undo hx hc.first).1]; exact hc.left :
      R.dst (R.dst x a) (R.back x a) ∈ D)
    (by rw [(R.undo hy hc.second).1]; exact hc.right)
  have := hl _ hs ⟨x,mem_union_left _ hc.left⟩
  have h₃ := R.into_union h
  rw [hc.count,he] at h₃
  omega

end Chroma.Frame.Routes
end
