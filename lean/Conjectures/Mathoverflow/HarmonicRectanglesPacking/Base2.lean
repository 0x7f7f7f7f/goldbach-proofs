import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base1

section
namespace ReciprocalSeed.Bridge

noncomputable section

def Site.bounds (u : Site) (d : Shape) := u.w.holds d.w ∧ u.h.holds d.h

def Site.valid (u : Site) (d : Shape) := u.bounds d ∨ u.bounds d.flip

def Arrangement (board : Shape) (xs : List Shape) (free : List Site) : Prop :=
  ∃ ds, List.Forall₂ Site.valid free ds ∧ Pack board (xs ++ ds) ∧
    mass (xs ++ ds) = board.area

def fromSeed (q : Budget) : Site := ⟨⟨q.w,q.w+142988⟩,⟨q.h,q.h+142988⟩⟩

theorem Site.valid.wide {u : Site} {d : Shape} (h : u.valid d) : u.wide.valid d := by
  unfold Site.wide
  split
  · rcases h with h|h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  · exact h

theorem seed_arrangement :
    Arrangement unitBoard ((List.range' 1 71494).map Shape.tile)
      ((freeBudgets grids rows).map fromSeed) := by
  obtain ⟨ds,hd,hp,hm⟩ := tight_prefix
  refine ⟨ds,?_,hp,hm⟩
  have hs (q : Budget) (d : Shape) (h : Budget.box 142988 q d) :
      (fromSeed q).bounds d := by
    simpa only [Site.bounds,Interval.holds,fromSeed,Nat.cast_add,Budget.box,Low] using h
  apply List.forall₂_map_left_iff.mpr
  exact hd.imp fun u v h => h.imp (hs u v) (hs u v.flip)

namespace Arrangement

variable {d : Shape} {xs ys : List Shape} {free free' : List Site}

theorem perm (h : Arrangement d xs free) (e : xs.Perm ys) : Arrangement d ys free := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  exact ⟨ds,hd,hp.perm (e.append_right _),(mass_perm (e.append_right _)).symm.trans hm⟩

theorem perm_free (h : Arrangement d xs free) (e : free.Perm free') :
    Arrangement d xs free' := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨ds',hd',hp'⟩ := List.perm_comp_forall₂ e.symm hd
  exact ⟨ds',hd',hp.perm (hp'.symm.append_left _),(mass_perm (hp'.append_left _)).trans hm⟩

theorem turn (h : Arrangement d xs free) : Arrangement d.flip xs free := by
  obtain ⟨cs,hc,hp,hm⟩ := h
  exact ⟨cs,hc,hp.turn,hm.trans (mul_comm _ _)⟩

theorem put {u : Site} (h : Arrangement d xs (u::free))
    (p : ∀ b, u.bounds b → Arrangement b ys free') :
    Arrangement d (xs ++ ys) (free' ++ free) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨b,ds',he,hd',rfl⟩ := List.forall₂_cons_left_iff.mp hd
  have hd : Arrangement b ys free' := by
    rcases he with he|he
    · exact p _ he
    · exact (p _ he).turn
  obtain ⟨cs,hc,hcp,hcm⟩ := hd
  refine ⟨cs ++ ds',List.rel_append hc hd',?_,?_⟩
  · simpa only [List.append_assoc] using hp.replace_at hcp
  · rw [mass_append,mass_cons] at hm
    rw [mass_append] at hcm
    rw [mass_append,mass_append,mass_append]
    linarith only [hm,hcm]

theorem face {u : Site} (h : Arrangement d xs (u::free)) :
    Arrangement d xs (u.wide::free) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨b,ds',he,hd',rfl⟩ := List.forall₂_cons_left_iff.mp hd
  exact ⟨b::ds',.cons he.wide hd',hp,hm⟩

end Arrangement

theorem interval_w {n : Nat} (hn : 0 < n) :
    (enclose 1 n).holds (Shape.tile n).w := by
  simpa only [Nat.cast_one,Shape.tile] using enclose_holds 1 hn

theorem interval_h (n : Nat) : (enclose 1 (n+1)).holds (Shape.tile n).h := by
  simpa only [Nat.cast_one,Nat.cast_add,Nat.cast_succ,Nat.cast_zero,zero_add,Shape.tile] using enclose_holds 1 (Nat.succ_pos n)

theorem interval_long {a c : Nat} (ha : 0 < a) (hc : 0 < c) :
    (harmonic a c 1).holds (long ((List.range' a c).map Shape.tile)) := by
  have he : (List.range' a c).map Shape.tile =
      (List.range c).map (fun i => Shape.tile (a+i)) := Span.tile_map ⟨a,c⟩
  rw [he,long,List.map_map,range_sum]
  simpa only [Function.comp_def,Shape.tile,Nat.cast_add,Nat.cast_one,one_mul] using
    harmonic_holds ha hc 1

theorem Interval.holds.sub_le {u v : Interval} {x y : ℝ}
    (hu : u.holds x) (hv : v.holds y) (h : y ≤ x) : (u.decrease v).holds (x-y) := by
  have ht : (v.lo:ℝ) ≤ u.hi := hv.1.trans
    ((mul_le_mul_of_nonneg_left h quantum_pos.le).trans hu.2)
  refine ⟨below_sub hu.1 hv.2 h,?_⟩
  simp only [Interval.decrease,Nat.cast_sub (Nat.cast_le.mp ht),mul_sub]
  exact sub_le_sub hu.2 hv.1

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge
noncomputable section

def run (a c : Nat) := (List.range' a c).map Shape.tile

theorem band_row {u : Site} {d : Shape} {a c : Nat}
    (hu : u.bounds d) (ha : 0 < a) (hc : 0 < c)
    (hh : (enclose 1 (a+1)).hi < u.h.lo) (hw : (harmonic a c 1).hi < u.w.lo) :
    Arrangement d (run a c)
      (caps a c 1 u.h ++ [⟨u.w.decrease (harmonic a c 1),u.h⟩]) := by
  have hwidth := scaled_bound (interval_long ha hc).2 hw hu.1.1
  have hheight := scaled_bound (interval_h a).2 hh hu.2.1
  have ht (n : Nat) (hn : a ≤ n) : (Shape.tile n).h ≤ d.h :=
    (tile_h_anti hn).trans hheight
  have inside (v : Shape) (hv : v ∈ run a c) : 0 ≤ v.w ∧ 0 ≤ v.h ∧ v.h ≤ d.h := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
    have han := (List.mem_range'_1.mp hn).1
    exact ⟨below_zero (interval_w (ha.trans_le han)).1,below_zero (interval_h n).1,ht n han⟩
  refine ⟨(run a c).map (over d.h) ++ [⟨d.w-long (run a c),d.h⟩],?_,?_,row_mass _ _⟩
  · apply List.rel_append
    · have he : run a c =
          (List.range c).map (fun i => Shape.tile (a+i)) := Span.tile_map ⟨a,c⟩
      rw [caps,he,List.map_map]
      apply for_range
      intro i _
      left
      simp only [Nat.mul_one,cap,Nat.add_sub_cancel,harmonic,ite_true,Function.comp_def]
      exact ⟨interval_w (Nat.add_pos_left ha i),hu.2.sub_le (interval_h _) (ht _ (Nat.le_add_right _ _))⟩
    · exact List.Forall₂.cons (Or.inl ⟨hu.1.decrease (interval_long ha hc) hw,hu.2⟩) .nil
  · rw [← List.append_assoc]
    exact pack_row d _ inside hwidth (below_zero hu.2.1)

theorem advance {board : Shape} {xs : List Shape} {q q' : Queue} {a c skip : Nat}
    (hp : Arrangement board xs q.sites) (h : step q a c skip = some q') :
    Arrangement board (xs ++ run a c) q'.sites := by
  rw [step] at h
  split at h
  · contradiction
  · rename_i u t hd
    have hx := (hp.perm_free (draw_perm hd)).face
    simp only [cut] at h
    split at h
    · rename_i he
      obtain ⟨ha,hc,hh,hw⟩ := he
      obtain rfl := Option.some.inj h
      have hy := hx.put (fun _ hb => band_row hb ha hc hh hw)
      simp only [Queue.sites,expand_cons,Ticket.sites,List.append_assoc,List.singleton_append] at hy ⊢
      exact hy
    · contradiction

def issued (w : Nat) : List Shape := run (w >>> 29) ((w >>> 15) % 16384)

theorem direct_sound {board : Shape} {xs : List Shape} {q q' : Queue} {ws : List Nat}
    (hp : Arrangement board xs q.sites) (h : direct q ws = some q') :
    Arrangement board (xs ++ ws.flatMap issued) q'.sites := by
  induction ws generalizing q xs with
  | nil =>
    simp only [direct,Option.some.injEq] at h
    simpa [h] using hp
  | cons w ws ih =>
    rw [direct] at h
    split at h
    · contradiction
    · rename_i t ht
      rw [List.flatMap_cons,← List.append_assoc]
      exact ih (advance hp ht) h

theorem checked_sound {board : Shape} {xs : List Shape} {q : Queue} {zs : List Nat}
    (hp : Arrangement board xs q.sites) (h : checked q zs = true) :
    ∃ q' : Queue, Arrangement board (xs ++ (zs.flatMap (unpack 55 96)).flatMap issued) q'.sites := by
  induction zs generalizing q xs with
  | nil => exact ⟨q,by simpa using hp⟩
  | cons z zs ih =>
    rw [checked] at h
    split at h
    · contradiction
    · rename_i t ht
      rw [List.flatMap_cons,List.flatMap_append,← List.append_assoc]
      exact ih (direct_sound hp ht) h

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

structure Collector where
  ready : List Window
  saved : List Window

def before (n : Nat) : List Window → List Window
  | [] => []
  | w::ws =>
    if n = 0 then []
    else if n ≤ w.count then [⟨w.first,n,w.dim⟩]
    else w::before (n-w.count) ws

def harvest (s : Collector) : List Row → Option Collector
  | [] => some s
  | r::rs =>
    match addRow r s.ready with
    | none => none
    | some fresh => harvest ⟨fresh,before r.skip s.ready ++ s.saved⟩ rs

def harvestChunks (s : Collector) : List Nat → Option Collector
  | [] => some s
  | z::zs =>
    match harvest s (rowChunk z) with
    | none => none
    | some t => harvestChunks t zs

def loadSeed (gs ts : List Nat) : Option (Site × List Window) :=
  match reserves firstRoom gs with
  | none => none
  | some (q,ws) =>
    match harvestChunks ⟨flank::ws,[]⟩ ts with
    | none => none
    | some t => some (fromSeed q,t.ready ++ t.saved)

theorem before_spec (n : Nat) (ws : List Window) :
    pending (before n ws) = (pending ws).take n := by
  induction ws generalizing n with
  | nil => simp [pending,before]
  | cons w ws ih =>
    rw [before,pending_cons]
    split
    · rename_i h
      simp [h,pending]
    split
    · rename_i h
      have h' : w.budgets.length = w.count := by simp [Window.budgets]
      have h'' : List.range' w.first w.count =
          List.range' w.first n ++ List.range' (w.first+n) (w.count-n) := by
        rw [List.range'_append_1,Nat.add_sub_of_le h]
      rw [List.take_append_of_le_length (by omega)]
      simp only [pending,List.flatMap_cons,List.flatMap_nil,List.append_nil,Window.budgets,h'',
        List.map_append]
      exact (List.take_left' (by simp)).symm
    · rename_i h
      have h' : w.budgets.length = w.count := by simp [Window.budgets]
      rw [pending_cons,ih,List.take_append,h',List.take_of_length_le (show w.budgets.length ≤ n by omega)]

theorem harvest_spec {s t : Collector} {rs : List Row} (h : harvest s rs = some t) :
    pending (t.ready ++ t.saved) = remains s.ready rs ++ pending s.saved := by
  induction rs generalizing s with
  | nil =>
    simp only [harvest,Option.some.injEq] at h
    simp [h,pending,remains]
  | cons r rs ih =>
    rw [harvest] at h
    split at h
    · contradiction
    · rename_i fresh he
      rw [remains,he]
      have hh := ih h
      dsimp only at hh
      rw [hh,List.append_assoc,← before_spec]
      simp [pending]

theorem harvest_append {s t : Collector} {rs : List Row}
    (h : harvest s rs = some t) (zs : List Row) :
    harvest s (rs ++ zs) = harvest t zs := by
  induction rs generalizing s with
  | nil =>
    simp [harvest] at h
    rw [h,List.nil_append]
  | cons r rs ih =>
    simp only [List.cons_append,harvest] at h ⊢
    split at h
    · contradiction
    · exact ih h

theorem harvestChunks_spec {s t : Collector} {ts : List Nat}
    (h : harvestChunks s ts = some t) : harvest s (ts.flatMap rowChunk) = some t := by
  induction ts generalizing s with
  | nil => exact h
  | cons z zs ih =>
    rw [harvestChunks] at h
    split at h
    · contradiction
    · rename_i v he
      rw [List.flatMap_cons,harvest_append he]
      exact ih h

theorem loaded {gs ts : List Nat} {u : Site} {ws : List Window}
    (h : loadSeed gs ts = some (u,ws)) :
    (freeBudgets gs ts).map fromSeed = u::(pending ws).map fromSeed := by
  rw [loadSeed] at h
  split at h
  · contradiction
  · rename_i q xs hr
    split at h
    · contradiction
    · rename_i t ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have he := harvest_spec (harvestChunks_spec ht)
      simp only [freeBudgets,hr,List.map_cons,he]
      simp [pending]

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open Finset
noncomputable section

def strip (a r c i : Nat) :=
  ∑ j ∈ range c, (Shape.tile (a+j*r+i)).w

def stack (a r j : Nat) :=
  ∑ i ∈ range r, (Shape.tile (a+j*r+i)).h

theorem strip_holds {a r c : Nat} (ha : 0 < a) (hc : 0 < c) (i : Nat) :
    (harmonic (a+i) c r).holds (strip a r c i) := by
  have he : strip a r c i = ∑ j ∈ range c, 1/(((a+i:Nat):ℝ)+r*(j:ℝ)) := by
    apply sum_congr rfl
    intro j _
    simp only [Shape.tile,Nat.cast_add,Nat.cast_mul]
    ring
  rw [he]
  exact harmonic_holds (Nat.add_pos_left ha i) hc r

theorem stack_holds {a r : Nat} (hr : 0 < r) (j : Nat) :
    (harmonic (a+j*r+1) r 1).holds (stack a r j) := by
  have he : stack a r j = ∑ i ∈ range r, 1/(((a+j*r+1:Nat):ℝ)+(1:Nat)*(i:ℝ)) := by
    apply sum_congr rfl
    intro i _
    simp only [Shape.tile,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  rw [he]
  exact harmonic_holds (Nat.succ_pos _) hr 1

def course {a r c : Nat} {w δ : ℝ} (ha : 0 < a) (hw : strip a r c 0 ≤ w) (hδ : 0 ≤ δ) :
    Grid ⟨w,stack a r 0+δ⟩ where
  r := r
  c := c
  w i j := (Shape.tile (a+j*r+i)).w
  h i j := (Shape.tile (a+j*r+i)).h
  room := ⟨(show 0 ≤ strip a r c 0 from sum_nonneg fun _ _ =>
    below_zero (tile_w (by omega)).1).trans hw,
    (add_nonneg (show 0 ≤ stack a r 0 from sum_nonneg fun _ _ => below_zero (tile_h _).1) hδ)⟩
  wnon _i _j := below_zero (tile_w (by omega)).1
  hnon _i _j := below_zero (tile_h _).1
  wdown _i _k _j h := tile_w_anti (by omega) (Nat.add_le_add_left h _)
  hdown _i _j _k h := tile_h_anti
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _)
  wsum := by rw [Nat.Ico_zero_eq_range]; exact hw
  hsum := le_add_of_nonneg_right hδ

section
variable {a r c : Nat} {w δ : ℝ} (ha : 0 < a) (hw : strip a r c 0 ≤ w) (hδ : 0 ≤ δ)

theorem course_run : (course ha hw hδ).actual = run a (r*c) := by
  change (List.range (r*c)).map (fun k => Shape.tile (a+k/r*r+k % r)) = _
  rw [run,List.range'_eq_map_range,List.map_map]
  apply List.map_congr_left
  intro k _
  rw [Nat.add_assoc,Nat.div_add_mod']
  rfl

theorem course_strip (i : Nat) : (course ha hw hδ).fromRight i 0 = strip a r c i := by
  rw [Grid.fromRight,Nat.Ico_zero_eq_range]
  rfl

theorem course_stack (j : Nat) : (course ha hw hδ).fromBase r j = stack a r j := rfl

theorem course_lid (hr : 0 < r) (j : Nat) :
    (course ha hw hδ).lid j =
      ⟨(Shape.tile (a+j*r+r-1)).w,stack a r 0+δ-stack a r j⟩ := by
  change Shape.mk (Shape.tile (a+j*r+(r-1))).w _ = _
  rw [show a+j*r+(r-1) = a+j*r+r-1 by omega]
  rfl

theorem course_rim (i : Nat) :
    (course ha hw hδ).rim i =
      ⟨w-strip a r c i,
        if i+1 = r then (Shape.tile (a+i)).h+δ else (Shape.tile (a+i)).h⟩ := by
  have he : (course ha hw hδ).elevation = δ := by
    change stack a r 0 + δ - stack a r 0 = δ
    ring
  rw [Grid.rim,he,course_strip]
  simp only [course,Nat.zero_mul,Nat.add_zero]

end

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

open Finset
noncomputable section

def fibers (a r c : Nat) : List Shape :=
  let X := fun i j => ∑ k ∈ Ico j c, (Shape.tile (a+k*r+i)).w
  let Y := fun i j => ∑ k ∈ range i, (Shape.tile (a+j*r+k)).h
  (List.range ((r-1)*(c-1))).map fun k =>
    let i := k % (r-1)
    let j := k/(r-1)
    ⟨X i (j+1)-X (i+1) (j+1),Y (i+1) j-Y (i+1) (j+1)⟩

def wall (a r c : Nat) (W D : Interval) (i : Nat) : Site :=
  let h := enclose 1 (a+i+1)
  ⟨W.decrease (harmonic (a+i) c r),if i+1 = r then h.increase D else h⟩

def fringe (a r c : Nat) (W D : Interval) : List Ticket :=
  Ticket.panel a c r ((harmonic (a+1) r 1).increase D) ::
    (List.range r).map fun i => .box (wall a r c W D i)

theorem expand_boxes (l : List Nat) (f : Nat → Site) :
    expand (l.map fun i => .box (f i)) = l.map f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,expand_cons,Ticket.sites,List.singleton_append,ih,List.map_cons]

section
variable {a r c : Nat} {w δ : ℝ} {W D : Interval}
    (ha : 0 < a) (hw : strip a r c 0 ≤ w) (hδ : 0 ≤ δ)

theorem course_fibers : (course ha hw hδ).interior = fibers a r c := rfl

theorem valid_wall (hc : 0 < c) (hW : W.holds w) (hD : D.holds δ) (i : Nat) :
    (wall a r c W D i).valid ((course ha hw hδ).rim i) := by
  rw [course_rim]
  have hm : strip a r c i ≤ w := by
    rw [← course_strip ha hw hδ]
    exact ((course ha hw hδ).right_anti (Nat.zero_le i) le_rfl).trans
      (course ha hw hδ).wsum
  left
  refine ⟨hW.sub_le (strip_holds ha hc i) hm,?_⟩
  simp only [wall]
  split
  · exact (interval_h _).increase hD
  · exact interval_h _

theorem height_exact (hr : 0 < r) (hD : D.holds δ) :
    ((harmonic (a+1) r 1).increase D).holds (stack a r 0+δ) := by
  have h : (harmonic (a+1) r 1).holds (stack a r 0) := by
    simpa only [Nat.zero_mul,Nat.add_zero] using stack_holds (a:=a) hr 0
  exact h.increase hD

theorem valid_lid (hr : 0 < r) (hD : D.holds δ) (j : Nat) :
    (cap (a+j*r) r ((harmonic (a+1) r 1).increase D)).valid ((course ha hw hδ).lid j) := by
  rw [course_lid ha hw hδ hr]
  have hm : stack a r j ≤ stack a r 0+δ :=
    ((course ha hw hδ).base_mono le_rfl (Nat.zero_le j)).trans (course ha hw hδ).hsum
  have hpos : 0 < a+j*r+r-1 := by omega
  left
  exact ⟨interval_w hpos,(height_exact hr hD).sub_le (stack_holds hr j) hm⟩

theorem fringe_valid (hr : 0 < r) (hc : 0 < c) (hW : W.holds w) (hD : D.holds δ) :
    List.Forall₂ Site.valid (expand (fringe a r c W D))
      ((List.range c).map (course ha hw hδ).lid ++ (List.range r).map (course ha hw hδ).rim) := by
  rw [fringe,expand_cons,Ticket.sites,expand_boxes]
  exact List.rel_append (for_range fun j _ => valid_lid ha hw hδ hr hD j)
    (for_range fun i _ => valid_wall ha hw hδ hc hW hD i)

include ha hw hδ in
theorem grid_arrangement (hr : 1 < r) (hc : 0 < c) (hW : W.holds w) (hD : D.holds δ) :
    Arrangement ⟨w,stack a r 0+δ⟩ (run a (r*c) ++ fibers a r c) (expand (fringe a r c W D)) := by
  let g := course ha hw hδ
  let ds := (List.range c).map g.lid ++ (List.range r).map g.rim
  have hp := g.raised_pack hr
  have hm := g.raised_mass hr hc
  have he : (g.actual ++ g.margin).Perm ((g.actual ++ g.interior) ++ ds) := by
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  have hrun : g.actual = run a (r*c) := course_run ha hw hδ
  have hseams : g.interior = fibers a r c := rfl
  rw [← hrun,← hseams]
  exact ⟨ds,fringe_valid ha hw hδ (by omega) hc hW hD,hp.perm he,(mass_perm he).symm.trans hm⟩

end
end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

structure Shot where
  first : Nat
  count : Nat
  depth : Nat
  extra : Nat

def Shot.padding (s : Shot) : Interval := ⟨s.extra,s.extra⟩

def Shot.height (s : Shot) := (harmonic (s.first+1) s.depth 1).increase s.padding

def Site.narrow (u : Site) :=
  if u.h.lo < u.w.lo then Site.mk u.h u.w else u

def Shot.guard (s : Shot) (u : Site) : Prop :=
  0 < s.first ∧ 0 < s.count ∧ 1 < s.depth ∧
  (harmonic s.first s.count s.depth).hi < u.w.lo ∧ s.height.hi < u.h.lo

instance (s : Shot) (u : Site) : Decidable (s.guard u) := by
  unfold Shot.guard
  infer_instance

def Shot.rest (s : Shot) (u : Site) := Site.narrow ⟨u.w,u.h.decrease s.height⟩

def Shot.margins (s : Shot) (u : Site) := fringe s.first s.depth s.count u.w s.padding

def lay (u : Site) : List Shot → Option (Site × List Ticket)
  | [] => some (u,[])
  | s::ss =>
    if s.guard u then
      match lay (s.rest u) ss with
      | none => none
      | some (last,ws) => some (last,s.margins u ++ ws)
    else none

noncomputable section

def Shot.items (s : Shot) :=
  run s.first (s.depth*s.count) ++ fibers s.first s.depth s.count

theorem Site.valid.narrow {u : Site} {d : Shape} (h : u.valid d) : u.narrow.valid d := by
  unfold Site.narrow
  split
  · rcases h with h|h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  · exact h

theorem Shot.pad_exact (s : Shot) : s.padding.holds (s.extra / (quantum:ℝ)) := by
  have he : (quantum:ℝ)*(s.extra / (quantum:ℝ)) = s.extra := by
    rw [mul_div_cancel₀ _ quantum_pos.ne']
  simp [Interval.holds,Shot.padding,he]

theorem shot_valid {s : Shot} {u : Site} {d : Shape}
    (h : s.guard u) (hu : u.bounds d) :
    Arrangement d s.items (s.rest u :: expand (s.margins u)) := by
  obtain ⟨ha,hc,hr,hx,hy⟩ := h
  have hw : strip s.first s.depth s.count 0 ≤ d.w :=
    scaled_bound (strip_holds ha hc 0).2 hx hu.1.1
  let δ := s.extra / (quantum:ℝ)
  let T := stack s.first s.depth 0 + δ
  have hd : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) quantum_pos.le
  have hT : s.height.holds T := height_exact (by omega) s.pad_exact
  have ht := scaled_bound hT.2 hy hu.2.1
  obtain ⟨ds,hf,hp,hm⟩ := grid_arrangement ha hw hd hr hc hu.1 s.pad_exact
  let b : Shape := ⟨d.w,d.h-T⟩
  have hb : (s.rest u).valid b :=
    Site.valid.narrow (Or.inl ⟨hu.1,hu.2.decrease hT hy⟩)
  have room := Pack.rows (below_zero hT.1) ht (below_zero hu.1.1)
  refine ⟨b::ds,List.Forall₂.cons hb hf,?_,?_⟩
  · have hx := room.replace hp
    rw [List.append_assoc] at hx
    exact hx.perm (List.perm_append_comm.append_left _)
  · change mass (s.items ++ ds) = d.w*T at hm
    rw [mass_append] at hm
    rw [mass_append,mass_cons]
    change mass s.items + (d.w*(d.h-T)+mass ds) = d.w*d.h
    linarith only [hm]

theorem lay_valid {u last : Site} {board : Shape} {xs : List Shape}
    {free : List Site} {ss : List Shot} {ws : List Ticket}
    (hp : Arrangement board xs (u::free)) (h : lay u ss = some (last,ws)) :
    Arrangement board (xs ++ ss.flatMap Shot.items) (last::(free ++ expand ws)) := by
  induction ss generalizing u xs free ws with
  | nil =>
    simp only [lay,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa [expand] using hp
  | cons s ss ih =>
    rw [lay] at h
    split at h
    · rename_i hs
      have hk := hp.put (fun _ hb => shot_valid hs hb)
      rw [List.cons_append] at hk
      have hx := hk.perm_free (List.Perm.cons _ List.perm_append_comm)
      cases e : lay (s.rest u) ss with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨v,tail⟩ := pair
        simp only [e,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa only [List.flatMap_cons,List.append_assoc,expand,List.flatMap_append]
          using ih hx e
    · contradiction

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

/-- Each leaf stores a block of consecutive interval endpoints as 26-bit digits.
    A branch only routes lookups. All values are checked by the packing guard. -/
inductive Atlas where
  | leaf (base word : Nat)
  | node (split : Nat) (left right : Atlas)

namespace Atlas

def read (k : Nat) : Atlas → Nat
  | .leaf i z => (z >>> (26*(k-i))) % 67108864
  | .node m l r => if k < m then read k l else read k r

def length (t : Atlas) (k : Nat) := t.read (k+1)-t.read k

noncomputable def tiles (t : Atlas) (k : Nat) := run (t.read k) (t.length k)

theorem chain {t : Atlas} {n : Nat} (h : ∀ i < n, 0 < t.length i) :
    t.read 0 ≤ t.read n ∧
    (List.range n).flatMap t.tiles = run (t.read 0) (t.read n-t.read 0) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨h₀,hw⟩ := ih fun i hi => h i (by omega)
    have h₁ := h n (Nat.lt_succ_self _)
    rw [length] at h₁
    refine ⟨by omega,?_⟩
    rw [List.range_succ,List.flatMap_append,hw,List.flatMap_singleton,tiles]
    rw [run,run,run,← List.map_append]
    have he := List.range'_append_1 (s:=t.read 0) (m:=t.read n-t.read 0) (n:=t.length n)
    rw [Nat.add_sub_of_le h₀,show t.read n-t.read 0+t.length n=t.read (n+1)-t.read 0 by
      rw [length]
      omega] at he
    exact congrArg (List.map Shape.tile) he

theorem coverage {t : Atlas} {n : Nat} {ks : List Nat} (hp : ks.Perm (List.range n))
    (h : ∀ i ∈ ks, 0 < t.length i) :
    t.read 0 ≤ t.read n ∧ (ks.flatMap t.tiles).Perm (run (t.read 0) (t.read n-t.read 0)) := by
  have hc := chain (t:=t) (n:=n) fun i hi =>
    h i (hp.mem_iff.mpr (List.mem_range.mpr hi))
  rw [← hc.2]
  exact ⟨hc.1,hp.flatMap_right _⟩

end Atlas

def singletonKey (i : Nat) := Span.key ⟨i,1⟩

theorem rank_perm {pieces : List (List Nat)} {n : Nat}
    (h : total (total singletonKey) pieces = (n,(1 <<< n)-1)) :
    pieces.flatten.Perm (List.range n) := by
  have hs (i : Nat) :
      (singletonKey i).1 = [i].length ∧ ∀ k, (singletonKey i).2.testBit k = true ↔ k ∈ [i] :=
    ⟨rfl,mask_spec ⟨i,1⟩⟩
  have hj (l : List Nat) :
      (total singletonKey l).1 = l.length ∧
      ∀ k, (total singletonKey l).2.testBit k = true ↔ k ∈ l := by
    have he : l.flatMap (fun i => [i]) = l := by induction l <;> simp_all
    simpa only [he] using total_spec _ (fun i => [i]) hs l
  have ht := total_spec _ id hj pieces
  have he : pieces.flatMap id = pieces.flatten := by simp [List.flatMap_def]
  rw [h,he] at ht
  have hsub : List.range n ⊆ pieces.flatten := by
    intro i hi
    apply (ht.2 i).mp
    change (Span.mask ⟨0,n⟩).testBit i = true
    rw [mask_spec,Span.labels,← List.range_eq_range']
    exact hi
  exact ((List.subperm_of_subset List.nodup_range hsub).perm_of_length_le
    (by rw [← ht.1,List.length_range])).symm

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

def rowRank (w : Nat) := w >>> 15

def padRank (w : Nat) := w >>> 48

def rowsOf (ws : List Nat) := ws.flatMap (unpack 34 128)

def padsOf (ws : List Nat) := ws.flatMap (unpack 67 64)

def groups (gs rs : List Nat) : List (List Nat) :=
  (padsOf gs).map padRank :: rs.map (fun z => (unpack 34 128 z).map rowRank)

def ranksOk (gs rs : List Nat) (n : Nat) : Bool :=
  decide (total (total singletonKey) (groups gs rs) = (n,(1 <<< n)-1))

namespace Atlas

variable (t : Atlas)

def stamp (v : Nat) : Shot :=
  let k := padRank v
  ⟨t.read k,t.length k / 6,6,(v % (1 <<< 48)) <<< 24⟩

def padFits (v : Nat) : Bool :=
  decide (0 < t.length (padRank v) ∧ t.length (padRank v) % 6 = 0)

def stages (gs : List Nat) := (padsOf gs).map t.stamp

def march (q : Queue) : List Nat → Option Queue
  | [] => some q
  | w::ws =>
    let i := rowRank w
    match step q (t.read i) (t.length i) (w % 32768) with
    | none => none
    | some v => march v ws

def process (q : Queue) : List Nat → Option Queue
  | [] => some q
  | z::zs =>
    match t.march q (unpack 34 128 z) with
    | none => none
    | some v => process v zs

def openSeed (source : Option (Site × List Window)) (gs : List Nat) : Option Queue :=
  match source with
  | none => none
  | some (u,ws) =>
    if (padsOf gs).all t.padFits then
      match lay u (t.stages gs) with
      | none => none
      | some (last,gaps) =>
        some ⟨((pending ws).map (Ticket.box ∘ fromSeed)) ++ gaps,[.box last]⟩
    else none

def play (source : Option (Site × List Window)) (gs rs : List Nat) : Option Queue :=
  match t.openSeed source gs with
  | none => none
  | some q => t.process q rs

def valid (gs rs : List Nat) : Bool :=
  (t.play (loadSeed grids rows) gs rs).isSome

end Atlas

theorem groups_perm {gs rs : List Nat} {n : Nat} (h : ranksOk gs rs n = true) :
    ((padsOf gs).map padRank ++ (rowsOf rs).map rowRank).Perm (List.range n) := by
  have he (xs : List Nat) :
      (xs.map (fun z => (unpack 34 128 z).map rowRank)).flatten = (rowsOf xs).map rowRank := by
    unfold rowsOf
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.flatten_cons,ih,List.flatMap_cons,List.map_append]
  simp only [ranksOk,decide_eq_true_eq] at h
  have hp := rank_perm h
  rwa [groups,List.flatten_cons,he] at hp

theorem step_positive {q q' : Queue} {a c skip : Nat} (h : step q a c skip = some q') : 0 < c := by
  rw [step] at h
  split at h
  · contradiction
  · simp only [cut] at h
    split at h
    · rename_i he
      exact he.2.1
    · contradiction

namespace Atlas

variable {t : Atlas}

theorem march_append {q out : Queue} {ws : List Nat}
    (h : t.march q ws = some out) (zs : List Nat) :
    t.march q (ws ++ zs) = t.march out zs := by
  induction ws generalizing q with
  | nil =>
    simp [march] at h
    rw [h,List.nil_append]
  | cons w ws ih =>
    simp only [List.cons_append,march] at h ⊢
    split at h
    · contradiction
    · exact ih h

theorem process_flat {q out : Queue} {rs : List Nat}
    (h : t.process q rs = some out) : t.march q (rowsOf rs) = some out := by
  unfold rowsOf
  induction rs generalizing q with
  | nil => exact h
  | cons z zs ih =>
    rw [process] at h
    split at h
    · contradiction
    · rename_i v he
      rw [List.flatMap_cons,march_append he]
      exact ih h

theorem march_pos {q out : Queue} {ws : List Nat} (h : t.march q ws = some out) :
    ∀ i ∈ ws.map rowRank, 0 < t.length i := by
  induction ws generalizing q with
  | nil => simp
  | cons w ws ih =>
    simp only [march] at h
    split at h
    · contradiction
    · rename_i v he
      rw [List.map_cons]
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact step_positive he
      · exact ih h i hi

theorem march_sound {q out : Queue} {ws : List Nat} {d : Shape} {xs : List Shape}
    (hp : Arrangement d xs q.sites) (h : t.march q ws = some out) :
    Arrangement d (xs ++ (ws.map rowRank).flatMap t.tiles) out.sites := by
  induction ws generalizing q xs with
  | nil =>
    simp only [march,Option.some.injEq] at h
    simpa [h] using hp
  | cons w ws ih =>
    simp only [march] at h
    split at h
    · contradiction
    · rename_i v he
      rw [List.map_cons,List.flatMap_cons,← List.append_assoc]
      exact ih (advance hp he) h

end Atlas
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

def layout (q : Budget) : List Nat → Budget × List Window
  | [] => (q,[])
  | z::zs =>
    let p := mkPattern z
    let t := layout (p.remainder q) zs
    (t.1,⟨0,p.r*p.c,p.gap q⟩::t.2)

def push (s : Collector) (r : Row) : Collector :=
  match findParent r.skip s.ready with
  | none => s
  | some (a,tail) =>
    ⟨⟨0,r.span.count+1,rowGaps r.span a⟩::tail, before r.skip s.ready ++ s.saved⟩

def collect (s : Collector) (ts : List Nat) : Collector :=
  ts.foldl (fun state z => (rowChunk z).foldl push state) s

def source (gs ts : List Nat) : Site × List Window :=
  let t := layout firstRoom gs
  let endState := collect ⟨flank::t.2,[]⟩ ts
  (fromSeed t.1,endState.ready ++ endState.saved)

theorem layout_eq {q b : Budget} {gs : List Nat} {ws : List Window}
    (h : reserves q gs = some (b,ws)) : layout q gs = (b,ws) := by
  induction gs generalizing q ws with
  | nil => exact Option.some.inj h
  | cons z zs ih =>
    rw [reserves] at h
    split at h
    · cases e : reserves ((mkPattern z).remainder q) zs with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨v,tail⟩ := pair
        simp only [e,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [layout,ih e]
    · contradiction

theorem push_ready {w out : List Window} {done : List Window} {r : Row}
    (h : addRow r w = some out) :
    push ⟨w,done⟩ r = ⟨out,before r.skip w ++ done⟩ := by
  unfold addRow at h
  cases e : findParent r.skip w with
  | none => simp [e] at h
  | some p =>
    obtain ⟨a,tail⟩ := p
    simp only [e] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp only [push,e]
    · contradiction

theorem harvest_eq {s : Collector} {rs : List Row} {ws : List Window}
    (h : batch s.ready rs = some ws) :
    harvest s rs = some (rs.foldl push s) ∧ (rs.foldl push s).ready = ws := by
  induction rs generalizing s with
  | nil => exact ⟨rfl,Option.some.inj h⟩
  | cons r rs ih =>
    rw [batch] at h
    split at h
    · contradiction
    · rename_i fresh he
      have hh := push_ready (done:=s.saved) he
      rw [harvest,he,List.foldl_cons,hh]
      exact ih (s:=⟨fresh,before r.skip s.ready ++ s.saved⟩) h

theorem collected {s : Collector} {ts : List Nat} (h : validRows s.ready ts = true) :
    harvestChunks s ts = some (collect s ts) := by
  induction ts generalizing s with
  | nil => rfl
  | cons z zs ih =>
    rw [validRows] at h
    split at h
    · contradiction
    · rename_i fresh he
      have hh := harvest_eq (s:=s) he
      rw [harvestChunks,hh.1]
      exact ih (s:=(rowChunk z).foldl push s) (by rw [hh.2]; exact h)

theorem source_eq {gs ts : List Nat} (hgs : gs = grids) (h : seedOK ts = true) :
    loadSeed gs ts = some (source gs ts) := by
  unfold seedOK at h
  rw [← hgs] at h
  split at h
  · contradiction
  · rename_i q ws he
    have hc := collected (s:=⟨flank::ws,[]⟩) h
    simp only [loadSeed,source,he,layout_eq he,hc]

theorem source_lemma {gs ts : List Nat} {p : Site × List Window}
    (h : loadSeed gs ts = some p) :
    (freeBudgets gs ts).map fromSeed = p.1::(pending p.2).map fromSeed := by
  cases p
  exact loaded h

theorem source_correct :
    Arrangement unitBoard ((List.range' 1 71494).map Shape.tile)
      ((source grids rows).1::(pending (source grids rows).2).map fromSeed) := by
  rw [← source_lemma (source_eq rfl seed_valid)]
  exact seed_arrangement

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

noncomputable section
namespace Atlas

def residue (t : Atlas) (w : Nat) :=
  fibers (t.stamp w).first (t.stamp w).depth (t.stamp w).count

variable {t : Atlas}

theorem split_stamp {w : Nat} (h : t.padFits w = true) :
    (t.stamp w).items = t.tiles (padRank w) ++ t.residue w := by
  simp only [padFits,decide_eq_true_eq] at h
  have he : 6*(t.length (padRank w)/6) = t.length (padRank w) :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
  simp only [residue,stamp,Shot.items,tiles,he]

theorem extract_pads {vs : List Nat} (h : vs.all t.padFits = true) :
    ((vs.map t.stamp).flatMap Shot.items).Perm
      (vs.flatMap t.residue ++ (vs.map padRank).flatMap t.tiles) := by
  induction vs with
  | nil => exact List.Perm.refl _
  | cons w vs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hw,hv⟩ := h
    simp only [List.map_cons,List.flatMap_cons,split_stamp hw,List.append_assoc]
    have hx := (ih hv).append_left (t.tiles (padRank w) ++ t.residue w)
    simp only [List.append_assoc] at hx
    refine hx.trans ?_
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc
      (t.tiles (padRank w)) (t.residue w ++ vs.flatMap t.residue) ((vs.map padRank).flatMap t.tiles))

theorem fuse {gs rs : List Nat} {n : Nat} (ha : t.read 0 = 71495)
    (hk : ranksOk gs rs n = true)
    (hg : (padsOf gs).all t.padFits = true)
    (hr : ∀ i ∈ (rowsOf rs).map rowRank, 0 < t.length i) :
    ((run 1 71494 ++ (t.stages gs).flatMap Shot.items) ++
      ((rowsOf rs).map rowRank).flatMap t.tiles).Perm
      ((padsOf gs).flatMap t.residue ++ run 1 (t.read n-1)) := by
  have hp := groups_perm hk
  have hn : ∀ i ∈ ((padsOf gs).map padRank ++ (rowsOf rs).map rowRank), 0 < t.length i := by
    intro i hi
    rcases List.mem_append.mp hi with hj|hj
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
      have hx := List.all_eq_true.mp hg w hw
      simp only [padFits,decide_eq_true_eq] at hx
      exact hx.1
    · exact hr _ hj
  obtain ⟨hmin,he⟩ := coverage hp hn
  rw [ha] at hmin
  rw [ha,List.flatMap_append] at he
  have he' : run 1 71494 ++ run 71495 (t.read n-71495) = run 1 (t.read n-1) := by
    unfold run
    rw [← List.map_append]
    have hx := List.range'_append_1 (s:=1) (m:=71494) (n:=t.read n-71495)
    rw [show 71494+(t.read n-71495)=t.read n-1 by omega] at hx
    exact congrArg (List.map Shape.tile) hx
  rw [← he']
  have hx := ((extract_pads hg).append_left (run 1 71494)).append_right
    ((rowsOf rs).map rowRank |>.flatMap t.tiles)
  simp only [List.append_assoc] at hx
  simp only [stages,List.append_assoc]
  exact hx.trans ((List.perm_append_comm_assoc _ _ _).trans
    ((he.append_left _).append_left _))

end Atlas
end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

def sift (ws : List Window) : List Nat → List Window
  | [] => []
  | i::is =>
    match findParent (i-1) ws with
    | none => []
    | some (b,tail) => ⟨0,1,fun _ => b⟩::sift tail is

def flagged (xs : List Nat) := xs.flatMap (unpack 17 128)

def selected (p : Site × List Window) (xs : List Nat) : Site × List Window :=
  (p.1,sift p.2 (flagged xs))

theorem sift_perm (ws : List Window) (is : List Nat) :
    ∃ rest, (pending ws).Perm (pending (sift ws is) ++ rest) := by
  induction is generalizing ws with
  | nil => exact ⟨pending ws,List.Perm.refl _⟩
  | cons i is ih =>
    rw [sift]
    split
    · exact ⟨pending ws,List.Perm.refl _⟩
    · rename_i b tail hf
      obtain ⟨rest,hr⟩ := ih tail
      refine ⟨rest ++ (pending ws).take (i-1),?_⟩
      have hh := (find_order hf).trans (List.Perm.cons _ (hr.append_right _))
      rw [List.append_assoc] at hh
      exact hh

theorem selected_fit (p : Site × List Window) (xs : List Nat) {board : Shape} {pieces : List Shape}
    (hp : Arrangement board pieces (p.1 :: (pending p.2).map fromSeed)) :
    ∃ extra : List Site, Arrangement board pieces
      ((selected p xs).1 :: ((pending (selected p xs).2).map fromSeed ++ extra)) := by
  obtain ⟨rest,hr⟩ := sift_perm p.2 (flagged xs)
  have hx := hr.map fromSeed
  rw [List.map_append] at hx
  exact ⟨rest.map fromSeed,hp.perm_free (List.Perm.cons _ hx)⟩

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

noncomputable section

theorem advance_with {board : Shape} {xs : List Shape} {q q' : Queue} {a c skip : Nat}
    {extra : List Site} (hp : Arrangement board xs (q.sites ++ extra))
    (h : step q a c skip = some q') :
    Arrangement board (xs ++ run a c) (q'.sites ++ extra) := by
  rw [step] at h
  split at h
  · contradiction
  · rename_i u t hd
    have hx := hp.perm_free ((draw_perm hd).append_right extra)
    rw [List.cons_append] at hx
    simp only [cut] at h
    split at h
    · rename_i he
      obtain ⟨ha,hc,hh,hw⟩ := he
      obtain rfl := Option.some.inj h
      have hy := hx.face.put (fun _ hb => band_row hb ha hc hh hw)
      simp only [Queue.sites,expand_cons,Ticket.sites,List.append_assoc,List.singleton_append] at hy ⊢
      exact hy
    · contradiction

theorem expand_seed (bs : List Budget) :
    expand (bs.map (Ticket.box ∘ fromSeed)) = bs.map fromSeed := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,expand_cons,Function.comp_apply,Ticket.sites,List.singleton_append,
      ih,List.map_cons]

theorem rotate_seed (z : Site) (as bs cs : List Site) :
    (z::((as ++ bs) ++ cs)).Perm (((as ++ cs) ++ [z]) ++ bs) := by
  have h := List.Perm.cons z (List.perm_append_comm (l₁:=bs) (l₂:=cs) |>.append_left as)
  rw [List.append_assoc as bs cs]
  apply h.trans
  rw [← List.append_assoc as cs bs]
  have h' : (z::(as ++ cs) ++ bs).Perm (((as ++ cs) ++ [z]) ++ bs) :=
    (List.perm_append_comm (l₁:=[z]) (l₂:=as ++ cs)).append_right _
  exact h'

namespace Atlas
variable {t : Atlas}

theorem march_with {q out : Queue} {ws : List Nat} {d : Shape} {xs : List Shape}
    {extra : List Site} (hp : Arrangement d xs (q.sites ++ extra))
    (h : t.march q ws = some out) :
    Arrangement d (xs ++ (ws.map rowRank).flatMap t.tiles) (out.sites ++ extra) := by
  induction ws generalizing q xs with
  | nil =>
    simp only [march,Option.some.injEq] at h
    simpa [h] using hp
  | cons w ws ih =>
    simp only [march] at h
    split at h
    · contradiction
    · rename_i v he
      rw [List.map_cons,List.flatMap_cons,← List.append_assoc]
      exact ih (advance_with hp he) h

theorem open_valid {p : Site × List Window} {gs : List Nat} {q : Queue} {extra : List Site}
    {board : Shape} {xs : List Shape}
    (hp : Arrangement board xs (p.1 :: ((pending p.2).map fromSeed ++ extra)))
    (h : t.openSeed (some p) gs = some q) :
    (padsOf gs).all t.padFits = true ∧
      Arrangement board (xs ++ (t.stages gs).flatMap Shot.items) (q.sites ++ extra) := by
  obtain ⟨u,ws⟩ := p
  simp only [openSeed] at h
  split at h
  · rename_i hv
    split at h
    · contradiction
    · rename_i last free he
      obtain rfl := Option.some.inj h
      have hk := lay_valid hp he
      have hh := hk.perm_free (rotate_seed _ _ _ _)
      refine ⟨hv,?_⟩
      have he' : expand ((pending ws).map (Ticket.box ∘ fromSeed) ++ free) =
          (pending ws).map fromSeed ++ expand free := by
        unfold expand
        rw [List.flatMap_append]
        exact congrArg (· ++ _) (expand_seed _)
      simp only [Queue.sites,he']
      exact hh
  · contradiction

theorem play_valid {p : Site × List Window} {gs rs : List Nat} {q : Queue} {extra : List Site}
    {n : Nat} (hp : Arrangement unitBoard (run 1 71494)
      (p.1 :: ((pending p.2).map fromSeed ++ extra)))
    (h : t.play (some p) gs rs = some q) (ha : t.read 0 = 71495)
    (hk : ranksOk gs rs n = true) :
    Arrangement unitBoard ((padsOf gs).flatMap t.residue ++ run 1 (t.read n-1))
      (q.sites ++ extra) := by
  rw [play] at h
  split at h
  · contradiction
  · rename_i mid he
    obtain ⟨hg,hm⟩ := open_valid hp he
    have hr := process_flat h
    exact (march_with hm hr).perm (fuse ha hk hg (march_pos hr))

theorem extend {gs rs ids : List Nat} {n stop : Nat}
    (h : (t.play (some (selected (source grids rows) ids)) gs rs).isSome = true)
    (ha : t.read 0 = 71495) (hz : t.read n = stop+1) (hk : ranksOk gs rs n = true) :
    ∃ extra : List Site, Arrangement unitBoard ((padsOf gs).flatMap t.residue ++ run 1 stop) extra := by
  obtain ⟨rest,hr⟩ := selected_fit _ ids source_correct
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp h
  have he := play_valid (n:=n) hr hq ha hk
  rw [hz,Nat.add_sub_cancel] at he
  exact ⟨_,he⟩

end Atlas
end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

def baskets (ws : List Window) (gaps : List Ticket) :=
  (ws.map fun w => w.budgets.map (Ticket.box ∘ fromSeed)) ++ (gaps.map fun t => [t])

def recover (u : Site) : List Shot → Site × List Ticket
  | [] => (u,[])
  | s::ss =>
    let t := recover (s.rest u) ss
    (t.1,s.margins u ++ t.2)

theorem recover_spec {u last : Site} {ss : List Shot} {xs : List Ticket}
    (h : lay u ss = some (last,xs)) : recover u ss = (last,xs) := by
  induction ss generalizing u xs with
  | nil => exact Option.some.inj h
  | cons s ss ih =>
    rw [lay] at h
    split at h
    · cases e : lay (s.rest u) ss with
      | none => simp [e] at h
      | some p =>
        obtain ⟨v,tail⟩ := p
        simp only [e,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [recover,ih e]
    · contradiction

theorem baskets_spec (ws : List Window) (gaps : List Ticket) :
    expand (baskets ws gaps).flatten = (pending ws).map fromSeed ++ expand gaps := by
  have hx : (gaps.map fun t => [t]).flatten = gaps := by induction gaps <;> simp_all
  have hw : (ws.map fun w => w.budgets.map (Ticket.box ∘ fromSeed)).flatten =
      (pending ws).map (Ticket.box ∘ fromSeed) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.map_cons,List.flatten_cons,ih,pending_cons,List.map_append]
  rw [baskets,List.flatten_append,hx,hw]
  unfold expand
  rw [List.flatMap_append]
  exact congrArg (· ++ _) (expand_seed _)

def sectionQ (xs : List (List Ticket)) (start count : Nat) : Queue :=
  ⟨((xs.drop start).take count).flatten,[]⟩

def remainderQ (xs : List (List Ticket)) (start : Nat) : List Site :=
  expand (xs.drop start).flatten

theorem sectionQ_spec (xs : List (List Ticket)) (start count : Nat) :
    remainderQ xs start = (sectionQ xs start count).sites ++ remainderQ xs (start+count) := by
  have e := List.take_append_drop count (xs.drop start)
  have h := congrArg (fun ys => expand ys.flatten) e.symm
  simp only [List.flatten_append,List.drop_drop,expand,List.flatMap_append] at h
  simp only [sectionQ,Queue.sites,remainderQ,expand,List.flatMap_nil,List.append_nil]
  exact h

structure Batch where
  count : Nat
  cmds : List Nat

namespace Atlas

variable (t : Atlas)

def origins (p : Site × List Window) (gs : List Nat) : List (List Ticket) :=
  baskets p.2 (recover p.1 (t.stages gs)).2

def boardsOk (p : Site × List Window) (gs : List Nat) : Bool :=
  (padsOf gs).all t.padFits && (lay p.1 (t.stages gs)).isSome

def batchOk (xs : List (List Ticket)) (i : Nat) (b : Batch) : Bool :=
  (t.process (sectionQ xs i b.count) b.cmds).isSome

def eachOk (xs : List (List Ticket)) (i : Nat) : List Batch → Prop
  | [] => True
  | b::bs => t.batchOk xs i b = true ∧ eachOk xs (i+b.count) bs

def output (xs : List (List Ticket)) (i : Nat) : List Batch → List Site
  | [] => remainderQ xs i
  | b::bs =>
    let q := (t.process (sectionQ xs i b.count) b.cmds).getD ⟨[],[]⟩
    q.sites ++ output xs (i+b.count) bs

end Atlas

def commands (bs : List Batch) := bs.flatMap Batch.cmds

theorem indices_cons (b : Batch) (bs : List Batch) :
    (rowsOf (commands (b::bs))).map rowRank =
      (rowsOf b.cmds).map rowRank ++ (rowsOf (commands bs)).map rowRank := by
  simp only [rowsOf,commands,List.flatMap_cons,List.flatMap_append,List.map_append]

namespace Atlas

variable {t : Atlas} {xs : List (List Ticket)} {i : Nat} {bs : List Batch}

theorem each_pos (h : t.eachOk xs i bs) :
    ∀ i ∈ (rowsOf (commands bs)).map rowRank, 0 < t.length i := by
  induction bs generalizing i with
  | nil => simp [rowsOf,commands]
  | cons b bs ih =>
    rw [eachOk] at h
    obtain ⟨hb,ht⟩ := h
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hb
    rw [indices_cons]
    intro j hj
    exact (List.mem_append.mp hj).elim (march_pos (process_flat hq) j) (ih ht j)

theorem each_valid {board : Shape} {items : List Shape} {fixed : List Site}
    (hp : Arrangement board items (remainderQ xs i ++ fixed))
    (h : t.eachOk xs i bs) :
    Arrangement board (items ++ ((rowsOf (commands bs)).map rowRank).flatMap t.tiles)
      (t.output xs i bs ++ fixed) := by
  induction bs generalizing i items fixed with
  | nil => simpa [commands,rowsOf,output] using hp
  | cons b bs ih =>
    rw [eachOk] at h
    obtain ⟨hb,ht⟩ := h
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hb
    rw [sectionQ_spec xs i b.count,List.append_assoc] at hp
    have hy := march_with hp (process_flat hq)
    have hz := hy.perm_free (List.perm_append_comm_assoc _ _ _)
    have hx := ih hz ht
    rw [indices_cons,List.flatMap_append,← List.append_assoc,output,hq]
    simp only [Option.getD_some,List.append_assoc]
    rw [List.append_assoc] at hx
    exact hx.perm_free (List.perm_append_comm_assoc _ _ _)

theorem combined {p : Site × List Window} {gs : List Nat} {n : Nat}
    (hp : Arrangement unitBoard (run 1 71494) (p.1::(pending p.2).map fromSeed))
    (hb : t.boardsOk p gs = true) (hc : t.eachOk (t.origins p gs) 0 bs)
    (ha : t.read 0 = 71495) (hk : ranksOk gs (commands bs) n = true) :
    Arrangement unitBoard ((padsOf gs).flatMap t.residue ++ run 1 (t.read n-1))
      (t.output (t.origins p gs) 0 bs ++ [(recover p.1 (t.stages gs)).1]) := by
  simp only [boardsOk,Bool.and_eq_true] at hb
  obtain ⟨hg,hl⟩ := hb
  obtain ⟨⟨last,gaps⟩,hy⟩ := Option.isSome_iff_exists.mp hl
  have hq := lay_valid hp hy
  have hh : Arrangement unitBoard (run 1 71494 ++ (t.stages gs).flatMap Shot.items)
      (remainderQ (t.origins p gs) 0 ++ [(recover p.1 (t.stages gs)).1]) := by
    simp only [remainderQ,origins,recover_spec hy,List.drop_zero,baskets_spec]
    change Arrangement _ _ ([last] ++ _) at hq
    exact hq.perm_free List.perm_append_comm
  exact (each_valid hh hc).perm (fuse ha hk hg (each_pos hc))

theorem assembled_seed {gs : List Nat} {n stop : Nat}
    (hb : t.boardsOk (source grids rows) gs = true)
    (hc : t.eachOk (t.origins (source grids rows) gs) 0 bs)
    (ha : t.read 0 = 71495) (hz : t.read n = stop+1)
    (hk : ranksOk gs (commands bs) n = true) :
    Arrangement unitBoard ((padsOf gs).flatMap t.residue ++ run 1 stop)
      (t.output (t.origins (source grids rows) gs) 0 bs ++
        [(recover (source grids rows).1 (t.stages gs)).1]) := by
  have hx := combined (p:=source grids rows) source_correct hb hc ha hk
  rw [hz,Nat.add_sub_cancel] at hx
  exact hx

end Atlas
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

/-- The vertices below n are the chronological intervals. n ends the walk. -/
def Walk (next : Nat → Nat) (n i : Nat) : List Nat → Nat → Prop
  | [], exit => i = exit
  | a::as, exit => i = a ∧ i < n ∧ Walk next n (next i) as exit

namespace Walk

variable {next : Nat → Nat} {n i j k : Nat} {xs ys : List Nat}

theorem join (h : Walk next n i xs j) (g : Walk next n j ys k) :
    Walk next n i (xs ++ ys) k := by
  induction xs generalizing i with
  | nil =>
    rw [Walk] at h
    rw [h,List.nil_append]
    exact g
  | cons a xs ih =>
    rw [Walk] at h
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem unique (h : Walk next n i xs n) (g : Walk next n i ys n) : xs = ys := by
  induction xs generalizing i ys with
  | nil =>
    rw [Walk] at h
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [Walk] at g
      exact False.elim (g.2.1.ne h)
  | cons a xs ih =>
    rw [Walk] at h
    cases ys with
    | nil =>
      rw [Walk] at g
      exact False.elim (h.2.1.ne g)
    | cons b ys =>
      rw [Walk] at g
      exact congrArg₂ List.cons (h.1.symm.trans g.1) (ih h.2.2 g.2.2)

theorem suffix (h : Walk next n i xs n) (hj : j ∈ xs) :
    ∃ tail, tail.length ≤ xs.length ∧ Walk next n j tail n := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hj with hja|hjs
    · obtain rfl := hja
      have hi := (show i = j ∧ _ from h).1
      exact ⟨_,le_rfl,hi ▸ h⟩
    · rw [Walk] at h
      obtain ⟨tail,ht,hh⟩ := ih h.2.2 hjs
      exact ⟨tail,ht.trans (Nat.le_succ _),hh⟩

theorem no_repeat (h : Walk next n i xs n) : xs.Nodup := by
  induction xs generalizing i with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have hc := h
    rw [Walk] at hc
    obtain ⟨rfl,_,ht⟩ := hc
    refine List.nodup_cons.mpr ⟨?_,ih ht⟩
    intro hi
    obtain ⟨tail,hl,hh⟩ := suffix ht hi
    have he := unique h hh
    rw [← he,List.length_cons] at hl
    omega

theorem subset (h : Walk next n i xs k) : xs ⊆ List.range n := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    rw [Walk] at h
    obtain ⟨rfl,hi,ht⟩ := h
    exact List.cons_subset.mpr ⟨List.mem_range.mpr hi,ih ht⟩

theorem covers (h : Walk next n i xs n) (hl : xs.length = n) : xs.Perm (List.range n) :=
  (List.subperm_of_subset h.no_repeat h.subset).perm_of_length_le (by simp [hl])

end Walk

structure Entry where
  label : Nat
  next : Nat
  skip : Nat

inductive Tape where
  | block (first anchor bits width word : Nat)
  | branch (pivot : Nat) (left right : Tape)

namespace Tape

def entry (i : Nat) : Tape → Entry
  | .block first anchor bits width word =>
    let field := word >>> ((i-first)*(bits+20+width))
    ⟨anchor+field % (1 <<< bits),(field >>> bits) % 1048576,
      (field >>> (bits+20)) % (1 <<< width)⟩
  | .branch k l r => if i < k then entry i l else entry i r

def label (t : Tape) (i : Nat) := (t.entry i).label

def next (t : Tape) (i : Nat) := (t.entry i).next

def length (t : Tape) (i : Nat) := t.label (i+1)-t.label i

def path (t : Tape) (i : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => i::path t (t.next i) m

theorem path_length (t : Tape) (i m : Nat) : (t.path i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [path,List.length_cons,ih]

end Tape

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

structure Leg where
  width : Nat
  count : Nat
  stop : Nat

namespace Tape

def pulse (t : Tape) (n i : Nat) (q : Queue) : Nat → Option (Nat × Queue)
  | 0 => some (i,q)
  | k+1 =>
    if i < n then
      match step q (t.label i) (t.length i) (t.entry i).skip with
      | none => none
      | some v => pulse t n (t.next i) v k
    else none

def legOK (t : Tape) (n : Nat) (roots : List (List Ticket)) (b i : Nat) (seg : Leg) : Bool :=
  match t.pulse n i (sectionQ roots b seg.width) seg.count with
  | none => false
  | some (j,_) => j == seg.stop

def finished (t : Tape) (n : Nat) (roots : List (List Ticket)) (b i : Nat) : List Leg → Prop
  | [] => i = n
  | s::ls => t.legOK n roots b i s = true ∧ finished t n roots (b+s.width) s.stop ls

def itinerary (t : Tape) (i : Nat) : List Leg → List Nat
  | [] => []
  | s::ls => t.path i s.count ++ itinerary t s.stop ls

def leftovers (t : Tape) (n : Nat) (roots : List (List Ticket)) (b i : Nat) :
    List Leg → List Site
  | [] => remainderQ roots b
  | s::ls =>
    let q := (t.pulse n i (sectionQ roots b s.width) s.count).getD (0,⟨[],[]⟩)
    q.2.sites ++ leftovers t n roots (b+s.width) s.stop ls

noncomputable def pieces (t : Tape) (i : Nat) := run (t.label i) (t.length i)

variable {t : Tape} {n i j count b : Nat} {q q' : Queue} {roots : List (List Ticket)}
  {s : Leg} {ls : List Leg}

theorem leg_true (h : t.legOK n roots b i s = true) :
    ∃ out, t.pulse n i (sectionQ roots b s.width) s.count = some (s.stop,out) := by
  rw [legOK] at h
  split at h
  · contradiction
  · rename_i j v he
    obtain rfl := eq_of_beq h
    exact ⟨v,he⟩

theorem pulse_walk (h : t.pulse n i q count = some (j,q')) :
    Walk t.next n i (t.path i count) j ∧ ∀ v ∈ t.path i count, 0 < t.length v := by
  induction count generalizing i q with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl,by simp [path]⟩
  | succ m ih =>
    rw [pulse] at h
    split at h
    · rename_i hi
      split at h
      · contradiction
      · rename_i v hv
        obtain ⟨hw,hp⟩ := ih h
        rw [path]
        refine ⟨⟨rfl,hi,hw⟩,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact step_positive hv
        · exact hp k hk
    · contradiction

theorem pulse_valid {d : Shape} {items : List Shape} {rest : List Site}
    (hp : Arrangement d items (q.sites ++ rest)) (h : t.pulse n i q count = some (j,q')) :
    Arrangement d (items ++ (t.path i count).flatMap t.pieces) (q'.sites ++ rest) := by
  induction count generalizing i q items with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa [path] using hp
  | succ m ih =>
    rw [pulse] at h
    split at h
    · split at h
      · contradiction
      · rename_i v hv
        rw [path,List.flatMap_cons,← List.append_assoc]
        exact ih (advance_with hp hv) h
    · contradiction

theorem finished_walk (h : t.finished n roots b i ls) :
    Walk t.next n i (t.itinerary i ls) n ∧
      ∀ v ∈ t.itinerary i ls, 0 < t.length v := by
  induction ls generalizing b i with
  | nil => exact ⟨h,by simp [itinerary]⟩
  | cons s ls ih =>
    rw [finished] at h
    obtain ⟨q,hq⟩ := leg_true h.1
    obtain ⟨ha,hb⟩ := pulse_walk hq
    obtain ⟨hc,hd⟩ := ih h.2
    rw [itinerary]
    exact ⟨ha.join hc,fun v hv => (List.mem_append.mp hv).elim (hb v) (hd v)⟩

theorem finished_valid {d : Shape} {items : List Shape} {rest : List Site}
    (hp : Arrangement d items (remainderQ roots b ++ rest)) (h : t.finished n roots b i ls) :
    Arrangement d (items ++ (t.itinerary i ls).flatMap t.pieces)
      (t.leftovers n roots b i ls ++ rest) := by
  induction ls generalizing b i items rest with
  | nil => simpa [itinerary,leftovers] using hp
  | cons s ls ih =>
    rw [finished] at h
    obtain ⟨q,hq⟩ := leg_true h.1
    rw [sectionQ_spec roots b s.width,List.append_assoc] at hp
    have hy := pulse_valid hp hq
    have hz := hy.perm_free (List.perm_append_comm_assoc _ _ _)
    have hx := ih hz h.2
    rw [itinerary,List.flatMap_append,leftovers,hq]
    rw [List.append_assoc] at hx
    simp only [Option.getD_some,List.append_assoc]
    exact hx.perm_free (List.perm_append_comm_assoc _ _ _)

theorem itinerary_length (t : Tape) (i : Nat) (ls : List Leg) :
    (t.itinerary i ls).length = (ls.map Leg.count).sum := by
  induction ls generalizing i with
  | nil => rfl
  | cons s ls ih =>
    rw [itinerary,List.length_append,path_length,ih,List.map_cons,List.sum_cons]

end Tape
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge.Tape

def padsOf (ws : List Nat) := ws.flatMap (unpack 68 64)

def gridAt (t : Tape) (v : Nat) : Shot :=
  let i := padRank v
  ⟨t.label i,t.length i / 6,6,(v % (1 <<< 48)) <<< 24⟩

def padFits (t : Tape) (v : Nat) : Bool :=
  decide (0 < t.length (padRank v) ∧ t.length (padRank v) % 6 = 0)

def placements (t : Tape) (gs : List Nat) := (padsOf gs).map t.gridAt

def padPath (t : Tape) (n i j : Nat) : List Nat → Bool
  | [] => i == j
  | k::ks => i == k && decide (i < n) && padPath t n (t.next i) j ks

def ready (t : Tape) (p : Site × List Window) (gs : List Nat) (n first i : Nat) : Bool :=
  (padsOf gs).all t.padFits && t.padPath n first i ((padsOf gs).map padRank) &&
    (lay p.1 (t.placements gs)).isSome

def origins (t : Tape) (p : Site × List Window) (gs : List Nat) :=
  baskets p.2 (recover p.1 (t.placements gs)).2

def last (t : Tape) (p : Site × List Window) (gs : List Nat) :=
  (recover p.1 (t.placements gs)).1

theorem pad_walk {t : Tape} {n i j : Nat} {ks : List Nat} (h : t.padPath n i j ks = true) :
    Walk t.next n i ks j := by
  induction ks generalizing i with
  | nil => exact eq_of_beq h
  | cons k ks ih =>
    simp only [padPath,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih h.2⟩

theorem chain {t : Tape} {n : Nat} (h : ∀ i < n, 0 < t.length i) :
    t.label 0 ≤ t.label n ∧
    (List.range n).flatMap t.pieces = run (t.label 0) (t.label n-t.label 0) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨h₀,hw⟩ := ih fun i hi => h i (by omega)
    have h₁ := h n (Nat.lt_succ_self _)
    rw [length] at h₁
    refine ⟨by omega,?_⟩
    rw [List.range_succ,List.flatMap_append,hw,List.flatMap_singleton,pieces]
    rw [run,run,run,← List.map_append]
    have he := List.range'_append_1 (s:=t.label 0) (m:=t.label n-t.label 0) (n:=t.length n)
    rw [Nat.add_sub_of_le h₀,show t.label n-t.label 0+t.length n=t.label (n+1)-t.label 0 by
      rw [length]
      omega] at he
    exact congrArg (List.map Shape.tile) he

theorem coverage {t : Tape} {n : Nat} {ks : List Nat} (hp : ks.Perm (List.range n))
    (h : ∀ i ∈ ks, 0 < t.length i) :
    t.label 0 ≤ t.label n ∧ (ks.flatMap t.pieces).Perm (run (t.label 0) (t.label n-t.label 0)) := by
  have hc := chain (t:=t) (n:=n) fun i hi =>
    h i (hp.mem_iff.mpr (List.mem_range.mpr hi))
  rw [← hc.2]
  exact ⟨hc.1,hp.flatMap_right _⟩

noncomputable section
def residue (t : Tape) (w : Nat) :=
  fibers (t.gridAt w).first (t.gridAt w).depth (t.gridAt w).count

variable {t : Tape}

theorem split_gridAt {w : Nat} (h : t.padFits w = true) :
    (t.gridAt w).items = t.pieces (padRank w) ++ t.residue w := by
  simp only [padFits,decide_eq_true_eq] at h
  have he : 6*(t.length (padRank w)/6) = t.length (padRank w) :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
  simp only [residue,gridAt,Shot.items,pieces,he]

theorem extract_pads {vs : List Nat} (h : vs.all t.padFits = true) :
    ((vs.map t.gridAt).flatMap Shot.items).Perm
      (vs.flatMap t.residue ++ (vs.map padRank).flatMap t.pieces) := by
  induction vs with
  | nil => exact List.Perm.refl _
  | cons w vs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hw,hv⟩ := h
    simp only [List.map_cons,List.flatMap_cons,split_gridAt hw,List.append_assoc]
    have hx := (ih hv).append_left (t.pieces (padRank w) ++ t.residue w)
    simp only [List.append_assoc] at hx
    refine hx.trans ?_
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc
      (t.pieces (padRank w)) (t.residue w ++ vs.flatMap t.residue) ((vs.map padRank).flatMap t.pieces))

theorem fuse_walk {gs : List Nat} {ks : List Nat} {n first : Nat}
    (ha : t.label 0 = 71495)
    (hp : Walk t.next n first ((padsOf gs).map padRank ++ ks) n)
    (hl : (padsOf gs).length + ks.length = n)
    (hg : (padsOf gs).all t.padFits = true)
    (hr : ∀ i ∈ ks, 0 < t.length i) :
    ((run 1 71494 ++ (t.placements gs).flatMap Shot.items) ++ ks.flatMap t.pieces).Perm
      ((padsOf gs).flatMap t.residue ++ run 1 (t.label n-1)) := by
  have hn : ∀ i ∈ ((padsOf gs).map padRank ++ ks), 0 < t.length i := by
    intro i hi
    rcases List.mem_append.mp hi with hj|hj
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
      have hx := List.all_eq_true.mp hg w hw
      simp only [padFits,decide_eq_true_eq] at hx
      exact hx.1
    · exact hr _ hj
  obtain ⟨hmin,he⟩ := coverage (hp.covers (by rwa [List.length_append,List.length_map])) hn
  rw [ha] at hmin
  rw [ha,List.flatMap_append] at he
  have he' : run 1 71494 ++ run 71495 (t.label n-71495) = run 1 (t.label n-1) := by
    unfold run
    rw [← List.map_append]
    have hx := List.range'_append_1 (s:=1) (m:=71494) (n:=t.label n-71495)
    rw [show 71494+(t.label n-71495)=t.label n-1 by omega] at hx
    exact congrArg (List.map Shape.tile) hx
  rw [← he']
  have hx := ((extract_pads hg).append_left (run 1 71494)).append_right (ks.flatMap t.pieces)
  simp only [List.append_assoc] at hx
  simp only [placements,List.append_assoc]
  exact hx.trans ((List.perm_append_comm_assoc _ _ _).trans
    ((he.append_left _).append_left _))

end
end ReciprocalSeed.Bridge.Tape
end

section
namespace ReciprocalSeed.Bridge.Tape

def count (gs : List Nat) (legs : List Leg) := (padsOf gs).length + (legs.map Leg.count).sum

def released (t : Tape) (p : Site × List Window) (gs : List Nat) (n i : Nat)
    (legs : List Leg) :=
  t.leftovers n (t.origins p gs) 0 i legs ++ [t.last p gs]

variable {p : Site × List Window} {t : Tape} {gs : List Nat} {legs : List Leg}
    {n start i stop : Nat}

theorem join {rest : List Site}
    (hp : Arrangement unitBoard (run 1 71494) (p.1::((pending p.2).map fromSeed ++ rest)))
    (hb : t.ready p gs n start i = true)
    (hc : t.finished n (t.origins p gs) 0 i legs)
    (ha : t.label 0 = 71495) (hz : t.label n = stop+1) (hk : count gs legs = n) :
    Arrangement unitBoard ((padsOf gs).flatMap t.residue ++ run 1 stop)
      (t.released p gs n i legs ++ rest) := by
  simp only [ready,Bool.and_eq_true] at hb
  obtain ⟨⟨hg,hw⟩,hl⟩ := hb
  obtain ⟨⟨u,gaps⟩,hy⟩ := Option.isSome_iff_exists.mp hl
  have hq := lay_valid hp hy
  have hh : Arrangement unitBoard (run 1 71494 ++ (t.placements gs).flatMap Shot.items)
      (remainderQ (t.origins p gs) 0 ++ ([t.last p gs] ++ rest)) := by
    simp only [remainderQ,origins,last,recover_spec hy,List.drop_zero,baskets_spec]
    have he := hq.perm_free (rotate_seed _ _ _ _)
    rw [List.append_assoc _ [u] rest] at he
    exact he
  obtain ⟨hw',hr⟩ := finished_walk hc
  have hlen : (padsOf gs).length + (t.itinerary i legs).length = n := by
    rw [itinerary_length]
    exact hk
  have hperm := fuse_walk ha ((pad_walk hw).join hw') hlen hg hr
  rw [hz,Nat.add_sub_cancel] at hperm
  rw [released,List.append_assoc]
  exact (finished_valid hh hc).perm hperm

theorem full
    (hb : t.ready (source grids rows) gs n start i = true)
    (hc : t.finished n (t.origins (source grids rows) gs) 0 i legs)
    (ha : t.label 0 = 71495) (hz : t.label n = stop+1) (hk : count gs legs = n) :
    Arrangement unitBoard ((padsOf gs).flatMap t.residue ++ run 1 stop)
      (t.released (source grids rows) gs n i legs) := by
  have hp : Arrangement unitBoard (run 1 71494)
      ((source grids rows).1 :: ((pending (source grids rows).2).map fromSeed ++ [])) := by
    rw [List.append_nil]
    exact source_correct
  have hf := join hp hb hc ha hz hk
  rwa [List.append_nil] at hf

theorem to_pack {aux : List Shape} {extra : List Site}
    (h : Arrangement unitBoard (aux ++ run 1 stop) extra) :
    ∃ ds, Pack unitBoard (run 1 stop ++ ds) ∧ mass ds = 1/(1+(stop:ℝ)) := by
  obtain ⟨ds,_,hp,hm⟩ := h
  refine ⟨aux ++ ds,hp.perm (exchange _ _ _),?_⟩
  have hh := (mass_perm (exchange aux (run 1 stop) ds)).symm.trans hm
  rw [mass_append,run,mass_span (by decide)] at hh
  norm_num [unitBoard,Shape.area] at hh
  rw [one_div]
  linarith only [hh]

theorem sparse {ids : List Nat}
    (hb : t.ready (selected (source grids rows) ids) gs n start i = true)
    (hc : t.finished n (t.origins (selected (source grids rows) ids) gs) 0 i legs)
    (ha : t.label 0 = 71495) (hz : t.label n = stop+1) (hk : count gs legs = n) :
    ∃ ds, Pack unitBoard (run 1 stop ++ ds) ∧ mass ds = 1/(1+(stop:ℝ)) := by
  obtain ⟨rest,hr⟩ := selected_fit _ ids source_correct
  exact to_pack (join hr hb hc ha hz hk)

end ReciprocalSeed.Bridge.Tape
end

section
namespace ReciprocalSeed.Bridge

noncomputable section

def cover (a r : Nat) (Y : ℝ) (i : Nat) : Shape :=
  ⟨(Shape.tile (a+i*r+r-1)).w,Y-stack a r i⟩

def roofline (a c r : Nat) (Y : ℝ) := (List.range c).map (cover a r Y)

def Aligned : Ticket → List Shape → Prop
  | .box u, ds => ∃ d, ds = [d] ∧ u.valid d
  | .panel a c r H, ds => ∃ Y, H.holds Y ∧ ds = roofline a c r Y ∧
      ∀ i < c, (cap (a+i*r) r H).valid (cover a r Y i)

def Displays (ts : List Ticket) (ds : List Shape) : Prop :=
  ∃ groups, List.Forall₂ Aligned ts groups ∧ groups.flatten = ds

def Exhibit (board : Shape) (items : List Shape) (ts : List Ticket) : Prop :=
  ∃ ds, Displays ts ds ∧ Pack board (items ++ ds) ∧ mass (items ++ ds) = board.area

namespace Displays

theorem nil : Displays [] [] := ⟨[],.nil,rfl⟩

variable {ts us : List Ticket} {xs ys : List Shape} {t : Ticket}

theorem cons (h : Aligned t xs) (hs : Displays ts ys) :
    Displays (t::ts) (xs++ys) := by
  obtain ⟨gs,hg,rfl⟩ := hs
  exact ⟨xs::gs,.cons h hg,rfl⟩

theorem extract (h : Displays (t::ts) xs) :
    ∃ bs ds, Aligned t bs ∧ Displays ts ds ∧ xs = bs ++ ds := by
  obtain ⟨gs,hg,rfl⟩ := h
  obtain ⟨bs,rs,hb,hr,rfl⟩ := List.forall₂_cons_left_iff.mp hg
  exact ⟨bs,rs.flatten,hb,⟨rs,hr,rfl⟩,rfl⟩

theorem append (h : Displays ts xs) (hu : Displays us ys) :
    Displays (ts++us) (xs++ys) := by
  obtain ⟨gs,hg,rfl⟩ := h
  obtain ⟨fs,hf,rfl⟩ := hu
  exact ⟨gs++fs,List.rel_append hg hf,List.flatten_append⟩

theorem perm (h : Displays ts xs) (e : ts.Perm us) :
    ∃ ys, Displays us ys ∧ ys.Perm xs := by
  obtain ⟨gs,hg,rfl⟩ := h
  obtain ⟨fs,hf,hp⟩ := List.perm_comp_forall₂ e.symm hg
  exact ⟨fs.flatten,⟨fs,hf,rfl⟩,hp.flatten⟩

theorem boxes {vs : List Site} (h : List.Forall₂ Site.valid vs xs) :
    Displays (vs.map Ticket.box) xs := by
  induction h with
  | nil => exact nil
  | @cons v d vs ds h hs ih =>
    exact cons (xs:=[d]) (t:=.box v) ⟨d,rfl,h⟩ ih

end Displays

namespace Exhibit

variable {d : Shape} {xs ys : List Shape} {free more : List Ticket}

theorem boxes {vs : List Site} (h : Arrangement d xs vs) :
    Exhibit d xs (vs.map Ticket.box) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  exact ⟨ds,.boxes hd,hp,hm⟩

theorem perm (h : Exhibit d xs free) (he : xs.Perm ys) : Exhibit d ys free := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  exact ⟨ds,hd,hp.perm (he.append_right _),(mass_perm (he.append_right _)).symm.trans hm⟩

theorem perm_free (h : Exhibit d xs free) (he : free.Perm more) : Exhibit d xs more := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨es,hr,ep⟩ := hd.perm he
  exact ⟨es,hr,hp.perm (ep.symm.append_left _),(mass_perm (ep.append_left _)).trans hm⟩

theorem turn (h : Exhibit d xs free) : Exhibit d.flip xs free := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  exact ⟨ds,hd,hp.turn,hm.trans (mul_comm _ _)⟩

theorem put {u : Site} (h : Exhibit d xs (.box u::free))
    (p : ∀ b, u.bounds b → Exhibit b ys more) :
    Exhibit d (xs ++ ys) (more ++ free) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨bs,ds',he,hd',rfl⟩ := hd.extract
  obtain ⟨b,rfl,hu⟩ := he
  have hd : Exhibit b ys more := by
    rcases hu with hu|hu
    · exact p _ hu
    · exact (p _ hu).turn
  obtain ⟨cs,hc,hcp,hcm⟩ := hd
  refine ⟨cs ++ ds',hc.append hd',?_,?_⟩
  · rw [List.singleton_append] at hp
    simpa only [List.append_assoc] using hp.replace_at hcp
  · rw [List.singleton_append,mass_append,mass_cons] at hm
    rw [mass_append] at hcm
    rw [mass_append,mass_append,mass_append]
    linarith only [hm,hcm]

theorem face {u : Site} (h : Exhibit d xs (.box u::free)) :
    Exhibit d xs (.box u.wide::free) := by
  obtain ⟨ds,hd,hp,hm⟩ := h
  obtain ⟨bs,ds',he,hd',rfl⟩ := hd.extract
  obtain ⟨b,rfl,hu⟩ := he
  exact ⟨[b]++ds',.cons (xs:=[b]) (t:=.box u.wide) ⟨b,rfl,hu.wide⟩ hd',hp,hm⟩

end Exhibit
end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

def thin (a c r : Nat) (H : Interval) : List Ticket :=
  if c = 0 then [] else [.panel a c r H]

def Queue.tickets (q : Queue) := q.todo ++ q.closed

noncomputable section

theorem cover_add (a r : Nat) (Y : ℝ) (i j : Nat) :
    cover a r Y (i+j) = cover (a+i*r) r Y j := by
  simp only [cover,stack,Nat.add_mul,Nat.add_assoc]

theorem roofline_add (a r : Nat) (Y : ℝ) (m n : Nat) :
    roofline a (m+n) r Y = roofline a m r Y ++ roofline (a+m*r) n r Y := by
  simp only [roofline,List.range_add,List.map_append,List.map_map,Function.comp_def,cover_add]

theorem roofline_split {a c i r : Nat} (Y : ℝ) (hi : i < c) :
    roofline a c r Y = roofline a i r Y ++
      cover a r Y i :: roofline (a+i*r+r) (c-(i+1)) r Y := by
  calc
    _ = roofline a (i+(1+(c-(i+1)))) r Y := by rw [show i+(1+(c-(i+1)))=c by omega]
    _ = _ := by
      rw [roofline_add,roofline_add]
      simp only [roofline,List.range_one,List.map_cons,List.map_nil,Nat.one_mul,List.singleton_append]
      rw [show cover a r Y i = cover (a+i*r) r Y 0 by
        simpa only [Nat.add_zero] using cover_add a r Y i 0]

theorem Displays.thin {a c r : Nat} {H : Interval} {Y : ℝ}
    (hy : H.holds Y)
    (hs : ∀ i < c, (cap (a+i*r) r H).valid (cover a r Y i)) :
    Displays (Bridge.thin a c r H) (roofline a c r Y) := by
  rw [Bridge.thin]
  split
  · rename_i h
    simp only [h,roofline,List.range_zero,List.map_nil]
    exact Displays.nil
  · have hx : Aligned (.panel a c r H) (roofline a c r Y) := ⟨Y,hy,rfl,hs⟩
    simpa only [List.append_nil] using Displays.cons hx Displays.nil

theorem Aligned.split {a c r i : Nat} {H : Interval} {ds : List Shape}
    (h : Aligned (.panel a c r H) ds) (hi : i < c) :
    Displays (thin a i r H ++ Ticket.box (cap (a+i*r) r H) ::
      thin (a+i*r+r) (c-(i+1)) r H) ds := by
  obtain ⟨Y,hy,rfl,hs⟩ := h
  rw [roofline_split Y hi]
  refine Displays.append (.thin hy (fun j hj => hs j (by omega)))
    (Displays.cons (xs:=[cover a r Y i]) (t:=.box (cap (a+i*r) r H)) ⟨_,rfl,hs i hi⟩ ?_)
  apply Displays.thin hy
  intro j hj
  have hw := hs (i+1+j) (by omega)
  rw [cover_add,show a+(i+1)*r = a+i*r+r by
    rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]] at hw
  rw [Nat.add_mul,← Nat.add_assoc a,show a+(i+1)*r = a+i*r+r by
    rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]] at hw
  exact hw

theorem Exhibit.split {d : Shape} {xs : List Shape} {a c r i : Nat} {H : Interval}
    {todo closed rest : List Ticket}
    (p : Exhibit d xs ((.panel a c r H::todo)++closed++rest)) (hi : i < c) :
    Exhibit d xs (((Ticket.box (cap (a+i*r) r H) ::
      (thin (a+i*r+r) (c-(i+1)) r H ++ todo)) ++ (thin a i r H ++ closed)) ++ rest) := by
  simp only [List.cons_append,List.append_assoc] at p
  obtain ⟨ds,hd,hp,hm⟩ := p
  obtain ⟨bs,ds',he,hd',rfl⟩ := hd.extract
  have pf := (he.split hi).append hd'
  have hw : Exhibit d xs _ := ⟨_,pf,hp,hm⟩
  refine hw.perm_free ?_
  simpa only [List.cons_append,List.append_assoc] using
    List.perm_append_comm_assoc (thin a i r H)
      (Ticket.box (cap (a+i*r) r H) :: (thin (a+i*r+r) (c-(i+1)) r H ++ todo))
      (closed++rest)

theorem Exhibit.defer {d : Shape} {xs : List Shape} {t : Ticket}
    {todo closed rest : List Ticket}
    (p : Exhibit d xs ((t::todo)++closed++rest)) :
    Exhibit d xs (todo++(t::closed)++rest) := by
  refine p.perm_free ?_
  simpa only [List.nil_append,List.cons_append,List.append_assoc] using
    List.perm_append_comm_assoc [t] todo (closed++rest)

theorem draw_aligned {d : Shape} {xs : List Shape} {i : Nat} {u : Site} {q : Queue}
    {todo closed rest : List Ticket}
    (p : Exhibit d xs (todo++closed++rest)) (h : draw i closed todo = some (u,q)) :
    Exhibit d xs (.box u::(q.tickets ++ rest)) := by
  induction todo generalizing closed i with
  | nil => simp [draw] at h
  | cons t ts ih =>
    cases t with
    | box v =>
      rw [draw] at h
      split at h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact p
      · exact ih p.defer h
    | panel a c r H =>
      rw [draw] at h
      split at h
      · rename_i hs
        dsimp only at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hback : (if i=0 then closed else .panel a i r H :: closed) =
            thin a i r H ++ closed := by
          by_cases he : i=0 <;> simp [he,thin]
        have htodo : (if i+1 < c then .panel (a+i*r+r) (c-(i+1)) r H :: ts else ts) =
            thin (a+i*r+r) (c-(i+1)) r H ++ ts := by
          by_cases he : i+1<c
          · simp [he,thin,show c-(i+1)≠0 by omega]
          · simp [he,thin,show c-(i+1)=0 by omega]
        simp only [Queue.tickets,hback,htodo]
        exact p.split hs
      · exact ih p.defer h

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge
noncomputable section

theorem aligned_row {u : Site} {d : Shape} {a c : Nat}
    (hu : u.bounds d) (ha : 0 < a) (hc : 0 < c)
    (hh : (enclose 1 (a+1)).hi < u.h.lo) (hw : (harmonic a c 1).hi < u.w.lo) :
    Exhibit d (run a c) [.panel a c 1 u.h,.box ⟨u.w.decrease (harmonic a c 1),u.h⟩] := by
  have hwidth := scaled_bound (interval_long ha hc).2 hw hu.1.1
  have hheight := scaled_bound (interval_h a).2 hh hu.2.1
  have ht (n : Nat) (hn : a ≤ n) : (Shape.tile n).h ≤ d.h :=
    (tile_h_anti hn).trans hheight
  have inside (v : Shape) (hv : v ∈ run a c) : 0 ≤ v.w ∧ 0 ≤ v.h ∧ v.h ≤ d.h := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
    have han := (List.mem_range'_1.mp hn).1
    exact ⟨below_zero (interval_w (ha.trans_le han)).1,below_zero (interval_h n).1,ht n han⟩
  refine ⟨(run a c).map (over d.h) ++ [⟨d.w-long (run a c),d.h⟩],?_,?_,row_mass _ _⟩
  · have he : run a c = (List.range c).map (fun i => Shape.tile (a+i)) :=
      Span.tile_map ⟨a,c⟩
    have hf (i : Nat) : cover a 1 d.h i = over d.h (Shape.tile (a+i)) := by
      simp only [cover,stack,Finset.sum_range_one,Nat.mul_one,Nat.add_zero,Nat.add_sub_cancel,over]
    have ha' : Aligned (.panel a c 1 u.h) ((run a c).map (over d.h)) := by
      refine ⟨d.h,hu.2,?_,?_⟩
      · rw [he,List.map_map,roofline]
        exact List.map_congr_left fun i _ => (hf i).symm
      · intro i _
        left
        rw [hf]
        simp only [Nat.mul_one,cap,Nat.add_sub_cancel,harmonic,ite_true]
        exact ⟨interval_w (Nat.add_pos_left ha i),hu.2.sub_le (interval_h _) (ht _ (Nat.le_add_right _ _))⟩
    refine Displays.cons ha' ?_
    exact Displays.cons (xs:=[⟨d.w-long (run a c),d.h⟩]) (t:=.box ⟨u.w.decrease (harmonic a c 1),u.h⟩)
      ⟨_,rfl,Or.inl ⟨hu.1.decrease (interval_long ha hc) hw,hu.2⟩⟩ Displays.nil
  · rw [← List.append_assoc]
    exact pack_row d _ inside hwidth (below_zero hu.2.1)

theorem advance_aligned {board : Shape} {xs : List Shape} {q q' : Queue} {a c skip : Nat}
    {rest : List Ticket}
    (hp : Exhibit board xs (q.tickets ++ rest)) (h : step q a c skip = some q') :
    Exhibit board (xs ++ run a c) (q'.tickets ++ rest) := by
  rw [step] at h
  split at h
  · contradiction
  · rename_i u t hd
    have hx := (draw_aligned hp hd).face
    simp only [cut] at h
    split at h
    · rename_i he
      obtain ⟨ha,hc,hh,hw⟩ := he
      obtain rfl := Option.some.inj h
      exact hx.put (fun _ hb => aligned_row hb ha hc hh hw)
    · contradiction

end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge
open Finset
noncomputable section

section
variable {a r c : Nat} {w δ : ℝ} {W D : Interval}
    (ha : 0 < a) (hw : strip a r c 0 ≤ w) (hδ : 0 ≤ δ)

theorem fringe_exact (hr : 0 < r) (hc : 0 < c) (hW : W.holds w) (hD : D.holds δ) :
    Displays (fringe a r c W D)
      ((List.range c).map (course ha hw hδ).lid ++ (List.range r).map (course ha hw hδ).rim) := by
  have h₁ : Aligned (.panel a c r ((harmonic (a+1) r 1).increase D))
      ((List.range c).map (course ha hw hδ).lid) := by
    refine ⟨stack a r 0 + δ,height_exact hr hD,?_,?_⟩
    · exact List.map_congr_left fun i _ => course_lid ha hw hδ hr i
    · intro i _
      simpa only [cover,course_lid ha hw hδ hr i] using valid_lid ha hw hδ hr hD i
  have h₂ : List.Forall₂ Site.valid ((List.range r).map (wall a r c W D))
      ((List.range r).map (course ha hw hδ).rim) :=
    for_range fun i _ => valid_wall ha hw hδ hc hW hD i
  have h₃ := Displays.cons h₁ (Displays.boxes h₂)
  simpa only [List.map_map,Function.comp_def,fringe] using h₃

include ha hw hδ in
theorem grid_exact (hr : 1 < r) (hc : 0 < c) (hW : W.holds w) (hD : D.holds δ) :
    Exhibit ⟨w,stack a r 0+δ⟩ (run a (r*c) ++ fibers a r c) (fringe a r c W D) := by
  let g := course ha hw hδ
  let ds := (List.range c).map g.lid ++ (List.range r).map g.rim
  have hp := g.raised_pack hr
  have hm := g.raised_mass hr hc
  have he : (g.actual ++ g.margin).Perm ((g.actual ++ g.interior) ++ ds) := by
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  have hrun : g.actual = run a (r*c) := course_run ha hw hδ
  have hseams : g.interior = fibers a r c := rfl
  rw [← hrun,← hseams]
  exact ⟨ds,fringe_exact ha hw hδ (by omega) hc hW hD,hp.perm he,(mass_perm he).symm.trans hm⟩


end

theorem shot_exact {s : Shot} {u : Site} {d : Shape}
    (h : s.guard u) (hu : u.bounds d) :
    Exhibit d s.items (.box (s.rest u) :: s.margins u) := by
  obtain ⟨ha,hc,hr,hx,hy⟩ := h
  have hw : strip s.first s.depth s.count 0 ≤ d.w :=
    scaled_bound (strip_holds ha hc 0).2 hx hu.1.1
  let δ := s.extra / (quantum:ℝ)
  let T := stack s.first s.depth 0 + δ
  have hd : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) quantum_pos.le
  have hT : s.height.holds T := height_exact (by omega) s.pad_exact
  have ht := scaled_bound hT.2 hy hu.2.1
  obtain ⟨ds,hf,hp,hm⟩ := grid_exact ha hw hd hr hc hu.1 s.pad_exact
  let b : Shape := ⟨d.w,d.h-T⟩
  have hb : (s.rest u).valid b :=
    Site.valid.narrow (Or.inl ⟨hu.1,hu.2.decrease hT hy⟩)
  have room := Pack.rows (below_zero hT.1) ht (below_zero hu.1.1)
  refine ⟨b::ds,Displays.cons (t:=.box (s.rest u)) (xs:=[b]) ⟨_,rfl,hb⟩ hf,?_,?_⟩
  · have hx := room.replace hp
    rw [List.append_assoc] at hx
    exact hx.perm (List.perm_append_comm.append_left _)
  · change mass (s.items ++ ds) = d.w*T at hm
    rw [mass_append] at hm
    rw [mass_append,mass_cons]
    change mass s.items + (d.w*(d.h-T)+mass ds) = d.w*d.h
    linarith only [hm]

theorem lay_exact {u last : Site} {board : Shape} {xs : List Shape}
    {free : List Ticket} {ss : List Shot} {ws : List Ticket}
    (hp : Exhibit board xs (.box u::free)) (h : lay u ss = some (last,ws)) :
    Exhibit board (xs ++ ss.flatMap Shot.items) (.box last::(free ++ ws)) := by
  induction ss generalizing u xs free ws with
  | nil =>
    simp only [lay,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa using hp
  | cons s ss ih =>
    rw [lay] at h
    split at h
    · rename_i hs
      have hk := hp.put (fun _ hb => shot_exact hs hb)
      rw [List.cons_append] at hk
      have hx := hk.perm_free (List.Perm.cons _ List.perm_append_comm)
      cases e : lay (s.rest u) ss with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨v,tail⟩ := pair
        simp only [e,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa only [List.flatMap_cons,List.append_assoc]
          using ih hx e
    · contradiction


end
end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge

def capPrefix (a r : Nat) (H : Interval) : Nat → Nat
  | 0 => 0
  | m+1 =>
    if 125000000*(cap (a+m*r) r H).h.lo < quantum then m+1 else capPrefix a r H m

theorem capPrefix_le (a c r : Nat) (H : Interval) : capPrefix a r H c ≤ c := by
  induction c with
  | zero => exact le_rfl
  | succ n ih =>
    rw [capPrefix]
    split <;> omega

def classify (a c r : Nat) (H : Interval) :=
  if a < (if r=1 then 600000 else 2400000) then 0 else capPrefix a r H c

theorem classify_le (a c r : Nat) (H : Interval) : classify a c r H ≤ c := by
  unfold classify
  have h := capPrefix_le a c r H
  split_ifs <;> omega

def segments (a c r : Nat) (H : Interval) (k : Nat) :=
  thin a k r H ++ (caps (a+k*r) (c-k) r H).map Ticket.box

def Ticket.resolved : Ticket → List Ticket
  | .box u => [.box u]
  | .panel a c r H => segments a c r H (classify a c r H)

theorem Aligned.segments {a c r : Nat} {H : Interval} {k : Nat} {ds : List Shape}
    (h : Aligned (.panel a c r H) ds) (hk : k ≤ c) :
    Displays (Bridge.segments a c r H k) ds := by
  obtain ⟨Y,hy,rfl,hs⟩ := h
  have hr : roofline a c r Y = roofline a k r Y ++ roofline (a+k*r) (c-k) r Y := by
    rw [← roofline_add,Nat.add_sub_of_le hk]
  rw [hr]
  refine Displays.append (.thin hy (fun i hi => hs i (hi.trans_le hk))) (.boxes ?_)
  apply for_range
  intro i hi
  have ht := hs (k+i) (by omega)
  rw [cover_add,Nat.add_mul,← Nat.add_assoc] at ht
  exact ht

theorem Aligned.resolved {t : Ticket} {ds : List Shape} (h : Aligned t ds) :
    Displays t.resolved ds := by
  cases t with
  | box u =>
    simpa only [Ticket.resolved,List.append_nil] using Displays.cons h Displays.nil
  | panel a c r H => exact h.segments (classify_le a c r H)

theorem Displays.resolved {ts : List Ticket} {ds : List Shape} (h : Displays ts ds) :
    Displays (ts.flatMap Ticket.resolved) ds := by
  induction ts generalizing ds with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨xs,ys,hx,hy,rfl⟩ := h.extract
    exact hx.resolved.append (ih hy)

end ReciprocalSeed.Bridge
end

section
namespace ReciprocalSeed.Bridge.Tape

theorem baskets_exact (ws : List Window) (gaps : List Ticket) :
    (baskets ws gaps).flatten = (pending ws).map (Ticket.box ∘ fromSeed) ++ gaps := by
  have hx : (gaps.map fun t => [t]).flatten = gaps := by induction gaps <;> simp_all
  have hw : (ws.map fun w => w.budgets.map (Ticket.box ∘ fromSeed)).flatten =
      (pending ws).map (Ticket.box ∘ fromSeed) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.map_cons,List.flatten_cons,ih,pending_cons,List.map_append]
  rw [baskets,List.flatten_append,hx,hw]

def unsorted (xs : List (List Ticket)) (start : Nat) := (xs.drop start).flatten

theorem section_exact (xs : List (List Ticket)) (start count : Nat) :
    unsorted xs start = (sectionQ xs start count).tickets ++ unsorted xs (start+count) := by
  have e := congrArg List.flatten (List.take_append_drop count (xs.drop start)).symm
  rw [List.flatten_append,List.drop_drop] at e
  simp only [sectionQ,Queue.tickets,unsorted,List.append_nil]
  exact e

def leftoverTickets (t : Tape) (n : Nat) (roots : List (List Ticket)) (b i : Nat) :
    List Leg → List Ticket
  | [] => unsorted roots b
  | s::ls =>
    let q := (t.pulse n i (sectionQ roots b s.width) s.count).getD (0,⟨[],[]⟩)
    q.2.tickets ++ leftoverTickets t n roots (b+s.width) s.stop ls

variable {t : Tape} {n i j count b : Nat} {q q' : Queue} {roots : List (List Ticket)}
  {s : Leg} {ls : List Leg}

theorem pulse_exact {d : Shape} {items : List Shape} {rest : List Ticket}
    (hp : Exhibit d items (q.tickets ++ rest)) (h : t.pulse n i q count = some (j,q')) :
    Exhibit d (items ++ (t.path i count).flatMap t.pieces) (q'.tickets ++ rest) := by
  induction count generalizing i q items with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa [path] using hp
  | succ m ih =>
    rw [pulse] at h
    split at h
    · split at h
      · contradiction
      · rename_i v hv
        rw [path,List.flatMap_cons,← List.append_assoc]
        exact ih (advance_aligned hp hv) h
    · contradiction

theorem finished_exact {d : Shape} {items : List Shape} {rest : List Ticket}
    (hp : Exhibit d items (unsorted roots b ++ rest)) (h : t.finished n roots b i ls) :
    Exhibit d (items ++ (t.itinerary i ls).flatMap t.pieces)
      (t.leftoverTickets n roots b i ls ++ rest) := by
  induction ls generalizing b i items rest with
  | nil => simpa [itinerary,leftoverTickets] using hp
  | cons s ls ih =>
    rw [finished] at h
    obtain ⟨q,hq⟩ := leg_true h.1
    rw [section_exact roots b s.width,List.append_assoc] at hp
    have hy := pulse_exact hp hq
    have hz := hy.perm_free (List.perm_append_comm_assoc _ _ _)
    have hx := ih hz h.2
    rw [itinerary,List.flatMap_append,leftoverTickets,hq]
    rw [List.append_assoc] at hx
    simp only [Option.getD_some,List.append_assoc]
    exact hx.perm_free (List.perm_append_comm_assoc _ _ _)


theorem rotate (z : Ticket) (as bs cs : List Ticket) :
    (z::((as ++ bs) ++ cs)).Perm (((as ++ cs) ++ [z]) ++ bs) := by
  have h := List.Perm.cons z (List.perm_append_comm (l₁:=bs) (l₂:=cs) |>.append_left as)
  rw [List.append_assoc as bs cs]
  apply h.trans
  rw [← List.append_assoc as cs bs]
  exact (List.perm_append_comm (l₁:=[z]) (l₂:=as ++ cs)).append_right _

def releasedExact (t : Tape) (p : Site × List Window) (gs : List Nat) (n i : Nat)
    (legs : List Leg) :=
  t.leftoverTickets n (t.origins p gs) 0 i legs ++ [.box (t.last p gs)]

variable {p : Site × List Window} {t : Tape} {gs : List Nat} {legs : List Leg}
    {n start i stop : Nat}

theorem joinExact {rest : List Site}
    (hp : Arrangement unitBoard (run 1 71494) (p.1::((pending p.2).map fromSeed ++ rest)))
    (hb : t.ready p gs n start i = true)
    (hc : t.finished n (t.origins p gs) 0 i legs)
    (ha : t.label 0 = 71495) (hz : t.label n = stop+1) (hk : Tape.count gs legs = n) :
    Exhibit unitBoard ((padsOf gs).flatMap t.residue ++ run 1 stop)
      (t.releasedExact p gs n i legs ++ rest.map Ticket.box) := by
  simp only [ready,Bool.and_eq_true] at hb
  obtain ⟨⟨hg,hw⟩,hl⟩ := hb
  obtain ⟨⟨u,gaps⟩,hy⟩ := Option.isSome_iff_exists.mp hl
  have hf := Exhibit.boxes hp
  simp only [List.map_cons,List.map_append,List.map_map] at hf
  have hq := lay_exact hf hy
  have hh : Exhibit unitBoard (run 1 71494 ++ (t.placements gs).flatMap Shot.items)
      (unsorted (t.origins p gs) 0 ++ ([.box (t.last p gs)] ++ rest.map Ticket.box)) := by
    simp only [unsorted,origins,last,recover_spec hy,List.drop_zero,baskets_exact]
    have he := hq.perm_free (rotate _ _ _ _)
    rw [List.append_assoc _ [Ticket.box u] _] at he
    exact he
  obtain ⟨hw',hr⟩ := finished_walk hc
  have hlen : (padsOf gs).length + (t.itinerary i legs).length = n := by
    rw [itinerary_length]
    exact hk
  have hperm := fuse_walk ha ((pad_walk hw).join hw') hlen hg hr
  rw [hz,Nat.add_sub_cancel] at hperm
  rw [releasedExact,List.append_assoc]
  exact (finished_exact hh hc).perm hperm

theorem fullExact
    (hb : t.ready (source grids rows) gs n start i = true)
    (hc : t.finished n (t.origins (source grids rows) gs) 0 i legs)
    (ha : t.label 0 = 71495) (hz : t.label n = stop+1) (hk : Tape.count gs legs = n) :
    Exhibit unitBoard ((padsOf gs).flatMap t.residue ++ run 1 stop)
      (t.releasedExact (source grids rows) gs n i legs) := by
  have hp : Arrangement unitBoard (run 1 71494)
      ((source grids rows).1 :: ((pending (source grids rows).2).map fromSeed ++ [])) := by
    rw [List.append_nil]
    exact source_correct
  have hf := joinExact hp hb hc ha hz hk
  simpa only [List.map_nil,List.append_nil] using hf


end ReciprocalSeed.Bridge.Tape
end
