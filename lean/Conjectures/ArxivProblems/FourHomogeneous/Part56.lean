import Conjectures.ArxivProblems.FourHomogeneous.Part34
import Conjectures.ArxivProblems.FourHomogeneous.Part41
import Conjectures.ArxivProblems.FourHomogeneous.Part44
import Conjectures.ArxivProblems.FourHomogeneous.Part46
import Conjectures.ArxivProblems.FourHomogeneous.Part48
import Conjectures.ArxivProblems.FourHomogeneous.Part49
import Conjectures.ArxivProblems.FourHomogeneous.Part51
import Conjectures.ArxivProblems.FourHomogeneous.Part52
import Conjectures.ArxivProblems.FourHomogeneous.Part53
import Conjectures.ArxivProblems.FourHomogeneous.Part54

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- CloudTip -/
section
namespace Chroma.Ten
open Finset Survey

variable {V : Type} [DecidableEq V] {G : Frame V} {k : ℕ} {v u w : ℕ → V}
    {P : Core} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name} {g : ℕ → ℕ → V}

namespace CloudTip

theorem neighbor {x p y : V} (xp : p ∈ G.nb x) (xy : y ∈ G.nb x) (hne : y ≠ p)
    (hx : G.HasTri x) (hp : ¬ G.HasTri p) : G.HasTri y := by
  obtain ⟨b,xb,c,xc,bc⟩ := hx
  have pb : p ≠ b := by
    rintro rfl
    exact hp ⟨_,G.symm xp,_,bc,xc⟩
  have pc : p ≠ c := by
    rintro rfl
    exact hp ⟨_,G.symm xp,_,G.symm bc,xb⟩
  have hc : ({p,b,c} : Finset V) = G.nb x := by
    apply eq_of_subset_of_card_le
    · exact insert_subset xp (insert_subset xb (singleton_subset_iff.mpr xc))
    rw [card_insert_of_notMem (by simp [pb,pc]),card_pair (G.ne bc)]
    exact G.bound x
  rw [← hc,mem_insert,mem_insert,mem_singleton] at xy
  rcases xy.resolve_left hne with rfl|rfl
  · exact ⟨_,G.symm xb,_,bc,xc⟩
  exact ⟨_,G.symm xc,_,G.symm bc,xb⟩

theorem in_three (c : (G.restrict B).Circuit 3 u) {i : ℕ} (hi : i < 3) :
    G.InTriangle ((range 3).image u) (u i) := by
  let j := OS.roll 3 i
  let l := OS.roll 3 j
  have hj : j < 3 := OS.roll_lt c.pos i
  have hl : l < 3 := OS.roll_lt c.pos j
  have he : OS.roll 3 l = i := by unfold l j; interval_cases i <;> rfl
  have e := G.restrict_sub B _ (c.edge l hl)
  rw [he] at e
  refine ⟨mem_image_of_mem _ (mem_range.mpr hi),u j,?_,u l,?_,G.restrict_sub B _ (c.edge j hj)⟩
  · exact mem_inter.mpr ⟨G.restrict_sub B _ (c.edge i hi),mem_image_of_mem _ (mem_range.mpr hj)⟩
  exact mem_inter.mpr ⟨G.symm e,mem_image_of_mem _ (mem_range.mpr hl)⟩

end CloudTip
end Chroma.Ten
end

/- NineTen -/
section
namespace Chroma.Ten
open Finset Survey TriWord

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}

private theorem gap_three (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (hc : G.Near 9 v) (he : G.turns 9 v = {4,7}) : False := by
  have ht : 9-2 ∈ G.turns 9 v := by rw [he]; decide
  obtain ⟨s,L⟩ := makeLayout H hc le_rfl hf ht
  have hu := L.mini_unlocked (by decide)
  have p := L.plan_of_extra hf hu
    (L.mini_four hf (by decide) (fun e => by omega)) (L.mini_five H (by decide))
  have hs : MiniFixed s := by
    have mem := p.ordinary_mem H L.regular ht (by decide)
    refine ⟨.inl mem,?_,?_⟩ <;> intro e <;> rw [e] at mem <;> revert mem <;> decide
  obtain ⟨S,f,z⟩ := p.place H
  have t : 4 ∈ corners s := by rw [p.corners_turns,he]; decide
  have sh := z.seven H le_rfl hf L.regular hs
  rcases (Mini.duo_finish H hf le_rfl (by decide) z hs sh).2 with
    ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> revert t <;> decide +kernel

theorem near_cases (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (c : G.Near n v) (hn : 9 ≤ n) (hu : n ≤ 10)
    (ht : ∀ b, Align G T5 10 b → T5.issue G b) :
    (∃ b, Align G E9 9 b) ∨ (∃ b, Align G A27 10 b) := by
  obtain ⟨w,N,hx,hd⟩ := c.mini_direction H hf hn
  obtain ⟨s,L⟩ := makeLayout H N hn hf hx
  have p := L.plan_of_extra hf (L.mini_unlocked hu) (L.mini_four hf hu hd) (L.mini_five H hu)
  obtain ⟨S,f,z⟩ := p.place H
  by_cases opp : s = [.yy,.tip,.yy,.tip]
  · subst s
    have eq : n = 10 := p.total.symm
    subst n
    exact .inr (opposite H hf z ht)
  have hs : MiniFixed s := by
    refine ⟨?_,?_,opp⟩
    · have mem := p.ordinary_mem H L.regular hx (by omega)
      rcases show n = 9 ∨ n = 10 by omega with rfl|rfl
      · exact .inl mem
      exact .inr mem
    intro e
    subst s
    have eq : n = 10 := p.total.symm
    exact hd eq (p.pent 4 (by omega) rfl)
  have sh := z.seven H hn hf L.regular hs
  rcases (Mini.duo_finish H hf hn hu z hs sh).2 with ⟨_,h⟩|⟨_,b,d,e⟩
  · exact .inl h
  exact (gap_three H hf d e).elim

end Chroma.Ten
end

/- CloudTest -/
section
namespace Chroma.Ten
open Finset Survey

variable {V : Type} [DecidableEq V] {G : Frame V} {k : ℕ} {v u w : ℕ → V}
    {P : Core} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name} {g : ℕ → ℕ → V}

namespace CloudTip

private theorem orbit (c : G.Copy F10plus.rows v) : G.Circuit 10 v := by
  have lt : 10 ≤ F10plus.rows.length := by decide
  have h : ∀ i < 10, OS.roll 10 i ∈ typed F10plus.rows i := by decide +kernel
  exact ⟨by decide,c.inj.mono (coe_subset.mpr (range_mono lt)),
    fun i hi => c.nb i (by omega) (mem_image_of_mem _ (h i hi))⟩

private theorem skipped (z : Cage G F10plus S f) (H : G.LongStage) (nt : NoTouch G)
    (c : G.Copy F10plus.rows v) (cl : OuterTri G v)
    (base : ∀ i < F10plus.rows.length, f (i,0) = v i) (lab : Labeled F10plus f a)
    (hb : B ⊆ G.verts \ S) {x y : V} (hy : y ∈ B) (hx : x ∈ G.nb y ∩ S)
    (pick : (a x).root ∈ [5,6,8,9]) : G.HasTri x ∧ G.HasTri y := by
  let i := (a x).root
  have hit : i < 10 ∧ F10plus.depth i = 1 :=
    (show ∀ j ∈ [5,6,8,9], j < 10 ∧ F10plus.depth j = 1 by decide +kernel) _ pick
  have lim : 10 ≤ F10plus.rows.length := by decide
  have hi := hit.1.trans_le lim
  have hw : F10plus.width i = 2 := by simp [Core.width,hit.2]
  obtain ⟨⟨_,j,ht,he⟩,hm⟩ := z.portname H.cubic lab hb hy hx
  change Tip (F10plus.depth i) j at ht
  rw [hit.2] at ht
  have je : j = 1 := by unfold Tip at ht; omega
  rw [je] at he
  have xeq : f (i,1) = x := by
    rw [show number (a x) = 1 by rw [number,he]; rfl] at hm
    exact hm
  have vx : x ∈ G.nb (v i) ∩ S := by
    rw [← base i hi,z.adj i hi 0 (by omega),← xeq]
    exact mem_image_of_mem _ (by simp [Core.inner,hw])
  have off : x ∉ (range 10).image v := by
    rintro h
    obtain ⟨l,hl,hx'⟩ := mem_image.mp h
    have hl' := (mem_range.mp hl).trans_le lim
    have pos : 0 < F10plus.width l := by unfold Core.width; split_ifs <;> decide
    have m : (l,0) ∈ F10plus.cells := by simp [Core.cells,hl',pos]
    have m' : (i,1) ∈ F10plus.cells := by simp [Core.cells,hi,hw]
    have := z.inj m m' ((base l hl').trans (hx'.trans xeq.symm))
    simp at this
  have htri := cl i hit.1 x (mem_inter.mp vx).1 off
  have notri : ¬ G.HasTri (v i) :=
    fun h => nt 10 (by decide) le_rfl v (orbit c) ⟨i,hit.1,h⟩
  have ne : y ≠ v i := by
    intro h
    have hv : v i ∈ S := by
      rw [← base i hi,z.cover]
      exact mem_image_of_mem _ (by simp [Core.cells,hi,hw])
    exact (mem_sdiff.mp (hb hy)).2 (h.symm ▸ hv)
  exact ⟨htri,neighbor (G.symm (mem_inter.mp vx).1) (G.symm (mem_inter.mp hx).1) ne htri notri⟩

theorem no_skip (z : Cage G P S f) (H : G.LongStage) (nt : NoTouch G)
    (c : G.Copy P.rows v) (cl : Cloud G P v)
    (base : ∀ i < P.rows.length, f (i,0) = v i) (lab : Labeled P f a)
    (hb : B ⊆ G.verts \ S) (h : (G.restrict B).Circuit 3 u)
    (t : G.Tickets S B k u w g) (hk : k ≤ 3)
    (i : ℕ) (hi : i < k) (j : ℕ) (hj : j ≤ Frame.Pane.extra u w i) :
    ¬ skip P (a (g i j)) := by
  rintro ⟨rfl,pick⟩
  have hx := t.hit i hi j hj
  have hw := (mem_inter.mp (t.pane.w_mem hi)).2
  obtain ⟨gx,gy⟩ := skipped z H nt c (cl rfl) base lab hb hw hx pick
  have utri := in_three h (hi.trans_le hk)
  by_cases eq : w i = u i
  · have ho : g i j ∉ (range 3).image u := by
      intro m
      obtain ⟨l,hl,e⟩ := mem_image.mp m
      have b := (G.restrict_mem.mp (h.edge l (mem_range.mp hl))).1
      exact (mem_sdiff.mp (hb b)).2 (e.symm ▸ (mem_inter.mp hx).2)
    exact Frame.GuestCut.away H utri gx ho (eq ▸ (mem_inter.mp hx).1)
  have ho : w i ∉ (range 3).image u := by
    intro m
    obtain ⟨l,hl,e⟩ := mem_image.mp m
    exact (t.pane.contact i hi).off_circuit eq h (mem_range.mp hl) e.symm
  exact Frame.GuestCut.away H utri gy ho
    (G.restrict_sub B _ ((t.pane.contact i hi).leaf eq).1)

end CloudTip
end Chroma.Ten
end

/- AuxEnd -/
section
namespace Chroma.Ten
open Finset Survey

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
    {P : Core} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name}

theorem Cage.aux_cover (z : Cage G P S f) (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (ap : Aux P n) (al : Align G P n v) (base : ∀ i < P.rows.length, f (i,0) = v i)
    (tags : Labeled P f a) (hb : B ⊆ G.verts \ S) (r : RowsFit G P v (auxTable P)) :
    Seven.Covers (auxTable P) P.Known (Aware G S B a) := by
  have d := aux_desk ap
  refine ⟨d.1,?_⟩
  rintro i hi j hj l hl b ⟨p,_,ht⟩
  by_cases he : ((auxTable P).read i).root = ((auxTable P).read j).root
  · exact d.2.2 _ hi _ hj l hl b (z.aux_same H hf ap al base tags hb p he hl ht)
  exact r i hi j hj l hl b ht he (z.visit_base H.cubic base tags hb p he)

theorem aux_pending (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (ap : Aux P n) (al : Align G P n v) : P = T5 ∧ P.issue G v := by
  obtain ⟨h,hr⟩ := aux_dist H hf ap al
  rcases h with h|h
  · exfalso
    obtain ⟨hs,hv,hl⟩ := aux_models ap
    obtain ⟨S,f,z,base⟩ := place H.cubic hs al.1 h
      (fun i hi h₁ => (hl i hi h₁).elim)
    obtain ⟨B,hb⟩ := z.end_cover H hf hv
    obtain ⟨a,tags⟩ := z.labels
    have d := z.aware H.cubic tags hb.sub
    have cov := z.aux_cover H hf ap al base tags hb.sub hr
    obtain ⟨_,ht,hh⟩ := aux_checked ap
    have duo : G.TriDuo S B := by
      apply duo_of_windows hb H.cubic
      · intro one
        obtain ⟨_,_,_,_,_,_,_,_,s⟩ := hb.single H.cubic d one
        exact Seven.single cov ht s
      intro k q u w g t c tk
      have hn : k ≤ 7 ∧ (q ≠ 0 → k ≤ q ∧ q ≤ 7) := by unfold Window at t; omega
      have sc := tk.scan d hn.1 (q := q) (c.imp_right (fun e =>
        ⟨(hn.2 (by have := e.size; omega)).1,(hn.2 (by have := e.size; omega)).2,e⟩))
      rcases t with ⟨rfl,rfl⟩|t
      · exact Seven.triple cov ht sc
      exact aux_empty ap cov t sc
    obtain ⟨u,w,g,u',w',g',c,c',t,t',hd⟩ := duo
    have q := t.scan d (by decide) (q := 3) (.inr ⟨by decide,by decide,c⟩)
    have q' := t'.scan d (by decide) (q := 3) (.inr ⟨by decide,by decide,c'⟩)
    obtain ⟨x,y,c₁,c₂,ne,p₁,p₂,m⟩ := FixedCheck.two_edges cov.sixth hh q q'
    exact z.no_pair H hf tags hb.sub c c' t t' hd ⟨x,y,c₁,c₂,ne,p₁,p₂,by omega⟩
  exact h

theorem aux_out (H : G.LongStage) (hf : G.NoEvenBelow 10)
    (c : G.Near n v) (hn : 9 ≤ n) (hu : n ≤ 10) : False := by
  have ht : ∀ b, Align G T5 10 b → T5.issue G b :=
    fun _ z => (aux_pending H hf (.inr (.inl ⟨rfl,rfl⟩)) z).2
  rcases near_cases H hf c hn hu ht with ⟨b,hb⟩|⟨b,hb⟩
  · exact (by decide +kernel : E9 ≠ T5) (aux_pending H hf (.inl ⟨rfl,rfl⟩) hb).1
  exact (by decide +kernel : A27 ≠ T5) (aux_pending H hf (.inr (.inr ⟨rfl,rfl⟩)) hb).1

end Chroma.Ten
end

/- FarConnect -/
section
namespace Chroma.Ten
open Finset Survey

variable {V : Type} [DecidableEq V] {G : Frame V} {k q s : ℕ} {v u w : ℕ → V}
    {P : Core} {S B : Finset V} {f : ℕ × ℕ → V} {a : V → Name} {g : ℕ → ℕ → V}

theorem Cage.ticket_pair (z : Cage G P S f) (H : G.LongStage) (nt : NoTouch G)
    (c : G.Copy P.rows v) (cl : Cloud G P v)
    (base : ∀ i < P.rows.length, f (i,0) = v i) (lab : Labeled P f a)
    (hb : B ⊆ G.verts \ S) (t : G.Tickets S B k u w g) (hk : k ≤ 7)
    (hq : q = 0 ∨ (k ≤ q ∧ q ≤ 7 ∧ (G.restrict B).Circuit q u)) :
    Scan P.Known (PairTest G S B a P) k q (Frame.Pane.extra u w) (Frame.capture a g) := by
  have sc := t.scan (z.aware H.cubic lab hb) hk hq
  constructor
  · exact sc.width
  · exact sc.legal
  · intro i hi h
    have b := sc.fork i hi h
    exact ⟨b.1,b.2.1,by simp⟩
  intro i hi j hj hij l hl b h₁
  have p := sc.path i hi j hj hij l hl b h₁
  have lift {r : ℕ} (d : Aware G S B a (a (g i l)) (a (g j b)) r (q == 3)) :
      PairTest G S B a P (a (g i l)) (a (g j b)) r (q == 3) := by
    refine ⟨d.1,d.2.1,fun hh => ⟨d.2.2 hh,?_⟩⟩
    have eq := beq_iff_eq.mp hh
    obtain ⟨h₁,_,h₂⟩ := hq.resolve_left (by omega)
    rw [eq] at h₁ h₂
    exact ⟨CloudTip.no_skip z H nt c cl base lab hb h₂ t h₁ i hi l hl,
      CloudTip.no_skip z H nt c cl base lab hb h₂ t h₁ j hj b (by assumption)⟩
  exact ⟨lift p.1,fun h => lift (p.2 h)⟩

theorem Cage.far_covers (z : Cage G P S f) (h : (P,s) ∈ stageList)
    (H : G.LongStage) (hf : G.NoEvenBelow 10) (nt : NoTouch G)
    (sl : Slow G (minEar s)) (ba : Bans G s) (lab : Labeled P f a) (hb : B ⊆ G.verts \ S) :
    Far.Covers (book P) P.Known (PairTest G S B a P) (traffic G S f (minEar s)) := by
  refine witness z h ⟨book_legal h,?_⟩
  rintro i hi j hj r hr tri ⟨p,_,ht⟩
  exact FarArc.step h i hi j hj r hr tri ht
    (fun he => z.far_same H hf h nt lab hb p he hr (fun b => (ht b).1))
    (fun he => FarArc.law h H hf nt sl ba z.root_copy (z.visit H.cubic lab hb p he))

theorem Cage.far_escape (z : Cage G P S f) (h : (P,s) ∈ stageList)
    (H : G.LongStage) (hf : G.NoEvenBelow 10) (nt : NoTouch G)
    (sl : Slow G (minEar s)) (ba : Bans G s) (c : G.Copy P.rows v)
    (cl : Cloud G P v) (base : ∀ i < P.rows.length, f (i,0) = v i) :
    P = F9 ∧ CageDuo.Escape G v := by
  obtain ⟨B,hb⟩ := z.end_cover H hf (far_models h).2
  obtain ⟨a,lab⟩ := z.labels
  have cov := z.far_covers h H hf nt sl ba lab hb.sub
  have done := book_pass h
  have duo : G.TriDuo S B := by
    apply duo_of_windows hb H.cubic
    · intro one
      obtain ⟨_,_,_,_,_,_,_,_,hx,hy,hz,xy,xz,yz⟩ :=
        hb.single H.cubic (z.aware H.cubic lab hb.sub) one
      exact Far.single cov done ⟨hx,hy,hz,⟨xy.1,xy.2.1,by simp⟩,
        ⟨xz.1,xz.2.1,by simp⟩,⟨yz.1,yz.2.1,by simp⟩⟩
    intro k q u w g window hc t
    have hn : k ≤ 7 ∧ (q ≠ 0 → k ≤ q ∧ q ≤ 7) := by unfold Window at window; omega
    have sc := z.ticket_pair H nt c cl base lab hb.sub t hn.1 (q := q) (hc.imp_right (fun e =>
      ⟨(hn.2 (by have := e.size; omega)).1,(hn.2 (by have := e.size; omega)).2,e⟩))
    have x := z.far_extra H hf nt sl lab hb.sub t (q := q) (hc.imp_right fun e =>
      ⟨(hn.2 (by have := e.size; omega)).1,e⟩)
    rcases window with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Far.triple cov done sc
    · exact Far.four cov done sc x
    · exact Far.six cov done sc x
    exact Far.seven cov done sc x
  obtain ⟨u,w,g,u',w',g',d,d',t,t',hd⟩ := duo
  have p := z.ticket_pair H nt c cl base lab hb.sub t (by decide) (q := 3)
    (.inr ⟨by decide,by decide,d⟩)
  have p' := z.ticket_pair H nt c cl base lab hb.sub t' (by decide) (q := 3)
    (.inr ⟨by decide,by decide,d'⟩)
  exact z.far_pair H hf nt lab hb.sub d d' t t' hd (book_edges h cov.pair p p') base

end Chroma.Ten
end

/- AwayTen -/
section
namespace Chroma.Ten
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x : V}

omit [DecidableEq V] in
private theorem tri_exists (p : G.HasTri x) : G.HasCircuit 3 := by
  obtain ⟨y,xy,z,xz,yz⟩ := p
  let v (i : ℕ) := if i = 0 then x else if i = 1 then y else z
  refine ⟨v,le_rfl,?_,?_⟩
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact (G.ne xy h).elim
      | exact (G.ne xz h).elim
      | exact (G.ne yz h).elim
      | exact (G.ne xy h.symm).elim
      | exact (G.ne xz h.symm).elim
      | exact (G.ne yz h.symm).elim
  intro i hi
  interval_cases i
  · exact xy
  · exact yz
  exact G.symm xz

theorem away (H : G.LongStage) (hf : G.NoEvenBelow 10) : NoTouch G := by
  intro k hl hu v c hit
  obtain ⟨i,hi,ht⟩ := hit
  obtain ⟨n,w,d⟩ := H.near (tri_exists ht)
  have lower := d.lower H hf
  exact aux_out H hf d (by omega) (le_trans (le_of_not_gt fun h => d.least _ hl h v c ⟨i,hi,ht⟩) hu)

end Chroma.Ten
end

/- WideFinish -/
section
namespace Chroma
open Finset Survey TriWord

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ}
    {S B : Finset V} {v : ℕ → V} {s : Script} {f : ℕ × ℕ → V}
    {a : V → Name} {b : Bool}

namespace TriWord.Placed

theorem wide_no_echo (z : Placed G n v s S f) (H : G.LongStage) (tags : Tags s f a)
    (hb : B ⊆ G.verts \ S) {u w : ℕ → V} {g : ℕ → ℕ → V}
    (t : G.Tickets S B 5 u w g) :
    ¬ Echo (Frame.Pane.extra u w) (Frame.capture (Origin n b a) g) := by
  rintro ⟨hd,i,hi,x,y,_,h⟩
  have bound (j : ℕ) (hj : j < 5) : Fixed s (a (g j 0)) :=
    z.test_legal H tags hb _ (mem_inter.mp (t.pane.w_mem hj)).2 _ (t.hit j hj 0 (Nat.zero_le _))
  have he (p q : ℕ) (hp : p < 5) (hq : q < 5)
      (e : Frame.capture (Origin n b a) g p 0 = Frame.capture (Origin n b a) g q 0) :
      (a (g p 0)).root = (a (g q 0)).root :=
    by_contra fun ne => wide_root_ne (b := b) z.plan (bound p hp) (bound q hq) ne (congrArg Name.root e)
  apply z.no_echo_at H tags hb t i (by omega) (fun j _ hj => hd j (by omega))
    (he _ _ (by omega) (by omega) x) (he _ _ (by omega) (by omega) y)
  left
  rw [← wide_height n b (a (g (i+1) 0))]
  exact h.le

theorem wide_out (z : Placed G n v s S f) (H : G.LongStage)
    (F : Family G n v s b) (hn : limit b ≤ n) (hf : G.NoEvenBelow 12) : False := by
  obtain ⟨B,hb⟩ := z.end_attached H hf (by decide : 5 ≤ 12-2)
  obtain ⟨a,tags⟩ := z.tags
  have p := z.wide_detail H F hn hf tags hb.sub
  obtain ⟨u,w,g,u',w',g',c,c',t,t',hd⟩ := hb.duo H.cubic p
    (fun _ _ _ => free_single) (fun _ _ => free_five) (fun _ _ => free_triangle)
    (fun _ _ => free_echo) (fun _ _ _ => z.wide_no_echo H tags hb.sub)
  have q := free_three (t.scan p (by decide) (q := 3) (.inr ⟨by decide,by decide,c⟩))
  have q' := free_three (t'.scan p (by decide) (q := 3) (.inr ⟨by decide,by decide,c'⟩))
  obtain ⟨rfl,sig⟩ := q
  exact z.no_signal_pair H hf F hn tags hb.sub c c' hd t t' sig q'.2

end TriWord.Placed

theorem Frame.LongStage.no_near_long (h : G.LongStage) (hf : G.NoEvenBelow 12)
    (c : G.Near n v) (hn : 11 ≤ n) : False := by
  obtain ⟨y,s,p,hs,_⟩ := makeLongPlan h c hn hf
  obtain ⟨S,f,z⟩ := p.place h
  rcases hs with hS|hS
  · by_cases e : 13 ≤ n
    · exact z.wide_out h (b := false) hS e hf
    have hm := hS.ordinary_mem h p.active (by omega)
    apply z.fixed_out h hn hf
    rcases (show n=11 ∨ n=12 by omega) with rfl|rfl
    · exact .inl hm
    exact .inr (.inl hm)
  by_cases e : 15 ≤ n
  · exact z.wide_out h (b := true) hS e hf
  have := hS.odd
  have hm := hS.small (by omega)
  apply z.fixed_out h hn hf
  right
  right
  rcases (show n=11 ∨ n=13 by omega) with rfl|rfl
  · exact .inl hm
  exact .inr hm

theorem Frame.LongStage.eight_ten (h : G.LongStage) :
    G.HasCircuit 8 ∨ (G.NoEvenBelow 10 ∧ G.HasCircuit 10) := by
  by_cases h8 : G.HasCircuit 8
  · exact .inl h8
  obtain ⟨hf,h10|⟨h12,n,v,hn,c⟩⟩ := h.near_or_ten h8
  · exact .inr ⟨hf,h10⟩
  exact (h.no_near_long h12 c hn).elim

end Chroma
end

/- FarPush -/
section
namespace Chroma.Ten
open Finset Survey

variable {V : Type} [DecidableEq V] {G : Frame V} {s : ℕ} {v : ℕ → V} {P : Core}

theorem offer_or_escape (h : (P,s) ∈ stageList) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (ba : Bans G s) (c : G.Copy P.rows v)
    (st : Straight G P v) (cl : Cloud G P v) :
    Offer G P v ∨ (P = F9 ∧ CageDuo.Escape G v) := by
  have nt := away H hf
  have sl := slow hf nt ba
  have hs := (far_models h).1
  by_cases pe : Peace G P v
  · obtain ⟨S,f,z,base⟩ := place H.cubic hs c pe st
    exact .inr (z.far_escape h H hf nt sl ba c cl base)
  unfold Peace at pe
  push Not at pe
  obtain ⟨i,j,t,w,e,lt⟩ := pe
  have visit : Visit G P v i j t false := ⟨w,e,by simp⟩
  have law := FarArc.law h H hf nt sl ba c visit
  have r := FarArc.extra h e.left e.right e.ne e.pos e.fresh lt law
  left
  rcases le_total i j with hij|hji
  · rw [min_eq_left hij,max_eq_right hij] at r
    exact ⟨i,j,t,w,e,r⟩
  rw [min_eq_right hji,max_eq_left hji] at r
  obtain ⟨w',e',_⟩ := AuxArc.swap visit (fun hx =>
    AuxArc.edge_iff.mpr (hs.flip j e.right.1 _ (AuxArc.edge_iff.mp hx)))
  exact ⟨j,i,t,w',e',r⟩

theorem force_offer (h : (P,s) ∈ stageList) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (ba : Bans G s) (c : G.Copy P.rows v)
    (st : Straight G P v) (cl : Cloud G P v) (ne : P ≠ F9) : Offer G P v :=
  (offer_or_escape h H hf ba c st cl).resolve_right (fun he => ne he.1)

omit [DecidableEq V] in
theorem no_offer (h : Offer G P v)
    (h2 : P ≠ F2) (h3 : P ≠ F3) (h5 : P ≠ F5) (h7 : P ≠ F7) : False := by
  obtain ⟨_,_,_,_,_,⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩⟩ := h
  · exact h2 e
  · exact h3 e
  · exact h5 e
  exact h7 e

theorem simple_offer (h : (P,s) ∈ stageList) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (ba : Bans G s)
    (nd : ∀ i < P.rows.length, P.depth i ≠ 2) (ne : P ≠ F9) (np : P ≠ F10plus) :
    Push G P :=
  fun _ c => force_offer h H hf ba c (fun _ hi hd => (nd _ hi hd).elim)
    (fun e => (np e).elim) ne

theorem simple_out (h : (P,s) ∈ stageList) (H : G.LongStage)
    (hf : G.NoEvenBelow 10) (ba : Bans G s)
    (nd : ∀ i < P.rows.length, P.depth i ≠ 2) (ne : P ≠ F9) (np : P ≠ F10plus)
    (h2 : P ≠ F2) (h3 : P ≠ F3) (h5 : P ≠ F5) (h7 : P ≠ F7) : Absent G P :=
  fun _ c => no_offer (simple_offer h H hf ba nd ne np _ c) h2 h3 h5 h7

namespace Reflect
def flip (i : ℕ) := [1,0,9,8,7,6,5,4,3,2,12,11,10].getD i 0

theorem copy (c : G.Copy F9.rows v) : G.Copy F9.rows (fun i => v (flip i)) := by
  have lt : ∀ i < F9.rows.length, flip i < F9.rows.length := by decide +kernel
  have inj : ∀ i < F9.rows.length, ∀ j < F9.rows.length, flip i = flip j → i = j :=
    by decide +kernel
  have ed : ∀ i < F9.rows.length, ∀ j ∈ typed F9.rows i, flip j ∈ typed F9.rows (flip i) :=
    by decide +kernel
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact c.verts (mem_image_of_mem _ (mem_range.mpr (lt i (mem_range.mp hi))))
  · intro i hi j hj eq
    exact inj i (mem_range.mp hi) j (mem_range.mp hj)
      (c.inj (mem_range.mpr (lt i (mem_range.mp hi))) (mem_range.mpr (lt j (mem_range.mp hj))) eq)
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact c.nb _ (lt i hi) (mem_image_of_mem v (ed i hi j hj))
end Reflect

theorem ninth (H : G.LongStage) (hf : G.NoEvenBelow 10) (ba : Bans G 6) :
    Absent G F9 := by
  have mirror (v : ℕ → V) (c : G.Copy F9.rows v) : CageDuo.Escape G v := by
    have nd : ∀ i < F9.rows.length, F9.depth i ≠ 2 := by decide +kernel
    have st : Straight G F9 v := fun i hi hd => (nd i hi hd).elim
    have cl : Cloud G F9 v := fun e => ((by decide +kernel : F9 ≠ F10plus) e).elim
    rcases offer_or_escape (P := F9) (by decide +kernel) H hf ba c st cl with x|⟨_,e⟩
    · exact (no_offer x (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).elim
    exact e
  intro v c
  exact CageDuo.no_reflection H.cubic (away H hf) (mirror v c) (mirror _ (Reflect.copy c))
    rfl rfl rfl rfl rfl rfl rfl

end Chroma.Ten
end

/- TenBarrier -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem LongStage.eight_or_ten (h : G.LongStage) :
    G.HasCircuit 8 ∨ G.HasCircuit 10 :=
  h.eight_ten.imp id And.right

theorem four_of_eight_ten [Fintype V]
    (a : ∀ H : Frame V, H.LongStage → H.HasCircuit 8 → False)
    (b : ∀ H : Frame V, H.LongStage → H.NoEvenBelow 10 → H.HasCircuit 10 → False)
    (A : SimpleGraph V) [DecidableRel A.Adj] (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2 := by
  refine four_of_long ?_ A h3 h
  intro H hh
  rcases hh.eight_ten with e|⟨hf,e⟩
  · exact a H hh e
  exact b H hh hf e

theorem eight_ten_reduction [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.LongStage ∧ (H.HasCircuit 8 ∨ (H.NoEvenBelow 10 ∧ H.HasCircuit 10)) := by
  obtain ⟨H,e,_⟩ := cubic_evens A h3 h hn
  exact ⟨H,e,e.eight_ten⟩

end Chroma.Frame
end

/- OctLeaf -/
section
namespace Chroma.Oct
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {R : Table} {f : ℕ → V} {k y : ℕ} {a b : V}

def Trouble (G : Frame V) (S : Finset V) (x : V) : Prop :=
  let W := G.restrict (G.verts \ S)
  ∃ a b, a ≠ b ∧ G.nb x \ S = {a,b} ∧ Two W a b ∧
    Disjoint (W.nb a) (W.nb b) ∧ ¬ Good (Panel W a b)

theorem out_leaf (z : G.LongStage) (hs : S ⊆ G.verts) (hk : k < 84)
    (m : (G.restrict S).Models (sheet k).rows f)
    (hy : planY k = some y) : Trouble G S (f y) := by
  obtain ⟨yl,p,hp,nb,ne,H,r,form,win,i,hi,link,mode,other⟩ := positive_table k hk hy
  have h := m.far_count z.cubic (chartWF hk) yl
  rw [nb,card_singleton] at h
  obtain ⟨a,b,diff,eq⟩ := card_eq_two.mp (show (G.nb (f y) \ S).card = 2 by omega)
  have ha : a ∈ G.nb (f y) \ S := by rw [eq]; simp
  have hb : b ∈ G.nb (f y) \ S := by rw [eq]; simp
  have ys := m.on_shore yl
  obtain ⟨t,sep⟩ := unequal_exit z ys ha hb diff
  refine ⟨a,b,diff,eq,t,sep,?_⟩
  intro good
  have aoff : a ∈ G.nb (f y) \ S.erase (f y) := mem_sdiff.mpr
    ⟨(mem_sdiff.mp ha).1,fun h' => (mem_sdiff.mp ha).2 (mem_of_mem_erase h')⟩
  have boff : b ∈ G.nb (f y) \ S.erase (f y) := mem_sdiff.mpr
    ⟨(mem_sdiff.mp hb).1,fun h' => (mem_sdiff.mp hb).2 (mem_of_mem_erase h')⟩
  have he : f y ∈ G.nb (f (skipRow y i)) \ S.erase (f y) := by
    rw [link]
    have h' : f p ∈ (G.restrict S).nb (f y) := by rw [m.nb _ yl,nb]; simp
    exact mem_sdiff.mpr ⟨G.symm (G.restrict_sub _ _ h'),notMem_erase _ _⟩
  have e' := chartErase m (chartWF hk) yl
  rw [← r] at e'
  apply socket z ((erase_subset _ _).trans hs) e' form win hi mode other he aoff boff diff
  rwa [insert_erase ys]

theorem Trouble.rare (t : Trouble G S (f y)) (z : G.LongStage)
    (hs : S ⊆ G.verts) (non : S.Nonempty)
    (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) (low : G.cross (G.verts \ S) < 12) :
    ∃ a b, a ≠ b ∧ G.nb (f y) \ S = {a,b} ∧ Rare (G.restrict (G.verts \ S)) a b := by
  obtain ⟨a,b,ne,e,ports,dis,bad⟩ := t
  have sub : G.verts \ S ⊂ G.verts := by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨x,hx⟩ := non
    exact fun xx => (mem_sdiff.mp (xx (hs hx))).2 hx
  exact ⟨a,b,ne,e,(two_contacts hl (z.shade sub) hb (z.plain_blocks sub hl hb low) ports ne dis).resolve_left bad⟩

end Chroma.Oct
end

/- JustEight -/
section
namespace Chroma.Ten
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {s d t : ℕ}

omit [DecidableEq V] in
private theorem plus_ban (b : Bans G s) (h : Strike G d t)
    (step : banList.take (s+1) = banList.take s ++ [(d,t)]) : Bans G (s+1) := by
  intro v c i j u e
  rw [step,List.mem_append,List.mem_singleton]
  rintro (q|q)
  · exact b _ c _ _ _ e q
  obtain ⟨hd,rfl⟩ := Prod.mk.inj q
  exact h _ c _ _ hd e

theorem ban_all (H : G.LongStage) (hf : G.NoEvenBelow 10) : Bans G 7 := by
  have nt := away H hf
  have b0 : Bans G 0 := fun _ _ _ _ _ _ => List.not_mem_nil
  have h1 : Absent G F1 := by
    apply simple_out _ H hf b0 <;> decide +kernel
  have b1 := plus_ban b0 (strike1_of_absent h1) rfl
  have h2 : Push G F2 := by apply simple_offer _ H hf b1 <;> decide +kernel
  have b2 := plus_ban b1 (strike2_of_absent (strike2 hf h2)) rfl
  have h3 : Push G F3 := by apply simple_offer _ H hf b2 <;> decide +kernel
  have b3 := plus_ban b2 (strike3_of_absent (strike3 hf h3)) rfl
  have h4 : Absent G F4 := by apply simple_out _ H hf b3 <;> decide +kernel
  have h5 : Push G F5 := by apply simple_offer _ H hf b3 <;> decide +kernel
  have b4 := plus_ban b3 (strike5_of_absent (strike5 h4 h5)) rfl
  have h6 : Absent G F6 := by apply simple_out _ H hf b4 <;> decide +kernel
  have h7p : Absent G F7plus := by apply simple_out _ H hf b4 <;> decide +kernel
  have h7 : Push G F7 := by
    intro v c
    exact force_offer (P := F7) (by decide +kernel) H hf b4 c
      (straight7 H hf nt c h7p) (fun e => ((by decide +kernel : F7 ≠ F10plus) e).elim)
      (by decide +kernel)
  have b5 := plus_ban b4 (strike7_of_absent (strike7 H hf nt b4 h6 h7)) rfl
  have h8 : Absent G F8 := by apply simple_out _ H hf b5 <;> decide +kernel
  have b6 := plus_ban b5 (strike8_of_absent h8) rfl
  exact plus_ban b6 (strike9_of_absent (ninth H hf b6)) rfl

theorem no_ten (H : G.LongStage) (hf : G.NoEvenBelow 10) : ¬ G.HasCircuit 10 := by
  rintro ⟨v,c⟩
  have ba := ban_all H hf
  have out : ∀ b, G.Copy F10.rows b → Straight G F10 b → False := by
    intro b hb st
    have cl : Cloud G F10 b := fun e => ((by decide +kernel : F10 ≠ F10plus) e).elim
    have h := force_offer (P := F10) (by decide +kernel) H hf ba hb st cl (by decide +kernel)
    exact no_offer h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b,hb,cl⟩ := final10 H hf (away H hf) c out
  have nd : ∀ i < F10plus.rows.length, F10plus.depth i ≠ 2 := by decide +kernel
  have st : Straight G F10plus b := fun _ hi hd => (nd _ hi hd).elim
  have h := force_offer (P := F10plus) (by decide +kernel) H hf ba hb st (fun _ => cl)
    (by decide +kernel)
  exact no_offer h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Chroma.Ten

namespace Chroma.Frame
variable {V : Type} [DecidableEq V] {G : Frame V}

theorem LongStage.eight (h : G.LongStage) : G.HasCircuit 8 :=
  h.eight_ten.resolve_right (fun d => Ten.no_ten h d.1 d.2)

theorem four_of_eight [Fintype V]
    (a : ∀ H : Frame V, H.LongStage → H.HasCircuit 8 → False)
    (A : SimpleGraph V) [DecidableRel A.Adj] (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2 :=
  four_of_long (fun H hh => a H hh hh.eight) A h3 h

theorem eight_reduction [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.LongStage ∧ H.HasCircuit 8 := by
  obtain ⟨H,e,_⟩ := cubic_evens A h3 h hn
  exact ⟨H,e,e.eight⟩

end Chroma.Frame
end

/- OctCenter -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {k : ℕ}
    {R : Table} {f : ℕ → V} {x : V}

theorem Trouble.only_rare (t : Trouble G S x) (z : G.LongStage)
    (hs : S ⊆ G.verts) (non : S.Nonempty)
    (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) :
    ∃ a b, a ≠ b ∧ G.nb x \ S = {a,b} ∧ Rare (G.restrict (G.verts \ S)) a b := by
  obtain ⟨a,b,ne,e,ports,dis,bad⟩ := t
  have sub : G.verts \ S ⊂ G.verts := by
    obtain ⟨x,hx⟩ := non
    exact ⟨sdiff_subset,fun xx => (mem_sdiff.mp (xx (hs hx))).2 hx⟩
  have p : Whole.Light (G.restrict (G.verts \ S)) :=
    ⟨z.blocksThin sub hl hb,fun e => z.four_free e.lift_restrict⟩
  exact ⟨a,b,ne,e,(Whole.two_contacts hl (z.shade sub) hb p ports ne dis).resolve_left bad⟩

def countPorts (R : Table) := ∑ i ∈ range R.length, (3 - (typed R i).card)

theorem layout_size (hc : G.Cubic) (hs : S ⊆ G.verts) (m : (G.restrict S).Models R f)
    (hw : WellFormed R) : S.card = R.length ∧ G.cross S = countPorts R := by
  have hv : S = (range R.length).image f := (G.restrict_verts hs).symm.trans m.verts
  refine ⟨by rw [hv,card_image_of_injOn m.inj,card_range],?_⟩
  calc
    G.cross S = ∑ x ∈ (range R.length).image f, (G.nb x \ S).card := by rw [← hv]; rfl
    _ = countPorts R := by
      rw [sum_image m.inj]
      apply sum_congr rfl
      intro i hi
      have e := m.far_count hc hw (mem_range.mp hi)
      omega

def SingleFailure (G : Frame V) (k : ℕ) (S : Finset V) (f : ℕ → V) : Prop :=
  ∃ y, planY k = some y ∧ Trouble G S (f y) ∧
    ∃ a b, a ≠ b ∧ G.nb (f y) \ S = {a,b} ∧ Rare (G.restrict (G.verts \ S)) a b

theorem reduce_connected (z : G.LongStage) (hk : k < 83)
    (hs : S ⊆ G.verts) (m : (G.restrict S).Models (sheet k).rows f)
    (hl : (G.restrict (G.verts \ S)).Linked 1)
    (hb : ¬ (G.restrict (G.verts \ S)).Filled) :
    k = 58 ∨ SingleFailure G k S f := by
  by_cases eq : k = 58
  · exact .inl eq
  have h0 : k ≠ 0 := by
    rintro rfl
    obtain ⟨a,b⟩ := layout_size z.cubic hs m (chartWF (by decide))
    exact hb (z.fill_six hs (by rw [a]; decide +kernel) (by rw [a]; decide +kernel)
      (by rw [b]; decide +kernel))
  right
  cases he : planY k with
  | none => exact (out_dual z hs (by omega) m he h0 eq hk.ne hl hb).elim
  | some y =>
    have h := out_leaf z hs (by omega) m he
    have hy := (positive_table k (by omega) he).1
    exact ⟨y,he,h,h.only_rare z hs ⟨_,m.on_shore hy⟩ hl hb⟩

theorem opened (H : G.LongStage) (hk : k < 83) (pr : Prior G k) (left : KeptOut G k)
    (c : G.Copy (sheet k).core.rows f) :
    ∃ S g, S ⊆ G.verts ∧ (G.restrict S).Models (sheet k).rows g ∧
      ¬ (G.restrict (G.verts \ S)).Filled := by
  obtain ⟨out,tri⟩ := extra84 H (by omega : k < 84) pr left
  obtain ⟨sound,vers⟩ := models k (by omega)
  rcases grow H.cubic sound c with ⟨S,x,z⟩|⟨i,j,t,a,b,u,l,d,n,w,C⟩|⟨i,a,b,w,C⟩
  · exact ⟨_,_,z.sub,chart (by omega) z,fun he => H.least.bad (z.fill H.cubic vers he).paint⟩
  · exact (out i j t a b u l d n w C).elim
  exact (tri hk.ne i a b w C).elim

end Chroma.Oct
end

/- OctCases -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}
    {S : Finset V} {f : ℕ → V} {k y q : ℕ} {a b : V}
    {h : Bool} {v r : ℕ → V} {U : ℕ → Finset V}

structure Region (G : Frame V) (k : ℕ) (S : Finset V) (f : ℕ → V) : Prop where
  stage : G.LongStage
  index : k < 84
  prior : Prior G k
  sub : S ⊆ G.verts
  chart : (G.restrict S).Models (sheet k).rows f
  bad : ¬ (G.restrict (G.verts \ S)).Filled

structure Central (G : Frame V) (k : ℕ) (S : Finset V) (f : ℕ → V)
    (y : ℕ) (a b : V) (q : ℕ) (h : Bool) (v r : ℕ → V)
    (U : ℕ → Finset V) : Prop extends Region G k S f where
  root : planY k = some y
  linked : (G.restrict (G.verts \ S)).Linked 1
  ne : a ≠ b
  attached : G.nb (f y) \ S = {a,b}
  ports : Two (G.restrict (G.verts \ S)) a b
  avoid : ¬ Good (Panel (G.restrict (G.verts \ S)) a b)
  sides : Spread (G.restrict (G.verts \ S)) a b q h v r U
  outer : Outside G S (sheet k).rows f y a b (misses k)

theorem Region.center (p : Region G k S f) (hk : k < 83)
    (hl : (G.restrict (G.verts \ S)).Linked 1) :
    ∃ y a b q h v r U, Central G k S f y a b q h v r U := by
  have z := p.stage
  rcases reduce_connected z hk p.sub p.chart hl p.bad with rfl|⟨y,hy,t,_⟩
  · exact (out58 z p.prior p.sub p.chart hl p.bad).elim
  obtain ⟨a,b,ne,eq,pr,d,bad⟩ := t
  obtain ⟨yl,i,_,nb,_⟩ := positive_table k p.index hy
  have hd : (typed (sheet k).rows y).card = 1 := by rw [nb,card_singleton]
  have ht : G.verts \ S ⊂ G.verts := ⟨sdiff_subset,
    fun h => (mem_sdiff.mp (h (p.sub (p.chart.on_shore yl)))).2 (p.chart.on_shore yl)⟩
  have shade := z.shade ht
  have ok : Whole.Light (G.restrict (G.verts \ S)) :=
    ⟨z.blocksThin ht hl p.bad,fun e => z.four_free e.lift_restrict⟩
  have rr := (Whole.two_contacts hl shade p.bad ok pr ne d).resolve_left bad
  obtain ⟨q,h,v,hub⟩ := rr.hub hl ne pr d
  obtain ⟨r,U,sp⟩ := hub.spread hl shade pr
  exact ⟨_,_,_,_,_,_,_,_,p,hy,hl,ne,eq,pr,bad,sp,
    outside z p.sub p.chart (chartWF p.index) yl hd ne eq (masks p.index hy)⟩

theorem of_copy (z : G.LongStage) (hk : k < 83) (pr : Prior G k)
    (c : G.Copy (sheet k).core.rows v) : ∃ S f, Region G k S f := by
  obtain ⟨S,f,sub,m,bad⟩ := opened z hk pr (remove_kept z pr) c
  exact ⟨S,f,z,by omega,pr,sub,m,bad⟩

def Split (G : Frame V) : Prop :=
  ∃ k < 83, ∃ S f, Region G k S f ∧ ¬ (G.restrict (G.verts \ S)).Linked 1

def Remnant (G : Frame V) : Prop :=
  ∃ k S f y a b q h v r U, Central G k S f y a b q h v r U

theorem cases (z : G.LongStage) : Prior G 83 ∨ Split G ∨ Remnant G := by
  classical
  by_cases hn : ∃ k < 83, ∃ v, G.Copy (sheet k).core.rows v
  · let k := Nat.find hn
    obtain ⟨hk,u,c⟩ := Nat.find_spec hn
    have pr : Prior G k := fun j hj v m =>
      Nat.find_min hn hj ⟨lt_trans hj hk,v,m⟩
    obtain ⟨S,f,p⟩ := of_copy z hk pr c
    by_cases hl : (G.restrict (G.verts \ S)).Linked 1
    · exact .inr (.inr ⟨k,S,f,p.center hk hl⟩)
    exact .inr (.inl ⟨k,hk,S,f,p,hl⟩)
  exact .inl (fun j hj v m => hn ⟨j,hj,v,m⟩)

theorem eight_cases [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.LongStage ∧ H.HasCircuit 8 ∧ (Prior H 83 ∨ Split H ∨ Remnant H) := by
  obtain ⟨H,e,p⟩ := Frame.eight_reduction A h3 h hn
  exact ⟨H,e,p,cases e⟩

end Chroma.Oct
end

/- BareDef -/
section
namespace Chroma.Bare
open Finset Oct
variable {V : Type} [DecidableEq V]

structure Final (G : Frame V) : Prop extends G.LongStage where
  prior : Prior G 83
  bans : ∀ v, G.Circuit 8 v → ∀ i j t, G.HasEar 8 v i j t →
    4 ≤ t ∧ (t = 4 → arcGap 8 i j ≠ 3)
  touch : ∀ n, 4 ≤ n → n ≤ 8 → ∀ c, G.Circuit n c → ¬ G.Touches n c

structure Base (G : Frame V) (c y : ℕ → V) : Prop extends G.Circuit 8 c where
  out : ∀ i < 8, y i ∉ (range 8).image c
  spoke : ∀ i < 8, y i ∈ G.nb (c i)
  unique : ∀ i < 8, ∀ z ∈ G.nb (c i), z ∉ (range 8).image c → z = y i
  injY : Set.InjOn y (↑(range 8) : Set ℕ)
  apart : ∀ i < 8, ∀ j < 8, y j ∉ G.nb (y i)

def Mate (G : Frame V) (c y : ℕ → V) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∃ z ∉ (range 8).image c, z ∈ G.nb (y i) ∧ z ∈ G.nb (y j)

def Plain (G : Frame V) (y : ℕ → V) (i : ℕ) : Prop := ¬ G.HasTri (y i)

def Hot (G : Frame V) (y : ℕ → V) (i : ℕ) : Prop :=
  Plain G y i ∧ ∃ z ∈ G.nb (y i), G.HasTri z

def add (i j : ℕ) := (i+j) % 8

def Spin (c : ℕ → V) (i : ℕ) : ℕ → V := fun j => c (add (i+1) j)

def Naked (G : Frame V) (c y : ℕ → V) : Prop := Base G c y ∧ Plain G y 7

end Chroma.Bare
end

/- BareEnd -/
section
namespace Chroma.Bare
open Finset Oct

variable {V : Type} [DecidableEq V]

def board := (sheet 83).rows
def ports : List ℕ := [0,8,9,3,10,11,6,13,14]

structure Stage (G : Frame V) (c y : ℕ → V) (S : Finset V) (f : ℕ → V) : Prop where
  final : Final G
  naked : Naked G c y
  sub : S ⊆ G.verts
  model : (G.restrict S).Models board f
  main : ∀ i < 8, f i = c i
  root : f 8 = y 1 ∧ f 9 = y 2 ∧ f 10 = y 4 ∧ f 11 = y 5 ∧ f 12 = y 7

structure Fault (G : Frame V) (c y : ℕ → V) (S : Finset V) (f : ℕ → V)
    (B : Finset V) : Prop extends Stage G c y S f where
  off : B ⊆ G.verts \ S
  nonempty : B.Nonempty
  linked : (G.restrict B).Linked 1
  bad : ¬ (G.restrict B).Filled
  exit : ∀ x ∈ B, ∀ z ∈ G.nb x, z ∉ B → z ∈ S

abbrev Label := ℕ × ℕ

def Clean (d : Label) : Prop := d.1 ∈ ports ∧ d.2 ∈ ports ∧ d.1 ≤ d.2

def Meets (G : Frame V) (f : ℕ → V) (u w : V) (d : Label) : Prop :=
  Clean d ∧ (u = w ↔ d.1 = d.2) ∧ f d.1 ∈ G.nb w ∧ f d.2 ∈ G.nb w

structure Row (G : Frame V) (B : Finset V) (f : ℕ → V) (k q : ℕ)
    (u w : ℕ → V) (m : ℕ → Label) : Prop where
  pane : (G.restrict B).Pane k u w
  ring : q = 0 ∨ (k ≤ q ∧ (G.restrict B).Circuit q u)
  mark : ∀ i < k, Meets G f (u i) (w i) (m i)

end Chroma.Bare
end

/- BareDrawDef -/
section
namespace Chroma.Bare
open Finset

namespace Draw

/-- Append one directed incidence. The old order of the row is retained. -/
def note (R : Table) (a b : ℕ) : Table := R.set a (R.getD a [] ++ [b])

/-- The two incidences of an edge of the enlarged table. -/
def join (R : Table) (a b : ℕ) : Table := note (note R a b) b a

/-- Adjoin one trivalent vertex with prescribed old neighbours. -/
def star (R : Table) (a b c : ℕ) : Table :=
  let n := R.length
  note (note (note (R ++ [[a,b,c]]) a n) b n) c n

/-- Incidences in the strand, in traversal order, including the optional closing edge. -/
def links (a n q i : ℕ) : List ℕ :=
  (if i = 0 then [] else [a+(i-1)]) ++
  (if i+1 < n then [a+(i+1)] else []) ++
  (if q = 0 then [] else if i = 0 then [a+(n-1)] else if i+1 = n then [a] else [])

def strand (R : Table) (k q : ℕ) : Table :=
  R ++ (List.range (max k q)).map (links R.length (max k q) q)

/-- Repeated entries denote a direct contact. Only a split contact creates a vertex. -/
def mark (a : ℕ) (R : Table) (z : ℕ × Label) : Table :=
  if z.2.1 = z.2.2 then join R (a+z.1) z.2.1 else star R (a+z.1) z.2.1 z.2.2

end Draw

/-- Start a new strand after all previous vertices. Positions may be listed in any order. -/
def drawOnto (R : Table) (k q : ℕ) (l : List (ℕ × Label)) : Table :=
  l.foldl (Draw.mark R.length) (Draw.strand R k q)

def drawOn (k q : ℕ) (l : List (ℕ × Label)) : Table :=
  drawOnto board k q l

def draw (k q : ℕ) (l : List Label) : Table :=
  drawOn k q (l.mapIdx fun i d => (i,d))

variable {V : Type} [DecidableEq V] {G : Frame V} {B : Finset V}
  {f u w : ℕ → V} {m : ℕ → Label} {k q : ℕ}

/-- On forgetting the closing edge, any initial segment of a row is a row. -/
theorem Row.takeRow (r : Row G B f k q u w m) {j : ℕ} (hj : j ≤ k) :
    Row G B f j 0 u w m where
  pane := {
    mem := fun i hi => r.pane.mem i (hi.trans_le hj)
    inj := fun _ hi _ ht => r.pane.inj (range_mono hj hi) (range_mono hj ht)
    edge := fun i hi => r.pane.edge i (hi.trans_le hj)
    contact := fun i hi => r.pane.contact i (hi.trans_le hj) }
  ring := .inl rfl
  mark := fun i hi => r.mark i (hi.trans_le hj)

end Chroma.Bare
end

/- BareLayout -/
section
/-! Keeping the neighbour indices in range lets us add vertices without losing
old incidences when we extend the labelling function. -/

namespace Chroma.Bare.Draw
open Finset

variable {V : Type} {G : Frame V} {R T : Table} {v u : ℕ → V}
  {a b c k q i : ℕ} {x : V}

structure Layout (G : Frame V) (R : Table) (v : ℕ → V) : Prop where
  mem : ∀ i < R.length, v i ∈ G.verts
  inj : ∀ i < R.length, ∀ j < R.length, v i = v j → i = j
  edge : ∀ i < R.length, ∀ j ∈ R[i]?.getD [], j < R.length ∧ v j ∈ G.nb (v i)

theorem Layout.copy [DecidableEq V] (p : Layout G R v) : G.Copy R v := by
  refine ⟨?_, fun i hi j hj => p.inj i (mem_range.mp hi) j (mem_range.mp hj), ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact p.mem i (mem_range.mp hi)
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (p.edge i hi j (List.mem_toFinset.mp hj)).2

theorem note_length (R : Table) (a b : ℕ) : (note R a b).length = R.length := by
  simp [note]

theorem join_length (R : Table) (a b : ℕ) : (join R a b).length = R.length := by
  simp only [join,note_length]

theorem star_length (R : Table) (a b c : ℕ) : (star R a b c).length = R.length + 1 := by
  simp [star,note_length]

theorem strand_length (R : Table) (k q : ℕ) :
    (strand R k q).length = R.length + max k q := by
  simp [strand]

theorem Layout.note (p : Layout G R v) (ha : a < R.length) (hb : b < R.length)
    (e : v b ∈ G.nb (v a)) : Layout G (Draw.note R a b) v := by
  refine ⟨by rw [note_length]; exact p.mem,by rw [note_length]; exact p.inj,?_⟩
  intro i hi j hj
  rw [note_length] at hi ⊢
  rw [List.getElem?_eq_getElem (by rw [note_length]; exact hi)] at hj
  simp only [Draw.note,List.getElem_set,Option.getD_some] at hj
  by_cases h : a = i
  · subst i
    simp only [ite_true,List.mem_append,List.mem_singleton] at hj
    rcases hj with old | rfl
    · exact p.edge a ha j old
    exact ⟨hb,e⟩
  rw [ite_eq_right h] at hj
  apply p.edge i hi j
  rw [List.getElem?_eq_getElem hi]
  exact hj

theorem Layout.join (p : Layout G R v) (ha : a < R.length) (hb : b < R.length)
    (e : v b ∈ G.nb (v a)) : Layout G (Draw.join R a b) v :=
  (p.note ha hb e).note (by rw [note_length]; exact hb) (by rw [note_length]; exact ha) (G.symm e)

def extend (n : ℕ) (v u : ℕ → V) (i : ℕ) : V :=
  if i < n then v i else u (i-n)

theorem old (h : i < a) : extend a v u i = v i := ite_eq_left h

theorem new (a i : ℕ) : extend a v u (a+i) = u i := by simp [extend]

theorem Layout.append (p : Layout G R v)
    (mem : ∀ i < T.length, u i ∈ G.verts)
    (inj : ∀ i < T.length, ∀ j < T.length, u i = u j → i = j)
    (sep : ∀ i < T.length, ∀ j < R.length, u i ≠ v j)
    (edge : ∀ i < T.length, ∀ j ∈ T[i]?.getD [],
      j < R.length + T.length ∧ extend R.length v u j ∈ G.nb (u i)) :
    Layout G (R ++ T) (extend R.length v u) := by
  constructor
  · intro i hi
    rw [List.length_append] at hi
    unfold extend
    split
    · exact p.mem i (by omega)
    exact mem _ (by omega)
  · intro i hi j hj e
    rw [List.length_append] at hi hj
    unfold extend at e
    split_ifs at e with s t t
    · exact p.inj i s j t e
    · exact (sep _ (by omega) _ s e.symm).elim
    · exact (sep _ (by omega) _ t e).elim
    have := inj _ (by omega) _ (by omega) e
    omega
  intro i hi j hj
  rw [List.length_append] at hi ⊢
  by_cases h : i < R.length
  · rw [List.getElem?_append_left h] at hj
    obtain ⟨lt,adj⟩ := p.edge i h j hj
    rw [old h,old lt]
    exact ⟨by omega,adj⟩
  rw [List.getElem?_append_right (by omega)] at hj
  rw [show extend R.length v u i = u (i-R.length) from ite_eq_right h]
  exact edge _ (by omega) j hj

theorem Layout.star (p : Layout G R v)
    (fresh : ∀ j < R.length, x ≠ v j)
    (ha : a < R.length) (hb : b < R.length) (hc : c < R.length)
    (ea : v a ∈ G.nb x) (eb : v b ∈ G.nb x) (ec : v c ∈ G.nb x) :
    Layout G (Draw.star R a b c) (extend R.length v (fun _ => x)) := by
  let w := extend R.length v (fun _ => x)
  have h : Layout G (R ++ [[a,b,c]]) w := by
    refine p.append (fun _ _ => G.src ea) ?_ (fun _ _ => fresh) ?_
    · intro i hi j hj _
      change i < 1 at hi
      change j < 1 at hj
      omega
    intro i hi j hj
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    simp at hj
    rcases hj with rfl | rfl | rfl
    · rw [old ha]
      exact ⟨by omega,ea⟩
    · rw [old hb]
      exact ⟨by omega,eb⟩
    rw [old hc]
    exact ⟨by omega,ec⟩
  have hx : w R.length = x := new R.length 0
  have e {j : ℕ} (hj : j < R.length) (he : v j ∈ G.nb x) :
      w R.length ∈ G.nb (w j) := by
    rw [hx,show w j = v j from old hj]
    exact G.symm he
  have h₁ := h.note (by simp; omega) (by simp) (e ha ea)
  have h₂ := h₁.note (by simp [note_length]; omega) (by simp [note_length]) (e hb eb)
  exact h₂.note (by simp [note_length]; omega) (by simp [note_length]) (e hc ec)

theorem Layout.isolated (p : Layout G R v) (mem : x ∈ G.verts)
    (fresh : ∀ j < R.length, x ≠ v j) :
    Layout G (R ++ [[]]) (extend R.length v (fun _ => x)) := by
  refine p.append (fun _ _ => mem) ?_ (fun _ _ => fresh) ?_
  · intro i hi j hj _
    change i < 1 at hi
    change j < 1 at hj
    omega
  intro i hi j hj
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  simp at hj

end Chroma.Bare.Draw

namespace Chroma.Bare.Draw

variable {V : Type} {G : Frame V} {R : Table} {v u : ℕ → V}
  {a k n q i j : ℕ}

theorem links_edge (e : ∀ t, t+1 < n → u (t+1) ∈ G.nb (u t))
    (cl : q ≠ 0 → 0 < n → u 0 ∈ G.nb (u (n-1)))
    (hi : i < n) (hj : j ∈ links a n q i) :
    ∃ t < n, j = a+t ∧ u t ∈ G.nb (u i) := by
  rcases List.mem_append.mp hj with old | last
  · rcases List.mem_append.mp old with pre | post
    · split at pre
      · contradiction
      refine ⟨i-1,by omega,List.mem_singleton.mp pre,G.symm ?_⟩
      have z := e (i-1) (by omega)
      rwa [show i-1+1=i by omega] at z
    split at post
    · exact ⟨i+1,by omega,List.mem_singleton.mp post,e i (by omega)⟩
    contradiction
  split at last
  · contradiction
  rename_i nq
  split at last
  · subst i
    exact ⟨n-1,by omega,List.mem_singleton.mp last,G.symm (cl nq hi)⟩
  split at last
  · rw [show i = n-1 by omega]
    exact ⟨0,by omega,List.mem_singleton.mp last,cl nq (by omega)⟩
  contradiction

theorem Layout.strand (p : Layout G R v)
    (mem : ∀ i < max k q, u i ∈ G.verts)
    (inj : ∀ i < max k q, ∀ j < max k q, u i = u j → i = j)
    (sep : ∀ i < max k q, ∀ j < R.length, u i ≠ v j)
    (edge : ∀ i, i+1 < max k q → u (i+1) ∈ G.nb (u i))
    (cl : q ≠ 0 → 0 < max k q → u 0 ∈ G.nb (u (max k q-1))) :
    Layout G (Draw.strand R k q) (extend R.length v u) := by
  unfold Draw.strand
  refine p.append (by simpa using mem) (by simpa using inj) (by simpa using sep) ?_
  intro i hi j hj
  simp only [List.length_map,List.length_range] at hi ⊢
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi),List.getElem_range] at hj
  obtain ⟨t,ht,rfl,h⟩ := links_edge (a := R.length) edge cl hi hj
  rw [new]
  exact ⟨by omega,h⟩

end Chroma.Bare.Draw
end

/- BareDrawing -/
section
namespace Chroma.Bare
open Finset Draw

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w v g : ℕ → V} {m : ℕ → Label} {k q i j : ℕ}

namespace Draw

/-- The support includes the unmarked part of a circuit as well as all contacts. -/
def reach (k q : ℕ) (u w : ℕ → V) : Finset V :=
  (range (max k q)).image u ∪ (range k).image w

theorem reach_u (hi : i < max k q) : u i ∈ reach k q u w :=
  mem_union_left _ (mem_image_of_mem u (mem_range.mpr hi))

theorem reach_w (hi : i < k) : w i ∈ reach k q u w :=
  mem_union_right _ (mem_image_of_mem w (mem_range.mpr hi))

/-- An extension preserving every old position, with a bound on the set of new vertices. -/
structure More (G : Frame V) (D : Finset V) (R T : Table) (v g : ℕ → V) : Prop where
  layout : Layout G T g
  size : R.length ≤ T.length
  keep : ∀ i < R.length, g i = v i
  tail : ∀ i < T.length, R.length ≤ i → g i ∈ D

variable {R T U : Table} {D E : Finset V} {a : ℕ}

omit [DecidableEq V] in
theorem More.trans (p : More G D R T v g) (h : More G E T U g u)
    (sub : D ⊆ E) : More G E R U v u := by
  refine ⟨h.layout,p.size.trans h.size,fun i hi =>
    (h.keep i (hi.trans_le p.size)).trans (p.keep i hi),?_⟩
  intro i hi lo
  rcases lt_or_ge i T.length with lt | ge
  · rw [h.keep i lt]
    exact sub (p.tail i lt lo)
  exact h.tail i hi ge

omit [DecidableEq V] in
theorem More.refl (p : Layout G R v) : More G D R R v v :=
  ⟨p,le_rfl,fun _ _ => rfl,fun _ hi lo => (hi.not_ge lo).elim⟩

theorem port_lt {x : ℕ} (h : x ∈ ports) : x < board.length := by
  have : ∀ i ∈ ports, i < board.length := by decide +kernel
  exact this x h

theorem board_well : WellFormed board := by
  unfold WellFormed
  exact of_decide_eq_true (by decide +kernel)

end Draw

theorem Stage.layout (p : Stage G c y S f) : Layout G board f := by
  constructor
  · intro i hi
    have h : f i ∈ (G.restrict S).verts := by
      rw [p.model.verts]
      exact mem_image_of_mem f (mem_range.mpr hi)
    exact (mem_inter.mp h).1
  · intro i hi j hj
    exact p.model.inj (mem_range.mpr hi) (mem_range.mpr hj)
  intro i hi j hj
  have m : j ∈ typed board i := List.mem_toFinset.mpr hj
  refine ⟨mem_range.mp (board_well i hi m),G.restrict_sub S _ ?_⟩
  rw [p.model.nb i hi]
  exact mem_image_of_mem f m

theorem Fault.fresh_board (F : Fault G c y S f B) {x : V} (hx : x ∈ B) :
    ∀ i < board.length, x ≠ f i := by
  rintro i hi rfl
  have h : f i ∈ (G.restrict S).verts := by
    rw [F.model.verts]
    exact mem_image_of_mem f (mem_range.mpr hi)
  exact (mem_sdiff.mp (F.off hx)).2 (mem_inter.mp h).2

theorem Fault.draw_star (F : Fault G c y S f B) {x : V} (hx : x ∈ B)
    {i j t : ℕ} (hi : i ∈ ports) (hj : j ∈ ports) (ht : t ∈ ports)
    (ei : f i ∈ G.nb x) (ej : f j ∈ G.nb x) (et : f t ∈ G.nb x) :
    ∃ g, G.Copy (Draw.star board i j t) g :=
  ⟨_,(F.layout.star (F.fresh_board hx) (port_lt hi) (port_lt hj) (port_lt ht) ei ej et).copy⟩

namespace Draw
open OS

theorem spine_mem (r : Row G B f k q u w m) (hi : i < max k q) :
    u i ∈ (G.restrict B).verts := by
  rcases r.ring with h | ⟨le,h⟩
  · exact r.pane.mem i (by omega)
  exact (G.restrict B).src (h.edge i (by omega))

theorem in_B (r : Row G B f k q u w m) : reach k q u w ⊆ B := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (mem_inter.mp (spine_mem r (mem_range.mp ht))).2
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  exact (mem_inter.mp (r.pane.w_mem (mem_range.mp ht))).2

theorem spine_inj (r : Row G B f k q u w m)
    (hi : i < max k q) (hj : j < max k q) (e : u i = u j) : i = j := by
  rcases r.ring with h | ⟨le,h⟩
  · exact r.pane.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
  exact h.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e

theorem spine_edge (r : Row G B f k q u w m) (hi : i+1 < max k q) :
    u (i+1) ∈ G.nb (u i) := by
  apply G.restrict_sub B
  rcases r.ring with h | ⟨le,h⟩
  · exact r.pane.edge i (by omega)
  have z := h.edge i (by omega)
  rwa [roll,ite_eq_left (by omega)] at z

theorem spine_closing (r : Row G B f k q u w m) (nq : q ≠ 0) :
    u 0 ∈ G.nb (u (max k q-1)) := by
  obtain ⟨le,h⟩ := r.ring.resolve_left nq
  have z := h.edge (max k q-1) (by omega)
  rw [roll,ite_eq_right (by omega)] at z
  exact G.restrict_sub B _ z

theorem leaf_fresh (r : Row G B f k q u w m) (hi : i < k)
    (hne : w i ≠ u i) (hj : j < max k q) : w i ≠ u j := by
  rcases r.ring with h | ⟨le,h⟩
  · exact r.pane.w_ne_v hi (by omega) hne
  exact (r.pane.contact i hi).off_circuit hne h (by omega)

variable {R : Table} {a : ℕ} {z : ℕ × Label}

/-- Attach a single mark. No unused position is allocated for a direct contact. -/
theorem place (r : Row G B f k q u w m) (p : Layout G R v)
    (len : board.length ≤ a) (room : a+k ≤ R.length)
    (base : ∀ i < board.length, v i = f i)
    (spine : ∀ i < k, v (a+i) = u i)
    (hz : z.1 < k ∧ z.2 = m z.1)
    (fresh : w z.1 ≠ u z.1 → ∀ j < R.length, w z.1 ≠ v j) :
    ∃ g, More G {w z.1} R (mark a R z) v g := by
  have h : Meets G f (u z.1) (w z.1) z.2 := hz.2.symm ▸ r.mark _ hz.1
  have ha := port_lt h.1.1
  have hb := port_lt h.1.2.1
  have hx : a+z.1 < R.length := by omega
  have ea : v z.2.1 ∈ G.nb (w z.1) := by rw [base _ ha]; exact h.2.2.1
  have eb : v z.2.2 ∈ G.nb (w z.1) := by rw [base _ hb]; exact h.2.2.2
  unfold mark
  split
  · rename_i e
    rw [← h.2.1.mpr e,← spine _ hz.1] at ea
    refine ⟨v,p.join hx (by omega) ea,by rw [join_length],fun _ _ => rfl,?_⟩
    intro i hi lo
    rw [join_length] at hi
    omega
  rename_i e
  have ne : w z.1 ≠ u z.1 := fun d => e (h.2.1.mp d.symm)
  have ex : v (a+z.1) ∈ G.nb (w z.1) := by
    rw [spine _ hz.1]
    exact G.symm (G.restrict_sub B _ ((r.pane.contact z.1 hz.1).leaf ne).1)
  refine ⟨_,p.star (fresh ne) hx (by omega) (by omega) ex ea eb,
    by rw [star_length]; omega,fun _ hi => old hi,?_⟩
  intro i hi lo
  rw [star_length] at hi
  rw [show i = R.length by omega,mem_singleton]
  exact new _ 0

end Draw
end Chroma.Bare
end

/- BareChange -/
section
namespace Chroma.Bare

/-- Reflect the octagon across vertices 3 and 7, and independently interchange
the two leaves at vertex 12. -/
def changePort (ref ab : Bool) (i : ℕ) : ℕ :=
  if i < 13 then
    if ref then
      if i < 7 then 6 - i else if 8 ≤ i ∧ i < 12 then 19 - i else i
    else i
  else if ab ∧ i < 15 then 27 - i else i

/-- Return the two ports in increasing order even when the permutation
has interchanged their order. Equal ports encode a direct contact. -/
def changeLabel (ref ab : Bool) (x : Label) : Label :=
  let a := changePort ref ab x.1
  let b := changePort ref ab x.2
  if a ≤ b then (a,b) else (b,a)

end Chroma.Bare
end

/- BareRev -/
section
namespace Chroma.Bare
open Finset OS
variable {V : Type} {G : Frame V} {q k : ℕ} {u w c y f : ℕ → V}

private theorem cycle_reindex (C : G.Circuit q u) (p : ℕ → ℕ)
    (bound : ∀ j < q, p j < q)
    (inj : ∀ i < q, ∀ j < q, p i = p j → i = j)
    (next : ∀ i < q, p (roll q i) = roll q (p i) ∨ roll q (p (roll q i)) = p i) :
    G.Circuit q (u ∘ p) := by
  refine ⟨C.size,?_,?_⟩
  · intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact inj i hi' j hj' (C.inj (mem_range.mpr (bound i hi')) (mem_range.mpr (bound j hj')) eq)
  intro i hi
  change u (p (roll q i)) ∈ G.nb (u (p i))
  rcases next i hi with e|e
  · rw [e]
    exact C.edge _ (bound i hi)
  rw [← e]
  exact G.symm (C.edge _ (bound _ (roll_lt C.pos i)))

variable [DecidableEq V] {B S : Finset V} {m : ℕ → Label}

theorem Row.drop_ring (r : Row G B f k q u w m) : Row G B f k 0 u w m :=
  ⟨r.pane,.inl rfl,r.mark⟩

/-- Extend the change of indices on a pane to the full cycle, when present.
The function for the cycle need only agree on the new pane. -/
private theorem Row.reindex (r : Row G B f k q u w m) {t : ℕ} (ht : t ≤ k) (a : ℕ → ℕ)
    (bound : ∀ i < t, a i < k)
    (inj : ∀ i < t, ∀ j < t, a i = a j → i = j)
    (step : ∀ i, i+1 < t → a (i+1) = a i+1 ∨ a i = a (i+1)+1)
    (extend : k ≤ q → (G.restrict B).Circuit q u →
      ∃ u', (G.restrict B).Circuit q u' ∧ ∀ i < t, u' i = u (a i)) :
    ∃ u' w', Row G B f t q u' w' (fun i => m (a i)) := by
  have ex : ∃ u', (q = 0 ∨ t ≤ q ∧ (G.restrict B).Circuit q u') ∧
      ∀ i < t, u' i = u (a i) := by
    rcases r.ring with z|⟨l,C⟩
    · exact ⟨u ∘ a,.inl z,fun _ _ => rfl⟩
    obtain ⟨u',C',hu⟩ := extend l C
    exact ⟨u',.inr ⟨le_trans ht l,C'⟩,hu⟩
  obtain ⟨u',hr,hu⟩ := ex
  refine ⟨u',w ∘ a,⟨?_,?_,?_,?_⟩,hr,?_⟩
  · intro i hi
    rw [hu i hi]
    exact r.pane.mem _ (bound i hi)
  · intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [hu i hi',hu j hj'] at eq
    exact inj i hi' j hj' (r.pane.inj (mem_range.mpr (bound i hi')) (mem_range.mpr (bound j hj')) eq)
  · intro i hi
    have h : i < t := by omega
    rw [hu i h,hu (i+1) hi]
    rcases step i hi with e|e
    · rw [e]
      exact r.pane.edge _ (e ▸ bound _ hi)
    rw [e]
    exact (G.restrict B).symm (r.pane.edge _ (e ▸ bound _ h))
  · intro i hi
    rw [hu i hi]
    exact r.pane.contact _ (bound i hi)
  intro i hi
  rw [hu i hi]
  exact r.mark _ (bound i hi)

theorem Row.slice (r : Row G B f k q u w m) (i t : ℕ) (h : i+t ≤ k) :
    ∃ u' w', Row G B f t q u' w' (fun j => m (i+j)) := by
  refine r.reindex (by omega) (fun j => i+j) (by intros; omega)
    (by intros; omega) (fun j _ => .inl (Nat.add_assoc i j 1).symm) ?_
  intro l C
  let p := fun j => if i+j < q then i+j else i+j-q
  refine ⟨u ∘ p,cycle_reindex C p ?_ ?_ ?_,?_⟩
  · intro j hj
    unfold p
    split <;> omega
  · intro j hj a ha eq
    unfold p at eq
    split_ifs at eq <;> omega
  · intro j hj
    left
    unfold p roll
    split_ifs <;> omega
  intro j hj
  exact congrArg u (ite_eq_left (by omega) : p j = i+j)

theorem Row.reverse (r : Row G B f k q u w m) :
    ∃ u' w', Row G B f k q u' w' (fun j => m (k-1-j)) := by
  refine r.reindex le_rfl (fun j => k-1-j) (by intros; omega)
    (by intros; omega) (by intros; right; omega) ?_
  intro l C
  let p := fun j => if j < k then k-1-j else q+k-1-j
  refine ⟨u ∘ p,cycle_reindex C p ?_ ?_ ?_,?_⟩
  · intro j hj
    unfold p
    split <;> omega
  · intro j hj a ha eq
    unfold p at eq
    split_ifs at eq <;> omega
  · intro j hj
    right
    unfold p roll
    split_ifs <;> omega
  intro j hj
  exact congrArg u (ite_eq_left hj : p j = k-1-j)

private theorem main_perm (ref ab : Bool) :
    ∀ i < 8, changePort ref ab i < 8 ∧ changePort ref ab (changePort ref ab i) = i ∧
      (changePort ref ab (roll 8 i) = roll 8 (changePort ref ab i) ∨
        roll 8 (changePort ref ab (roll 8 i)) = changePort ref ab i) := by
  cases ref <;> cases ab <;> decide +kernel

private theorem board_perm (ref ab : Bool) :
    Short.Renames board board (changePort ref ab) := by
  cases ref <;> cases ab <;> decide +kernel

private theorem ports_perm (ref ab : Bool) :
    ∀ i ∈ ports, changePort ref ab i ∈ ports ∧ changePort ref ab (changePort ref ab i) = i := by
  cases ref <;> cases ab <;> decide +kernel

private theorem Naked.change (n : Naked G c y) (ref ab : Bool) :
    Naked G (c ∘ changePort ref ab) (y ∘ changePort ref ab) := by
  let p := changePort ref ab
  have h : ∀ i < 8, p i < 8 := fun i hi => (main_perm ref ab i hi).1
  have inv : ∀ i < 8, p (p i) = i := fun i hi => (main_perm ref ab i hi).2.1
  have inj : ∀ i < 8, ∀ j < 8, p i = p j → i = j := by
    intro i hi j hj eq
    exact (inv _ hi).symm.trans ((congrArg p eq).trans (inv _ hj))
  have im : (range 8).image (c ∘ p) = (range 8).image c := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem c (mem_range.mpr (h i (mem_range.mp hi)))
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    exact mem_image.mpr ⟨p i,mem_range.mpr (h i hi'),congrArg c (inv _ hi')⟩
  have C := cycle_reindex n.1.toCircuit p h inj (fun i hi => (main_perm ref ab i hi).2.2)
  refine ⟨⟨C,?_,fun i hi => n.1.spoke _ (h i hi),?_,?_,
    fun i hi j hj => n.1.apart _ (h i hi) _ (h j hj)⟩,?_⟩
  · intro i hi
    rw [im]
    exact n.1.out _ (h i hi)
  · intro i hi z hz ho
    rw [im] at ho
    exact n.1.unique _ (h i hi) z hz ho
  · intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact inj i hi' j hj' (n.1.injY (mem_range.mpr (h i hi')) (mem_range.mpr (h j hj')) eq)
  change ¬ G.HasTri (y (p 7))
  rw [show p 7 = 7 by unfold p; cases ref <;> cases ab <;> rfl]
  exact n.2

theorem Fault.change (F : Fault G c y S f B) (ref ab : Bool) :
    Fault G (c ∘ changePort ref ab) (y ∘ changePort ref ab) S (f ∘ changePort ref ab) B := by
  refine ⟨⟨F.final,F.naked.change ref ab,F.sub,F.model.rename (board_perm ref ab),
    fun i hi => F.main _ (main_perm ref ab i hi).1,?_⟩,F.off,F.nonempty,F.linked,F.bad,F.exit⟩
  obtain ⟨a,b,d,e,g⟩ := F.root
  cases ref
  · cases ab <;> exact ⟨a,b,d,e,g⟩
  cases ab <;> exact ⟨e,d,b,a,g⟩

omit [DecidableEq V] in
private theorem Meets.change {v z : V} {d : Label} (r : Meets G f v z d) (ref ab : Bool) :
    Meets G (f ∘ changePort ref ab) v z (changeLabel ref ab d) := by
  let p := changePort ref ab
  obtain ⟨ha,ia⟩ := ports_perm ref ab d.1 r.1.1
  obtain ⟨hb,ib⟩ := ports_perm ref ab d.2 r.1.2.1
  have eq : v = z ↔ p d.1 = p d.2 := r.2.1.trans
    ⟨congrArg p, fun h => ia.symm.trans ((congrArg p h).trans ib)⟩
  have a : (f ∘ p) (p d.1) ∈ G.nb z := by
    rw [Function.comp_apply,show p (p d.1) = d.1 from ia]
    exact r.2.2.1
  have b : (f ∘ p) (p d.2) ∈ G.nb z := by
    rw [Function.comp_apply,show p (p d.2) = d.2 from ib]
    exact r.2.2.2
  dsimp only [changeLabel]
  split
  · rename_i le
    exact ⟨⟨ha,hb,le⟩,eq,a,b⟩
  rename_i gt
  exact ⟨⟨hb,ha,le_of_not_ge gt⟩,eq.trans eq_comm,b,a⟩

theorem Fault.transform (F : Fault G c y S f B) (r : Row G B f k q u w m)
    (ref ab rev : Bool) :
    ∃ c' y' f' u' w', Fault G c' y' S f' B ∧
      Row G B f' k q u' w' (fun i => changeLabel ref ab (m (if rev then k-1-i else i))) := by
  have ex : ∃ u' w', Row G B f k q u' w' (fun i => m (if rev then k-1-i else i)) := by
    cases rev
    · exact ⟨u,w,r⟩
    exact r.reverse
  obtain ⟨u',w',r'⟩ := ex
  exact ⟨_,_,_,u',w',F.change ref ab,r'.pane,r'.ring,
    fun i hi => (r'.mark i hi).change ref ab⟩

end Chroma.Bare
end

/- BareDraw -/
section
namespace Chroma.Bare
open Finset Draw

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w v : ℕ → V} {m : ℕ → Label} {k q t : ℕ}
  {R : Table} {a : ℕ} {l : List (ℕ × Label)}

namespace Draw

/-- The unplaced leaves remain fresh at every step, in any order. -/
theorem finish (r : Row G B f k q u w m) (p : Layout G R v)
    (len : board.length ≤ a) (room : a+k ≤ R.length)
    (base : ∀ i < board.length, v i = f i)
    (spine : ∀ i < k, v (a+i) = u i)
    (nd : (l.map Prod.fst).Nodup) (h : ∀ z ∈ l, z.1 < k ∧ z.2 = m z.1)
    (fresh : ∀ z ∈ l, w z.1 ≠ u z.1 → ∀ j < R.length, w z.1 ≠ v j) :
    ∃ g, More G (reach k q u w) R (l.foldl (mark a) R) v g := by
  induction l generalizing R v with
  | nil => exact ⟨_,More.refl p⟩
  | cons z l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have hz := h z (List.mem_cons_self ..)
    obtain ⟨g,pg⟩ := place r p len room base spine hz (fresh z (List.mem_cons_self ..))
    have keep := pg.keep
    have big := pg.size
    obtain ⟨y,py⟩ := ih pg.layout (room.trans big)
      (fun i hi => (keep i (by omega)).trans (base i hi))
      (fun i hi => (keep _ (by omega)).trans (spine i hi)) nd.2
      (fun t ht => h t (List.mem_cons_of_mem _ ht)) (by
        intro t ht ne j hj eq
        rcases lt_or_ge j R.length with lt | ge
        · rw [keep j lt] at eq
          exact fresh t (List.mem_cons_of_mem _ ht) ne j lt eq
        have tg := eq.trans (mem_singleton.mp (pg.tail j hj ge))
        have st := (h t (List.mem_cons_of_mem _ ht)).1
        have e := r.pane.w_inj (mem_range.mpr st) (mem_range.mpr hz.1) tg
        exact nd.1 (List.mem_map.mpr ⟨t,ht,e⟩))
    exact ⟨y,pg.trans py (singleton_subset_iff.mpr (reach_w hz.1))⟩

/-- Append a row to a previously drawn copy carrying the original board in front. -/
theorem enlarge (r : Row G B f k q u w m) (p : Layout G R v)
    (len : board.length ≤ R.length) (base : ∀ i < board.length, v i = f i)
    (sep : ∀ x ∈ reach k q u w, ∀ j < R.length, x ≠ v j)
    (nd : (l.map Prod.fst).Nodup) (h : ∀ z ∈ l, z.1 < k ∧ z.2 = m z.1) :
    ∃ g, More G (reach k q u w) R (drawOnto R k q l) v g ∧
      R.length + max k q ≤ (drawOnto R k q l).length ∧
      ∀ i < max k q, g (R.length+i) = u i := by
  have st : More G (reach k q u w) R (strand R k q) v (extend R.length v u) := by
    refine ⟨p.strand (fun _ hi => (mem_inter.mp (spine_mem r hi)).1)
      (fun _ hi _ hj => spine_inj r hi hj) (fun _ hi => sep _ (reach_u hi))
      (fun _ hi => spine_edge r hi) (fun nq _ => spine_closing r nq),
      by rw [strand_length]; omega,fun _ hi => old hi,?_⟩
    intro i hi lo
    rw [strand_length] at hi
    rw [extend,ite_eq_right (not_lt.mpr lo)]
    exact reach_u (by omega)
  obtain ⟨g,pg⟩ := finish r st.layout len
    (by rw [strand_length]; omega) (fun i hi => (old (hi.trans_le len)).trans (base i hi))
    (fun i _ => new _ i) nd h (by
      intro z hz ne j hj
      have t := (h z hz).1
      rw [strand_length] at hj
      unfold extend
      split
      · exact sep _ (reach_w t) j (by omega)
      exact leaf_fresh r t ne (by omega))
  refine ⟨g,st.trans pg (by exact fun _ h => h),by rw [← strand_length]; exact pg.size,?_⟩
  intro i hi
  rw [pg.keep _ (by rw [strand_length]; omega),new]

theorem enumerate (t : ℕ) (m : ℕ → Label) :
    (((List.range t).map m).mapIdx fun i d => (i,d)) =
      (List.range t).map (fun i => (i,m i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem order (t : ℕ) (m : ℕ → Label) :
    (((List.range t).map (fun i => (i,m i))).map Prod.fst).Nodup := by
  simpa [List.map_map,Function.comp_def] using List.nodup_range (n := t)

theorem listed (m : ℕ → Label) (ht : t ≤ k) :
    ∀ z ∈ (List.range t).map (fun i => (i,m i)), z.1 < k ∧ z.2 = m z.1 := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact ⟨(List.mem_range.mp hi).trans_le ht,rfl⟩

end Draw

theorem Fault.drawOn_more (F : Fault G c y S f B) (r : Row G B f k q u w m)
    (nd : (l.map Prod.fst).Nodup) (h : ∀ z ∈ l, z.1 < k ∧ z.2 = m z.1) :
    ∃ g, More G (reach k q u w) board (drawOn k q l) f g ∧
      board.length + max k q ≤ (drawOn k q l).length ∧
      ∀ i < max k q, g (board.length+i) = u i :=
  enlarge r F.layout le_rfl (fun _ _ => rfl)
    (fun _ hx => F.fresh_board (in_B r hx)) nd h

theorem Fault.drawOn_copy (F : Fault G c y S f B) (r : Row G B f k q u w m)
    (nd : (l.map Prod.fst).Nodup) (h : ∀ z ∈ l, z.1 < k ∧ z.2 = m z.1) :
    ∃ g, G.Copy (drawOn k q l) g := by
  obtain ⟨g,p,_⟩ := F.drawOn_more r nd h
  exact ⟨g,p.layout.copy⟩

theorem Fault.draw_more (F : Fault G c y S f B) (r : Row G B f k q u w m) (ht : t ≤ k) :
    ∃ g, More G (reach k q u w) board (draw k q ((List.range t).map m)) f g ∧
      board.length + max k q ≤ (draw k q ((List.range t).map m)).length ∧
      ∀ i < max k q, g (board.length+i) = u i := by
  rw [draw,enumerate]
  exact F.drawOn_more r (order t m) (listed m ht)

theorem Fault.draw_copy (F : Fault G c y S f B) (r : Row G B f k q u w m) (ht : t ≤ k) :
    ∃ g, G.Copy (draw k q ((List.range t).map m)) g := by
  obtain ⟨g,p,_⟩ := F.draw_more r ht
  exact ⟨g,p.layout.copy⟩

theorem Fault.draw_labels (F : Fault G c y S f B) (r : Row G B f k q u w m)
    {L : List Label} (len : L.length ≤ k) (labels : ∀ i (h : i < L.length), L[i] = m i) :
    ∃ g, G.Copy (draw k q L) g := by
  have eq : L = (List.range L.length).map m := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [labels i hi]
  exact eq.symm ▸ F.draw_copy r len

end Chroma.Bare

namespace Chroma.Bare
open Finset Draw

variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {f c y u w u' w' : ℕ → V} {m m' : ℕ → Label} {k q k' q' t t' : ℕ}

/-- Direct marks do not change the length of the table. -/
theorem Draw.direct_length (R : Table) (a : ℕ) {l : List (ℕ × Label)}
    (direct : ∀ z ∈ l, z.2.1 = z.2.2) :
    (l.foldl (mark a) R).length = R.length := by
  induction l generalizing R with
  | nil => rfl
  | cons z l ih =>
    rw [List.foldl_cons,ih _ (fun y hy => direct y (List.mem_cons_of_mem _ hy)),
      mark,ite_eq_left (direct z (List.mem_cons_self ..)),join_length]

theorem Row.direct_length (r : Row G B f k q u u m) (ht : t ≤ k) :
    (draw k q ((List.range t).map m)).length = board.length + max k q := by
  rw [draw,enumerate,drawOn,drawOnto,Draw.direct_length,strand_length]
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact (r.mark _ ((List.mem_range.mp hi).trans_le ht)).2.1.mp rfl

/-- The initial six contacts of a theta arm are direct. The next vertex
of a second arm supplies another edge to the board. -/
theorem Fault.draw_extra (F : Fault G c y S f B) (r : Row G B f 6 8 u u m)
    {z : V} (hz : z ∈ B) (fresh : ∀ i < 8, u i ≠ z)
    (at6 : z ∈ G.nb (u 6)) {x : ℕ} (port : x ∈ ports) (touch : f x ∈ G.nb z) :
    ∃ g, G.Copy (Draw.join (Draw.join (draw 6 8 ((List.range 6).map m) ++ [[]]) 21 23) x 23) g := by
  let T := draw 6 8 ((List.range 6).map m)
  have len : T.length = 23 := r.direct_length le_rfl
  have bx : x < board.length := port_lt port
  have b15 : board.length = 15 := rfl
  obtain ⟨v,p,_,spine⟩ := F.draw_more r le_rfl
  have free : ∀ j < T.length, z ≠ v j := by
    intro j hj e
    rcases lt_or_ge j board.length with lt | ge
    · rw [p.keep j lt] at e
      exact F.fresh_board hz j lt e
    rcases mem_union.mp (p.tail j hj ge) with h | h
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact fresh i (mem_range.mp hi) (eq.trans e.symm)
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact fresh i ((mem_range.mp hi).trans (by decide)) (eq.trans e.symm)
  let g := extend T.length v (fun _ => z)
  have s : Layout G (T ++ [[]]) g :=
    p.layout.isolated (mem_sdiff.mp (F.off hz)).1 free
  have gx : g x = f x := (old (by omega : x < T.length)).trans (p.keep x bx)
  have gi : g 21 = u 6 := (old (by omega : 21 < T.length)).trans (spine 6 (by decide))
  have gz : g 23 = z := by
    change extend T.length v (fun _ => z) 23 = z
    rw [len]
    exact new 23 0
  have e : g 23 ∈ G.nb (g 21) := by rw [gz,gi]; exact at6
  have h : g 23 ∈ G.nb (g x) := by rw [gz,gx]; exact G.symm touch
  have b : (T ++ [[]]).length = 24 := by simp [len]
  have j := s.join (by omega) (by omega) e
  exact ⟨_,(j.join (by rw [join_length]; omega) (by rw [join_length]; omega) h).copy⟩

/-- Two extensions of the same board, each using arbitrary subsets of marks. -/
theorem Fault.drawOn_pair (F : Fault G c y S f B) (r : Row G B f k q u w m)
    (s : Row G B f k' q' u' w' m') (sep : Disjoint (reach k q u w) (reach k' q' u' w'))
    {l l' : List (ℕ × Label)} (nd : (l.map Prod.fst).Nodup)
    (h : ∀ z ∈ l, z.1 < k ∧ z.2 = m z.1)
    (nd' : (l'.map Prod.fst).Nodup) (h' : ∀ z ∈ l', z.1 < k' ∧ z.2 = m' z.1) :
    ∃ g, G.Copy (drawOnto (drawOn k q l) k' q' l') g := by
  obtain ⟨v,p,_⟩ := F.drawOn_more r nd h
  have free : ∀ x ∈ reach k' q' u' w', ∀ i < (drawOn k q l).length, x ≠ v i := by
    intro x hx i hi e
    rcases lt_or_ge i board.length with lt | ge
    · rw [p.keep i lt] at e
      exact F.fresh_board (in_B s hx) i lt e
    exact disjoint_left.mp sep (p.tail i hi ge) (e ▸ hx)
  obtain ⟨g,t,_⟩ := enlarge s p.layout p.size p.keep free nd' h'
  exact ⟨g,t.layout.copy⟩

theorem Fault.draw_both (F : Fault G c y S f B) (r : Row G B f k q u w m)
    (s : Row G B f k' q' u' w' m') (sep : Disjoint (reach k q u w) (reach k' q' u' w'))
    (ht : t ≤ k) (ht' : t' ≤ k') :
    ∃ g, G.Copy (drawOnto (draw k q ((List.range t).map m))
      k' q' (((List.range t').map m').mapIdx fun i d => (i,d))) g := by
  rw [draw,enumerate,enumerate]
  exact F.drawOn_pair r s sep (order t m) (listed m ht) (order t' m') (listed m' ht')

/-- For two triangular leaves it suffices to separate the two circuits,
since their non-direct contacts have degree one. -/
theorem Fault.draw_pair (F : Fault G c y S f B) (r : Row G B f 2 3 u w m)
    (s : Row G B f 2 3 u' w' m')
    (sep : Disjoint ((range 3).image u) ((range 3).image u')) :
    ∃ g, G.Copy (drawOnto (draw 2 3 ((List.range 2).map m))
      2 3 (((List.range 2).map m').mapIdx fun i d => (i,d))) g := by
  have a := r.ring.resolve_left (by decide)
  have b := s.ring.resolve_left (by decide)
  exact F.draw_both r s (a.2.extended_disjoint b.2 sep r.pane s.pane a.1 b.1) le_rfl le_rfl

end Chroma.Bare
end

/- BareScanDef -/
section
namespace Chroma.Bare

/-- Each entry represents the two orders of an incomplete triangle. -/
def halves : List (Label × Label) :=
  [
    ((8,8),(11,11)),((8,8),(10,11)),((8,8),(10,13)),((8,8),(10,14)),
    ((8,8),(11,13)),((8,8),(11,14)),((9,9),(13,13)),((9,9),(14,14)),
    ((9,9),(11,13)),((9,9),(11,14)),((3,3),(13,13)),((3,3),(14,14)),
    ((10,10),(13,13)),((10,10),(14,14)),((0,13),(10,10)),((0,13),(10,11)),
    ((0,14),(10,10)),((0,14),(10,11)),((8,9),(11,11)),((8,9),(13,13)),
    ((8,9),(14,14)),((8,9),(10,11)),((8,9),(10,13)),((8,9),(10,14)),
    ((8,9),(11,13)),((8,9),(11,14)),((8,11),(13,13)),((8,11),(14,14)),
    ((8,13),(10,10)),((8,13),(11,11)),((8,13),(10,11)),((8,14),(10,10)),
    ((8,14),(11,11)),((8,14),(10,11)),((9,13),(11,11)),((9,13),(10,11)),
    ((9,14),(11,11)),((9,14),(10,11)),((10,11),(13,13)),((10,11),(14,14)),
    ((6,13),(9,9)),((6,13),(8,9)),((6,14),(9,9)),((6,14),(8,9))]

/-- All oriented words on a six-place arm of an eight-cycle. -/
def full : List (List Label) :=
  [
    [(8,8),(10,10),(13,13),(14,14),(9,9),(11,11)],
    [(8,8),(10,10),(14,14),(13,13),(9,9),(11,11)],
    [(11,11),(9,9),(13,13),(14,14),(10,10),(8,8)],
    [(11,11),(9,9),(14,14),(13,13),(10,10),(8,8)]]

namespace Scan

/-- The only individual contacts compatible with the base board. -/
def letters : List Label :=
  [
    (0,0),(8,8),(9,9),(3,3),(10,10),(11,11),(6,6),
    (13,13),(14,14),(0,13),(0,14),(8,9),(8,11),(8,13),
    (8,14),(9,13),(9,14),(3,13),(3,14),(10,11),(10,13),
    (10,14),(11,13),(11,14),(6,13),(6,14)]

end Scan

end Chroma.Bare
end

/- BareScanCore -/
section
namespace Chroma.Bare.Scan
open Oct

/-- A word is a little-endian string of five-bit indices in letters. -/
def digit (z i : ℕ) : ℕ := z / 32^i % 32

def char (x : ℕ) : Label := letters.getD x (0,0)

def read (k z : ℕ) : List Label := (List.range k).map fun i => char (digit z i)

def pack (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => a 0 + 32 * pack (fun i => a (i+1)) k

/-- Permutations of the 26 letters. Their action is checked on each letter below. -/
def perm (ref ab : Bool) (x : ℕ) : ℕ :=
  let p := if ref then
      if ab then 396668743868416351775662834760913359014
      else 437915091336771422528558099537955229862
    else if ab then 1055022339302951363047945301933420546080
    else 1096268686771306433800840566710462416928
  if x < 26 then digit p x else if ref then 6 else 0

def axis (k : ℕ) (rev : Bool) (i : ℕ) : ℕ := if rev then k-1-i else i

def act (k z : ℕ) (ref ab rev : Bool) : ℕ :=
  pack (fun i => perm ref ab (digit z (axis k rev i))) k

def orbit (k z : ℕ) : List ℕ :=
  [false,true].flatMap fun r =>
    [false,true].flatMap fun a => [false,true].map fun v => act k z r a v

/-- Two windows may be joined only if their common subword agrees.
The masks may have collisions, which only add candidates. -/
def bucket (t s x : ℕ) := x % (32^t) % s * 32

def mask (t s : ℕ) (A : List ℕ) : ℕ :=
  Reject.mark (A.map fun x => bucket t s (x / 32) + x % 32)

def promote (t s : ℕ) (A : List ℕ) : List ℕ :=
  let M := mask t s A
  A.flatMap fun y =>
    ((List.range 26).filter (fun i => M.testBit (bucket t s y + i))).map (fun i => i + 32*y)

/-- Subsequence test. The right side can contain repetitions. -/
def covers : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => covers (if x == y then xs else x :: xs) ys

/-- Bottom-up merge with explicit bounds. Only containment is needed, so a
limit reached early leaves the remaining entries in their original order. -/
def blend : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, x::a, y::b =>
    if x ≤ y then x :: blend n a (y::b) else y :: blend n (x::a) b

def rounds : List (List ℕ) → List (List ℕ)
  | a::b::l => blend 4096 a b :: rounds l
  | l => l

def ordered : ℕ → List (List ℕ) → List ℕ
  | 0, l => l.flatten
  | n+1, l => ordered n (rounds l)

def arrange (l : List ℕ) := ordered 12 (l.map fun x => [x])

private theorem in_blend {a b : List ℕ} {n z : ℕ} (h : z ∈ blend n a b) :
    z ∈ a ∨ z ∈ b := by
  induction n generalizing a b with
  | zero => exact List.mem_append.mp h
  | succ n ih =>
    cases a with
    | nil => exact .inr h
    | cons x a =>
      cases b with
      | nil => exact .inl h
      | cons y b =>
        rw [blend] at h
        split at h
        · rcases List.mem_cons.mp h with hx|h
          · exact .inl (List.mem_cons.mpr (.inl hx))
          exact (ih h).imp_left (fun e => List.mem_cons.mpr (.inr e))
        rcases List.mem_cons.mp h with hy|h
        · exact .inr (List.mem_cons.mpr (.inl hy))
        exact (ih h).imp_right (fun e => List.mem_cons.mpr (.inr e))

private theorem in_pass {l : List (List ℕ)} {z : ℕ} (h : z ∈ (rounds l).flatten) :
    z ∈ l.flatten := by
  match l with
  | [] => exact h
  | [_] => exact h
  | a::b::l =>
    rw [rounds,List.flatten_cons,List.mem_append] at h
    rw [List.flatten_cons,List.flatten_cons,List.mem_append,List.mem_append]
    rcases h with h|h
    · exact (in_blend h).imp_right (fun e => .inl e)
    exact .inr (.inr (in_pass h))

private theorem in_order {n z : ℕ} {l : List (List ℕ)} (h : z ∈ ordered n l) :
    z ∈ l.flatten := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih => exact in_pass (ih h)

theorem in_arrange {l : List ℕ} {z : ℕ} (h : z ∈ arrange l) : z ∈ l := by
  have e := in_order h
  simpa using e

def ledger (k : ℕ) (A B X : List ℕ) : Bool :=
  covers A (arrange (B ++ X.flatMap (orbit k)))

/-- Packed certificates for a short circuit, adjacent triangles, a previous
sheet, or a vertex with four neighbours. -/
def decode (w : ℕ) : List ℕ :=
  let x := w / 8
  match w % 8 with
  | 0 => 0 :: Pocket.digits 4 x
  | 1 => 1 :: Pocket.digits 6 x
  | 2 => 2 :: Pocket.digits 6 x
  | 3 =>
    let j := x % 128
    3 :: j :: Pocket.digits (sheet j).core.rows.length (x / 128)
  | 5 => 5 :: Pocket.digits 5 x
  | _ => []

def check (k q z w : ℕ) : Bool := reject (draw k q (read k z)) 83 (decode w)

def batch (k q : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | z::Z, w::W => check k q z w && batch k q Z W
  | _, _ => false

def Hit (k : ℕ) (m : ℕ → Label) (z : ℕ) : Prop :=
  ∀ i < k, digit z i < 26 ∧ m i = char (digit z i)

def Layer (k q : ℕ) (A : List ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : Frame V} {c y f u w : ℕ → V}
    {S B : Finset V} {m : ℕ → Label},
    Fault G c y S f B → Row G B f k q u w m → ∃ z ∈ A, Hit k m z

def Excluded (k q : ℕ) (X : List ℕ) : Prop :=
  ∀ z ∈ X, ∃ w, check k q z w = true

variable {k q t s x y z : ℕ} {A B X Y : List ℕ} {m : ℕ → Label}

theorem digit0 (x : ℕ) : digit x 0 = x % 32 := by simp [digit]

theorem digitS (x i : ℕ) : digit x (i+1) = digit (x/32) i := by
  rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]

theorem digit_lt (x i : ℕ) : digit x i < 32 := Nat.mod_lt _ (by decide)

theorem digit_pack {a : ℕ → ℕ} (h : ∀ i, a i < 32) (i : ℕ) (hi : i < k) :
    digit (pack a k) i = a i := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    rw [pack]
    cases i with
    | zero => rw [digit0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [digitS,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (h 0),zero_add]
      exact ih (fun i => h (i+1)) i (by omega)

theorem same {a b : ℕ} (h : ∀ i < k, digit a i = digit b i) :
    a % 32^k = b % 32^k := by
  induction k generalizing a b with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ',Nat.mod_mul,Nat.mod_mul (x := b),← digit0,← digit0 b,h 0 (by omega)]
    exact congrArg (fun t => digit b 0 + 32*t)
      (ih fun i hi => by rw [← digitS,← digitS,h (i+1) (by omega)])

theorem char_inj : ∀ i < 26, ∀ j < 26, char i = char j → i = j := by decide +kernel

theorem perm_lt (r a : Bool) (i : ℕ) : perm r a i < 32 := by
  unfold perm
  dsimp
  split
  · exact digit_lt _ _
  split <;> decide

theorem perm_inv : ∀ (r a : Bool), ∀ i < 32,
    changeLabel r a (char (perm r a i)) = char i := by decide +kernel

theorem promoted (h : Layer (t+1) 0 A) (s : ℕ) : Layer (t+2) 0 (promote t s A) := by
  intro V inst G c y f u w S D m F r
  obtain ⟨a,ha,pa⟩ := h F (r.takeRow (Nat.le_succ _))
  obtain ⟨u',w',r'⟩ := r.slice 1 (t+1) (by omega)
  obtain ⟨b,hb,pb⟩ := h F r'
  have ha0 := pa 0 (by omega)
  rw [digit0] at ha0
  have eq : a / 32 % 32^t = b % 32^t := by
    apply same
    intro i hi
    rw [← digitS]
    obtain ⟨oa,ea⟩ := pa (i+1) (by omega)
    obtain ⟨ob,eb⟩ := pb i (by omega)
    simp only [Nat.add_comm 1 i] at eb
    exact char_inj _ oa _ ob (ea.symm.trans eb)
  have bit : (mask t s A).testBit (bucket t s b + a % 32) = true := by
    rw [mask,Reject.mark_spec]
    exact List.mem_map.mpr ⟨a,ha,by simp only [bucket,eq]⟩
  refine ⟨a % 32 + 32*b,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr
    ⟨a % 32,List.mem_filter.mpr ⟨List.mem_range.mpr ha0.1,bit⟩,rfl⟩⟩,?_⟩
  intro i hi
  cases i with
  | zero =>
    rw [digit0,Nat.add_mul_mod_self_left,Nat.mod_mod]
    exact ha0
  | succ i =>
    rw [digitS,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide :
      0 < 32)),zero_add]
    simpa only [Nat.add_comm 1 i] using pb i (by omega)

theorem contained (ok : covers A B = true) (hz : z ∈ A) : z ∈ B := by
  induction B generalizing A with
  | nil => cases A <;> contradiction
  | cons b B ih =>
    cases A with
    | nil => contradiction
    | cons a A =>
      rw [covers] at ok
      split at ok
      · rename_i e
        rw [beq_iff_eq] at e
        rcases List.mem_cons.mp hz with rfl|hz
        · exact List.mem_cons.mpr (.inl e)
        exact List.mem_cons.mpr (.inr (ih ok hz))
      exact List.mem_cons.mpr (.inr (ih ok hz))

theorem blocked (k q : ℕ) (X W : List ℕ) (ok : batch k q X W = true) : Excluded k q X := by
  induction X generalizing W with
  | nil => intro z hz; contradiction
  | cons x X ih =>
    cases W with
    | nil => contradiction
    | cons w W =>
      rw [batch,Bool.and_eq_true] at ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨w,ok.1⟩
      exact ih W ok.2 z hz

theorem Excluded.append (p : Excluded k q X) (r : Excluded k q Y) :
    Excluded k q (X ++ Y) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (p z) (r z)

theorem close (h : Layer k 0 A) (bad : Excluded k q X) (ok : ledger k A B X = true) :
    Layer k q B := by
  intro V inst G c y f u w S D m F r
  obtain ⟨z,hz,p⟩ := h F (r.takeRow le_rfl)
  rcases List.mem_append.mp (in_arrange (contained ok hz)) with hp|hp
  · exact ⟨z,hp,p⟩
  obtain ⟨x,hx,hz⟩ := List.mem_flatMap.mp hp
  obtain ⟨ref,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨ab,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨rev,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨c',y',f',u',w',F',r'⟩ := F.transform r ref ab rev
  obtain ⟨W,hw⟩ := bad x hx
  obtain ⟨g,cg⟩ := F'.draw_labels r' (L := read k x) (by simp [read]) (by
    intro i hi
    simp only [read,List.length_map,List.length_range] at hi
    have hb : axis k rev i < k := by unfold axis; split <;> omega
    have eq : axis k rev (axis k rev i) = i := by unfold axis; split <;> omega
    have hm := (p _ hb).2
    rw [act,digit_pack (fun _ => perm_lt _ _ _) _ hb,eq] at hm
    change _ = changeLabel ref ab (m (axis k rev i))
    rw [hm,perm_inv ref ab _ (digit_lt _ _)]
    simp [read])
  exact (reject_sound F.final.toLongStage F.final.prior hw _ cg).elim

end Chroma.Bare.Scan
end

/- BareScanOne -/
section
namespace Chroma.Bare.Scan
open Oct

/-- A forbidden single split is certified by a subgraph of the board
with one trivalent vertex added. -/
private def fork : List (Label × ℕ) :=
  [
    ((0,8),4260096),((0,9),342526635550999123),((0,3),18267462380323387),
    ((0,10),378555432569963131),((0,11),4388603649),((0,6),4245248),
    ((3,8),585475859804128851),((8,10),12114690905872598675),((6,8),1933639937),
    ((3,9),2491152),((9,10),2552791825),((9,11),13268765833645099667),
    ((6,9),586703981103843963),((3,10),4277272),((3,11),414402641696788051),
    ((3,6),18085874488184379),((6,10),587827538112451155),((6,11),3016232),
    ((13,14),3804512)]

private theorem start : (ports.all fun a => ports.all fun b =>
    decide (b < a) || letters.contains (a,b) ||
    fork.any fun p => p.1 == (a,b) && reject (draw 1 0 [(a,b)]) 83 (decode p.2)) = true := by
  decide +kernel

def row1 : List ℕ := List.range 26

theorem one : Layer 1 0 row1 := by
  intro V inst G c y f u w S D m F r
  obtain ⟨ha,hb,le⟩ := (r.mark 0 (by decide)).1
  have h := List.all_eq_true.mp (List.all_eq_true.mp start _ ha) _ hb
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,Prod.mk.eta] at h
  rcases h with (lt|good)|bad
  · exact (Nat.not_lt.mpr le lt).elim
  · obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp good
    have hi' : i < 26 := hi
    refine ⟨i,List.mem_range.mpr hi',?_⟩
    intro j hj
    rw [show j = 0 by omega,digit0,Nat.mod_eq_of_lt (by omega)]
    exact ⟨hi',by rw [char,List.getD_eq_getElem _ _ hi,eq]⟩
  obtain ⟨p,_,h⟩ := List.any_eq_true.mp bad
  obtain ⟨g,cg⟩ := F.draw_copy r (t := 1) le_rfl
  rw [Bool.and_eq_true] at h
  exact (reject_sound F.final.toLongStage F.final.prior h.2 _ cg).elim

end Chroma.Bare.Scan
end

/- BareScanTwo -/
section
namespace Chroma.Bare.Scan

def rowR2Q0 : List ℕ :=
  [
    1,4,32,33,36,37,39,40,51,52,53,54,55,66,67,68,69,70,
    71,72,73,74,77,78,84,85,86,87,88,89,98,100,103,104,109,110,
    118,119,128,129,130,131,132,135,136,137,138,141,142,143,144,150,151,152,
    153,161,162,165,166,167,168,171,173,174,175,176,194,197,225,226,227,228,
    229,231,232,235,236,243,257,258,259,260,261,263,264,267,268,275,290,292,
    307,322,324,339,357,359,360,371,372,373,374,375,376,377,391,392,399,400,
    401,402,404,405,418,419,420,421,435,436,437,438,439,450,451,452,453,467,
    468,469,470,471,484,485,492,499,501,502,503,516,517,524,531,532,534,535,
    556,588,609,615,616,617,618,619,621,622,623,624,641,642,651,652,653,654,
    656,673,674,683,684,685,686,687,705,706,707,708,715,717,718,719,720,737,
    738,739,740,747,749,750,751,752,770,772,779,802,804,811]

private def xsR2Q0P0 : List ℕ :=
  [
    0,35,41,49,64,65,75,76,81,96,99,105,139,160,169,192,224,233,
    237,239,241,265,269,271,273,288,297,329,352,353,355,361,363,369,384,385,
    387,393,395,396]
private theorem xsR2Q0P0Out : Excluded 2 0 xsR2Q0P0 :=
  blocked 2 0 xsR2Q0P0
  [
    138207493,2285658633,4693491969,17879298644091405971,4163125505,2277581321,
    4583496,17880526555919190675,2554209041,4161552641,138183197,19006569391281177235,
    289466588520024659,13275523292525200019,482102159577456211,593386741849883219,4164257537,4583528,
    4583528,4583528,4583528,3896388961,3896388961,3896388961,
    3896388961,146596101,155508997,155508997,4165271809,4591424,
    2562843409,9026424141841979,4796736,10257877163870779,4165271809,4591424,
    593495882432843387,19006569399306977939,651444837458371,4813120]
  (by decide +kernel)

private def xsR2Q0P1 : List ℕ :=
  [
    416,417,425,427,428,429,433,457,461,465,480,481,482,483,489,491,493,495,
    497,521,525,527,529,544,547,553,561,585,593,608,640,649,655,681,704,713,
    745,768,777,809]
private theorem xsR2Q0P1Out : Excluded 2 0 xsR2Q0P1 :=
  blocked 2 0 xsR2Q0P1
  [
    4165271809,4591424,4677239041,651444837458371,21234689243322785427,4829504,
    14744494499415611,7925913737527867,4952535361,16798500875855201939,593609200884548219,18996191351685580435,
    4591432,2562843409,651444541076931,651444802889155,14919352281712187,4829512,
    2570461969,15149637640106555,15609557206732637843,4952535369,593820342550644347,593609200683221627,
    146571805,651444541076931,155484701,15149637640106555,155484701,365010389292127827,
    18987392781545512595,651444541076931,593668217007162963,15149637640106555,482102160682655355,651444541076931,
    15149637640106555,4165256961,4677224193,231391817113027]
  (by decide +kernel)

private theorem ledgerR2Q0 :
    ledger 2 (promote 0 1 row1) rowR2Q0 (xsR2Q0P0 ++ xsR2Q0P1) = true := by decide +kernel

theorem passR2Q0 : Layer 2 0 rowR2Q0 :=
  close (promoted one 1) (xsR2Q0P0Out |>.append xsR2Q0P1Out) ledgerR2Q0

end Chroma.Bare.Scan
end

/- BareScanThree -/
section
namespace Chroma.Bare.Scan

def rowR3Q0 : List ℕ :=
  [
    51,143,144,1061,1075,1076,1077,1078,1079,1159,1160,1167,1168,1174,1175,1176,1177,1189,
    1191,1192,1197,1198,1199,1200,1252,1253,1267,1284,1285,1299,1639,1640,1641,1642,1645,1646,
    1647,1648,1680,1711,1730,1731,1732,1744,1762,1763,1764,1775,2119,2120,2134,2135,2136,2137,
    2151,2152,2166,2167,2183,2184,2198,2199,2200,2201,2215,2216,2221,2222,2276,2277,2279,2280,
    2284,2291,2308,2309,2311,2312,2316,2323,2355,2387,2469,2483,2484,2485,2486,2487,2501,2515,
    2516,2517,2518,2519,2700,2702,2732,2733,2753,2766,2785,2797,3143,3144,3207,3208,3303,3304,
    3308,3335,3336,3340,3493,3509,3511,3525,3540,3542,3777,3790,3792,3809,3821,3823,4135,4136,
    4150,4151,4167,4168,4169,4170,4173,4174,4199,4200,4205,4206,4231,4232,4233,4234,4237,4238,
    4321,4322,4327,4328,4331,4332,4353,4354,4359,4360,4363,4364,4517,4535,4549,4566,4588,4599,
    4620,4630,4801,4811,4813,4814,4815,4816,4833,4843,4845,4846,4847,4848,4875,4907,5153,5159,
    5160,5172,5173,5174,5175,5191,5192,5193,5194,5197,5198,5204,5205,5281,5291,5293,5294,5295,
    5296,5345,5346,5355,5377,5378,5387,5479,5480,5492,5493,5494,5495,5496,5497,5538,5539,5540,
    5557,5570,5571,5572,5588,5621,5652,6228,6229,6315,7204,7205,7219,7234,7235,7236,7237,7246,
    7253,7254,7255,7266,7268,7278,7287,7297,7298,7299,7300,7309,7310,7312,7319,7329,7330,7339,
    7394,7395,7396,7403,7404,7411,7426,7427,7428,7435,7436,7443,7525,7539,7540,7541,7542,7543,
    7568,7570,7573,7777,7787,7789,7790,7791,7792,8228,8229,8243,8258,8259,8260,8261,8269,8276,
    8278,8279,8290,8292,8301,8310,8321,8322,8323,8324,8333,8334,8335,8342,8353,8354,8363,8418,
    8419,8420,8427,8428,8435,8450,8451,8452,8459,8460,8467,8549,8563,8564,8565,8566,8567,8591,
    8593,8596,8801,8811,8813,8814,8815,8816,9284,9285,9348,9825,10308,10309,10372,10849,11429,11430,
    11431,11432,11492,11493,11495,11496,11507,11524,11525,11527,11528,11539,11879,11880,11972,12004,12036,12068,
    12514,12515,12516,12519,12520,12546,12547,12548,12551,12552,12772,12789,12804,12820,12930,12944,12962,12975,
    13380,13381,13384,13397,13399,13412,13416,13431,13444,13447,13448,13463,13473,13474,13477,13921,13927,13928,
    13986,14020,14050,14051,14052,14404,14405,14407,14420,14422,14436,14439,14454,14468,14471,14472,14486,14497,
    14498,14501,14945,14951,14952,14978,15042,15043,15044,15076,15488,15489,15496,15511,15521,15525,15752,15762,
    15765,15969,15975,15976,16033,16044,16068,16097,16099,16100,16512,16513,16519,16534,16545,16549,16775,16785,
    16788,16993,16999,17000,17025,17036,17089,17091,17092,17124,17800,17808,17813,18823,18831,18836,19488,19489,
    19495,19496,19681,19682,19687,19688,19691,19713,19714,19719,19720,19723,19746,19778,19815,19816,19874,19906,
    20513,20517,20549,20550,20552,20558,20837,20839,20840,20872,20880,20882,20898,20930,20931,20933,20997,21004,
    21537,21541,21573,21574,21575,21581,21861,21863,21864,21895,21903,21905,21922,21923,21925,21954,21989,21996,
    22561,22564,22565,22594,22599,22600,22606,22626,22632,22638,22657,22658,22664,22670,22672,22885,22887,22888,
    22946,22978,22979,22980,23044,23585,23588,23589,23618,23623,23624,23629,23650,23655,23661,23681,23682,23687,
    23693,23695,23909,23911,23912,23970,23971,23972,24002,24036,24642,24705,24706,24933,25666,25729,25730,25957]

private def xsR3Q0P0 : List ℕ :=
  [
    32,128,1025,1056,1057,1152,1153,1161,1185,1249,1251,1633,1665,1729,2114,2115,2121,2125,
    2146,2157,2176,2177,2178,2185,2189,2209,2210,2219,2242,2273,2274,2275,2283,2338,2466,2467,
    2689,2690,2699,2701]
private theorem xsR3Q0P0Out : Excluded 3 0 xsR3Q0P0 :=
  blocked 3 0 xsR3Q0P0
  [
    146596101,146596101,4591424,4165271809,146923845,4165271809,
    4591424,17942414731454449299,4591424,4591424,17404168883385140883,4591424,
    4591424,4591424,146924109,2562843409,71488103818523,71762981725467,
    4591432,3422315322051131,622732960927353467,622732960935742075,4591432,11676743753373354643,
    11676752549466376851,17583288980488882835,4591432,616261504542147,4591432,19926184674710521491,
    4591432,2562843409,616261504542147,4591432,4591432,2562843409,
    17583289159803767443,4591432,616261504542147,490374559487738451]
  (by decide +kernel)

private def xsR3Q0P1 : List ℕ :=
  [
    2754,2763,2765,2818,2827,3139,3145,3200,3209,3299,3491,4097,4128,4129,4162,4163,4194,4224,
    4225,4386,4514,4515,5152,5187,7200,7201,7207,7239,7241,7245,7271,7277,7296,7305,7311,7341,
    7343,7393,7399,7431]
private theorem xsR3Q0P1Out : Excluded 3 0 xsR3Q0P1 :=
  blocked 3 0 xsR3Q0P1
  [
    4591432,616261504542147,490374559487738451,4591432,616261504542147,146571805,
    10168918669888059,19211783325748795,364863057920822867,146571805,146571805,549512970581837395,
    540505771327358547,16925989726069227,73816043136283,4165288985,152334412877251,19284404249045483,
    19284404517480939,20753823296396757651,21042053672548469395,4165288985,289609347930489427,17035130406243899,
    17148448822297147,16923936832365035,4591464,4591464,616261242729923,17207400542552635,
    4591464,16996294310019643,20081767490964692627,616261242729923,487871006978327123,561128274567673427,
    561128274567673427,19570208821229035,146926701,4591464]
  (by decide +kernel)

private def xsR3Q0P2 : List ℕ :=
  [
    7527,7559,7567,7569,7785,8231,8263,8265,8295,8329,8365,8367,8417,8423,8551,8583,8809,9289,
    9344,9353,9833,10313,10377,10857,11425,11435,11489,11491,11499,11873,11881,11883,11905,11915,11969,11979,
    12043,12513,12523,12524]
private theorem xsR3Q0P2Out : Excluded 3 0 xsR3Q0P2 :=
  blocked 3 0 xsR3Q0P2
  [
    4591464,4591464,488191995654160979,488191995452834387,616261242729923,3905023329,
    3905023329,15148538162033211,3905023329,15148538162033211,17957230686072418963,17957230686072418963,
    628498482093011539,3905023329,3905023329,3905023329,15148538162033211,164159749,
    154984709,164159749,172548357,164159749,164159749,172548357,
    545961514410435,5059136,545961514410435,10255713574095419,5059136,545962588152259,
    326531297361266259,5321280,545962588152259,5321280,545962588152259,5321280,
    5321280,632791185874199123,5247201857,5075520]
  (by decide +kernel)

private def xsR3Q0P3 : List ℕ :=
  [
    12780,12844,12929,12939,13379,13385,13389,13421,13440,13441,13449,13453,13483,13485,13929,13931,13933,13953,
    13963,13965,13997,14017,14027,14029,14061,14409,14413,14445,14473,14477,14509,14953,14957,14977,14987,14989,
    15041,15051,15053,15490]
private theorem xsR3Q0P3Out : Excluded 3 0 xsR3Q0P3 :=
  blocked 3 0 xsR3Q0P3
  [
    5337664,5337664,305763331765486163,5515637313,10177716908296763,4945936641,
    5091904,5091904,289902237717856891,632793238767903315,4945936641,5091904,
    5247201857,5091904,4946198785,5515637313,5354048,5214179137,
    5515637313,172903533,5354048,5214179137,5515637313,172903533,
    5354048,7925948097299003,5220971073,5220971073,7925948097299003,5220971073,
    5220971073,7925982457037371,5489406529,19788338760761915,5515637313,5489406529,
    19788338760761915,5515637313,5489406529,16962314613368379]
  (by decide +kernel)

private def xsR3Q0P4 : List ℕ :=
  [
    15497,15501,15503,15522,15531,15533,15535,15759,15761,15977,15979,15981,15983,16045,16047,16065,16066,16075,
    16077,16079,16109,16111,16521,16525,16527,16557,16559,16783,17001,17005,17007,17026,17035,17037,17090,17099,
    17101,17103,17133,17809]
private theorem xsR3Q0P4Out : Excluded 3 0 xsR3Q0P4 :=
  blocked 3 0 xsR3Q0P4
  [
    5247201897,5247201897,5091912,632829558118655571,5247201865,5247201897,
    5091912,5354056,2587247377,5515637353,5515637321,5515637353,
    5354056,5515637353,5354056,489177158073762387,5214179145,5515637321,
    172903533,172903533,5515637353,5354056,488678273086358099,15645586038111340179,
    5220971081,15645586038111340179,5220971081,5489406537,488678274160099923,15645586072471078547,
    5489406537,19788338761810491,5515637321,21830409859446331,19788338761810491,5515637321,
    21830409859446331,5489406537,21829239483021883,172524061]
  (by decide +kernel)

private def xsR3Q0P5 : List ℕ :=
  [
    18833,19875,20512,20546,20547,20553,20557,20879,20899,21577,22560,22595,22601,22605,22637,22656,22665,22947,
    23020,23625,23689,24044,24649,24704,25673]
private theorem xsR3Q0P5Out : Excluded 3 0 xsR3Q0P5 :=
  blocked 3 0 xsR3Q0P5
  [
    172524061,11381613517771323,289616227394355795,16962314680411627,17040868482551355,5247201897,
    5247201897,5515637353,19671511360684603,8395373096120915,289616227394355795,326657605903027795,
    5247201897,5247201897,5247201897,20260787643100567187,5247201897,489171766883172947,
    5515637337,8395373096120915,8395373096120915,5515637337,4945921793,6772460742909499,
    232491329789379]
  (by decide +kernel)

private theorem ledgerR3Q0 :
    ledger 3 (promote 1 26 rowR2Q0) rowR3Q0 (xsR3Q0P0 ++ xsR3Q0P1 ++ xsR3Q0P2 ++ xsR3Q0P3 ++ xsR3Q0P4 ++ xsR3Q0P5) = true := by decide +kernel

theorem passR3Q0 : Layer 3 0 rowR3Q0 :=
  close (promoted passR2Q0 26) (xsR3Q0P0Out |>.append xsR3Q0P1Out |>.append xsR3Q0P2Out |>.append xsR3Q0P3Out |>.append xsR3Q0P4Out |>.append xsR3Q0P5Out) ledgerR3Q0

end Chroma.Bare.Scan
end

/- BareScanFour -/
section
namespace Chroma.Bare.Scan

def rowR4Q0 : List ℕ :=
  [
    4588,4620,33959,33960,34407,34408,34500,34532,37090,37095,37096,37122,37127,37128,37367,37398,37583,37584,
    37615,37616,38063,38064,38114,38146,38308,38325,38340,38356,38389,38420,40068,40080,40087,40098,40560,41092,
    41103,41110,41122,41583,52450,52455,52456,52482,52487,52488,53765,54757,55367,55368,55400,55432,55440,55812,
    56391,56392,56423,56455,56463,56804,67813,67816,67827,67845,67847,67859,68839,68840,68871,68872,69863,69864,
    69868,69895,69896,69900,70349,70350,70381,70382,70881,70913,71093,71124,72833,72846,72855,72865,72932,72940,
    72947,72963,72964,72972,72979,73109,73313,73326,73857,73869,73878,73889,73955,73956,73964,73971,73988,73996,
    74003,74132,74337,74349,79013,79463,79464,79556,79588,80037,80487,80488,80580,80612,86408,86418,86469,87431,
    87441,87461,88101,88516,89125,89508,100583,100584,100615,100616,102631,102632,102663,102664,105708,105730,105732,105740,
    106722,106724,106732,106764,132325,132357,132816,132847,133351,133352,133356,133383,133384,133388,133558,133559,133590,133591,
    134375,134376,134407,134408,135393,135400,135403,135425,135431,135435,138277,138309,138318,138327,138466,138475,138476,138498,
    138499,138507,138508,138597,138615,138640,139301,139333,139341,139350,139490,139491,139499,139500,139522,139531,139532,139621,
    139638,139663,144545,145122,145569,146114,146824,146834,147169,147847,147857,148161,153633,153959,153960,154018,154050,154657,
    154983,154984,155042,155074,164916,164917,165092,165124,165520,165551,165570,165584,165602,165615,166116,166119,166120,166148,
    166151,166152,166324,166325,166356,166357,166542,166573,168999,169000,169319,169320,169378,169410,171044,171074,171086,171093,
    171381,172068,172098,172109,172116,172404,175332,175335,175336,175364,175367,175368,177224,177237,177256,177287,177288,177826,
    178247,178260,178279,178311,178312,178818,179873,180865,199308,199340,230544,230551,230565,230576,231024,231528,231543,231559,
    231560,231575,231598,231877,231891,232108,232129,232161,232520,232584,232901,233185,233527,233543,233544,233550,233576,233582,
    233893,233925,233996,234209,234219,234529,234549,234574,234581,234869,236611,236612,236613,236642,236644,236673,236674,236675,
    236901,236915,237153,237163,237634,237635,237636,237637,237666,237668,237697,237698,237699,237700,237925,237939,238177,238187,
    240805,241255,241256,241348,241380,242180,242338,248865,249191,249192,249250,249282,263311,263318,263333,263343,263791,264295,
    264310,264327,264328,264342,264365,264613,264627,264844,264897,264929,265287,265351,265637,265921,266294,266311,266312,266317,
    266343,266349,266661,266693,266732,266945,266955,267297,267316,267341,267348,267636,269378,269379,269380,269381,269410,269412,
    269441,269442,269443,269444,269669,269683,269921,269931,270403,270404,270405,270434,270436,270465,270466,270467,270693,270707,
    270945,270955,273573,274023,274024,274116,274148,274916,275074,281633,281959,281960,282018,282050,297111,329878,367748,367767,
    367844,367859,367876,367891,368772,368790,368868,368883,368900,368915,380135,380136,380167,380168,383112,384135,400452,400469,
    400514,400528,400610,400611,400612,400642,400643,400644,401476,401492,401538,401551,401634,401635,401636,401666,401667,401668,
    408704,408712,409728,409735,413766,413768,414790,414791,428168,428182,428183,428185,428200,428292,428293,428307,429192,430338,
    431176,431189,445698,447557,448642,449666,460935,460950,460951,460952,460967,461028,461029,461043,461959,463074,463943,463956,
    478434,479301,481410,482434,495656,495671,495873,495884,496353,496680,496693,496801,504068,511016,511233,513061,514177,515108,
    515109,515201,528423,528438,528609,528620,529089,529447,529460,529569,536804,543783,543969,544805,546852,546853,546945,547969,
    569860,570018,602596,602754,629826,629838,629986,629995,630018,630027,630850,630861,631010,631019,631042,631051,634087,634088,
    634119,634120,635976,636999,656421,656552,656560,657576,657582,657669,657676,657861,666792,666885,667906,668741,669765,669857,
    669858,671905,689189,689319,689327,690343,690349,690405,690412,690597,699559,699621,700642,701509,701601,701602,702533,703649,
    722056,722064,723204,724040,725032,725064,725066,725069,725070,725249,725250,725259,732420,734276,735300,737409,754823,754831,
    755940,756807,757799,757831,757833,757837,757838,757985,757986,757995,765156,767044,768068,769153,790606,823373]

private def xsR4Q0P0 : List ℕ :=
  [
    34409,38049,38307,40065,40097,40545,55425,67820,68289,68333,68844,69313,69357,69857,69867,70337,70347,70411,
    70891,71074,71075,72834,72845,72866,72875,72930,72931,72939,73323,73325,73954,73963,74129,75361,79009,79457,
    87458,87459,88097,89506]
private theorem xsR4Q0P0Out : Excluded 4 0 xsR4Q0P0 :=
  blocked 4 0 xsR4Q0P0
  [
    35853868540187,4977463105,21429601365991995,632793238767903315,593384689135854163,593384689135854163,
    632793238767903315,20337962378634731,71759795135771,20337962378634731,658696095464000083,3422213351180859,
    658696095464000083,11676752447495506579,5230441033,11676752447495506579,5230441033,5230441033,
    5230441033,16960262692742715,544146707504466555,16962314613368379,559089638178211411,632829558118655571,
    5230441033,4977987401,531143121617179,5230441033,5230441033,559089638178211411,
    538298397671875,5230441033,15436731009709131411,720874476653315707,21429810778055227,22555710684897851,
    16960262692742715,544146707504466555,37712548045083,16960262692742715]
  (by decide +kernel)

private def xsR4Q0P1 : List ℕ :=
  [
    89507,105699,106723,122275,138306,138307,144546,155043,168993,169379,171075,230543,230573,230575,231017,231021,231023,231495,
    231527,231597,232109,232173,233197,233199,233511,233545,233549,233581,233609,233613,234221,234223,234535,234569,234573,236610,
    236685,237165,237167,237645]
private theorem xsR4Q0P1Out : Excluded 4 0 xsR4Q0P1 :=
  blocked 4 0 xsR4Q0P1
  [
    544146707504466555,154960413,154960413,154960413,16962314680411627,17040868482551355,
    20259551001758044819,659966067899208315,4928694402,180439647595803,326657605903027795,5230441065,
    5230441065,5230441065,5230441065,5230441065,5230441065,4717932617,
    542696265597379,5230441065,5230441065,5230441065,5230441065,5230441065,
    633185658051475027,5230441065,5230441065,5230441065,5230441065,5230441065,
    5230441065,5230441065,633185658051475027,5230441065,5230441065,4945471874,
    164244589,164244589,164244589,5230441065]
  (by decide +kernel)

private def xsR4Q0P2 : List ℕ :=
  [
    237677,237709,237711,237967,237969,238189,238191,242351,248864,248871,263341,263785,263789,264263,264941,266279,266313,266377,
    266381,266957,266959,267303,267337,269453,269933,269935,270413,270445,270477,270479,270735,270737,270957,270959,281639,299145,
    314400,331913,365729,365739]
private theorem xsR4Q0P2Out : Excluded 4 0 xsR4Q0P2 :=
  blocked 4 0 xsR4Q0P2
  [
    5230441065,5230441065,5230441065,5230441065,5230441065,5230441065,
    5230441065,5230441065,289616227394355795,633185658051475027,9656338044438075,489811043867132499,
    9656338044438075,542487203856667,22955173749537339,20264192857460880019,8394273585541715,11808115421397483,
    11808115421397483,22956241046844987,22956241046844987,20264192857460880019,8394273585541715,685564372596163,
    685564372596163,685564372596163,437175612684571,437175612684571,437175612684571,437175612684571,
    437175612684571,437175612684571,437175612684571,437175612684571,20264192857460880019,172810501,
    171761925,172810501,5255860033,5321536]
  (by decide +kernel)

private def xsR4Q0P3 : List ℕ :=
  [
    365793,367745,367777,367787,367843,367851,368225,368235,368867,368875,380129,383105,385153,400451,400513,400619,400620,401643,
    401644,408705,410241,415212,430217,430221,430305,430315,431137,431177,431181,431265,431275,431277,445472,445473,445665,445675,
    447565,448641,449613,449645]
private theorem xsR4Q0P3Out : Excluded 4 0 xsR4Q0P3 :=
  blocked 4 0 xsR4Q0P3
  [
    5255860033,5255860033,5255860033,5321536,15167841945305579,5321536,
    5524295489,5583680,289478890482862675,5321536,5524295489,5524295489,
    5524295489,543854308219980371,5255860033,548953277251867,5337920,694790377974041171,
    5337920,5524295489,5792730945,5862208,5214634241,5354304,
    5255860033,5482083137,163701061,5214634241,5354304,5255860033,
    548953277186331,5354304,724080449855939,172089669,5524295489,5750518593,
    5616448,5524295489,5616448,5616448]
  (by decide +kernel)

private def xsR4Q0P4 : List ℕ :=
  [
    449677,461036,461505,462060,462529,462985,462989,463073,463083,463553,463563,463945,463949,464045,478433,478443,481409,482445,
    496365,496673,496811,496813,496815,511008,511009,511201,511202,511211,513423,514178,515181,515213,515215,528610,528619,529099,
    529101,529581,529583,536802]
private theorem xsR4Q0P4Out : Excluded 4 0 xsR4Q0P4 :=
  blocked 4 0 xsR4Q0P4
  [
    5616448,671721908535861883,5524295489,671721908334535291,5524295489,7925982457070139,
    5489406785,5255860033,668207597895467643,5524295489,9925526087984005779,7925982457070139,
    5489406785,5489406785,5524295489,668207598969209467,5524295489,5757842241,
    693635342887028347,16926212259062251,548987636924699,549125075878171,5354312,540512926742873683,
    16926213332804075,668195243262657107,5524295497,5750518601,5878600,5524295497,
    693635342887028347,693635342887028347,5616456,5255860041,693562467226289747,693562467259844179,
    562262400612054611,15681614869490042515,5489406793,5524295497]
  (by decide +kernel)

private def xsR4Q0P5 : List ℕ :=
  [
    536803,537218,543970,543979,544801,546849,546914,546946,547981,547983,602339,629827,656557,656559,657581,672145,689325,722093,
    723180,725065,754861,755948,758252,769152,790601,823369]
private theorem xsR4Q0P5Out : Excluded 4 0 xsR4Q0P5 :=
  blocked 4 0 xsR4Q0P5
  [
    16588414470702285459,5792730953,5524295497,693562467259844179,16926213332804075,16926213332804075,
    5524295497,5524295497,672599419997796947,5757842249,171737629,326663378339073619,
    5214720321,15689807876369990291,15689807876369990291,5215175705,559102157101745747,5214720321,
    5482083161,13727802560880187,548950059106755,668207700974682747,672847808478490235,21489172445769675411,
    5214619393,233590842465731]
  (by decide +kernel)

private theorem ledgerR4Q0 :
    ledger 4 (promote 2 625 rowR3Q0) rowR4Q0 (xsR4Q0P0 ++ xsR4Q0P1 ++ xsR4Q0P2 ++ xsR4Q0P3 ++ xsR4Q0P4 ++ xsR4Q0P5) = true := by decide +kernel

theorem passR4Q0 : Layer 4 0 rowR4Q0 :=
  close (promoted passR3Q0 625) (xsR4Q0P0Out |>.append xsR4Q0P1Out |>.append xsR4Q0P2Out |>.append xsR4Q0P3Out |>.append xsR4Q0P4Out |>.append xsR4Q0P5Out) ledgerR4Q0

end Chroma.Bare.Scan
end

/- BareScanLong -/
section
namespace Chroma.Bare.Scan

def rowR5Q0 : List ℕ :=
  [
    146834,147857,1101031,1101032,1101063,1101064,1104008,1104016,1105031,1105039,1186885,1186903,1187042,1187074,1187909,1187926,1188066,1188098,
    1219669,1220692,1225864,1226887,1282795,1283157,1315531,1315924,1678562,1678594,1678603,1679586,1679595,1679618,1771780,1773826,1773835,1804516,
    1806562,1806571,2170116,2170124,2170131,2170478,2171108,2171116,2171123,2171501,2202860,2202884,2202892,2203876,2203884,2203916,2235628,2235659,
    2235660,2236651,2236652,2236684,2268196,2269220,2330679,2331077,2331361,2331701,2333825,2334305,2334820,2334849,2334852,2335329,2335339,2363446,
    2363813,2364097,2364468,2366564,2366593,2366596,2367073,2367083,2367617,2368097,3218668,3218675,3218700,3218707,3219692,3219699,3219724,3219731,
    3284203,3284204,3284235,3284236,3285227,3285228,3285259,3285260,4234402,4235426,4267244,4267276,4267283,4268268,4268275,4268300,4300012,4300034,
    4300044,4301026,4301036,4301068,4332802,4332811,4332812,4332919,4333794,4333803,4333804,4333942,4424880,4425902,4426181,4426465,4430917,4431205,
    4431938,4431941,4431970,4432229,4432243,4457647,4458669,4458917,4459201,4463682,4463685,4463714,4463973,4463987,4464709,4464997,5282960,5283983,
    5298248,5299271,5315713,5315726,5315812,5315844,5316737,5316749,5316836,5316868,5418215,5418216,5418247,5418248,5420104,5420117,5421127,5421140,
    5473424,5474771,5506191,5507507,5610724,5610756,5610771,5611748,5611763,5611780,5671172,5671187,5673218,5703908,5703923,5705954,6377874,6378897,
    7378096,7409900,7409932,7420069,7429157,7473388,7473420,7485601,7494689,7504949,7580837,7588897,7613605,7621665,8426671,8458476,8458508,8467621,
    8476709,8521964,8521996,8533153,8542241,8553524,8629413,8637473,8662181,8670241,11768545,11771011,11772034,11772035,11772036,11772513,11801281,11803778,
    11803779,11803780,11804257,11804803,12164354,12165346,12259585,12292321,12814471,12814472,12816455,12816456,12819523,12819524,12819554,12819556,12819586,12819587,
    12820546,12820547,12820548,12820578,12820580,12820610,12820611,12820612,12847239,12847240,12849223,12849224,12852290,12852291,12852292,12852322,12852324,12852354,
    12852355,12852356,12853315,12853316,12853346,12853348,12853378,12853379,13770821,13797636,14262338,14818373,14846180,15309890,15860997,15867941,15883297,15893764,
    15897640,16909541,16915493,16930849,16942308,16946215,18235520,18240582,19283072,19288134,20154821,20159555,20160578,20160579,20160580,20160869,20187557,20192322,
    20192323,20192324,20192613,20193347,20290820,20291812,20351237,20383973,21005480,21009666,21042433,21045409,21051557,22054055,22058210,22090977,22092961,22099109,
    23105794,23142529,23437444,24154338,24190081,24484996]

private def xsR5Q0P0 : List ℕ :=
  [
    1229441,1315521,1817729,2170017,2170465,2171107,2235627,2251170,2252194,2275970,2331681,2333826,2334315,2346017,2364107,2366562,2366594,2372226,
    2379170,2798753,3415107,4268259,4430915,4463683,5316835,7377647,7378095,7410413,7472879,7484577,7487879,7487889,7495015,7505583,7506605,7573575,
    7589223,7604327,7604397,7605319]
private theorem xsR5Q0P0Out : Excluded 5 0 xsR5Q0P0 :=
  blocked 5 0 xsR5Q0P0
  [
    5255860033,5255860033,5255860033,21463858025145835,21463858025145835,74200444937499,
    550086074876187,5255860041,5255860041,5255860041,16926212259062251,5255860041,
    580140143133979,16926212259062251,19009767843176228499,5255860041,5255860041,5255860041,
    5255860041,593386964562616915,163349021,327056934842797691,15216249147049451,326663378339073619,
    20193161463240658579,563638849715451515,550223513764123,563638849715451515,563638849715451515,654677854668227,
    5255860073,670631193450264187,5255860073,563638849715451515,563638849715451515,164228205,
    164228205,5255860073,22112846974694971,5255860073]
  (by decide +kernel)

private def xsR5Q0P1 : List ℕ :=
  [
    7606343,7606349,7606381,7621991,8426191,8458957,8542567,8622151,8637799,8652903,8652973,8653895,8654919,8654925,8654957,8670567,8797312,11771009,
    11771489,11771499,11801291,11803777,11804267,12819585,12849644,12852353,13111521,13770829,13798061,14262349,14356557,14389321,14389325,14750945,14752897,14752929,
    14753377,15405133,15437897,15437901]
private theorem xsR5Q0P1Out : Excluded 5 0 xsR5Q0P1 :=
  blocked 5 0 xsR5Q0P1
  [
    5255860073,22112846974694971,22112846974694971,5255860073,563388231799453267,563388231799453267,
    24082176421639739,545961862903235,545961862903235,437039282108699,21829308202433003,437039282108699,
    437039282108699,21829308202433003,21829308202433003,437039282108699,21453143648751760019,579739637433627,
    579740711175451,5846080,5846080,730819351992633939,5846080,579739637433627,
    5862464,22573523658345005715,20193052543954887315,5616704,5878848,5878848,
    190221421,5483593985,5878848,527466973966148219,707611103011578491,707611103011578491,
    708737002918421115,6026277953,7926051176579643,6026277953]
  (by decide +kernel)

private def xsR5Q0P2 : List ℕ :=
  [
    15868303,15894191,16483471,17177730,23142541,23208013,24250604]
private theorem xsR5Q0P2Out : Excluded 5 0 xsR5Q0P2 :=
  blocked 5 0 xsR5Q0P2
  [
    5878856,5878856,5878856,705393116580333179,518674356964570747,518674356964570747,
    24729266950130310803]
  (by decide +kernel)

private theorem ledgerR5Q0 :
    ledger 5 (promote 3 6986 rowR4Q0) rowR5Q0 (xsR5Q0P0 ++ xsR5Q0P1 ++ xsR5Q0P2) = true := by decide +kernel

theorem passR5Q0 : Layer 5 0 rowR5Q0 :=
  close (promoted passR4Q0 6986) (xsR5Q0P0Out |>.append xsR5Q0P1Out |>.append xsR5Q0P2Out) ledgerR5Q0

def rowR6Q0 : List ℕ :=
  [
    35232994,35233026,35234018,35234050,35328258,35360994,37985349,37986370,37986373,38018114,38018117,38019141,39227650,39260386,53713987,53715010,53715011,53715012,
    53746754,53746755,53746756,53747779,69443713,69443716,69444193,69475457,69475460,69475937,71541093,71572837,72582288,72615055,74594465,74603553,74697761,74730529,
    75642017,75651105,75746337,75779105,102997601,102998625,103030369,103031393,105094501,105095525,105127269,105128293,135500885,135533652,136553057,136584801,138649666,138649669,
    138649957,138681410,138681413,138681701,141637797,141646885,141798565,141831333,142685349,142694437,142847141,142879909,169543940,169576676,170105985,170107009,170107012,170138753,
    170138756,170139777,173382884,173382916,173383908,173383940,173443332,173476068,179543171,179544194,179544195,179544196,179575938,179575939,179575940,179576963,507551906,541105314,
    673357860,706911268]

private def xsR6Q0P0 : List ℕ :=
  [
    57744513,69475947,136584811,179576417,377640993,377736225,389291075,410126572,411175148,441524365,475077761,508600463]
private theorem xsR6Q0P0Out : Excluded 6 0 xsR6Q0P0 :=
  blocked 6 0 xsR6Q0P0
  [
    707611103011578491,181559885,668444403980288635,668410319542403707,188866885,188866885,
    122605956794819,5862720,5862720,5879104,8072122388414374547,5879112]
  (by decide +kernel)

private theorem ledgerR6Q0 :
    ledger 6 (promote 4 8243 rowR5Q0) rowR6Q0 (xsR6Q0P0) = true := by decide +kernel

theorem passR6Q0 : Layer 6 0 rowR6Q0 :=
  close (promoted passR5Q0 8243) (xsR6Q0P0Out) ledgerR6Q0

def rowR7Q0 : List ℕ :=
  [
    1127455811,1127456834,1127456835,1127456836,1127488578,1127488579,1127488580,1127489603,2222214177,2223229985,2289314981,2290330789,3295923233,3295956001,3296971809,3297004577,3363024037,3363056805,
    3364072613,3364105381,4369697825,4370713633,4436798629,4437814437,5548252291,5548253314,5548253315,5548253316,5548285058,5548285059,5548285060,5548286083]

private def xsR7Q0P0 : List ℕ :=
  [
    21547451535]
private theorem xsR7Q0P0Out : Excluded 7 0 xsR7Q0P0 :=
  blocked 7 0 xsR7Q0P0
  [
    6020838473]
  (by decide +kernel)

private theorem ledgerR7Q0 :
    ledger 7 (promote 5 1212 rowR6Q0) rowR7Q0 (xsR7Q0P0) = true := by decide +kernel

theorem passR7Q0 : Layer 7 0 rowR7Q0 :=
  close (promoted passR6Q0 1212) (xsR7Q0P0Out) ledgerR7Q0

def rowR8Q0 : List ℕ :=
  []

private theorem ledgerR8Q0 :
    ledger 8 (promote 6 274 rowR7Q0) rowR8Q0 ([]) = true := by decide +kernel

theorem passR8Q0 : Layer 8 0 rowR8Q0 :=
  close (promoted passR7Q0 274) ((by intro _ h; contradiction)) ledgerR8Q0

end Chroma.Bare.Scan
end

/- AllTriDef -/
section
namespace Chroma.Bare
open Finset
variable {V : Type}

/-- Marks exposed by the all-triangle region, in a bad component W of its complement. -/
structure Tags (G W : Frame V) (p : V) (P Y L D : V → Prop) : Prop where
  degree : ∀ x ∈ W.verts, 2 ≤ (W.nb x).card
  cases : ∀ x ∈ W.verts, (W.nb x).card = 2 → P x ∨ Y x ∨ L x ∨ D x
  ptri : ∀ {x}, P x → W.HasTri x
  ytri : ∀ {x}, Y x → G.HasTri x
  yntri : ∀ {x}, Y x → ¬ W.HasTri x
  ypair : ∀ {x}, Y x → ∃ y ∈ W.nb x, Y y
  yuniq : ∀ {x y z}, Y x → Y y → Y z → y ∈ W.nb x → z ∈ W.nb x → y = z
  lone : ∀ {x y}, L x → L y → x = y
  dtwo : ∀ {x y z}, D x → D y → D z → x = y ∨ x = z ∨ y = z
  pp : ∀ {x y}, P x → P y → y ∉ W.nb x
  py : ∀ {x y}, P x → Y y → y ∉ W.nb x
  pl : ∀ {x y}, P x → L y → y ∉ W.nb x
  pd : ∀ {x y}, P x → D y → y ∈ W.nb x → x = p
  ld : ∀ {x y}, L x → D y → y ∉ W.nb x
  dd : ∀ {x y}, D x → D y → y ∉ W.nb x
  path : ∀ {a b c d}, (L a ∨ D a) → Y b → Y c → (L d ∨ D d) →
    b ∈ W.nb a → c ∈ W.nb b → d ∈ W.nb c → [a,b,c,d].Nodup → False

end Chroma.Bare
end

/- BareThetaBook -/
section
/-! Vertex 21 is the far joint of the first arm, numbered immediately
after its six interiors. Vertex 23, on the other arm, also has a mark.
Already this one extra mark contradicts the earlier forbidden subgraphs. -/
namespace Chroma.Bare.ThetaArm
open Oct

private def cert (w : List Label) (i : ℕ) : List ℕ :=
  if 13 ≤ i then
    if i = (w.getD 2 (0,0)).1 then [3,71,i,12,27-i,18,19,20,21,23,17]
    else [1,i,18,19,20,21,23]
  else if (w.getD 0 (0,0)).1 = 8 then
    match i with
    | 0 => [3,82,1,0,23,21,20,19,9,2,8,15,22]
    | 8 => [3,74,8,23,21,20,19,9,2,1,15,22]
    | 9 => [3,74,9,19,20,11,5,4,3,2,23,21]
    | 3 => [3,79,3,2,9,19,20,11,5,4,23,21]
    | 10 => [1,10,16,15,22,21,23]
    | 11 => [0,11,20,21,23]
    | _ => [1,5,6,23,21,20,11]
  else
    match i with
    | 0 => [1,0,1,8,20,21,23]
    | 8 => [0,8,20,21,23]
    | 9 => [1,9,16,15,22,21,23]
    | 3 => [3,79,3,2,1,8,20,19,10,4,23,21]
    | 10 => [3,74,10,19,20,8,1,2,3,4,23,21]
    | 11 => [3,74,11,23,21,20,19,10,4,5,15,22]
    | _ => [3,82,5,6,23,21,20,19,10,4,11,15,22]

private theorem checked : ∀ w ∈ full, ∀ i ∈ ports,
    reject (Draw.join (Draw.join (draw 6 8 w ++ [[]]) 21 23) i 23) 83 (cert w i) = true := by
  decide +kernel

theorem ban {V : Type} [DecidableEq V] {G : Frame V} (h : Final G) {w : List Label}
    (hw : w ∈ full) {i : ℕ} (hi : i ∈ ports) :
    ∀ v, ¬ G.Copy (Draw.join (Draw.join (draw 6 8 w ++ [[]]) 21 23) i 23) v :=
  reject_sound h.toLongStage h.prior (checked w hw i hi)

end Chroma.Bare.ThetaArm
end

/- BareTriEnds -/
section
namespace Chroma.Bare
open Finset

/-- A full triangle or two disjoint triangles whose first two sites have exits. -/
def TriEnds {V : Type} [DecidableEq V] (G : Frame V) (B : Finset V) (f : ℕ → V) : Prop :=
  (∃ u w m, Row G B f 3 3 u w m) ∨
    ∃ u w m v z n, Row G B f 2 3 u w m ∧ Row G B f 2 3 v z n ∧
      Disjoint ((range 3).image u) ((range 3).image v)

end Chroma.Bare
end
