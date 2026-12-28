import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part43
import Conjectures.ArxivProblems.FourHomogeneous.Part59
import Conjectures.ArxivProblems.FourHomogeneous.Part63
import Conjectures.ArxivProblems.FourHomogeneous.Part67
import Conjectures.ArxivProblems.FourHomogeneous.Part68
import Conjectures.ArxivProblems.FourHomogeneous.Part72
import Conjectures.ArxivProblems.FourHomogeneous.Part73
import Conjectures.ArxivProblems.FourHomogeneous.Part74
import Conjectures.ArxivProblems.FourHomogeneous.Part75

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctSatelliteCheck -/
section
namespace Chroma.Divide.Satellite
open Oct

private theorem checked3 : everyIndex verify 3 = true :=
  by decide +kernel
private theorem checked6 : everyIndex verify 6 = true :=
  moreInkChecks (b := 3) checked3 (by decide +kernel)
private theorem checked11 : everyIndex verify 11 = true :=
  moreInkChecks (b := 5) checked6 (by decide +kernel)
private theorem checked12 : everyIndex verify 12 = true :=
  moreInkChecks (b := 1) checked11 (by decide +kernel)
private theorem checked17 : everyIndex verify 17 = true :=
  moreInkChecks (b := 5) checked12 (by decide +kernel)
private theorem checked18 : everyIndex verify 18 = true :=
  moreInkChecks (b := 1) checked17 (by decide +kernel)
private theorem checked19 : everyIndex verify 19 = true :=
  moreInkChecks (b := 1) checked18 (by decide +kernel)
private theorem checked23 : everyIndex verify 23 = true :=
  moreInkChecks (b := 4) checked19 (by decide +kernel)
private theorem checked27 : everyIndex verify 27 = true :=
  moreInkChecks (b := 4) checked23 (by decide +kernel)
private theorem checked31 : everyIndex verify 31 = true :=
  moreInkChecks (b := 4) checked27 (by decide +kernel)
private theorem checked35 : everyIndex verify 35 = true :=
  moreInkChecks (b := 4) checked31 (by decide +kernel)
private theorem checked36 : everyIndex verify 36 = true :=
  moreInkChecks (b := 1) checked35 (by decide +kernel)
private theorem checked40 : everyIndex verify 40 = true :=
  moreInkChecks (b := 4) checked36 (by decide +kernel)
private theorem checked45 : everyIndex verify 45 = true :=
  moreInkChecks (b := 5) checked40 (by decide +kernel)
private theorem checked46 : everyIndex verify 46 = true :=
  moreInkChecks (b := 1) checked45 (by decide +kernel)
private theorem checked51 : everyIndex verify 51 = true :=
  moreInkChecks (b := 5) checked46 (by decide +kernel)
private theorem checked52 : everyIndex verify 52 = true :=
  moreInkChecks (b := 1) checked51 (by decide +kernel)
private theorem checked56 : everyIndex verify 56 = true :=
  moreInkChecks (b := 4) checked52 (by decide +kernel)
private theorem checked57 : everyIndex verify 57 = true :=
  moreInkChecks (b := 1) checked56 (by decide +kernel)
private theorem checked61 : everyIndex verify 61 = true :=
  moreInkChecks (b := 4) checked57 (by decide +kernel)
private theorem checked62 : everyIndex verify 62 = true :=
  moreInkChecks (b := 1) checked61 (by decide +kernel)
private theorem checked65 : everyIndex verify 65 = true :=
  moreInkChecks (b := 3) checked62 (by decide +kernel)
private theorem checked66 : everyIndex verify 66 = true :=
  moreInkChecks (b := 1) checked65 (by decide +kernel)
private theorem checked69 : everyIndex verify 69 = true :=
  moreInkChecks (b := 3) checked66 (by decide +kernel)
private theorem checked71 : everyIndex verify 71 = true :=
  moreInkChecks (b := 2) checked69 (by decide +kernel)
private theorem checked72 : everyIndex verify 72 = true :=
  moreInkChecks (b := 1) checked71 (by decide +kernel)
private theorem checked74 : everyIndex verify 74 = true :=
  moreInkChecks (b := 2) checked72 (by decide +kernel)
private theorem checked75 : everyIndex verify 75 = true :=
  moreInkChecks (b := 1) checked74 (by decide +kernel)
private theorem checked79 : everyIndex verify 79 = true :=
  moreInkChecks (b := 4) checked75 (by decide +kernel)

theorem checks {k : ℕ} (hk : k < 79) :
    singles k = true ∧ twice k = true ∧ more k = true ∧ fours k = true := by
  have h := (everyIndex_iff _ _).mp checked79 k hk
  simp only [verify,Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

end Chroma.Divide.Satellite
end

/- WoodSplit -/
section
namespace Chroma.Oct.Coarse
open Finset Chroma.Oct.Fiber
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {k q y i : ℕ} {a b : V} {h : Bool} {f x v r : ℕ → V} {U : ℕ → Finset V}
    {N : List ℕ} {B : ℕ × V → Finset V} {c g : V → Hue} {e : ℕ × V}

theorem Wood.compatible (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N) :
    Fit (sheet k).rows y q h N (ties G (sheet k).rows y f q h N x)
      (arms G (G.restrict (G.verts \ S)) (sheet k).rows y f q h N x B) := by
  have hD := ties_shape G (sheet k).rows y f q h N x
  refine ⟨w.size,w.odd,w.order,w.buds,ties_perm p w ok,hD.1,hD.2,fun i hi =>
    w.all_count p ok hi,?_⟩
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  exact ⟨code_bound _ _ _ _ _,(w.mass p (mem_toList.mp he)).1⟩

theorem Wood.only_one (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U)
    (solo : Solo (slots (sheet k).rows y).length
      (arms G (G.restrict (G.verts \ S)) (sheet k).rows y f q h N x B))
    (hi : i < (slots (sheet k).rows y).length)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x)
    (pos : val (record G (sheet k).rows y f (B e)) i ≠ 0)
    (d : ℕ × V) (hd : d ∈ foliage (G.restrict (G.verts \ S)) q h N x)
    (ne : d ≠ e) : bumps G (sheet k).rows y f (B d) i = ∅ := by
  have h₁ := solo i hi
  unfold arms at h₁
  rw [List.filter_map,List.length_map,← List.toFinset_card_of_nodup
    ((Finset.nodup_toList _).filter _)] at h₁
  by_contra h
  have nz : val (record G (sheet k).rows y f (B d)) i ≠ 0 := by
    rw [w.digit p hd hi]
    exact mt card_eq_zero.mp h
  apply ne
  exact card_le_one_iff.mp h₁
    (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_toList.mpr hd,bne_iff_ne.mpr nz⟩))
    (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_toList.mpr he,bne_iff_ne.mpr pos⟩))

theorem Wood.plus (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N)
    (co : Coloring (G.restrict (G.verts \ S)) q h N x B c)
    (hi : i < (slots (sheet k).rows y).length) :
    val (tones G S (sheet k).rows y f c) i =
      (sums q h (ties G (sheet k).rows y f q h N x) i +
       ∑ d ∈ foliage (G.restrict (G.verts \ S)) q h N x,
          ∑ u ∈ bumps G (sheet k).rows y f (B d) i, (c u).val) % 3 := by
  rw [digit_tones hi,w.pieces,← w.direct_total p ok co hi]
  rfl

theorem Wood.stationary (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N)
    (co : Coloring (G.restrict (G.verts \ S)) q h N x B c)
    (hi : i < (slots (sheet k).rows y).length)
    (hz : loadAt (arms G (G.restrict (G.verts \ S)) (sheet k).rows y f q h N x B) i = 0) :
    val (tones G S (sheet k).rows y f c) i =
      sums q h (ties G (sheet k).rows y f q h N x) i % 3 := by
  rw [w.load p hi,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hz
  rw [w.plus p ok co hi,sum_eq_zero (fun e he => by rw [card_eq_zero.mp (hz e he),sum_empty]),
    Nat.add_zero]

omit [DecidableEq V] in
theorem adjust_sum {T : Finset V} {s t : ℕ}
    (hc : ∀ u ∈ T, c u ≠ topHue) (hg : ∀ u ∈ T, g u = adjusts s t (c u)) :
    (∑ u ∈ T, (g u).val) % 3 = (s * (∑ u ∈ T, (c u).val) + t*T.card) % 3 := by
  have eq : ∑ u ∈ T, (g u).val = ∑ u ∈ T, (s*(c u).val+t) % 3 := by
    apply sum_congr rfl
    intro u hu
    rw [hg _ hu,adjusts,ite_eq_right (hc _ hu)]
  rw [eq,← sum_nat_mod,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_comm T.card]

theorem result_move {A C E s b k : ℕ} (hs : s = 1 ∨ s = 2)
    (he : E % 3 = (s*C + b*k) % 3) :
    (A+E) % 3 = (A % 3 + s*(((A+C) % 3+3-A % 3) % 3) + b*k) % 3 := by
  rcases hs with rfl|rfl <;> omega

end Chroma.Oct.Coarse
end

/- WoodReady -/
section
namespace Chroma.Oct.Coarse
open Finset Chroma.Oct.Fiber
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {k q y i : ℕ} {a b : V} {h : Bool} {f x v r : ℕ → V} {U : ℕ → Finset V}
    {N : List ℕ} {B : ℕ × V → Finset V} {c g : V → Hue} {e : ℕ × V}

theorem Wood.plus_one (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N)
    (solo : Solo (slots (sheet k).rows y).length
      (arms G (G.restrict (G.verts \ S)) (sheet k).rows y f q h N x B))
    (hi : i < (slots (sheet k).rows y).length)
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x)
    (pos : val (record G (sheet k).rows y f (B e)) i ≠ 0)
    (co : Coloring (G.restrict (G.verts \ S)) q h N x B c) :
    val (tones G S (sheet k).rows y f c) i =
      (sums q h (ties G (sheet k).rows y f q h N x) i +
       ∑ u ∈ bumps G (sheet k).rows y f (B e) i, (c u).val) % 3 := by
  rw [w.plus p ok co hi,sum_eq_single_of_mem e he]
  intro d hd ne
  rw [w.only_one p solo hi he pos d hd ne,sum_empty]

theorem Wood.affine (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N)
    (solo : Solo (slots (sheet k).rows y).length
      (arms G (G.restrict (G.verts \ S)) (sheet k).rows y f q h N x B))
    (he : e ∈ foliage (G.restrict (G.verts \ S)) q h N x) :
    Affine (slots (sheet k).rows y).length (record G (sheet k).rows y f (B e))
      (column q h e.1) (contribution q h (ties G (sheet k).rows y f q h N x)
        (slots (sheet k).rows y).length)
      (actual G S (sheet k).rows y f q h N x B) := by
  rintro _ ⟨c,co,rfl⟩
  obtain ⟨d,hl,ne,t⟩ := w.permute co he
  refine ⟨d,hl,ne,?_⟩
  intro u hu b hb hn
  obtain ⟨g,hg,chg,off⟩ := t u hu b hb hn
  refine ⟨_,⟨g,hg,rfl⟩,stable p w he off,?_⟩
  intro i hi pos
  rw [digit_sums hi,w.plus_one p ok solo hi he pos hg,
    w.plus_one p ok solo hi he pos co,w.digit p he hi]
  apply result_move hu
  exact adjust_sum (fun z hz => (w.contact co he (face_on p.chart hi) hz).2.2)
    (fun z hz => chg _ (mem_inter.mp hz).2)

theorem Wood.active (w : Wood (G.restrict (G.verts \ S)) a b q h N x B)
    (p : Central G k S f y a b q h v r U) (ok : TableOK q h N) :
    Active (slots (sheet k).rows y).length (misses k) q h (ties G (sheet k).rows y f q h N x)
      (arms G (G.restrict (G.verts \ S)) (sheet k).rows y f q h N x B)
      (actual G S (sheet k).rows y f q h N x B) := by
  constructor
  · obtain ⟨c,hc⟩ := w.coloring (fun _ he => (w.tuned p he).1)
    exact ⟨_,c,hc,rfl⟩
  · rintro _ ⟨c,co,rfl⟩
    exact ⟨tones_bound _ _ _ _ _ _,p.outer c (w.gives ok p.ports p.ne co)⟩
  · rintro _ ⟨c,co,rfl⟩ i hi hz
    exact w.stationary p ok co hi hz
  · intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    exact marginal p w (mem_toList.mp he)
  intro solo z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  exact w.affine p ok solo (mem_toList.mp he)

end Chroma.Oct.Coarse
end

/- EndCentral -/
section
namespace Chroma.Oct
open Finset Coarse

variable {V : Type} [DecidableEq V] {G W : Frame V} {S : Finset V}
    {k q y : ℕ} {a b : V} {h : Bool} {f x v r : ℕ → V} {U : ℕ → Finset V}
    {N : List ℕ}

namespace Coarse
private theorem picked_buds {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (sub : a ⊆ b) : a.Sublist b := by
  induction b generalizing a with
  | nil => simpa using sub
  | cons x b ih =>
    obtain ⟨_,hp⟩ := List.pairwise_cons.mp hb
    by_cases hx : x ∈ a
    · cases a with
      | nil => contradiction
      | cons y a =>
        obtain ⟨hy,hs⟩ := List.pairwise_cons.mp ha
        have e : y = x := by
          rcases List.mem_cons.mp (sub List.mem_cons_self) with e|h
          · exact e
          have le := (List.pairwise_cons.mp hb).1 y h
          rcases List.mem_cons.mp hx with e|h'
          · exact e.symm
          exact (not_lt_of_ge le.le (hy x h')).elim
        subst y
        apply List.Sublist.cons_cons _ (ih hs (by exact hp) ?_)
        intro z hz
        exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ hz))).resolve_left (hy z hz).ne'
    exact List.Sublist.cons _ (ih ha hp (fun _ h => (List.mem_cons.mp (sub h)).resolve_left
      (fun e => hx (e ▸ h))))

theorem Center.rows_ok_set (fit : Center W a b q h N x) : N ∈ budRows q h := by
  cases h with
  | true =>
    have hz : N = [] := by
      cases N with
      | nil => rfl
      | cons x xs => exact Bool.noConfusion (fit.buds x List.mem_cons_self).2.2.2
    simp [budRows,hz]
  | false =>
    rw [budRows,ite_eq_right (by decide),List.mem_sublists]
    refine picked_buds fit.order (List.pairwise_lt_range.filter _) ?_
    intro i hi
    obtain ⟨hi0,hi1,hi2,_⟩ := fit.buds i hi
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hi1,decide_eq_true ⟨hi0,hi2⟩⟩

end Coarse

theorem Central.impossible (p : Central G k S f y a b q h v r U) : False := by
  obtain ⟨N,x,z⟩ := p.make_center p.permit
  obtain ⟨lo,eq,hi,amount⟩ := p.costs
  obtain ⟨tot,bound⟩ := port_bounds p.index p.root
  have q14 : q ≤ 14 := by unfold room at hi; split_ifs at * <;> omega
  have ok := row_check z.size z.odd q14 h N z.rows_ok_set
  obtain ⟨B,w⟩ := z.grow p ok
  have acts := w.active p ok
  have fit := w.compatible p ok
  obtain ⟨g,c⟩ := ties_copy p w ok
  exact Coarse.impossible p.stage p.index p.root p.prior fit acts c lo (eq.le.trans amount)

theorem no_central (p : Remnant G) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,c⟩ := p
  exact c.impossible

theorem final_or_split (z : G.LongStage) : Prior G 83 ∨ Split G :=
  (cases z).imp id (fun e => e.resolve_right no_central)

theorem two_cases [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (h3 : A.IsRegularOfDegree 3)
    (h : ∃ f : V → ℕ, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2)
    (hn : ¬ ∃ f : V → Fin 4, (∀ x y, A.Adj x y → f x ≠ f y) ∧
      ∀ x, ((A.neighborFinset x).image f).card = 2) :
    ∃ H : Frame V, H.LongStage ∧ H.HasCircuit 8 ∧ (Prior H 83 ∨ Split H) := by
  obtain ⟨H,e,p⟩ := Frame.eight_reduction A h3 h hn
  exact ⟨H,e,p,final_or_split e⟩

end Chroma.Oct
end

/- HighLarge -/
section
/-! Only the smaller of the two large components needs its full residual
check. The connected complement on that side moves intact to the other
large component. The opposite complement is read back in the first chart. -/
namespace Chroma.HighMark
open Finset Oct Divide
variable {V : Type} [DecidableEq V] {G : Frame V} {S T A B D : Finset V}
    {f g h : ℕ → V} {e : Entry} {i : ℕ}

namespace Mirror

private theorem trade_iff (m : Mirror G S f T g) {x : V} (hn : x ∉ S) :
    x ∈ T ↔ x ∈ G.nb (f 1) ∨ x ∈ G.nb (f 7) := by
  have a := m.diff
  rw [show ({g 11,g 12} : Finset V) = {g 11} ∪ {g 12} by simp,
    ← m.eleven,← m.twelve] at a
  have b := Finset.ext_iff.mp a x
  simpa only [mem_union,mem_sdiff,hn,not_false_eq_true,and_true] using b

private theorem connected_in_part (p : Part G T B) (sub : D ⊆ G.verts \ T)
    (linked : (G.restrict D).Linked 1) (meet : ∃ x ∈ D, x ∈ B) : D ⊆ B := by
  by_contra h
  have strict : D ∩ B ⊂ (G.restrict D).verts := by
    rw [G.restrict_verts (sub.trans sdiff_subset)]
    exact ⟨inter_subset_left,fun e => h (e.trans inter_subset_right)⟩
  obtain ⟨x,hx,hb⟩ := meet
  have le := linked _ strict ⟨x,mem_inter.mpr ⟨hx,hb⟩⟩
  have hz : (G.restrict D).cross (D ∩ B) = 0 := by
    apply Frame.cross_zero_iff_closed.mpr
    intro u hu v hv
    obtain ⟨_,ha,hd⟩ := G.restrict_mem.mp hv
    exact mem_inter.mpr ⟨hd,by_contra fun hn =>
      (mem_sdiff.mp (sub hd)).2 (p.closed u (mem_inter.mp hu).2 v ha hn)⟩
  omega

private structure Diagram (G : Frame V) (S : Finset V) (f : ℕ → V) (A : Finset V)
    (e : Entry) (h : ℕ → V) : Prop where
  site : Site G 79 S f A
  shape : LargeShape e
  weight : e.weight = G.cross A
  model : (G.restrict (S ∪ A)).Models (grid 79 e.form) h
  back : ∀ i < 16, h i = f i

private theorem diagram (p : Site G 79 S f A) (hw : 8 ≤ G.cross A)
    (r : Result G 79 S f A) : ∃ e h, Diagram G S f A e h := by
  obtain ⟨e,he,w,h,z,b⟩ := r
  exact ⟨e,h,p,largeShape he (hw.trans_eq w.symm),w,z,b⟩

namespace Diagram

private theorem full (p : Diagram G S f A e h)
    (hi : i < 16) (hc : (typed (grid 79 e.form) i).card = 3) :
    G.nb (f i) ⊆ S ∪ A := by
  have n := p.model.far_count p.site.stage.cubic p.shape.wf (hi.trans_le p.shape.size)
  rw [p.back i hi,hc] at n
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

private theorem take (p : Diagram G S f A e h) (m : Mirror G S f T g) :
    T \ S ⊆ A := by
  intro x hx
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hx
  have e : x ∈ S ∪ A := ((m.trade_iff hs).mp ht).elim
    (fun h => p.full (by decide) p.shape.one h)
    (fun h => p.full (by decide) p.shape.seven h)
  exact (mem_union.mp e).resolve_left hs

private theorem touch (p : Diagram G S f A e h) (m : Mirror G S f T g) :
    ∃ u ∈ S \ T, ∃ x ∈ G.verts \ (S ∪ A), x ∈ G.nb u := by
  have key (i : ℕ) (hi : i < 16) (hit : f i ∈ S \ T)
      (hc : (typed (grid 79 e.form) i).card < 3) :
      ∃ u ∈ S \ T, ∃ x ∈ G.verts \ (S ∪ A), x ∈ G.nb u := by
    have n := p.model.far_count p.site.stage.cubic p.shape.wf (hi.trans_le p.shape.size)
    rw [p.back i hi] at n
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nb (f i) \ (S ∪ A)).card by omega)
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact ⟨_,hit,x,mem_sdiff.mpr ⟨G.sub hx,hn⟩,hx⟩
  rcases p.shape.fresh with a|a
  · exact key 11 (by decide) (by rw [m.swap.diff]; simp) a
  exact key 12 (by decide) (by rw [m.swap.diff]; simp) a

private theorem absorb (p : Diagram G S f A e h) (m : Mirror G S f T g)
    (b : Part G T B) (st : S \ T ⊆ B)
    (linked : (G.restrict (G.verts \ (S ∪ A))).Linked 1) :
    G.verts \ (S ∪ A) ⊆ B := by
  have sub : G.verts \ (S ∪ A) ⊆ G.verts \ T := by
    intro x hx
    obtain ⟨hv,hs⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hv,fun ht => hs (mem_union_right S ?_)⟩
    exact p.take m (mem_sdiff.mpr ⟨ht,fun h => hs (mem_union_left A h)⟩)
  apply connected_in_part b sub linked
  obtain ⟨u,hu,x,hx,he⟩ := p.touch m
  exact ⟨x,hx,by_contra fun hn => (mem_sdiff.mp (sub hx)).2 (b.closed u (st hu) x he hn)⟩

private theorem outside (p : Diagram G S f A e h)
    (hi : i < (grid 79 e.form).length) : h i ∉ S ↔ 16 ≤ i := by
  constructor
  · intro hs
    by_contra! hlt
    rw [p.back i hlt] at hs
    exact hs (p.site.chart.on_shore hlt)
  intro hle hs
  rw [← G.restrict_verts p.site.sub,p.site.chart.verts] at hs
  obtain ⟨j,hj,eq⟩ := mem_image.mp hs
  have hj' : j < 16 := mem_range.mp hj
  rw [← p.back j hj'] at eq
  have := p.model.inj (mem_range.mpr (hj'.trans_le p.shape.size)) (mem_range.mpr hi) eq
  omega

private theorem either_port (p : Diagram G S f A e h)
    (hi : i < (grid 79 e.form).length) (j : ℕ) (hj : j < 16) :
    h i ∈ G.nb (f j) ↔ i ∈ typed (grid 79 e.form) j := by
  rw [← p.back j hj]
  exact p.model.ambient_adj p.shape.wf (hj.trans_le p.shape.size) hi

private theorem off_port (p : Diagram G S f A e h) (m : Mirror G S f T g)
    (hi : i < (grid 79 e.form).length) (ho : 16 ≤ i) :
    h i ∈ T ↔ i ∈ typed (grid 79 e.form) 1 ∨ i ∈ typed (grid 79 e.form) 7 := by
  rw [m.trade_iff ((p.outside hi).mpr ho),p.either_port hi 1 (by decide),p.either_port hi 7 (by decide)]

private theorem leaves (p : Diagram G S f A e h) (m : Mirror G S f T g)
    (hi : i < (grid 79 e.form).length) (h1 : i ∉ typed (grid 79 e.form) 1)
    (h7 : i ∉ typed (grid 79 e.form) 7) (ho : 16 ≤ i ∨ i = 11 ∨ i = 12) : h i ∉ T := by
  rcases ho with ho|rfl|rfl
  · exact fun ht => ((p.off_port m hi ho).mp ht).elim h1 h7
  · rw [p.back 11 (by decide)]
    exact (mem_sdiff.mp (show f 11 ∈ S \ T by rw [m.swap.diff]; simp)).2
  rw [p.back 12 (by decide)]
  exact (mem_sdiff.mp (show f 12 ∈ S \ T by rw [m.swap.diff]; simp)).2

private theorem residual (p : Diagram G S f A e h) (m : Mirror G S f T g)
    (d : Part G T D) (da : D ⊆ A) : 14 < G.cross A + G.cross D := by
  let R := grid 79 e.form
  let U := (range R.length).filter fun i => h i ∈ D
  have sub : U ⊆ range R.length := filter_subset _ _
  have cover : U.image h = D := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    intro hx
    have he : x ∈ (G.restrict (S ∪ A)).verts :=
      mem_inter.mpr ⟨(mem_sdiff.mp (d.sub hx)).1,mem_union_right _ (da hx)⟩
    rw [p.model.verts] at he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem h (mem_filter.mpr ⟨hi,hx⟩)
  have ne : U.Nonempty := by
    obtain ⟨x,hx⟩ := d.nonempty
    rw [← cover] at hx
    obtain ⟨i,hi,_⟩ := mem_image.mp hx
    exact ⟨i,hi⟩
  have cut := Short.row_cross p.site.stage.cubic p.model p.shape.wf sub
  rw [cover] at cut
  rw [cut,← p.weight]
  apply p.shape.residual U ne sub
  · intro i hi
    have hl := mem_range.mp (sub hi)
    have hd := (mem_filter.mp hi).2
    have outside := (p.outside hl).mp (mem_sdiff.mp (p.site.shore.sub (da hd))).2
    have missing := (mem_sdiff.mp (d.sub hd)).2
    rw [p.off_port m hl outside,not_or] at missing
    exact ⟨outside,missing⟩
  intro i hi j hj ho h1 h7
  have li := mem_range.mp (sub hi)
  have lj := p.shape.wf i li hj
  have edge := (p.model.ambient_adj p.shape.wf li (mem_range.mp lj)).mpr hj
  exact mem_filter.mpr ⟨lj,by_contra fun hn =>
    p.leaves m (mem_range.mp lj) h1 h7 ho (d.closed _ (mem_filter.mp hi).2 _ edge hn)⟩

end Diagram

def BigSide (G : Frame V) (S : Finset V) (f : ℕ → V) (A : Finset V) : Prop :=
  Site G 79 S f A ∧ 8 ≤ G.cross A ∧ Result G 79 S f A ∧
  Part G S (G.verts \ (S ∪ A)) ∧ (G.restrict (G.verts \ (S ∪ A))).Linked 1

private theorem smaller (m : Mirror G S f T g)
    (a : BigSide G S f A) (b : BigSide G T g B) : G.cross B < G.cross A := by
  obtain ⟨pa,la,ra,_,ha⟩ := a
  obtain ⟨pb,lb,rb,db,_⟩ := b
  obtain ⟨_,_,u⟩ := diagram pa la ra
  obtain ⟨_,_,v⟩ := diagram pb lb rb
  have st := v.take m.swap
  have absorb := u.absorb m pb.shore st ha
  have sub : G.verts \ (T ∪ B) ⊆ A := by
    intro x hx
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
    rw [mem_union,not_or] at hn
    have hs : x ∉ S := fun he => hn.2 (st (mem_sdiff.mpr ⟨he,hn.1⟩))
    by_contra h
    exact hn.2 (absorb (mem_sdiff.mpr ⟨hv,fun he => (mem_union.mp he).elim hs h⟩))
  have gap := u.residual m db sub
  have total := pb.shore.cut_rest pb.sub
  have budget : G.cross T = 14 := (CutRows.size pb.toRegion pb.lower pb.upper).2.1
  rw [CutRows.rest] at gap
  omega

theorem no_large (m : Mirror G S f T g)
    (a : BigSide G S f A) (b : BigSide G T g B) : False :=
  (m.smaller a b).asymm (m.swap.smaller b a)

end Mirror
end Chroma.HighMark
end
