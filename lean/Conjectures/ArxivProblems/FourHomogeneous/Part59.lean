import Conjectures.ArxivProblems.FourHomogeneous.Part55
import Conjectures.ArxivProblems.FourHomogeneous.Part57

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctAllocate -/
section
namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

abbrev Pick := Links × ℕ
abbrev Tray := List Pick
abbrev Trays := List Tray
abbrev BanTable := ℕ → ℕ → ℕ → Bool → List ℕ → List Links

/-- Static options for one terminal, rejecting forbidden shapes contained
entirely in that one terminal's links. -/
def tray (n q : ℕ) (h : Bool) (s : List ℕ) (i r c T : ℕ) (geo : Geo) : Tray :=
  (one n q h s i r c T).filterMap fun p =>
    let E := p.1.map fun j => (i,j)
    if bad geo (edgeMask E) then none else some (E,p.2)

def seatMask (p : Pick) := Reject.mark (p.1.map Prod.snd)

def narrow (f : Free) (t : ℕ) (row : Tray) : Tray :=
  row.filter fun p => usable f (seatMask p) && (t &&& p.2 != 0)

/-- Move a shortest row to the front. -/
def chooseRow : Trays → Trays
  | [] => []
  | r::rs =>
    if r.isEmpty then r::rs else
    match chooseRow rs with
    | [] => [r]
    | s::ss => if !s.isEmpty && r.length ≤ s.length then r::s::ss else s::r::ss

/-- Explore direct links without reusing ports. At each stage the live
colour words must lie in every mask seen so far. -/
def explore (n q : ℕ) (h : Bool) (g : List ℕ) (geo : Geo) : ℕ → Trays → Free → ℕ → Links → ℕ → Bool
  | 0, rs, _, t, B, _ => rs.isEmpty && close n q h B g t
  | a+1, rs, f, t, B, used =>
    match chooseRow (rs.map (narrow f t)) with
    | [] => false
    | r::rest => r.all fun p =>
      let seen := used ||| edgeMask p.1
      bad geo seen || explore n q h g geo a rest (spend f (seatMask p)) (t &&& p.2)
        (B ++ p.1) seen

/-- Use a common expression for all plans requiring the same number of
direct links at a given position. -/
def dispatch (n q : ℕ) (h : Bool) (s : List ℕ) (i c T : ℕ) (geo : Geo) : ℕ → Tray
  | 1 => tray n q h s i 1 c T geo
  | 2 => tray n q h s i 2 c T geo
  | j => tray n q h s i j c T geo

def demand (n : ℕ) (cap : ℕ → ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).filter fun i => usage g i < cap i

def arrange (n q : ℕ) (h : Bool) (s : List ℕ) (cap : ℕ → ℕ)
    (T : ℕ) (geo : Geo) (p : Groups) : Bool :=
  let rs := (demand n cap p.1).map fun i =>
    dispatch n q h s i (cap i) T geo (cap i - usage p.1 i)
  explore n q h p.1 geo rs.length rs (initial s) p.2 [] 0

def assigns (book : BanTable) (k y q : ℕ) (h : Bool) (N : List ℕ) : Bool :=
  let R := (sheet k).rows
  let n := (slots R y).length
  let F := total R y - room q h - N.length
  let ps := packets n (width R y) (options k) (misses k) F F
  let geo := geometry (book k y q h N)
  ps.isEmpty || bad geo 0 ||
    ps.all (arrange n q h (seats q h N) (width R y) (misses k) geo)

def sites (k y : ℕ) : List (ℕ × Bool × List ℕ) :=
  let b := total (sheet k).rows y
  [false,true].flatMap fun h =>
    (List.range (b+1)).flatMap fun q =>
      if decide ((if h then 5 else 7) ≤ q ∧ q % 2 = 1 ∧
          room q h ≤ b ∧ b ≤ room q h + 5) then
        ((budsets q h).filter fun N => room q h + N.length ≤ b).map fun N => (q,h,N)
      else []

def siteOK (book : BanTable) (k y : ℕ) (a : ℕ × Bool × List ℕ) : Bool :=
  assigns book k y a.1 a.2.1 a.2.2

def assignRow (book : BanTable) (k : ℕ) : Bool :=
  match planY k with
  | none => true
  | some y =>
    let R := (sheet k).rows
    (misses k == 0) || ((List.range (slots R y).length).all (fun i => width R y i ≤ 2) &&
       (sites k y).all (siteOK book k y))

end Chroma.Oct.Coarse
end

/- OctSearchProof -/
section
namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

/-- A real set of links can be read by taking one option from every row. -/
private def Realizes (n : ℕ) (U : ℕ → Prop) : Trays → Links → Prop
  | [], L => L = []
  | r::rs, L =>
    ∃ p ∈ r, Within n p.2 U ∧ (p.1.map Prod.snd).Nodup ∧
      ∃ K, L.Perm (p.1 ++ K) ∧ Realizes n U rs K

variable {n q T : ℕ} {h : Bool} {D B A L : Links} {rs : Trays} {U : ℕ → Prop}

private theorem actual_perm {E : Links} (hp : L.Perm E) (hl : Realizes n U rs L) :
    Realizes n U rs E := by
  cases rs with
  | nil =>
    rw [Realizes] at hl ⊢
    rw [hl] at hp
    exact List.Perm.eq_nil hp.symm
  | cons r rs =>
    rw [Realizes] at hl ⊢
    obtain ⟨p,hm,hw,hn,K,hk,ht⟩ := hl
    exact ⟨p,hm,hw,hn,K,hp.symm.trans hk,ht⟩

private theorem actual_swap {r s : Tray} (hl : Realizes n U (r::s::rs) L) :
    Realizes n U (s::r::rs) L := by
  rw [Realizes] at hl ⊢
  obtain ⟨p,hm,hw,hn,K,hk,ht⟩ := hl
  rw [Realizes] at ht
  obtain ⟨a,ha,hw',hn',J,hj,hu⟩ := ht
  refine ⟨a,ha,hw',hn',p.1 ++ J,?_,?_⟩
  · refine hk.trans ((hj.append_left _).trans ?_)
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  rw [Realizes]
  exact ⟨p,hm,hw,hn,J,List.Perm.refl _,hu⟩

private theorem choose_length (xs : Trays) : (chooseRow xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [chooseRow]
    split
    · rfl
    cases e : chooseRow rs with
    | nil => simp [← ih,e]
    | cons s ss => simp only; split <;> simp [← ih,e]

private theorem actual_choose (hl : Realizes n U rs L) :
    Realizes n U (chooseRow rs) L := by
  induction rs generalizing L with
  | nil => exact hl
  | cons r rs ih =>
    rw [Realizes] at hl
    obtain ⟨p,hm,hw,hn,K,hk,ht⟩ := hl
    have hp : Realizes n U (r::chooseRow rs) L := by
      rw [Realizes]
      exact ⟨p,hm,hw,hn,K,hk,ih ht⟩
    rw [chooseRow]
    split
    · rw [Realizes]
      exact ⟨p,hm,hw,hn,K,hk,ht⟩
    cases e : chooseRow rs with
    | nil => rwa [e] at hp
    | cons s ss =>
      rw [e] at hp
      simp only
      split
      · exact hp
      exact actual_swap hp

private theorem actual_narrow {f : Free} (hl : Realizes n U rs L) (he : ∃ x, U x)
    (ht : Within n T U) (fr : FreeFor f (L.map Prod.snd)) :
    Realizes n U (rs.map (narrow f T)) L := by
  induction rs generalizing L with
  | nil => exact hl
  | cons r rs ih =>
    rw [Realizes] at hl
    obtain ⟨p,hm,hw,hn,K,hk,hu⟩ := hl
    have eq := hk.map Prod.snd
    rw [List.map_append] at eq
    have us := (spend_for fr eq hn).1
    have rear := freeFor_front (freeFor_perm (eq.trans List.perm_append_comm) fr)
    rw [List.map_cons,Realizes]
    refine ⟨p,List.mem_filter.mpr ⟨hm,?_⟩,hw,hn,K,hk,ih hu rear⟩
    rw [Bool.and_eq_true]
    exact ⟨us,bne_iff_ne.mpr (within_nonzero he (within_meet ht hw))⟩

private theorem dispatch_eq (n q : ℕ) (h : Bool) (s : List ℕ) (i c T : ℕ) (geo : Geo)
    (r : ℕ) : dispatch n q h s i c T geo r = tray n q h s i r c T geo := by
  match r with
  | 0 | 1 | 2 | _+3 => rfl

private theorem actual_trays {R : Table} {y : ℕ} {N : List ℕ} {bl : List Links}
    (fit : Fit R y q h N D A) (act : Active (slots R y).length T q h D A U)
    (cw : ∀ i < (slots R y).length, width R y i ≤ 2) (ok : ∀ E ⊆ D, bad (geometry bl) (edgeMask E) = false) :
    Realizes (slots R y).length U
      ((demand (slots R y).length (width R y) (A.map Prod.fst)).map fun i =>
        dispatch (slots R y).length q h (seats q h N) i (width R y i) T (geometry bl)
          (width R y i - usage (A.map Prod.fst) i)) D := by
  have cov : ∀ d ∈ D, d.1 ∈ demand (slots R y).length (width R y) (A.map Prod.fst) := by
    intro d hd
    have hi := fit.inside d hd
    have hc := fit.count d.1 hi
    have he : d.2 ∈ direct D d.1 := direct_mem.mpr hd
    have hp := List.length_pos_of_mem he
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true ?_⟩
    rw [usage_map]
    omega
  refine actual_perm (direct_perm D (demand (slots R y).length (width R y) (A.map Prod.fst))
    (List.nodup_range.filter _) cov) ?_
  generalize he : demand (slots R y).length (width R y) (A.map Prod.fst) = is
  have hs : ∀ i ∈ is, i < (slots R y).length := fun i hi =>
    List.mem_range.mp (List.mem_filter.mp (show i ∈ demand (slots R y).length
      (width R y) (A.map Prod.fst) from he.symm ▸ hi)).1
  clear he cov
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := hs i List.mem_cons_self
    have seats_ok (u : ℕ) (hu : u ∈ direct D i) : u ∈ seats q h N :=
      fit.perm.subset (List.mem_append_left _ (List.mem_map.mpr
        ⟨(i,u),direct_mem.mp hu,rfl⟩))
    have eq := fit.count i hi
    have wc := cw i hi
    obtain ⟨l,m,hm,hp,hw⟩ := one_cover (q := q) (h := h) (c := width R y i) (direct_nodup i fit.uniq) seats_ok
      (show (direct D i).length = width R y i - usage (A.map Prod.fst) i by
        rw [usage_map]; omega) (by omega) hi act.range act.exists_point
        (fun he x hx => act.fixed x hx i hi (by rw [usage_map] at he; omega))
    let L := l.map fun j => (i,j)
    have sub : L ⊆ D := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact direct_mem.mp (hp.subset hj)
    rw [List.map_cons,List.flatMap_cons,Realizes]
    refine ⟨(L,m),?_,hw,?_,_,(hp.symm.map (fun j => (i,j))).append_right _,
      ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))⟩
    · rw [dispatch_eq]
      apply List.mem_filterMap.mpr
      refine ⟨(l,m),hm,?_⟩
      change (if bad (geometry bl) (edgeMask L) then none else some (L,m)) = _
      rw [ok _ sub]
      rfl
    simpa [L,Function.comp_def] using hp.nodup_iff.mpr (direct_nodup i fit.uniq)

private theorem explore_false {a t : ℕ} {f : Free} {geo : Geo}
    (act : Active n T q h D A U)
    (ok : ∀ E ⊆ D, bad geo (edgeMask E) = false)
    (len : rs.length = a)
    (hl : Realizes n U rs L) (perm : (B ++ L).Perm D)
    (fr : FreeFor f (L.map Prod.snd)) (hw : Within n t U)
    (run : explore n q h (A.map Prod.fst) geo a rs f t B (edgeMask B) = true) :
    False := by
  induction a generalizing rs L B f t with
  | zero =>
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp len
    obtain rfl : L = [] := hl
    rw [List.append_nil] at perm
    rw [explore,Bool.and_eq_true] at run
    exact close_sound act perm rfl hw run.2
  | succ a ih =>
    have real := actual_choose (actual_narrow hl act.exists_point hw fr)
    have sz : (chooseRow (rs.map (narrow f t))).length = a+1 := by
      rw [choose_length,List.length_map,len]
    rw [explore] at run
    cases e : chooseRow (rs.map (narrow f t)) with
    | nil => simp [e] at sz
    | cons r rest =>
      rw [e,Realizes] at real
      rw [e,List.length_cons,Nat.succ_inj] at sz
      rw [e] at run
      obtain ⟨p,hp,wt,hn,K,hk,hrest⟩ := real
      have step := List.all_eq_true.mp run p hp
      have part : (B ++ p.1 ++ K).Perm D := by
        rw [List.append_assoc]
        exact (hk.symm.append_left _).trans perm
      have safe := ok (B ++ p.1) (fun _ he => part.subset (List.mem_append_left _ he))
      have eq := hk.map Prod.snd
      rw [List.map_append] at eq
      refine ih sz hrest part (spend_for fr eq hn).2 (within_meet hw wt) ?_
      simp only [← edgeMask_append,safe,Bool.false_or] at step
      exact step

theorem arrange_false {R : Table} {y : ℕ} {N : List ℕ} {bl : List Links} {t : ℕ}
    (fit : Fit R y q h N D A) (act : Active (slots R y).length T q h D A U)
    (cw : ∀ i < (slots R y).length, width R y i ≤ 2)
    (ok : ∀ E ⊆ D, bad (geometry bl) (edgeMask E) = false)
    (hw : Within (slots R y).length t U)
    (run : arrange (slots R y).length q h (seats q h N) (width R y)
      T (geometry bl) (A.map Prod.fst,t) = true) : False := by
  have data := actual_trays fit act cw ok
  have start := initial_for (seats q h N) (seats_count q h N)
  exact explore_false (B := []) act ok rfl
    data (List.Perm.refl D) (freeFor_front (freeFor_perm fit.perm.symm start)) hw run

end Chroma.Oct.Coarse
end

/- OctRowProof -/
section
namespace Chroma.Oct.Coarse
open Chroma.Oct.Fiber

variable {k y q : ℕ} {h : Bool} {N : List ℕ} {A D : Links} {U : ℕ → Prop} {book : BanTable}

theorem Fit.mem_sites (fit : Fit (sheet k).rows y q h N D A)
    (hq : (if h then 5 else 7) ≤ q) (ht : total (sheet k).rows y ≤ room q h + 5) :
    (q,h,N) ∈ sites k y := by
  have eq := fit.balance
  have qb : q ≤ room q h := Nat.le_add_right _ _
  apply List.mem_flatMap.mpr
  refine ⟨h,by cases h <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_range.mpr (by omega),?_⟩
  have e : (if h then 5 else 7) ≤ q ∧ q % 2 = 1 ∧
      room q h ≤ total (sheet k).rows y ∧ total (sheet k).rows y ≤ room q h + 5 :=
    ⟨hq,fit.odd,by omega,ht⟩
  rw [ite_eq_left (decide_eq_true e)]
  exact List.mem_map.mpr ⟨N,List.mem_filter.mpr ⟨fit.mem_budsets,decide_eq_true (by omega)⟩,rfl⟩

private theorem packet_for (hk : k < 84) (hy : planY k = some y)
    (fit : Fit (sheet k).rows y q h N D A)
    (act : Active (slots (sheet k).rows y).length (misses k) q h D A U)
    (ht : total (sheet k).rows y ≤ room q h + 5) :
    ∃ t, (A.map Prod.fst,t) ∈ packets (slots (sheet k).rows y).length
      (width (sheet k).rows y) (options k) (misses k)
      (total (sheet k).rows y - room q h - N.length)
      (total (sheet k).rows y - room q h - N.length) ∧
      Within (slots (sheet k).rows y).length t U := by
  have eq := fit.balance
  have hf : charge (slots (sheet k).rows y).length A ≤ 5 := by omega
  rw [show total (sheet k).rows y - room q h - N.length =
    charge (slots (sheet k).rows y).length A by omega]
  have hc : ∀ i < (slots (sheet k).rows y).length,
      loadAt A i ≤ width (sheet k).rows y i := fun i hi =>
    (Nat.le_add_left _ _).trans (fit.count i hi).le
  refine packets_mem act.exists_point act.range ?_ (fun z hz => (fit.bound z hz).2) hc le_rfl
  intro z hz
  have hm : words (slots (sheet k).rows y).length z.1 ≤ 6 := by
    have lb : words (slots (sheet k).rows y).length z.1 - 1 ≤
        charge (slots (sheet k).rows y).length A :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩)
    omega
  refine option_mem hk hy rfl (fit.bound z hz).1 ?_ (fit.bound z hz).2 hm
    act.exists_point act.range (act.local_ok z hz)
  intro i hi
  exact (show val z.1 i ≤ loadAt A i from
    List.le_sum_of_mem (List.mem_map.mpr ⟨z,hz,rfl⟩)).trans (hc i hi)

theorem row_impossible (hk : k < 84) (hy : planY k = some y)
    (fit : Fit (sheet k).rows y q h N D A)
    (act : Active (slots (sheet k).rows y).length (misses k) q h D A U)
    (hq : (if h then 5 else 7) ≤ q) (ht : total (sheet k).rows y ≤ room q h + 5)
    (ok : ∀ E ⊆ D, bad (geometry (book k y q h N)) (edgeMask E) = false)
    (run : assignRow book k = true) : False := by
  have pos := within_nonzero act.exists_point act.range
  simp only [assignRow,hy,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,pos,false_or,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at run
  obtain ⟨cw,sites_done⟩ := run
  have here := sites_done _ (fit.mem_sites hq ht)
  obtain ⟨t,hm,hw⟩ := packet_for hk hy fit act ht
  simp only [siteOK,assigns,Bool.or_eq_true,List.isEmpty_iff] at here
  rcases here with ((empty|bad0)|done)
  · rw [empty] at hm
    contradiction
  · have ez := ok [] (List.nil_subset _)
    change bad _ 0 = false at ez
    rw [ez] at bad0
    contradiction
  exact arrange_false fit act cw ok hw (List.all_eq_true.mp done _ hm)

end Chroma.Oct.Coarse
end

/- OctAssignLow -/
section
namespace Chroma.Oct.Coarse

private theorem checkedRows11 : everyIndex (assignRow blocks) 11 = true :=
  by decide +kernel

private theorem checkedRows15 : everyIndex (assignRow blocks) 15 = true :=
  moreInkChecks (b := 4) checkedRows11 (by decide +kernel)

private theorem checkedRows18 : everyIndex (assignRow blocks) 18 = true :=
  moreInkChecks (b := 3) checkedRows15 (by decide +kernel)

private theorem checkedRows25 : everyIndex (assignRow blocks) 25 = true :=
  moreInkChecks (b := 7) checkedRows18 (by decide +kernel)

private theorem checkedRows30 : everyIndex (assignRow blocks) 30 = true :=
  moreInkChecks (b := 5) checkedRows25 (by decide +kernel)

private theorem checkedRows45 : everyIndex (assignRow blocks) 45 = true :=
  moreInkChecks (b := 15) checkedRows30 (by decide +kernel)

theorem checkedRows56 : everyIndex (assignRow blocks) 56 = true :=
  moreInkChecks (b := 11) checkedRows45 (by decide +kernel)

end Chroma.Oct.Coarse
end

/- OctAssignHigh -/
section
namespace Chroma.Oct.Coarse

private theorem checkedRows64 : everyIndex (assignRow blocks) 64 = true :=
  moreInkChecks (b := 8) checkedRows56 (by decide +kernel)

private theorem checkedRows65 : everyIndex (assignRow blocks) 65 = true :=
  moreInkChecks (b := 1) checkedRows64 (by decide +kernel)

private theorem checkedRows71 : everyIndex (assignRow blocks) 71 = true :=
  moreInkChecks (b := 6) checkedRows65 (by decide +kernel)

private theorem checkedRows74 : everyIndex (assignRow blocks) 74 = true :=
  moreInkChecks (b := 3) checkedRows71 (by decide +kernel)

private theorem checkedRows79 : everyIndex (assignRow blocks) 79 = true :=
  moreInkChecks (b := 5) checkedRows74 (by decide +kernel)

private theorem checkedRows80 : everyIndex (assignRow blocks) 80 = true :=
  moreInkChecks (b := 1) checkedRows79 (by decide +kernel)

theorem checkedRows81 : everyIndex (assignRow blocks) 81 = true :=
  moreInkChecks (b := 1) checkedRows80 (by decide +kernel)

end Chroma.Oct.Coarse
end

/- OctAssign -/
section
namespace Chroma.Oct.Coarse

private theorem splitRows {α : Type} {P : α → Bool} {L : List α} (m : ℕ)
    (a : (L.take m).all P = true) (b : (L.drop m).all P = true) : L.all P = true := by
  rw [← List.take_append_drop m L,List.all_append,a,b,Bool.and_true]

private theorem broadRow : assignRow blocks 81 = true := by
  rw [assignRow,show planY 81 = some 15 by decide +kernel]
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  right
  refine ⟨by decide +kernel,?_⟩
  exact splitRows 4 (by decide +kernel)
    (splitRows 4 (by decide +kernel)
      (splitRows 5 (by decide +kernel)
        (splitRows 7 (by decide +kernel) (by decide +kernel))))

private theorem checkedRows82 : everyIndex (assignRow blocks) 82 = true := by
  rw [everyIndex,broadRow,checkedRows81,Bool.and_true]

private theorem checkedRows84 : everyIndex (assignRow blocks) 84 = true :=
  moreInkChecks (b := 2) checkedRows82 (by decide +kernel)

/-- A marked odd hub cannot survive all the finite extension tests. -/
theorem impossible {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    {k y q : ℕ} {h : Bool} {N : List ℕ} {D A : Links} {U : ℕ → Prop}
    (H : G.LongStage) (hk : k < 84) (hy : planY k = some y) (pr : Prior G k)
    (fit : Fit (sheet k).rows y q h N D A)
    (act : Active (slots (sheet k).rows y).length (misses k) q h D A U)
    (c : G.Copy (join (sheet k).rows y q h N D) f)
    (hq : (if h then 5 else 7) ≤ q)
    (ht : total (sheet k).rows y ≤ room q h + 5) : False :=
  row_impossible (book := blocks) hk hy fit act hq ht (fun _ sub => no_bad sub (blocks_sound H pr c))
    ((everyIndex_iff _ _).mp checkedRows84 k hk)

end Chroma.Oct.Coarse
end
