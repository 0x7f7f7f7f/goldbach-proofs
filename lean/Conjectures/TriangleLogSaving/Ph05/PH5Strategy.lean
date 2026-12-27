import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5Foundations
import Conjectures.TriangleLogSaving.Ph05.PH5Remainder
import Conjectures.TriangleLogSaving.Ph05.PH5Transport

/- PH5Bridge -/
section
/- Identify the auxiliary table used in the matrix certificate with actual
   small representatives. The first 169 positions come from B. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows)
open F.PH5Support (mask em positions atMask)
open F.PH5Reduce (row)
open F.PH5Clean (smallMask candidates)

def anchors (p : Fin 5) : List ℕ :=
  ![[44,664], [631,442], [443,630], [665,43], [441,632]] p
def fixed (p : Fin 5) := anchors p ++ [4117,849,408,4690]
def available (p : Fin 5) : List ℕ :=
  (pool ++ [43,441,630,4692,4693]).filter fun x => decide (x ∉ anchors p)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem bridge_masks :
    (∀ p : Fin 5, ∀ i ∈ List.range' 169 6, ∃ x ∈ fixed p, mask p i = smallMask x) ∧
    (∀ p : Fin 5, ∀ x ∈ available p, x ∈ candidates ∧ em x = smallMask x) ∧
    (∀ p : Fin 5, ∀ x ∈ available p, ∀ i ∈ range 175,
      em x % 2^171 ≠ mask p i % 2^171) := by
  decide +kernel

theorem extra_mask {p : Fin 5} {x : ℕ} (hx : x ∈ available p) :
    paint (em x) = row x :=
  congrArg paint (bridge_masks.2.1 p x hx).2

theorem cross_ne {p : Fin 5} {x i : ℕ} (hx : x ∈ available p) (hi : i ∈ range 175) :
    paint (em x) ≠ paint (mask p i) :=
  fun he => bridge_masks.2.2 p x hx i hi (Twin.same he)

theorem inspect {p : Fin 5} {q : Finset ℕ} {i : ℕ}
    (hi : i ∈ PH5Support.pool q) :
    (i ∈ range 175 ∧ atMask p i = mask p i) ∨
    ∃ x ∈ q, i = 175+x ∧ atMask p i = em x := by
  rcases mem_union.mp hi with hi | hi
  · exact .inl ⟨hi, ite_eq_left (mem_range.mp hi)⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact .inr ⟨x,hx,rfl,by rw [atMask, ite_eq_right (by omega), Nat.add_sub_cancel_left]⟩

theorem injective {p : Fin 5} {q : Finset ℕ} (hq : ∀ x ∈ q, x ∈ available p) :
    Set.InjOn (fun i => paint (atMask p i)) (↑(PH5Support.pool q) : Set ℕ) := by
  intro i hi j hj he
  change paint (atMask p i) = paint (atMask p j) at he
  rcases inspect (p := p) hi with ⟨hi,ei⟩|⟨x,hx,rfl,ei⟩ <;>
    rcases inspect (p := p) hj with ⟨hj,ej⟩|⟨y,hy,rfl,ej⟩ <;> rw [ei,ej] at he
  · exact PH5Support.injective p hi hj he
  · exact (cross_ne (hq _ hy) hi he.symm).elim
  · exact (cross_ne (hq _ hx) hj he).elim
  · rw [extra_mask (hq _ hx), extra_mask (hq _ hy)] at he
    have h := candidate_masks x (bridge_masks.2.1 p x (hq _ hx)).1 y
      (bridge_masks.2.1 p y (hq _ hy)).1 (Twin.same he)
    exact congrArg (175 + ·) h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem contains {p : Fin 5} {q : Finset ℕ} {M : Rows}
    (hq : ∀ x ∈ q, x ∈ available p) (hb : B ⊆ M)
    (hf : present M (fixed p)) (he : ∀ x ∈ q, row x ∈ M) :
    ∀ i ∈ PH5Support.pool q, paint (atMask p i) ∈ M := by
  intro i hi
  rcases inspect (p := p) hi with ⟨hi,ei⟩|⟨x,hx,_,ei⟩
  · rw [ei]
    by_cases hl : i < 169
    · rw [mask,ite_eq_left hl]
      apply hb
      rw [B,← Twin.deck]
      exact mem_image_of_mem r (mem_image_of_mem idx (mem_range.mpr hl))
    have hs : i ∈ List.range' 169 6 := by
      have := mem_range.mp hi
      exact List.mem_range'.mpr ⟨i-169,by omega,by omega⟩
    obtain ⟨x,hx,eq⟩ := bridge_masks.1 p i hs
    rw [eq]
    exact hf _ hx
  rw [ei,extra_mask (hq _ hx)]
  exact he _ hx

end F.PH5Layout
end

/- PH5Standard -/
section
/- A test of the fixed part of a replacement extends to every compatible
   list of additional rows. This keeps the 38-row compatibility calculation
   separate from the matrix certificates. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows optimum exchanges)
open F.PH5Reduce (row)
open F.PH5Clean (smallMask compatible gate ports)

def room (v x : ℕ) : Prop := v ≠ 8 ∨ x ∉ [18,19,109,110]
instance (v x : ℕ) : Decidable (room v x) := by unfold room; infer_instance

def canGrow (i k e v : ℕ) (T : List ℕ) : Prop :=
  swapOK i k e v T ∧ ∀ x ∈ pool, x ≠ v → room v x →
    clear i k e v x ∧ (∀ w ∈ ports, gate x &&& w = 0) ∧
    ∀ y ∈ [e,v] ++ T, gate x &&& gate y = 0

instance (i k e v : ℕ) (T : List ℕ) : Decidable (canGrow i k e v T) := by
  unfold canGrow
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem poolFits : ∀ x ∈ pool, ∀ y ∈ pool, x < y → (x,y) ∉ prohibited →
    gate x &&& gate y = 0 := by decide +kernel

theorem compatible_extras {Z : List ℕ} (hp : ∀ x ∈ Z, x ∈ pool)
    (hs : Z.Pairwise fits) : compatible Z := by
  induction Z with
  | nil => intro i h; contradiction
  | cons a t ih =>
    obtain ⟨fst,rest⟩ := List.pairwise_cons.mp hs
    have ht : ∀ y ∈ t, y ∈ pool := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hx (y) (hy : y ∈ t) := poolFits a (hp a List.mem_cons_self) y (ht y hy)
      (fst y hy).1 (fst y hy).2
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hli <;> rcases List.mem_cons.mp hj with rfl|hlj
    · exact (ne rfl).elim
    · exact hx _ hlj
    · exact (Nat.and_comm _ _).trans (hx _ hli)
    exact ih ht rest _ hli _ hlj ne

theorem grow {i k e v : ℕ} {T Z : List ℕ} (g : canGrow i k e v T)
    (hp : ∀ x ∈ Z, x ∈ pool) (hs : Z.Pairwise fits)
    (hv : v ∉ Z) (hroom : ∀ x ∈ Z, room v x) :
    swapOK i k e v (Z ++ T) := by
  obtain ⟨⟨hi,hk,he,hv',hik,hie,hke,hiv,hkv,pt,ct,ready⟩,more⟩ := g
  have more' (x) (hx : x ∈ Z) := more x (hp x hx)
    (fun e => hv (e ▸ hx)) (hroom x hx)
  refine ⟨hi,hk,he,hv',hik,hie,hke,hiv,hkv,pt,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun t => (more' x t).1) (ct x)
  unfold PH5Clean.ready at ready ⊢
  have ht := of_decide_eq_true ready
  have part {x : ℕ} (hx : x ∈ [e,v] ++ (Z ++ T)) : x ∈ Z ∨ x ∈ [e,v] ++ T := by
    simp only [List.mem_append] at hx ⊢
    exact hx.elim (fun h => .inr (.inl h)) (Or.imp_right .inr)
  apply decide_eq_true
  intro x hx
  rcases part hx with hz|hT
  · have u := more' _ hz
    refine ⟨u.1.1,u.2.1,fun y hy ne => ?_⟩
    exact (part hy).elim (fun t => compatible_extras hp hs _ hz _ t ne) (u.2.2 y)
  refine ⟨(ht x hT).1,(ht x hT).2.1,fun y hy ne => ?_⟩
  rcases part hy with hz'|hT'
  · exact (Nat.and_comm _ _).trans ((more' _ hz').2.2 _ hT)
  exact (ht _ hT).2.2 _ hT' ne

def options : List ℕ :=
  [2,4,8,9,13,14,15,17,20,23,25,27,32,54,55,63,67,86,87,157,193,4692,4693]
def mainT (A : List ℕ) := A ++ [4117,849,408]
def altT (h : ℕ) := [4117,849,408,h,h+4681]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem mainReady : ∀ h ∈ [11,12], ∀ v ∈ options, v ≠ h+4681 →
    ∀ A ∈ doubles ++ triples, canGrow h (h+4681) 4690 v (mainT A) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem altReady : ∀ h ∈ [11,12], ∀ i ∈ [44,631,443,665], ∀ k ∈ [664,442,630,43],
    [i,k] ∈ doubles → ∀ v ∈ [43,44,442,443], v ∉ [i,k] →
      canGrow i k 667 v (altT h) := by
  decide +kernel

theorem rows_cons (x : ℕ) (t : List ℕ) : rows (x :: t) = insert (row x) (rows t) := by
  simp only [rows, List.map_cons, List.toFinset_cons]

theorem rows_nil : rows [] = ∅ := by simp only [rows, List.map_nil, List.toFinset_nil]

theorem asMain {H : Rows} {p : Port} {h j : ℕ} {A Z : List ℕ}
    (sp : Split H p h 408 j) (gr : Groups H A Z) :
    H = table p j h (h+4681) (Z ++ mainT A) := by
  rw [sp.form, gr.form]
  ext C
  simp only [table, mainT, Port.ids, Port.tail, rows_append, rows_cons, rows_nil,
    mem_union, mem_insert, notMem_empty, or_false]
  apply Iff.of_eq
  ac_rfl

theorem asAlt {H : Rows} {p : Port} {h j i k : ℕ} {Z : List ℕ}
    (sp : Split H p h 408 j) (gr : Groups H [i,k] Z) :
    H = table p j i k (Z ++ altT h) := by
  rw [sp.form, gr.form]
  ext C
  simp only [table, altT, Port.ids, Port.tail, rows_append, rows_cons, rows_nil,
    mem_union, mem_insert, notMem_empty, or_false]
  apply Iff.of_eq
  ac_rfl

theorem marker {H : Rows} {p : Port} {h j : ℕ} (sp : Split H p h 408 j) :
    row 408 ∈ H := by
  rw [sp.form]
  exact mem_union_left _ (mem_rows.mpr ⟨408,List.mem_append.mpr (.inr (by simp)),rfl⟩)

theorem mergePair {h : ℕ} (hh : h = 11 ∨ h = 12) :
    PH5Merge.pair (smallMask h) (smallMask (h+4681)) := by
  rcases hh with rfl|rfl
  · exact .inl (by decide +kernel)
  exact .inr (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem standard_exchange {H : Rows} {p : Port} {h j v : ℕ} {A Z : List ℕ}
    (ho : H ∈ optimum) (sp : Split H p h 408 j) (gr : Groups H A Z) (rd : Ready 408 A Z)
    (opt : v ∈ options) (ne : v ≠ h+4681) (hv : v ∉ Z) (hr : ∀ x ∈ Z, room v x)
    (hs : free (B ∪ table p j 4690 v (Z ++ mainT A)) →
      safe pos (B ∪ table p j 4690 v (Z ++ mainT A))) : exchanges H := by
  have hh : h ∈ [11,12] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using sp.hh
  have hc := mainReady h hh v opt ne A (List.mem_append.mpr gr.anchors)
  have choice : ∀ x ∈ options, x ∈ Choices.menu := by decide +kernel
  exact useMain ho sp.hj (asMain sp gr) (grow hc gr.extras rd.pairs hv hr)
    (mergePair sp.hh) (choice v opt) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem alternate {H : Rows} {p : Port} {h j v i k : ℕ} {Z : List ℕ}
    (ho : H ∈ optimum) (sp : Split H p h 408 j) (gr : Groups H [i,k] Z)
    (rd : Ready 408 [i,k] Z) (hA : [i,k] ∈ doubles)
    (opt : v ∈ [43,44,442,443]) (ne : v ∉ [i,k])
    (hs : free (B ∪ table p j 667 v (Z ++ altT h)) →
      safe pos (B ∪ table p j 667 v (Z ++ altT h))) : exchanges H := by
  have hh : h ∈ [11,12] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using sp.hh
  have info : i ∈ [44,631,443,665] ∧ k ∈ [664,442,630,43] ∧
      PH5Anchor.pair (smallMask i) (smallMask k) := by
    simp only [doubles,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq] at hA
    rcases hA with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact ⟨by decide,by decide,.inl (by decide +kernel)⟩
    · exact ⟨by decide,by decide,.inr (.inl (by decide +kernel))⟩
    · exact ⟨by decide,by decide,.inr (.inr (.inl (by decide +kernel)))⟩
    exact ⟨by decide,by decide,.inr (.inr (.inr (by decide +kernel)))⟩
  have choice : PH5Anchor.valid (smallMask v) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at opt
    rcases opt with rfl|rfl|rfl|rfl
    · exact .inl (by decide +kernel)
    · exact .inr (.inl (by decide +kernel))
    · exact .inr (.inr (.inl (by decide +kernel)))
    exact .inr (.inr (.inr (by decide +kernel)))
  have avoid : ∀ x ∈ [43,44,442,443], x ∉ pool ∧ x ≠ 8 := by decide +kernel
  have hv : v ∉ Z := fun hz => (avoid _ opt).1 (gr.extras v hz)
  have hr : ∀ x ∈ Z, room v x := fun _ _ => .inl (avoid _ opt).2
  have hc := altReady h hh i info.1 k info.2.1 hA v opt ne
  exact useAnchor ho sp.hj (asAlt sp gr) (grow hc gr.extras rd.pairs hv hr)
    info.2.2 (marker sp) choice hs

end F.PH5Layout
end

/- PH5RouteBanks -/
section
/- The three matrix lemmas are combined here using small representative
   indices. The input tables need only be subsets of the exchange board. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows)
open F.PH5Reduce (row)
open F.PH5Support (keySet keyCount coef Coordinates Reject)

def KeysValid : Prop :=
  ∀ (a : Fin 5) (i : ℕ), i < keyCount a →
    (∀ x ∈ keySet a i, x ∈ available a) ∧
    Coordinates a (keySet a i) (coef a) ∧ Reject a (keySet a i) (coef a)

def ThirdValid : Prop :=
  ∀ (M : Rows) (y z v : ℕ), free M → y ∈ pool → z ∈ pool → v ∈ pool →
    Coordinates 2 {43,y,z,v} (coef 2) → Coordinates 2 {441,y,z,v} (coef 2) →
    Reject 2 {43,y,z,v} (coef 2) → Reject 2 {441,y,z,v} (coef 2) →
    B ⊆ M → present M [43,441,630,4117,849,408,4690,y,z,v] → safe pos M

def AltValid : Prop :=
  ∀ (M : Rows) (a j h v : ℕ) (Z : List ℕ),
    a ∈ PH5Clean.p3 → j ∈ PH5Clean.js → PH5Exception.exceptional h v Z = true →
    B ⊆ M → present M (Z ++ [4117,849,408,667,h,h+4681,v,a,j]) →
    free M → safe pos M

def mainBoard (p : Port) (j v : ℕ) (A Z : List ℕ) :=
  B ∪ table p j 4690 v (Z ++ (A ++ [4117,849,408]))

def altBoard (p : Port) (j h v : ℕ) (Z : List ℕ) :=
  B ∪ table p j 667 v (Z ++ [4117,849,408,h,h+4681])

theorem mainMember {x : ℕ} {p : Port} {j v : ℕ} {A Z : List ℕ}
    (hx : x ∈ A ∨ x ∈ Z ∨ x ∈ [4117,849,408,4690,v]) :
    row x ∈ mainBoard p j v A Z := by
  apply mem_union_right
  refine mem_rows.mpr ⟨x,List.mem_append.mpr (.inl ?_),rfl⟩
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  tauto

theorem from_key (bank : KeysValid) {a : Fin 5} {i : ℕ} {p : Port} {j v : ℕ}
    {A Z : List ℕ} (hi : i < keyCount a)
    (ha : ∀ x ∈ anchors a, x ∈ A)
    (he : ∀ x ∈ keySet a i, x ∈ A ∨ x ∈ Z ∨ x = v)
    (hf : free (mainBoard p j v A Z)) : safe pos (mainBoard p j v A Z) := by
  obtain ⟨av,co,rj⟩ := bank a i hi
  refine PH5Support.safe_of_reject hf (injective av)
    (contains av subset_union_left ?_ ?_) co rj
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact mainMember (.inl (ha _ h))
    apply mainMember
    right
    right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  intro x hx
  rcases he x hx with h|h|rfl
  · exact mainMember (.inl h)
  · exact mainMember (.inr (.inl h))
  exact mainMember (.inr (.inr (by simp)))

theorem from_two (bank : KeysValid) (third : ThirdValid)
    {p : Port} {j y z v b c : ℕ} (hy : y ∈ pool) (hz : z ∈ pool) (hv : v ∈ pool)
    (hb : b < keyCount 2) (hc : c < keyCount 2)
    (eb : keySet 2 b = ({43,y,z,v} : Finset ℕ))
    (ec : keySet 2 c = ({441,y,z,v} : Finset ℕ))
    (hf : free (mainBoard p j v [43,441,630] [y,z])) :
    safe pos (mainBoard p j v [43,441,630] [y,z]) := by
  obtain ⟨_,co,rj⟩ := bank 2 b hb
  obtain ⟨_,co',rj'⟩ := bank 2 c hc
  rw [eb] at co rj
  rw [ec] at co' rj'
  refine third _ y z v hf hy hz hv co co' rj rj' subset_union_left ?_
  intro x hx
  apply mainMember
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  tauto

theorem from_alternate (alt : AltValid) {p : Port} {j h v : ℕ} {Z : List ℕ}
    (hj : j ∈ PH5Clean.js) (hx : PH5Exception.exceptional h v Z = true)
    (hf : free (altBoard p j h v Z)) : safe pos (altBoard p j h v Z) := by
  refine alt _ p.a j h v Z p.ha hj hx subset_union_left ?_ hf
  intro x hx'
  apply mem_union_right
  refine mem_rows.mpr ⟨x,?_,rfl⟩
  simp only [List.mem_append,Port.tail,List.mem_cons,List.not_mem_nil,or_false] at hx' ⊢
  tauto

end F.PH5Layout
end
