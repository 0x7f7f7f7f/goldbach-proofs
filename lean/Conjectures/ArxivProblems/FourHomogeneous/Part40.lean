import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part30
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part34

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- TriLegs -/
section
namespace Chroma.TriWord
open Finset OS

variable {V : Type} {G : Frame V} {v f g : ℕ → V} {x y : V}
  {n i j p q d e : ℕ} {s : Script}

/-- A cross edge between disjoint initial segments makes an ear,
unless those segments just consist of their two roots. -/
private theorem cross_edge_ear (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hf : f 0 = v i) (hg : g 0 = v j)
    (fi : ∀ a ≤ p, ∀ b ≤ p, f a = f b → a = b)
    (gi : ∀ a ≤ q, ∀ b ≤ q, g a = g b → a = b)
    (fe : ∀ a < p, f (a+1) ∈ G.nb (f a))
    (ge : ∀ a < q, g (a+1) ∈ G.nb (g a))
    (fo : ∀ a, 0 < a → a ≤ p → ∀ k < n, f a ≠ v k)
    (go : ∀ a, 0 < a → a ≤ q → ∀ k < n, g a ≠ v k)
    (sep : ∀ a ≤ p, ∀ b ≤ q, f a ≠ g b)
    (pos : 0 < p+q) (edge : g q ∈ G.nb (f p)) :
    G.HasEar n v i j (p+q+1) := by
  let z (a : ℕ) := if a ≤ p then f a else g (p+q+1-a)
  have L {a : ℕ} (ha : a ≤ p) : z a = f a := ite_eq_left ha
  have R {a : ℕ} (ha : p < a) : z a = g (p+q+1-a) := ite_eq_right ha.not_ge
  refine ⟨z,hi,hj,hne,by omega,(L (Nat.zero_le p)).trans hf,
    by rw [R (by omega),Nat.sub_self,hg],?_,?_,?_,by omega⟩
  · intro a ha b hb eq
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    by_cases al : a ≤ p <;> by_cases bl : b ≤ p
    · rw [L al,L bl] at eq
      exact fi _ al _ bl eq
    · rw [L al,R (by omega)] at eq
      exact (sep _ al _ (by omega) eq).elim
    · rw [R (by omega),L bl] at eq
      exact (sep _ bl _ (by omega) eq.symm).elim
    rw [R (by omega),R (by omega)] at eq
    have := gi _ (by omega) _ (by omega) eq
    omega
  · intro a ha
    rcases lt_trichotomy a p with h|rfl|h
    · rw [L h,L h.le]
      exact fe _ h
    · rw [R (a := a+1) (by omega),L le_rfl,show a+q+1-(a+1)=q by omega]
      exact edge
    rw [R (a := a+1) (by omega),R h,show p+q+1-a=p+q+1-(a+1)+1 by omega]
    exact G.symm (ge _ (by omega))
  intro a ha hb
  by_cases h : a ≤ p
  · rw [L h]
    exact fo _ ha h
  rw [R (by omega)]
  exact go _ (by omega) (by omega)

/-- Even if the legs meet earlier, their first intersection yields
a cross edge between disjoint prefixes, by cutting back one step. -/
theorem Leg.separated (C : G.Circuit n v) (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (left : Leg G n v i x d) (right : Leg G n v j y e)
    (noEar : ∀ t ≤ d+e+1, ¬ G.HasEar n v i j t) :
    x ≠ y ∧ (y ∈ G.nb x → x = v i ∧ y = v j) := by
  obtain ⟨r,hr,f,hf,hx,fi,fe,fo⟩ := left
  obtain ⟨u,hu,g,hg,hy,gi,ge,go⟩ := right
  have forbid (a : ℕ) (ha : a ≤ r) (b : ℕ) (hb : b ≤ u)
      (sep : ∀ k ≤ a, ∀ l ≤ b, f k ≠ g l)
      (pos : 0 < a+b) (edge : g b ∈ G.nb (f a)) : False := by
    apply noEar (a+b+1) (by omega)
    exact cross_edge_ear hi hj hne hf hg
      (fun k hk l hl => fi k (hk.trans ha) l (hl.trans ha))
      (fun k hk l hl => gi k (hk.trans hb) l (hl.trans hb))
      (fun k hk => fe k (hk.trans_le ha)) (fun k hk => ge k (hk.trans_le hb))
      (fun k hk h => fo k hk (h.trans ha)) (fun k hk h => go k hk (h.trans hb))
      sep pos edge
  have apart : ∀ a ≤ r, ∀ b ≤ u, f a ≠ g b := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha b hb eq
      rcases a with _|a
      · rw [hf] at eq
        rcases b.eq_zero_or_pos with h|h
        · rw [h,hg] at eq
          exact hne (C.inj (mem_range.mpr hi) (mem_range.mpr hj) eq)
        exact go _ h hb _ hi eq.symm
      have hp : b ≠ 0 := by
        rintro rfl
        rw [hg] at eq
        exact fo _ (by omega) ha _ hj eq
      exact forbid a (by omega) b hb
        (fun k hk l hl => ih k (by omega) (by omega) l (hl.trans hb))
        (by omega) (eq ▸ fe a ha)
  rw [← hx,← hy]
  refine ⟨apart _ le_rfl _ le_rfl, fun h => ?_⟩
  rcases (r+u).eq_zero_or_pos with he|he
  · rw [show r = 0 by omega,show u = 0 by omega,hf,hg]
    exact ⟨rfl,rfl⟩
  exact (forbid _ le_rfl _ le_rfl apart he h).elim

theorem Plan.separated [DecidableEq V] (P : Plan G n v s)
    (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (left : Leg G n v i x (role s i).depth) (right : Leg G n v j y (role s j).depth)
    (noL : ∀ t, ¬ Join s i j t) (noR : ∀ t, ¬ Join s j i t) :
    x ≠ y ∧ (y ∈ G.nb x → x = v i ∧ y = v j) := by
  apply Leg.separated P.near.toCircuit hi hj hne left right
  intro t ht ear
  rcases P.gap ear with h|h|h
  · omega
  · exact noL t h
  exact noR t h

end Chroma.TriWord
end

/- TriAssemble -/
section
namespace Chroma.TriWord
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {n k i j a b d e : ℕ}
  {v : ℕ → V} {s : Script} {p : Part} {x y z : V}

namespace Assembly

structure Lot (G : Frame V) (n : ℕ) (v : ℕ → V) (s : Script) (k : ℕ) (p : Part) : Prop where
  plan : Plan G n v s
  stage : G.LongStage
  here : k < s.length
  part : partAt s k = p

namespace Lot
variable (T : Lot G n v s k p)

def root (_T : Lot G n v s k p) (i : ℕ) := v (offset s k+i)

include T

theorem zone (h : i < p.width) : Zone s k (offset s k+i) :=
  Zone.mkPos (T.part.symm ▸ h)

theorem bound (h : i < p.width) : offset s k+i < n :=
  T.plan.index_lt T.here (T.zone h)

theorem at_pos (h : i < p.width) :
    role s (offset s k+i) = p.letters.getD i .i :=
  (Zone.letter T.here (T.part.symm ▸ h)).trans (by rw [T.part])

theorem successor (h : i+1 < p.width) : T.root (i+1) ∈ G.nb (T.root i) := by
  have h' := T.bound h
  have he := T.plan.near.edge _ (T.bound (show i < p.width by omega))
  rw [roll,ite_eq_left (by omega)]
    at he
  exact he

theorem row_base (ha : a < p.width) (hb : b < p.width) :
    T.root b ∈ G.nb (T.root a) ↔ b = a+1 ∨ a = b+1 := by
  constructor
  · intro he
    have h := T.plan.near.no_chord T.stage (T.bound ha) (T.bound hb) he
    have hw : p.width ≤ 5 := by cases p <;> decide
    have hn := T.plan.size
    unfold roll at h
    split_ifs at h <;> omega
  rintro (rfl|rfl)
  · exact T.successor hb
  exact G.symm (T.successor ha)

end Lot

/-- The conditions on a vertex drawn beyond the main circuit. -/
structure Pad (T : Lot G n v s k p) (a : ℕ) (x : V) : Prop where
  live : x ∈ G.verts
  away : ∀ j < n, x ≠ v j
  pin : ∀ i < p.width, x ∈ G.nb (T.root i) ↔ p.width+a ∈ p.inner i
  leg : ∃ i, Zone s k i ∧ Leg G n v i x (role s i).depth

def Pair (G : Frame V) (p : Part) (a b : ℕ) (x y : V) : Prop :=
  x ≠ y ∧ (y ∈ G.nb x ↔ p.width+b ∈ p.inner (p.width+a))

omit [DecidableEq V] in
theorem pair_edge (he : y ∈ G.nb x) (hl : p.width+b ∈ p.inner (p.width+a)) :
    Pair G p a b x y :=
  ⟨G.ne he,fun _ => hl,fun _ => he⟩

omit [DecidableEq V] in
theorem pair_miss (he : x ≠ y ∧ y ∉ G.nb x) (hl : p.width+b ∉ p.inner (p.width+a)) :
    Pair G p a b x y :=
  ⟨he.1,fun e => (he.2 e).elim,fun e => (hl e).elim⟩

private theorem on_line (p : Part) : ∀ i < p.width, ∀ j < p.width,
    j ∈ p.inner i ↔ j=i+1 ∨ i=j+1 := by cases p <;> decide +kernel

private theorem symmetric (p : Part) : ∀ i < p.rows.length,
    i ∉ p.inner i ∧ ∀ j < p.rows.length, (i ∈ p.inner j ↔ j ∈ p.inner i) := by
  cases p <;> decide +kernel

theorem leg_root (G : Frame V) (n : ℕ) (v : ℕ → V) (i d : ℕ) :
    Leg G n v i (v i) d :=
  ⟨0,Nat.zero_le d,fun _ => v i,rfl,rfl,by intros; omega,by intros; omega,by intros; omega⟩

theorem Lot.finish (T : Lot G n v s k p) (f : ℕ → V)
    (pads : ∀ i < p.rows.length-p.width, Pad T i (f i))
    (pairs : ∀ j < p.rows.length-p.width, ∀ i < j, Pair G p i j (f i) (f j)) :
    ∃ u, PieceAt G n v s k u := by
  let u (i : ℕ) := if i < p.width then T.root i else f (i-p.width)
  have lo {i} (h : i < p.width) : u i = T.root i := ite_eq_left h
  have hi {i} (h : p.width ≤ i) : u i = f (i-p.width) := ite_eq_right h.not_gt
  have ext {i} (h : p.width ≤ i) (h' : i < p.rows.length) :
      Pad T (i-p.width) (u i) := by rw [hi h]; exact pads _ (by omega)
  have step (i j : ℕ) (hj : j < p.rows.length) (hij : i < j) :
      u i ≠ u j ∧ (u j ∈ G.nb (u i) ↔ j ∈ p.inner i) := by
    by_cases hb : j < p.width
    · have ha := hij.trans hb
      rw [lo ha,lo hb,T.row_base ha hb,on_line p _ ha _ hb]
      refine ⟨fun h => ?_,Iff.rfl⟩
      have := T.plan.near.inj (mem_range.mpr (T.bound ha)) (mem_range.mpr (T.bound hb)) h
      omega
    have h := ext (le_of_not_gt hb) hj
    by_cases ha : i < p.width
    · rw [lo ha,h.pin i ha,Nat.add_sub_of_le (le_of_not_gt hb)]
      exact ⟨(h.away _ (T.bound ha)).symm,Iff.rfl⟩
    have h' := pairs (j-p.width) (by omega) (i-p.width) (by omega)
    unfold Pair at h'
    rw [Nat.add_sub_of_le (le_of_not_gt hb),Nat.add_sub_of_le (le_of_not_gt ha)] at h'
    rw [hi (le_of_not_gt ha),hi (le_of_not_gt hb)]
    exact h'
  refine ⟨u,?_⟩
  constructor <;> rw [T.part]
  · intro i hi'
    by_cases h : i < p.width
    · rw [lo h]
      exact G.src (T.plan.near.edge _ (T.bound h))
    exact (ext (le_of_not_gt h) hi').live
  · intro i hi' j hj' h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact ((step i j hj' h').1 h).elim
    · exact h'
    exact ((step j i hi' h').1 h.symm).elim
  · intro i hi' j hj'
    rcases lt_trichotomy i j with h|rfl|h
    · exact (step i j hj' h).2
    · exact iff_of_false (G.loop _) (symmetric p i hi').1
    exact G.mem_swap.trans ((step j i hi' h).2.trans ((symmetric p i hi').2 _ hj'))
  · exact fun _ h => lo h
  · exact fun _ h h' => (ext h' h).away
  intro i hi'
  by_cases h : i < p.width
  · rw [lo h]
    exact ⟨_,T.zone h,leg_root _ _ _ _ _⟩
  exact (ext (le_of_not_gt h) hi').leg

end Assembly
end Chroma.TriWord
end

/- TriSeed -/
section
namespace Chroma.TriWord.Assembly
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n k i j a b d e : ℕ}
  {v : ℕ → V} {s : Script} {p : Part} {x y z : V} {T : Lot G n v s k p}

def Reach (p : Part) (i j d : ℕ) : Prop :=
  i=j ∨ (j=i+1 ∧ (p.letters.getD i .i).corner) ∨ (i=j+1 ∧ (p.letters.getD j .i).corner) ∨
    (2 ≤ d ∧ (j=i+2 ∧ p.letters.getD j .i = .f ∨ i=j+2 ∧ p.letters.getD i .i = .f))

instance (p : Part) (i j d : ℕ) : Decidable (Reach p i j d) := by
  unfold Reach Letter.corner
  infer_instance

private theorem Lot.reach (T : Lot G n v s k p) (hi : i < p.width) (hj : j < p.width)
    {t : ℕ} (ht : t ≤ d+1)
    (he : Join s (offset s k+i) (offset s k+j) t ∨ Join s (offset s k+j) (offset s k+i) t) :
    Reach p i j d := by
  unfold Join at he
  rw [T.at_pos hi,T.at_pos hj] at he
  rcases he with (⟨_,h,h'⟩|⟨rfl,h,h'⟩)|(⟨_,h,h'⟩|⟨rfl,h,h'⟩)
  · exact .inr (.inl ⟨by omega,h'⟩)
  · exact .inr (.inr (.inr ⟨by omega,.inl ⟨by omega,h'⟩⟩))
  · exact .inr (.inr (.inl ⟨by omega,h'⟩))
  exact .inr (.inr (.inr ⟨by omega,.inr ⟨by omega,h'⟩⟩))

/-- A leg rooted in the chosen part, stopping at an exterior point. -/
structure Seed (T : Lot G n v s k p) (i d : ℕ) (x : V) : Prop where
  pos : i < p.width
  depth : d ≤ (p.letters.getD i .i).depth
  live : x ∈ G.verts
  away : ∀ a < n, x ≠ v a
  leg : Leg G n v (offset s k+i) x d

namespace Seed

variable (B : Seed T i d x)
include B

theorem depth_bound : d ≤ (role s (offset s k+i)).depth := by
  rw [T.at_pos B.pos]
  exact B.depth

theorem pad (q : ∀ j < p.width, x ∈ G.nb (T.root j) ↔ p.width+a ∈ p.inner j) : Pad T a x := by
  obtain ⟨r,hr,f,hf⟩ := B.leg
  exact ⟨B.live,B.away,q,_,T.zone B.pos,r,hr.trans B.depth_bound,f,hf⟩

theorem apart (C : Seed T j e y) (no : ¬ Reach p i j (d+e)) : x ≠ y ∧ y ∉ G.nb x := by
  have hi := T.bound B.pos
  have hj := T.bound C.pos
  have ne : offset s k+i ≠ offset s k+j := fun h => no (.inl (Nat.add_left_cancel h))
  have never (t : ℕ) (ht : t ≤ d+e+1) :
      ¬ G.HasEar n v (offset s k+i) (offset s k+j) t := by
    intro h
    rcases T.plan.gap h with h'|h'
    · have := B.depth_bound
      have := C.depth_bound
      omega
    exact no (T.reach B.pos C.pos ht h')
  have h := Leg.separated T.plan.near.toCircuit hi hj ne B.leg C.leg never
  exact ⟨h.1,fun he => B.away _ hi (h.2 he).1⟩

theorem hit (ha : a < n) (h : x ∈ G.nb (v a)) :
    ∃ j < p.width, a = offset s k+j ∧ Reach p i j d := by
  by_cases eq : offset s k+i = a
  · exact ⟨i,B.pos,eq.symm,.inl rfl⟩
  have hi := T.bound B.pos
  obtain ⟨t,ht,ear⟩ : ∃ t ≤ d+0+1, G.HasEar n v (offset s k+i) a t := by
    by_contra! he
    have hh := Leg.separated T.plan.near.toCircuit hi ha eq B.leg (leg_root _ _ _ _ 0) he
    exact B.away _ hi (hh.2 (G.symm h)).1
  rcases T.plan.gap ear with h'|h'
  · have := B.depth_bound
    omega
  obtain ⟨l,hl,hz⟩ := Zone.cover (s := s) (T.plan.total.symm ▸ ha)
  have he : k = l := h'.elim
    (fun q => q.same T.here hl (T.zone B.pos) hz)
    (fun q => (q.same hl T.here hz (T.zone B.pos)).symm)
  subst l
  unfold Zone at hz
  rw [T.part] at hz
  have hj : a-offset s k < p.width := by omega
  refine ⟨_,hj,by omega,T.reach B.pos hj ht ?_⟩
  rwa [Nat.add_sub_of_le hz.1]

theorem point (wide : ∀ j < p.width, Reach p i j d → j = i)
    (ha : a < n) (h : x ∈ G.nb (v a)) : a = offset s k+i := by
  obtain ⟨j,hj,rfl,h'⟩ := B.hit ha h
  rw [wide j hj h']

theorem alone (wide : ∀ j < p.width, Reach p i j d → j = i)
    (hy : y ∈ G.nb x) (hn : y ≠ T.root i) : ∀ a < n, y ≠ v a := by
  rintro a ha rfl
  exact hn (congrArg v (B.point wide ha (G.symm hy)))

theorem pin_one (wide : ∀ j < p.width, Reach p i j d → j = i)
    (adj : x ∈ G.nb (T.root i))
    (test : ∀ j < p.width, p.width+a ∈ p.inner j ↔ j = i) : Pad T a x := by
  apply B.pad
  intro j hj
  rw [test j hj]
  exact ⟨fun h => Nat.add_left_cancel (B.point wide (T.bound hj) h),fun h => h.symm ▸ adj⟩

theorem pin_two {r : ℕ} (wide : ∀ j < p.width, Reach p i j d → j = i ∨ j = r)
    (adj : x ∈ G.nb (T.root i)) (adj' : x ∈ G.nb (T.root r))
    (test : ∀ j < p.width, p.width+a ∈ p.inner j ↔ j=i ∨ j=r) : Pad T a x := by
  apply B.pad
  intro j hj
  rw [test j hj]
  constructor
  · intro h
    obtain ⟨l,hl,he,h'⟩ := B.hit (T.bound hj) h
    exact (Nat.add_left_cancel he).symm ▸ wide l hl h'
  rintro (rfl|rfl) <;> assumption

theorem pin_zero (none : ∀ j < n, x ∉ G.nb (v j))
    (test : ∀ j < p.width, p.width+a ∉ p.inner j) : Pad T a x := by
  exact B.pad (fun j hj => iff_of_false (none _ (T.bound hj)) (test j hj))

theorem clear (wide : ∀ j < p.width, Reach p i j d → j = i)
    (hn : x ∉ G.nb (T.root i)) : ∀ a < n, x ∉ G.nb (v a) := by
  intro a ha h
  rw [B.point wide ha h] at h
  exact hn h

theorem clear_two {r : ℕ} (wide : ∀ j < p.width, Reach p i j d → j=i ∨ j=r)
    (hn : x ∉ G.nb (T.root i)) (hn' : x ∉ G.nb (T.root r)) : ∀ a < n, x ∉ G.nb (v a) := by
  intro a ha h
  obtain ⟨j,hj,rfl,h'⟩ := B.hit ha h
  rcases wide j hj h' with rfl|rfl
  · exact hn h
  exact hn' h

end Seed
end Chroma.TriWord.Assembly
end

/- TriRim -/
section
namespace Chroma.TriWord.Assembly
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n k i j a b d e : ℕ}
  {v : ℕ → V} {s : Script} {p : Part} {x y z : V}

theorem other (H : G.LongStage) (hy : y ∈ G.nb x) (_hz : z ∈ G.nb x) (ne : y ≠ z) :
    ∃ u ∈ G.nb x, u ≠ y ∧ u ≠ z := by
  have h : ¬ G.nb x ⊆ {y,z} := by
    intro h
    have := card_le_card h
    rw [H.cubic _ (G.src hy),card_pair ne] at this
    omega
  obtain ⟨u,hu,hn⟩ := not_subset.mp h
  rw [mem_insert,mem_singleton,not_or] at hn
  exact ⟨u,hu,hn⟩

theorem fork (H : G.LongStage) (hy : y ∈ G.nb x) :
    ∃ z ∈ G.nb x, ∃ u ∈ G.nb x, z ≠ y ∧ u ≠ y ∧ z ≠ u := by
  have h : ((G.nb x).erase y).card = 2 := by
    rw [card_erase_of_mem hy,H.cubic _ (G.src hy)]
  obtain ⟨z,u,ne,he⟩ := card_eq_two.mp h
  obtain ⟨n1,h1⟩ := mem_erase.mp (show z ∈ (G.nb x).erase y by rw [he]; simp)
  obtain ⟨n2,h2⟩ := mem_erase.mp (show u ∈ (G.nb x).erase y by rw [he]; simp)
  exact ⟨z,h1,u,h2,n1,n2,ne⟩

omit [DecidableEq V] in
private theorem list_inj (l : List V) (h : l.length = d+1) (hd : l.Nodup) (w : V) :
    ∀ a ≤ d, ∀ b ≤ d, (l[a]?).getD w = (l[b]?).getD w → a = b := by
  intro a ha b hb e
  rw [List.getElem?_eq_getElem (show a < l.length by omega),
    List.getElem?_eq_getElem (show b < l.length by omega),
    Option.getD_some,Option.getD_some] at e
  exact hd.getElem_inj_iff.mp e

namespace Lot
variable (T : Lot G n v s k p)
include T

theorem rim (hi : i < p.width) : ∃ x, Rim G n v (offset s k+i) x := by
  have ht := T.bound hi
  obtain ⟨j,hj,eq⟩ := roll_prev ht
  have hj' := T.plan.near.edge _ hj
  rw [eq] at hj'
  obtain ⟨w,hw,h1,h2⟩ := other T.stage (T.plan.near.edge _ ht) (G.symm hj')
    (T.plan.near.no_reverse hj ht (congrArg v eq))
  refine ⟨w,hw,?_⟩
  rintro a ha rfl
  rcases T.plan.near.no_chord T.stage ht ha hw with he|he
  · exact h1 (congrArg v he)
  exact h2 (congrArg v (by unfold roll at eq he; split_ifs at eq he <;> omega))

theorem bridge (hi : i+1 < p.width) (hc : (p.letters.getD i .i).corner) :
    ∃ x, Rim G n v (offset s k+i) x ∧ Rim G n v (offset s k+(i+1)) x := by
  have hi' : i < p.width := by omega
  have h := T.bound hi'
  have h' := T.bound hi
  have ht := (T.plan.corner _ h).mp (by rwa [T.at_pos hi'])
  obtain ⟨_,x,hx,hy⟩ := Frame.mem_turns.mp ht
  have ho := T.plan.near.turn_out T.stage h hx hy
  rw [roll,ite_eq_left (by omega)] at hy
  exact ⟨x,⟨hx,ho⟩,hy,ho⟩

theorem one (hi : i < p.width) (hd : 1 ≤ (p.letters.getD i .i).depth)
    (r : Rim G n v (offset s k+i) x) : Seed T i 1 x := by
  let l := [T.root i,x]
  have nd : l.Nodup := by simp [l,root,G.ne r.1]
  refine ⟨hi,hd,G.sub r.1,r.2,1,le_rfl,fun j => (l[j]?).getD x,rfl,rfl,
    list_inj l rfl nd x,?_,?_⟩
  · intro j hj
    rw [show j = 0 by omega]
    exact r.1
  intro j hj hu
  rw [show j = 1 by omega]
  exact r.2

theorem two (hi : i < p.width) (hd : 2 ≤ (p.letters.getD i .i).depth)
    (r : Rim G n v (offset s k+i) x) (hy : y ∈ G.nb x)
    (ho : ∀ a < n, y ≠ v a) : Seed T i 2 y := by
  let l := [T.root i,x,y]
  have nd : l.Nodup := by simp [l,root,G.ne r.1,(ho _ (T.bound hi)).symm,G.ne hy]
  refine ⟨hi,hd,G.sub hy,ho,2,le_rfl,fun j => (l[j]?).getD x,rfl,rfl,
    list_inj l rfl nd x,?_,?_⟩
  · intro j hj
    interval_cases j
    · exact r.1
    exact hy
  intro j hj hu
  interval_cases j
  · exact r.2
  exact ho

theorem three (hi : i < p.width) (hd : 3 ≤ (p.letters.getD i .i).depth)
    (r : Rim G n v (offset s k+i) x) (hy : y ∈ G.nb x)
    (oy : ∀ a < n, y ≠ v a) (hz : z ∈ G.nb y) (ne : x ≠ z)
    (oz : ∀ a < n, z ≠ v a) : Seed T i 3 z := by
  let l := [T.root i,x,y,z]
  have nd : l.Nodup := by
    simp [l,root,G.ne r.1,(oy _ (T.bound hi)).symm,(oz _ (T.bound hi)).symm,
      G.ne hy,ne,G.ne hz]
  refine ⟨hi,hd,G.sub hz,oz,3,le_rfl,fun j => (l[j]?).getD x,rfl,rfl,
    list_inj l rfl nd x,?_,?_⟩
  · intro j hj
    interval_cases j
    · exact r.1
    · exact hy
    exact hz
  intro j hj hu
  interval_cases j
  · exact r.2
  · exact oy
  exact oz

end Lot
end Chroma.TriWord.Assembly
end

/- TriPack -/
section
namespace Chroma.TriWord.Assembly.Lot
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n k i j a b d e : ℕ}
  {v : ℕ → V} {s : Script} {p : Part} {x y z : V}

theorem duet (T : Lot G n v s k p) (len : p.rows.length-p.width = 2)
    (h0 : Pad T 0 x) (h1 : Pad T 1 y) (h01 : Pair G p 0 1 x y) :
    ∃ u, PieceAt G n v s k u := by
  apply T.finish (fun i => ([x,y][i]?).getD x)
  · rw [len]
    intro i hi
    interval_cases i
    · exact h0
    exact h1
  rw [len]
  intro j hj i hi
  interval_cases j <;> interval_cases i
  exact h01

theorem trio (T : Lot G n v s k p) (len : p.rows.length-p.width = 3)
    (h0 : Pad T 0 x) (h1 : Pad T 1 y) (h2 : Pad T 2 z)
    (h01 : Pair G p 0 1 x y) (h02 : Pair G p 0 2 x z) (h12 : Pair G p 1 2 y z) :
    ∃ u, PieceAt G n v s k u := by
  apply T.finish (fun i => ([x,y,z][i]?).getD x)
  · rw [len]
    intro i hi
    interval_cases i
    · exact h0
    · exact h1
    exact h2
  rw [len]
  intro j hj i hi
  interval_cases j <;> interval_cases i
  · exact h01
  · exact h02
  exact h12

theorem quartet (T : Lot G n v s k p) (len : p.rows.length-p.width = 4) {w : V}
    (h0 : Pad T 0 x) (h1 : Pad T 1 y) (h2 : Pad T 2 z) (h3 : Pad T 3 w)
    (h01 : Pair G p 0 1 x y) (h02 : Pair G p 0 2 x z) (h12 : Pair G p 1 2 y z)
    (h03 : Pair G p 0 3 x w) (h13 : Pair G p 1 3 y w) (h23 : Pair G p 2 3 z w) :
    ∃ u, PieceAt G n v s k u := by
  apply T.finish (fun i => ([x,y,z,w][i]?).getD x)
  · rw [len]
    intro i hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    exact h3
  rw [len]
  intro j hj i hi
  interval_cases j <;> interval_cases i
  · exact h01
  · exact h02
  · exact h12
  · exact h03
  · exact h13
  exact h23

theorem yy (T : Lot G n v s k .yy) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,hx⟩ := T.rim (i:=1) (by decide)
  obtain ⟨y,hy⟩ := T.rim (i:=2) (by decide)
  have X := T.one (by decide) (by decide) hx
  have Y := T.one (by decide) (by decide) hy
  exact T.duet rfl
    (X.pin_one (by decide) hx.1 (by decide))
    (Y.pin_one (by decide) hy.1 (by decide))
    (pair_miss (X.apart Y (by decide)) (by decide))

theorem apex (T : Lot G n v s k .apex) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,h1,h2⟩ := T.bridge (i:=1) (by decide) (by unfold Letter.corner; decide)
  have X := T.one (i:=2) (by decide) (by decide) h2
  apply T.finish (fun _ => x)
  · change ∀ i < 1, _
    intro i hi
    interval_cases i
    exact X.pin_two (r:=1) (by decide) h2.1 h1.1 (by decide)
  change ∀ j < 1, ∀ i < j, _
  intro j hj i hi
  omega

theorem bend (T : Lot G n v s k .bend) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,hx⟩ := T.rim (i:=1) (by decide)
  obtain ⟨y,h2,h3⟩ := T.bridge (i:=2) (by decide) (by unfold Letter.corner; decide)
  have X := T.one (i:=1) (by decide) (by decide) hx
  have Y := T.one (i:=3) (by decide) (by decide) h3
  exact T.duet rfl
    (X.pin_one (by decide) hx.1 (by decide))
    (Y.pin_two (r:=2) (by decide) h3.1 h2.1 (by decide))
    (pair_miss (X.apart Y (by decide)) (by decide))

end Chroma.TriWord.Assembly.Lot
end

/- TriPlace -/
section
namespace Chroma.TriWord
open Finset OS
variable {s : Script} {i j k l : ℕ}
  {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V} {f : ℕ × ℕ → V}

private theorem Zone.coords (hk : k < s.length) (hl : l < s.length)
    (hi : i < (partAt s k).width) (hj : j < (partAt s l).width)
    (e : offset s k+i = offset s l+j) : k = l ∧ i = j := by
  have eq := (Zone.mkPos hi).unique (by rw [e]; exact Zone.mkPos hj) hk hl
  subst l
  exact ⟨rfl,Nat.add_left_cancel e⟩

namespace Plan

theorem block_count (P : Plan G n v s) : 2 ≤ s.length := by
  have h : 9 ≤ offset s s.length := by rw [Zone.total,P.total]; exact P.size
  by_contra! hlt
  rcases show s.length = 0 ∨ s.length = 1 by omega with e|e
  · rw [e,Zone.zero] at h
    omega
  have hw : (partAt s 0).width ≤ 5 := by cases partAt s 0 <;> decide
  rw [e,Zone.step (show 0 < s.length by omega),Zone.zero] at h
  omega

/-- The last local position of a part rolls to the initial position of
the next part, including the seam between the last and first parts. -/
theorem seam_roll (P : Plan G n v s) (hk : k < s.length) :
    roll n (offset s k + ((partAt s k).width - 1)) = offset s (roll s.length k) := by
  have hw := (partAt s k).ends_spec.1
  have he := Zone.step hk
  by_cases h : k+1 < s.length
  · have hh : 0 < (partAt s (k+1)).width :=
      lt_of_lt_of_le (by decide) (partAt s (k+1)).ends_spec.1
    have := P.local_lt h hh
    rw [roll,ite_eq_left (by omega),roll,ite_eq_left h]
    omega
  have en : offset s (k+1) = n := by
    rw [show k+1 = s.length by omega,Zone.total,P.total]
  rw [roll,ite_eq_right (by omega),roll,ite_eq_right h,Zone.zero]

private theorem seam_step (P : Plan G n v s) (hk : k < s.length)
    (hl : l < s.length) (hne : k ≠ l)
    (hi : i < (partAt s k).width) (hj : j < (partAt s l).width)
    (e : offset s l+j = roll n (offset s k+i)) :
    i+1 = (partAt s k).width ∧ l = roll s.length k ∧ j = 0 := by
  by_cases h : i+1 < (partAt s k).width
  · have := P.local_lt hk h
    rw [roll,ite_eq_left (by omega),Nat.add_assoc] at e
    exact (hne (Zone.coords hk hl h hj e.symm).1).elim
  have hr := (Area.next_spec P.block_count hk).1
  have h0 : 0 < (partAt s (roll s.length k)).width :=
    lt_of_lt_of_le (by decide) (partAt s _).ends_spec.1
  rw [show i = (partAt s k).width - 1 by omega,P.seam_roll hk] at e
  exact ⟨by omega,Zone.coords hl hr hj h0 e⟩

variable (P : Plan G n v s) (b : ∀ k < s.length, PieceAt G n v s k (fun i => f (k,i)))
  (sep : Across G n v s)

include P b in
private theorem seam_edge (hk : k < s.length) :
    f (roll s.length k,0) ∈ G.nb (f (k,(partAt s k).width-1)) := by
  have hr := (Area.next_spec P.block_count hk).1
  have hw := (partAt s k).ends_spec.1
  have ht : (partAt s k).width - 1 < (partAt s k).width := by omega
  have hh : 0 < (partAt s (roll s.length k)).width :=
    lt_of_lt_of_le (by decide) (partAt s _).ends_spec.1
  rw [(b _ hr).base _ hh,(b _ hk).base _ ht,Nat.add_zero,← P.seam_roll hk]
  exact P.near.edge _ (P.local_lt hk ht)

include P b sep in
private theorem inj_cells : Set.InjOn f (↑(cells s) : Set (ℕ × ℕ)) := by
  rintro ⟨k,i⟩ h ⟨l,j⟩ h' he
  obtain ⟨hk,hi⟩ := Area.coordinates.mp h
  obtain ⟨hl,hj⟩ := Area.coordinates.mp h'
  by_cases eq : k = l
  · subst l
    exact congrArg (Prod.mk k) ((b _ hk).inj _ hi _ hj he)
  by_cases away : (partAt s k).width ≤ i ∨ (partAt s l).width ≤ j
  · exact ((sep hk hl eq (b _ hk) (b _ hl) hi hj away).1 he).elim
  have hi' : i < (partAt s k).width := by omega
  have hj' : j < (partAt s l).width := by omega
  rw [(b _ hk).base _ hi',(b _ hl).base _ hj'] at he
  have hpos := P.near.inj (mem_range.mpr (P.local_lt hk hi'))
    (mem_range.mpr (P.local_lt hl hj')) he
  exact (eq (Zone.coords hk hl hi' hj' hpos).1).elim

include P b sep in
private theorem cross_edge (H : G.LongStage) (hk : k < s.length)
    (hl : l < s.length) (hne : k ≠ l)
    (hi : i < (partAt s k).rows.length) (hj : j < (partAt s l).rows.length)
    (he : f (l,j) ∈ G.nb (f (k,i))) :
    (i = 0 ∧ (l,j) = backCell s k) ∨
      (i+1 = (partAt s k).width ∧ (l,j) = (roll s.length k,0)) := by
  by_cases away : (partAt s k).width ≤ i ∨ (partAt s l).width ≤ j
  · exact ((sep hk hl hne (b _ hk) (b _ hl) hi hj away).2 he).elim
  have hi' : i < (partAt s k).width := by omega
  have hj' : j < (partAt s l).width := by omega
  rw [(b _ hk).base _ hi',(b _ hl).base _ hj'] at he
  rcases P.near.no_chord H (P.local_lt hk hi') (P.local_lt hl hj') he with h|h
  · obtain ⟨ht,rfl,rfl⟩ := P.seam_step hk hl hne hi' hj' h
    exact .inr ⟨ht,rfl⟩
  obtain ⟨ht,hr,rfl⟩ := P.seam_step hl hk hne.symm hj' hi' h
  have hp : behind s.length k = l := by
    unfold roll at hr
    unfold behind
    split <;> split at hr <;> omega
  exact .inl ⟨rfl,by rw [backCell,hp,show j = (partAt s l).width-1 by omega]⟩

private theorem in_parts {x : V} :
    x ∈ inside s f k i ↔
      (∃ j ∈ (partAt s k).inner i, f (k,j) = x) ∨
      (i = 0 ∧ x = f (backCell s k)) ∨
      (i+1 = (partAt s k).width ∧ x = f (roll s.length k,0)) := by
  have hit (p : Prop) [Decidable p] (y : V) :
      x ∈ (if p then {y} else ∅ : Finset V) ↔ p ∧ x = y := by
    by_cases h : p <;> simp [h]
  simp only [inside,mem_union,mem_image,hit,or_assoc]

include P b sep in
private theorem nb_cells (H : G.LongStage) (hk : k < s.length)
    (hi : i < (partAt s k).rows.length) :
    G.nb (f (k,i)) ∩ (cells s).image f = inside s f k i := by
  ext x
  rw [mem_inter,in_parts]
  constructor
  · rintro ⟨he,hx⟩
    obtain ⟨⟨l,j⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hj⟩ := Area.coordinates.mp hy
    by_cases h : k = l
    · subst l
      exact .inl ⟨j,((b _ hk).row _ hi _ hj).mp he,rfl⟩
    rcases P.cross_edge b sep H hk hl h hi hj he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inr (.inl ⟨h₁,congrArg f h₂⟩)
    exact .inr (.inr ⟨h₁,congrArg f h₂⟩)
  rintro (⟨j,hj,rfl⟩|⟨rfl,rfl⟩|⟨ht,rfl⟩)
  · have hj' := Part.inner_lt hi hj
    exact ⟨((b _ hk).row _ hi _ hj').mpr hj,
      mem_image_of_mem _ (Area.coordinates.mpr ⟨hk,hj'⟩)⟩
  · have hp := Area.prev_spec P.block_count hk
    have he := P.seam_edge b hp.1
    rw [hp.2.2] at he
    exact ⟨G.symm he,mem_image_of_mem _ (Area.coordinates.mpr ⟨hp.1,Part.tail_lt _⟩)⟩
  rw [show i = (partAt s k).width-1 by omega]
  exact ⟨P.seam_edge b hk,mem_image_of_mem _
    (Area.coordinates.mpr ⟨(Area.next_spec P.block_count hk).1,Part.head_lt _⟩)⟩

/-- Assemble the local pieces. Edges between pieces can only be seams,
since a chord is impossible and the off-circuit vertices are separated. -/
theorem placed (P : Plan G n v s) (H : G.LongStage) {f : ℕ × ℕ → V}
    (b : ∀ k < s.length, PieceAt G n v s k (fun i => f (k,i)))
    (sep : Across G n v s) : ∃ S, Placed G n v s S f := by
  refine ⟨(cells s).image f,⟨P.block_count,?_,rfl,P.inj_cells b sep,?_⟩,P,b⟩
  · intro x hx
    obtain ⟨⟨k,i⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hk,hi⟩ := Area.coordinates.mp hi
    exact (b _ hk).mem _ hi
  intro k hk i hi
  exact P.nb_cells b sep H hk hi

end Plan
end Chroma.TriWord
end

/- TriTwins -/
section
namespace Chroma.TriWord.Assembly.Lot
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n k i j a b d e : ℕ}
  {v : ℕ → V} {s : Script} {p : Part} {x y z : V}

/-- The vertex beyond a triangular edge cannot have a third neighbour on
the circuit, and its exterior neighbour would make a square by returning
to either endpoint. -/
theorem tip (T : Lot G n v s k .tip) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,h0,h1⟩ := T.bridge (i:=0) (by decide) (by unfold Letter.corner; decide)
  have h01 := T.successor (i:=0) (by decide)
  have X := T.one (i:=1) (by decide) (by decide) h1
  obtain ⟨y,hy,ny0,ny1⟩ := other T.stage (G.symm h0.1) (G.symm h1.1) (G.ne h01)
  have lim : ∀ j < Part.tip.width, Reach .tip 1 j 1 → j=1 ∨ j=0 := by decide
  have oy : ∀ a < n, y ≠ v a := by
    rintro a ha rfl
    obtain ⟨j,hj,eq,h⟩ := X.hit ha (G.symm hy)
    rcases lim j hj h with rfl|rfl
    · exact ny1 (congrArg v eq)
    exact ny0 (congrArg v eq)
  have Y := T.two (i:=1) (by decide) (by decide) h1 hy oy
  have n1 : y ∉ G.nb (T.root 1) := fun h =>
    T.stage.four_free (Frame.Moore.four h0.1 hy (G.symm h) (G.symm h01) ny0.symm (G.ne h1.1).symm)
  have n0 : y ∉ G.nb (T.root 0) := fun h =>
    T.stage.four_free (Frame.Moore.four h1.1 hy (G.symm h) h01 ny1.symm (G.ne h0.1).symm)
  exact T.duet rfl
    (X.pin_two lim h1.1 h0.1 (by decide))
    (Y.pin_zero (Y.clear_two (r:=0) (by decide) n1 n0) (by decide))
    (pair_edge hy (by decide))

theorem plain (T : Lot G n v s k .plain) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,hx⟩ := T.rim (i:=1) (by decide)
  have X := T.one (i:=1) (by decide) (by decide) hx
  have htri := T.plan.plain _ (T.bound X.pos) x hx (.inr (T.at_pos X.pos))
  obtain ⟨y,hy,z,hz,ny,nz,nyz⟩ := fork T.stage (G.symm hx.1)
  have Y := T.two (i:=1) (by decide) (by decide) hx hy (X.alone (by decide) hy ny)
  have Z := T.two (i:=1) (by decide) (by decide) hx hz (X.alone (by decide) hz nz)
  have avoid {u : V} (hu : u ∈ G.nb x) : u ∉ G.nb (T.root 1) :=
    fun e => htri ⟨_,G.symm hx.1,_,hu,e⟩
  exact T.trio rfl
    (X.pin_one (by decide) hx.1 (by decide))
    (Y.pin_zero (Y.clear (by decide) (avoid hy)) (by decide))
    (Z.pin_zero (Z.clear (by decide) (avoid hz)) (by decide))
    (pair_edge hy (by decide)) (pair_edge hz (by decide))
    (pair_miss ⟨nyz,fun e => htri ⟨_,hy,_,hz,e⟩⟩ (by decide))

/-- Any triangle on the edge from R to its exterior neighbour would put a
second circuit vertex there. The plan only permits contact at R itself. -/
private theorem outer_free (T : Lot G n v s k .outer) (hx : Rim G n v (offset s k+1) x)
    (hy : y ∈ G.nb x) : y ∉ G.nb (T.root 1) := by
  intro he
  have X := T.one (i:=1) (by decide) (by decide) hx
  have oy := X.alone (by decide) hy (G.ne he).symm
  have hi := T.bound X.pos
  have hr := roll_lt T.plan.near.pos (offset s k+1)
  have hb : behind n (offset s k+1) < n := by unfold behind; split <;> omega
  rcases T.plan.near.tri_edge T.stage hi hx.1 he hy with ⟨h|h,_⟩|⟨h|h,_⟩
  · exact hx.2 _ hr h
  · exact hx.2 _ hb h
  · exact oy _ hr h
  exact oy _ hb h

theorem outer (T : Lot G n v s k .outer) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,hx⟩ := T.rim (i:=1) (by decide)
  have X := T.one (i:=1) (by decide) (by decide) hx
  obtain ⟨r,hr,w,hw,hrw⟩ := T.plan.outer _ (T.bound X.pos) x hx (T.at_pos X.pos)
  have nr : r ≠ T.root 1 := fun h => T.outer_free hx hw (by rw [← h]; exact hrw)
  have nw : w ≠ T.root 1 := fun h => T.outer_free hx hr (by rw [← h]; exact G.symm hrw)
  have ow := X.alone (by decide) hw nw
  have R := T.two (i:=1) (by decide) (by decide) hx hr (X.alone (by decide) hr nr)
  have W := T.two (i:=1) (by decide) (by decide) hx hw ow
  obtain ⟨t,ht,ntx,ntr⟩ := other T.stage (G.symm hw) (G.symm hrw) (G.ne hr)
  have nt : t ≠ T.root 1 := fun h => T.outer_free hx hw (by rw [← h]; exact G.symm ht)
  have U := T.three (i:=1) (by decide) (by decide) hx hw ow ht ntx.symm (W.alone (by decide) ht nt)
  have n1 : t ∉ G.nb (T.root 1) := fun h =>
    T.stage.four_free (Frame.Moore.four hx.1 hw ht (G.symm h) nw.symm ntx.symm)
  have nx : t ∉ G.nb x := fun h =>
    T.stage.four_free (Frame.Moore.four hr hrw ht (G.symm h) (G.ne hw) ntr.symm)
  have nrt : t ∉ G.nb r := fun h =>
    T.stage.four_free (Frame.Moore.four (G.symm hr) hw ht (G.symm h) (G.ne hrw) ntx.symm)
  exact T.quartet rfl
    (X.pin_one (by decide) hx.1 (by decide))
    (R.pin_zero (R.clear (by decide) (T.outer_free hx hr)) (by decide))
    (W.pin_zero (W.clear (by decide) (T.outer_free hx hw)) (by decide))
    (U.pin_zero (U.clear (by decide) n1) (by decide))
    (pair_edge hr (by decide)) (pair_edge hw (by decide)) (pair_edge hrw (by decide))
    (pair_miss ⟨ntx.symm,nx⟩ (by decide)) (pair_miss ⟨ntr.symm,nrt⟩ (by decide))
    (pair_edge ht (by decide))

end Chroma.TriWord.Assembly.Lot
end

/- TriSeparate -/
section
namespace Chroma.TriWord
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V} {s : Script}

/-- The gap condition separates every pair of different blocks
as soon as at least one chosen vertex is off the circuit. -/
theorem Plan.across (P : Plan G n v s) : Across G n v s := by
  intro k l hk hl hkl u w U W a b ha hb off
  obtain ⟨i,zi,ai⟩ := U.leg a ha
  obtain ⟨j,zj,bj⟩ := W.leg b hb
  have hi := P.index_lt hk zi
  have hj := P.index_lt hl zj
  have hij : i ≠ j := by
    rintro rfl
    exact hkl (zi.unique zj hk hl)
  obtain ⟨hne,h⟩ := P.separated hi hj hij ai bj
    (fun _ e => hkl (e.same hk hl zi zj)) (fun _ e => hkl (e.same hl hk zj zi).symm)
  refine ⟨hne,fun edge => ?_⟩
  obtain ⟨he,hf⟩ := h edge
  exact off.elim (fun h => U.away a ha h _ hi he) (fun h => W.away b hb h _ hj hf)

end Chroma.TriWord
end

/- TriParts -/
section
namespace Chroma.TriWord.Assembly.Lot
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n k i j a b d e : ℕ}
  {v : ℕ → V} {s : Script} {p : Part} {x y z : V}

private theorem pentagon (T : Lot G n v s k .five) :
    ∃ y z, Rim G n v (offset s k+2) y ∧ Rim G n v (offset s k+4) z ∧ z ∈ G.nb y := by
  have h4 : 4 < Part.five.width := by decide
  have h := T.plan.pent _ (T.bound h4) (T.at_pos h4)
  rw [show offset s k+4-2 = offset s k+2 by omega] at h
  obtain ⟨w,hw⟩ := h
  refine ⟨w 1,w 2,⟨?_,hw.outside 1 (by decide) (by decide)⟩,
    ⟨?_,hw.outside 2 (by decide) (by decide)⟩,hw.edge 1 (by decide)⟩
  · rw [← hw.first]
    exact hw.edge 0 (by decide)
  rw [← hw.last]
  exact G.symm (hw.edge 2 (by decide))

/-- The prescribed three-edge ear shares an endpoint with the second Y leg.
Any further edge from the other tip to this Y would make a square. -/
theorem five (T : Lot G n v s k .five) : ∃ u, PieceAt G n v s k u := by
  obtain ⟨x,hx⟩ := T.rim (i:=1) (by decide)
  obtain ⟨y,z,hy,hz,hyz⟩ := T.pentagon
  have X := T.one (i:=1) (by decide) (by decide) hx
  have Y := T.one (i:=2) (by decide) (by decide) hy
  have Z := T.one (i:=4) (by decide) (by decide) hz
  have htri := T.plan.plain _ (T.bound Z.pos) z hz (.inl (T.at_pos Z.pos))
  obtain ⟨w,hw,nw4,nwy⟩ := other T.stage (G.symm hz.1) (G.symm hyz) (hy.2 _ (T.bound Z.pos)).symm
  have W := T.two (i:=4) (by decide) (by decide) hz hw (Z.alone (by decide) hw nw4)
  have n4 : w ∉ G.nb (T.root 4) := fun h => htri ⟨_,G.symm hz.1,_,hw,h⟩
  have n2 : w ∉ G.nb (T.root 2) := fun h =>
    T.stage.four_free (Frame.Moore.four hy.1 hyz hw (G.symm h) (hz.2 _ (T.bound Y.pos)).symm nwy.symm)
  have ny : w ∉ G.nb y := fun h => htri ⟨_,G.symm hyz,_,hw,h⟩
  exact T.quartet rfl
    (X.pin_one (by decide) hx.1 (by decide))
    (Y.pin_one (by decide) hy.1 (by decide))
    (Z.pin_one (by decide) hz.1 (by decide))
    (W.pin_zero (W.clear_two (r:=2) (by decide) n4 n2) (by decide))
    (pair_miss (X.apart Y (by decide)) (by decide))
    (pair_miss (X.apart Z (by decide)) (by decide)) (pair_edge hyz (by decide))
    (pair_miss (X.apart W (by decide)) (by decide))
    (pair_miss ⟨nwy.symm,ny⟩ (by decide)) (pair_edge hw (by decide))

end Chroma.TriWord.Assembly.Lot

namespace Chroma.TriWord

variable {V : Type} [DecidableEq V] {G : Frame V} {n k : ℕ} {v : ℕ → V} {s : Script}

theorem Plan.piece_at (P : Plan G n v s) (H : G.LongStage) (hk : k < s.length) :
    ∃ u, PieceAt G n v s k u := by
  have T : Assembly.Lot G n v s k (partAt s k) := ⟨P,H,hk,rfl⟩
  cases he : partAt s k <;> rw [he] at T
  · exact T.yy
  · exact T.five
  · exact T.tip
  · exact T.apex
  · exact T.bend
  · exact T.plain
  exact T.outer

theorem Plan.piece (P : Plan G n v s) (H : G.LongStage) (_N : G.NoEvenBelow 10)
    (hk : k < s.length) : ∃ u, PieceAt G n v s k u :=
  P.piece_at H hk

end Chroma.TriWord
end

/- TriPlaceChoice -/
section
namespace Chroma.TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V} {s : Script}

/-- Local choices are compatible by the gap condition of the plan. -/
theorem Plan.placed_of_pieces (P : Plan G n v s) (H : G.LongStage)
    (b : ∀ k < s.length, ∃ u, PieceAt G n v s k u) :
    ∃ S f, Placed G n v s S f := by
  let f : ℕ × ℕ → V := fun q =>
    if hk : q.1 < s.length then Classical.choose (b q.1 hk) q.2 else v 0
  have hb : ∀ k < s.length, PieceAt G n v s k (fun i => f (k,i)) := by
    intro k hk
    simp only [f,dite_eq_left hk]
    exact Classical.choose_spec (b k hk)
  obtain ⟨S,hS⟩ := P.placed H (f := f) hb P.across
  exact ⟨S,f,hS⟩

end Chroma.TriWord
end

/- TriDraw -/
section
namespace Chroma.TriWord.Area
open Finset OS

variable {V : Type} [DecidableEq V] {G : Frame V} {s : Script} {S : Finset V}
    {f : ℕ × ℕ → V} {q g : V → Hue} {i j : ℕ}

/-- Read the colour of every neighbour in the complement once, with multiplicity
when two distinct neighbours have the same colour. -/
def extra (G : Frame V) (S : Finset V) (f : ℕ × ℕ → V) (q : V → Hue) (i j : ℕ) :=
  ∑ y ∈ G.nb (f (i,j)) \ S, (q y).val

variable (a : Area G s S f)
include a

theorem extra_zero (hc : G.Cubic) (q : V → Hue) (hi : i < s.length)
    (hj : j < (partAt s i).rows.length) (h : (partAt s i).room j = 0) :
    extra G S f q i j = 0 := by
  rw [extra,a.no_exit hc hi hj h,sum_empty]

private theorem assemble (h : Chain s (extra G S f q)) :
    ∃ (g : V → Hue) (x : ℕ → Fin 3) (c : ℕ → ℕ → Hue),
      (∀ y ∉ S, g y = q y) ∧
      ∀ i < s.length, (partAt s i).Works (extra G S f q i) (x i) (c i) ∧
        (∀ j < (partAt s i).rows.length, g (f (i,j)) = c i j) ∧
        g (f (backCell s i)) = (x i).castSucc ∧ g (f (roll s.length i,0)) = topHue := by
  classical
  obtain ⟨x,hx⟩ := h
  have hall : ∀ i, ∃ c, i < s.length →
      (partAt s i).Works (extra G S f q i) (x i) c ∧
      c ((partAt s i).width-1) = (x (roll s.length i)).castSucc := by
    intro i
    by_cases hi : i < s.length
    · obtain ⟨c,hc⟩ := hx i hi
      exact ⟨c,fun _ => hc⟩
    exact ⟨fun _ => topHue,fun h' => (hi h').elim⟩
  choose c hc using hall
  let p (z : ℕ × ℕ) := c z.1 z.2
  let g y := if y ∈ S then p (Function.invFunOn f (↑(cells s) : Set (ℕ × ℕ)) y) else q y
  have near (i : ℕ) (hi : i < s.length) (j : ℕ) (hj : j < (partAt s i).rows.length) :
      g (f (i,j)) = c i j :=
    (ite_eq_left (a.cell hi hj)).trans
      (congrArg p (a.inj.leftInvOn_invFunOn (coordinates.mpr ⟨hi,hj⟩)))
  refine ⟨g,x,c,fun _ hn => ite_eq_right hn,fun i hi => ⟨(hc i hi).1,near i hi,?_,?_⟩⟩
  · have hb := prev_spec a.long hi
    rw [backCell,near _ hb.1 _ (Part.tail_lt _),(hc _ hb.1).2,hb.2.2]
  have hn := (next_spec a.long hi).1
  rw [near _ hn _ (Part.head_lt _)]
  exact ((hc _ hn).1 _ (Part.head_lt _)).1.mpr (Part.ends_spec _).2.2.1

private theorem seen (ho : ∀ y ∉ S, g y = q y)
    (hi : i < s.length) (hj : j < (partAt s i).rows.length)
    {c : ℕ → Hue} {x : Fin 3}
    (hn : ∀ k < (partAt s i).rows.length, g (f (i,k)) = c k)
    (hb : g (f (backCell s i)) = x.castSucc) (hf : g (f (roll s.length i,0)) = topHue) :
    (G.nb (f (i,j))).image g =
      ((partAt s i).inner j).image c ∪ (if j = 0 then {x.castSucc} else ∅) ∪
        (if j + 1 = (partAt s i).width then {topHue} else ∅) ∪ (G.nb (f (i,j)) \ S).image q := by
  have hm : (G.nb (f (i,j)) ∩ S).image g =
      ((partAt s i).inner j).image c ∪ (if j = 0 then {x.castSucc} else ∅) ∪
        (if j + 1 = (partAt s i).width then {topHue} else ∅) := by
    have hrow : ((partAt s i).inner j).image (g ∘ fun k => f (i,k)) =
        ((partAt s i).inner j).image c := image_congr fun k hk => hn k (Part.inner_lt hj hk)
    rw [a.adj i hi j hj,inside,image_union,image_union,image_image,hrow]
    split <;> split <;> simp only [image_singleton,image_empty,hb,hf]
  have hw : (G.nb (f (i,j)) \ S).image g = (G.nb (f (i,j)) \ S).image q :=
    image_congr fun y hy => ho y (mem_sdiff.mp hy).2
  rw [← hm,← hw,← image_union]
  congr 1
  ext y
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

private theorem top_sum (ho : ∀ y ∉ S, g y = q y)
    (hi : i < s.length) (hj : j < (partAt s i).rows.length)
    {c : ℕ → Hue} {x : Fin 3}
    (hn : ∀ k < (partAt s i).rows.length, g (f (i,k)) = c k)
    (hb : g (f (backCell s i)) = x.castSucc) (ht : j + 1 ≠ (partAt s i).width) :
    (∑ y ∈ G.nb (f (i,j)), (g y).val) = Short.innerSum (partAt s i).rows c j +
      (if j = 0 then x.val else 0) + extra G S f q i j := by
  have hp : G.nb (f (i,j)) = G.nb (f (i,j)) ∩ S ∪ (G.nb (f (i,j)) \ S) := by
    ext y
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hd : Disjoint (G.nb (f (i,j)) ∩ S) (G.nb (f (i,j)) \ S) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
  have he : (∑ y ∈ G.nb (f (i,j)) \ S, (g y).val) = extra G S f q i j :=
    sum_congr rfl fun y hy => congrArg Fin.val (ho y (mem_sdiff.mp hy).2)
  have hin : (∑ k ∈ (partAt s i).inner j, (g (f (i,k))).val) =
      Short.innerSum (partAt s i).rows c j :=
    sum_congr rfl fun k hk => congrArg Fin.val (hn k (Part.inner_lt hj hk))
  rw [hp,sum_union hd,he,a.sum_inside hi hj,hin,hb,ite_eq_right ht,Nat.add_zero]
  rfl

private theorem local_row (hc : G.Cubic) (hq : (G.restrict (G.verts \ S)).Marked q)
    (ho : ∀ y ∉ S, g y = q y) (hi : i < s.length) (hj : j < (partAt s i).rows.length)
    {c : ℕ → Hue} {x : Fin 3}
    (hw : (partAt s i).Works (extra G S f q i) x c)
    (hn : ∀ k < (partAt s i).rows.length, g (f (i,k)) = c k)
    (hb : g (f (backCell s i)) = x.castSucc) (hf : g (f (roll s.length i,0)) = topHue) :
    (∀ y ∈ G.nb (f (i,j)), g (f (i,j)) ≠ g y) ∧ G.Local g (f (i,j)) := by
  have hd := hc _ (a.sub (a.cell hi hj))
  suffices g (f (i,j)) ∉ (G.nb (f (i,j))).image g ∧ ((G.nb (f (i,j))).image g).card = 2 from
    ⟨fun y hy he => this.1 (mem_image.mpr ⟨y,hy,he.symm⟩),by
      rw [Frame.Local,ite_eq_left hd]
      exact this.2⟩
  obtain ⟨hue,hprop,hcheck⟩ := hw j hj
  have hv := a.seen ho hi hj hn hb hf
  rw [hn _ hj]
  by_cases ht : j ∈ (partAt s i).tops
  · have htail : j + 1 ≠ (partAt s i).width := fun e =>
      (Part.ends_spec _).2.2.2 ((show j = (partAt s i).width - 1 by omega) ▸ ht)
    rw [ite_eq_left ht] at hcheck
    rw [hue.mpr ht] at hprop ⊢
    have htop : topHue ∉ (G.nb (f (i,j))).image g := by
      rw [hv,ite_eq_right htail,union_empty]
      intro h
      rcases mem_union.mp h with h | h
      · have hh := (mem_union.mp h).resolve_left hprop
        split at hh
        · exact (show ∀ z : Fin 3, topHue ≠ z.castSucc by decide) _ (mem_singleton.mp hh)
        exact notMem_empty _ hh
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact hq.far_finite (a.cell hi hj) hy he
    rw [Short.two_iff_nonzero hd htop,a.top_sum ho hi hj hn hb htail]
    exact ⟨htop,hcheck⟩
  have hhead : j ≠ 0 := by
    rintro rfl
    exact ht (Part.ends_spec _).2.2.1
  have hroom : (partAt s i).room j = 0 :=
    Nat.eq_zero_of_not_pos (mt ((partAt s i).row_spec j hj).2 ht)
  rw [ite_eq_right ht] at hcheck
  rw [hv,ite_eq_right hhead,union_empty,a.no_exit hc hi hj hroom,image_empty,union_empty]
  refine ⟨fun h => ?_,hcheck⟩
  have hh := (mem_union.mp h).resolve_left hprop
  split at hh
  · exact ht (hue.mp (mem_singleton.mp hh))
  exact notMem_empty _ hh

theorem paint_chain (hc : G.Cubic) (hq : (G.restrict (G.verts \ S)).Marked q)
    (h : Chain s (extra G S f q)) : G.Filled := by
  obtain ⟨g,x,c,ho,hg⟩ := a.assemble h
  refine ⟨g,hq.extend_top (fun y hy => ho y (mem_sdiff.mp hy).2) ?_ ?_⟩
  · intro y hy z hz hn
    have hs : z ∈ S := by_contra fun e => hn (mem_sdiff.mpr ⟨G.sub hz,e⟩)
    obtain ⟨i,hi,j,hj,rfl,he⟩ := a.exit_index hc hs (G.symm hz) (mem_sdiff.mp hy).2
    rw [(hg i hi).2.1 _ hj]
    exact ((hg i hi).1 j hj).1.mpr (((partAt s i).row_spec j hj).2 he)
  intro z hz hn
  have hs : z ∈ S := by_contra fun e => hn (mem_sdiff.mpr ⟨hz,e⟩)
  obtain ⟨i,hi,j,hj,rfl⟩ := a.index hs
  obtain ⟨hw,hm,hb,hf⟩ := hg i hi
  exact a.local_row hc hq ho hi hj hw hm hb hf

theorem fill_of_chain (hc : G.Cubic) (hz : (G.restrict (G.verts \ S)).Filled)
    (h : ∀ e : ℕ → ℕ → ℕ, (∀ i < s.length, ∀ j < (partAt s i).rows.length,
      (partAt s i).room j = 0 → e i j = 0) → Chain s e) : G.Filled := by
  obtain ⟨q,hq⟩ := hz
  exact a.paint_chain hc hq (h _ (fun _ hi _ hj => a.extra_zero hc q hi hj))

end Chroma.TriWord.Area
end

/- TriFill -/
section
namespace Chroma.TriWord
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {s : Script}
  {S : Finset V} {f : ℕ × ℕ → V}

/-- Extend a marked colouring across a cyclic arrangement of the seven parts. -/
theorem Area.fill (a : Area G s S f) (hc : G.Cubic) (h : Unlocked s)
    (hz : (G.restrict (G.verts \ S)).Filled) : G.Filled :=
  a.fill_of_chain hc hz (chain s h)

end Chroma.TriWord
end

/- ITube2Block0 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_part0 : tube2Book.Rows (((groups 6).drop 0).take 9) :=
  Scale.of_batch (zs := [60792010849534249923868616253792721142960654094419328766255995318019988807617598660060267928768051632610711386962350934597105448382880682580549746656964566084940237507763720764253829130248229519670345,43298833744138365735991302297620723788594057772591934630823609188260044152960007418162438774434481773619869995595978301486735877578252901226475770145161341729778304231850039433270511842512003583048,4728959159637236935655249487169898923024708168818622693320008650377191239497628570296823299276420554087300365991775148461181490624536291095472317762615263420984400794007191267183370791599063810622360367819054669,16891694490832076384017524864523,2043141430669969641452061177665849852035794002456226116951928064437182160807398838264838553800309515382769920961914139121561263224511890728275222224974575400272991033317531204091769568324,3912722185825002428376937405384662171902381106118341877316898933703449,29941354240679854939786637165983211149640504214792652271449785699320316095702791681007953822451761668888258223225497169126398872126010992875237286102055276478824050408724852247584313443654991038050633,3897480990749309417586577292376633755952539416703984808694083132184,217765092374976323941849097])
    (by decide +kernel)

end Chroma.Short
end

/- ITube5Block2 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_part25 : tube5Book.Rows (((groups 6).drop 25).take 21) :=
  Scale.of_batch (zs := [2720062779366094369150691186241194004397200263927326938490194369444912352477812693513841662733704844313888160360589525768024884672549012282233928010986421454180101520473004063525612229188,8458160834660343934211225314841038197400594910895767914748346391,666325196128610746725324465475519923007373615195881525379512233751906369563,8245777089532360544757395120107507427191942830444198587947542,2035594499,25383989098380296434799225866,2426565379,15874112875940937697772254813195,1592035660292,290168053405067148101789242773891573613682093159550058337207197123984737931358009528848174917103415464233989684994339340238038370087809222933164615245303831981257889378804882074303911324667544135,23512476843332392990818797489623226102060639709159004148754454,36966003193616926662492165412973891734947215254934604998254614,2941331778672732779827714430930124148848092763033787863577037814098852634,46980453636,27675549058938558314283605098251,1651251543812,636360847571252332443979373323,1653295960324,7142917998464379709274217055173644,2959360515,7222341376546631210196851722037885638825870340740175137174370430704053945457200278160539404706412720787685341101564653345494404488998285575654717187788658413419739011626603310292547088671028735389239665086909517])
    (by decide +kernel)

end Chroma.Short
end

/- ITube5Block0 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_part0 : tube5Book.Rows (((groups 6).drop 0).take 9) :=
  Scale.of_batch (zs := [31739634218956077228875873701157823193826279687993735919805525524277790238821341120425273811583532414754756402983441997893702017035839448763880619541505354508213732317523241063019975593399268564892825162,20566511458162159330522752109298182295868973497871527749418642554548525936658682414553108231619907158576883904594407128783577477647720285043017330719274426849304849272341359642403569843189082466478125024401253576893781770834,50498888506456249056990543726183867791500498265166274736070445713047913615014274024924895755739343671399975036488073459568565101574566622408629371730384205899446436429271917785895618375397417274774780505751885,1108608607014482212595843642265642871822,65116864521622171054294865662255898592689634050212313568735007650617065775435799699481823898831707473249845755835904610424004585632907678538316347282411463927938483803723502179269058532189681383752,36998882769993562607435098091875058158399805538735042591095062,20197697113891588794122562079369293103561280055565233283968417862881607170285620793515555414941488507767860980938777663237872498856625960258306356941419954704264759208991263219862126847159932567749193,46603328212941071258749123397155188439387665365822511150530838,6654890314760877494657081685455628])
    (by decide +kernel)

end Chroma.Short
end

/- ITube5Block4 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_part69 : tube5Book.Rows (((groups 6).drop 69).take 35) :=
  Scale.of_batch (zs := [4744102125993255633239874762285181050582476274326445044204066051608,226513576069878781447,77530409476,2955724035,11392926515787917298355296583149856269,1283749484548,11887477763,3407093609732,10642178,1157934645725574824865917386201566998006293862267495952022520597692607005879321560742686120977537624587975577811216817611984336959773039479836853135941077012878020876810797653400180658244,26345026048418263814610429122010023591289842055639522268567574,11114793825464458856704246964100451032786670980297761128381040663,40698091448704338278153449363122332878887291501154179092,1901762563,8950251419230557887969657948826233851432896745467548233057987607,7116543325869160147976,56927805154946348417004243965939601217235103848860920731157,9233330179187410183,3892980739,603495253682927396746756784892852858248396878772269750172694,46005441859851305402519817,3292724995,2954279939,22997533752861080537289245706,1889846275,1896413699,2963202307,20993,22996529364542182679834958090,10272532739,2954270979,769050627,51201,3196538810670379652996173746092452872303955003271443740759815227154994204223464774608631088892746316387825347912077500174496963571068267476987249063244549908511297839185627170267013952344282215832905,942095743727947188157187534887230493486297387494503940596180503])
    (by decide +kernel)

end Chroma.Short
end

/- ITube5Block5 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_part104 : tube5Book.Rows (((groups 6).drop 104).take 37) :=
  Scale.of_batch (zs := [8448492871283508524956122346731823706811563725020120344612997143,5834174534704362475871058662202020646121275849245417817115158,5377525763,8963720507896822820497280984380530239977127339209159932160145431,16537651745758944047368,8959093586707478848529790709135816890301846716768377603249544215,97260512884421036551,552736145156,335913613201337838785543625355413115473283951522380175801857815,18903878224860441624328,3298372099,159292151728133,26274358224121185974546815987021839885,1307426094596,8891678723,967184778244,33793,145485014076145386814226048010,527545420804,761421952004,702970120196,10751746,105470343450735172480697353,94557699,151556355,5438755587,65025,7372360245046554157978698889234392925282248535403621201977186513555933621476391220904116440161715731034777803782943121536286426676563485970690880358061516537082168975104597952525758548650539816084109689163,5069889537637919213375593993334241564739548281563841820189155351,36967867471733250743369805480354741284479698417136956461171478,6802928255759578876528372554700989971054469342692295098121930811672,77784569604,4332304998329260855148203136661797951115541610893347901961876428568,16662652125224942834440,33402926475247540540081137083049757315848263046838931804299798,89752643565982915632136,140406704900])
    (by decide +kernel)

end Chroma.Short
end

/- Dozen -/
section
namespace Chroma.Dozen
abbrev Cell := ℕ × ℕ
abbrev Word := ℕ → Cell

def dot (c : Cell) (x : ℕ) : Prop := x = c.1 ∨ x = c.2

def extra (c : Cell) : ℕ := if c.1 = c.2 then 0 else 1

def Allow (d : ℕ → ℕ) (x y t : ℕ) : Prop :=
  Space.Spaced 12 ⟨x,d x+1⟩ ⟨y,d y+1⟩ t ∧ ¬ (x = y ∧ d x = 1 ∧ t = 1)

structure Valid (d : ℕ → ℕ) (k q : ℕ) (w : Word) : Prop where
  small : ∀ i < k, (w i).1 ≤ (w i).2 ∧ (w i).2 < 12
  fork : ∀ i < k, (w i).1 ≠ (w i).2 → Allow d (w i).1 (w i).2 0
  step : ∀ i < k, ∀ j < k, i < j → ∀ x y, dot (w i) x → dot (w j) y →
    Allow d x y (j-i + extra (w i) + extra (w j)) ∧
    (q ≠ 0 → Allow d x y (q+i-j + extra (w i) + extra (w j)))

def Passage (k q : ℕ) (w : Word) (i j x y t : ℕ) : Prop :=
  i ≤ j ∧ j < k ∧ dot (w i) x ∧ dot (w j) y ∧
    ((i = j ∧ x ≠ y ∧ t = 0) ∨ (i < j ∧
      (t = j-i + extra (w i) + extra (w j) ∨
        (q ≠ 0 ∧ t = q+i-j + extra (w i) + extra (w j)))))

def Close (d : ℕ → ℕ) (x y : ℕ) : Prop :=
  (x = y ∧ 0 < d x) ∨ arcGap 12 x y = 1

def cost (d : ℕ → ℕ) (x y : ℕ) := if x = y then 2*d x else d x + d y + 3

def Check (d : ℕ → ℕ) (x y t u v s : ℕ) : Prop :=
  Close d x u → Close d y v → (x = u ∨ y = v) →
  x ≠ y → x ≠ v → u ≠ y → u ≠ v →
    let z := t+s+cost d x u+cost d y v
    z % 2 = 1 ∨ 12 ≤ z

def Both (d : ℕ → ℕ) (x y t u v s : ℕ) : Prop :=
  Check d x y t u v s ∧ Check d x y t v u s

def LineOK (d : ℕ → ℕ) (w : Word) : Prop :=
  ∀ i j x y t a b u v s, Passage 9 0 w i j x y t → Passage 9 0 w a b u v s →
    j < a → Both d x y t u v s

def PairOK (d : ℕ → ℕ) (q r : ℕ) (w z : Word) : Prop :=
  ∀ i j x y t a b u v s, Passage (q-1) q w i j x y t → Passage (r-1) r z a b u v s →
    Both d x y t u v s

def Shape (q : ℕ) : Prop := q = 5 ∨ q = 7 ∨ q = 9

end Chroma.Dozen
end

/- DozenData -/
section
namespace Chroma.Dozen

def candidates (l : List ℕ) (q : ℕ) : List (List Cell) :=
  if l = [0,1,1,0,2,0,1,1,0,2,0,2] ∧ q = 5 then [
    [(1,2),(9,9),(6,6),(4,11)],
    [(1,2),(7,9),(4,11),(4,11)],
    [(1,9),(4,9),(4,11),(7,11)],
    [(4,9),(2,2),(11,11),(6,7)],
    [(4,9),(4,9),(1,11),(6,7)],
    [(4,11),(6,6),(9,9),(1,2)],
    [(4,11),(4,11),(7,9),(1,2)],
    [(6,7),(11,11),(2,2),(4,9)],
    [(6,7),(1,11),(4,9),(4,9)],
    [(7,11),(4,11),(4,9),(1,9)]] else
  if l = [0,1,1,0,2,0,1,1,0,2,0,2] ∧ q = 9 then [
    [(1,2),(9,9),(9,9),(4,4),(4,4),(11,11),(11,11),(6,7)],
    [(6,7),(11,11),(11,11),(4,4),(4,4),(9,9),(9,9),(1,2)]] else
  if l = [0,1,1,0,1,1,0,2,0,2,0,2] ∧ q = 0 then [
    [(2,2),(4,4),(7,7),(11,11),(11,11),(7,7),(4,4),(2,2),(9,9)],
    [(2,2),(9,9),(7,7),(2,2),(11,11),(7,7),(4,4),(11,11),(9,9)],
    [(2,2),(9,9),(7,7),(4,4),(11,11),(11,11),(4,4),(7,7),(9,9)],
    [(2,2),(11,11),(7,7),(7,7),(11,11),(2,2),(4,4),(9,9),(9,9)],
    [(4,4),(2,2),(11,11),(7,7),(7,7),(11,11),(2,2),(4,4),(9,9)],
    [(4,4),(7,7),(11,11),(11,11),(7,7),(4,4),(2,2),(9,9),(9,9)],
    [(4,4),(9,9),(11,11),(2,2),(7,7),(7,7),(2,2),(11,11),(9,9)],
    [(4,4),(9,9),(11,11),(4,4),(7,7),(11,11),(2,2),(7,7),(9,9)],
    [(7,7),(2,2),(11,11),(7,7),(4,4),(11,11),(9,9),(4,4),(1,9)],
    [(7,7),(4,4),(11,11),(11,11),(4,4),(7,7),(9,9),(2,2),(1,9)],
    [(7,7),(9,9),(11,11),(2,2),(4,4),(7,7),(9,9),(11,11),(1,4)],
    [(9,9),(2,2),(4,4),(7,7),(11,11),(11,11),(7,7),(4,4),(2,2)],
    [(9,9),(2,2),(4,4),(7,7),(11,11),(11,11),(7,7),(4,4),(1,9)],
    [(9,9),(4,4),(2,2),(11,11),(7,7),(7,7),(11,11),(2,2),(4,4)],
    [(9,9),(4,4),(2,2),(11,11),(7,7),(7,7),(11,11),(2,2),(5,9)],
    [(9,9),(7,7),(2,2),(11,11),(7,7),(4,4),(11,11),(9,9),(4,4)],
    [(9,9),(7,7),(4,4),(11,11),(11,11),(4,4),(7,7),(9,9),(2,2)],
    [(9,9),(9,9),(2,2),(4,4),(7,7),(11,11),(11,11),(7,7),(4,4)],
    [(9,9),(9,9),(2,2),(4,4),(7,7),(11,11),(11,11),(7,7),(2,5)],
    [(9,9),(9,9),(4,4),(2,2),(11,11),(7,7),(7,7),(11,11),(2,2)],
    [(9,9),(9,9),(4,4),(2,2),(11,11),(7,7),(7,7),(11,11),(1,4)],
    [(9,9),(11,11),(2,2),(7,7),(7,7),(2,2),(11,11),(9,9),(4,4)],
    [(9,9),(11,11),(4,4),(7,7),(11,11),(2,2),(7,7),(9,9),(2,2)],
    [(11,11),(2,2),(7,7),(7,7),(2,2),(11,11),(9,9),(4,4),(5,9)],
    [(11,11),(4,4),(7,7),(11,11),(2,2),(7,7),(9,9),(2,2),(5,9)],
    [(11,11),(9,9),(7,7),(4,4),(2,2),(11,11),(9,9),(7,7),(2,5)],
    [(1,4),(11,11),(7,7),(7,7),(11,11),(2,2),(4,4),(9,9),(9,9)],
    [(1,4),(11,11),(9,9),(7,7),(4,4),(2,2),(11,11),(9,9),(7,7)],
    [(1,9),(2,2),(9,9),(7,7),(4,4),(11,11),(11,11),(4,4),(7,7)],
    [(1,9),(4,4),(7,7),(11,11),(11,11),(7,7),(4,4),(2,2),(9,9)],
    [(1,9),(4,4),(9,9),(11,11),(4,4),(7,7),(11,11),(2,2),(7,7)],
    [(2,5),(7,7),(9,9),(11,11),(2,2),(4,4),(7,7),(9,9),(11,11)],
    [(2,5),(7,7),(11,11),(11,11),(7,7),(4,4),(2,2),(9,9),(9,9)],
    [(5,9),(2,2),(9,9),(7,7),(2,2),(11,11),(7,7),(4,4),(11,11)],
    [(5,9),(2,2),(11,11),(7,7),(7,7),(11,11),(2,2),(4,4),(9,9)],
    [(5,9),(4,4),(9,9),(11,11),(2,2),(7,7),(7,7),(2,2),(11,11)]] else
  if l = [0,1,1,0,1,1,0,2,0,2,0,2] ∧ q = 5 then [
    [(2,2),(11,11),(9,9),(7,7)],
    [(4,4),(7,7),(9,9),(11,11)],
    [(7,7),(9,9),(11,11),(2,2)],
    [(7,7),(9,9),(11,11),(1,4)],
    [(9,9),(7,7),(4,4),(1,11)],
    [(9,9),(11,11),(2,2),(5,7)],
    [(11,11),(9,9),(7,7),(4,4)],
    [(11,11),(9,9),(7,7),(2,5)],
    [(1,2),(9,9),(7,7),(5,11)],
    [(1,4),(11,11),(9,9),(7,7)],
    [(1,7),(11,11),(9,9),(4,5)],
    [(1,11),(4,4),(7,7),(9,9)],
    [(2,5),(7,7),(9,9),(11,11)],
    [(4,5),(9,9),(11,11),(1,7)],
    [(5,7),(2,2),(11,11),(9,9)],
    [(5,11),(7,7),(9,9),(1,2)]] else
  if l = [0,1,1,0,1,1,0,2,0,2,0,2] ∧ q = 9 then [
    [(1,9),(2,2),(9,9),(7,7),(4,4),(11,11),(11,11),(5,7)],
    [(1,11),(7,7),(7,7),(2,2),(11,11),(9,9),(4,4),(5,9)],
    [(5,7),(11,11),(11,11),(4,4),(7,7),(9,9),(2,2),(1,9)],
    [(5,9),(4,4),(9,9),(11,11),(2,2),(7,7),(7,7),(1,11)]] else
  []

end Chroma.Dozen
end

/- DozenMasks -/
section
namespace Chroma.Dozen.Listing

def spread (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spread f n ||| f n

def code (c : Cell) : ℕ :=
  if c.1 = c.2 then c.1 else 12 + 12*c.1 + c.2

def readCell (i : ℕ) : Cell :=
  if i < 12 then (i,i) else ((i-12)/12,(i-12) % 12)

def fits (l : List ℕ) (x y t : ℕ) : Bool :=
  let z := l.getD x 0 + 1 + (l.getD y 0 + 1) + t + arcGap 12 x y
  (z % 2 == 1 || 12 ≤ z) && !(x == y && l.getD x 0 == 1 && t == 1)

def board (l : List ℕ) : ℕ :=
  spread (fun x => spread (fun y =>
    if x == y || (x < y && fits l x y 0) then 1 <<< code (x,y) else 0) 12) 12

def stripe := spread (fun i => 1 <<< (12*i)) 12

def view (l : List ℕ) (x t : ℕ) : ℕ :=
  (spread (fun y => if fits l x y t then 1 <<< y else 0) 12) |||
  ((spread (fun y => if fits l x y (t+1) then (2^12-1) <<< (12+12*y) else 0) 12) &&&
   (spread (fun y => if fits l x y (t+1) then stripe <<< (12+y) else 0) 12))

def call (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => f (n+1)

def ray (l : List ℕ) (c : Cell) (t : ℕ) : ℕ :=
  call (fun x => call (view l x) (t + extra c)) c.1 &&&
  call (fun x => call (view l x) (t + extra c)) c.2

def advance (l : List ℕ) (q a : ℕ) : ℕ :=
  let c := readCell a
  spread (fun j =>
    let m := ray l c (j+1)
    (if q = 0 then m else m &&& ray l c (q-(j+1))) <<< (156*j)) 8

def everyBit (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => m == 0
  | n+1, m =>
    if m = 0 then true else f m.log2 && everyBit f n (m % (1 <<< m.log2))

def walk (l : List ℕ) (q : ℕ) : ℕ → List Cell → ℕ → Bool
  | 0, s, m => (q == 0 || m % 2^156 == 0) && (candidates l q).contains s
  | n+1, s, m => everyBit (fun a =>
      walk l q n (s ++ [readCell a]) ((m >>> 156) &&& call (advance l q) a))
      48 (m % 2^156)

def audit (l : List ℕ) (q : ℕ) : Bool :=
  walk l q (if q = 0 then 9 else q-1) [] (spread (fun i => board l <<< (156*i)) 9)

end Chroma.Dozen.Listing
end

/- DozenCheckAll -/
section
namespace Chroma.Dozen.Listing
theorem first : [0,5,7,9].all (audit [0,1,1,0,1,1,0,1,1,0,1,1]) = true := by decide +kernel
theorem second : [0,5,7,9].all (audit [0,1,1,0,2,0,1,1,0,2,0,2]) = true := by decide +kernel
theorem third : [0,5,7,9].all (audit [0,1,1,0,1,1,0,2,0,2,0,2]) = true := by decide +kernel
end Chroma.Dozen.Listing
end

/- DozenSound -/
section
namespace Chroma.Dozen.Listing

variable {l : List ℕ} {x y t i j k q m n a : ℕ} {c : Cell} {w : Word}

theorem spread_bit {f : ℕ → ℕ} (hi : i < n) (h : (f i).testBit a = true) :
    (spread f n).testBit a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | rfl
    · exact .inl (ih ht)
    · exact .inr h

theorem raised (h : m.testBit a = true) (j : ℕ) :
    (m <<< j).testBit (j+a) = true := by
  simp [Nat.testBit_shiftLeft, h]

theorem unit_bit (i : ℕ) : (1 <<< i).testBit i = true := by
  simp [Nat.one_shiftLeft]

theorem code_lt (h : c.1 ≤ c.2 ∧ c.2 < 12) : code c < 156 := by
  unfold code
  split <;> omega

theorem read_code (h : c.1 ≤ c.2 ∧ c.2 < 12) : readCell (code c) = c := by
  by_cases he : c.1 = c.2
  · rw [code, ite_eq_left he, readCell, ite_eq_left (lt_of_le_of_lt h.1 h.2)]
    exact Prod.ext rfl he
  rw [code, ite_eq_right he, readCell, ite_eq_right (by omega)]
  apply Prod.ext <;> dsimp <;> omega

theorem fits_of (h : Allow (fun i => l.getD i 0) x y t) : fits l x y t = true := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff]
  refine ⟨h.1, fun hh => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  exact h.2 ⟨hh.1.1, hh.1.2, hh.2⟩

theorem board_bit (h : Valid (fun i => l.getD i 0) k q w) (hi : i < k) :
    (board l).testBit (code (w i)) = true := by
  obtain ⟨ha,hb⟩ := h.small i hi
  apply spread_bit (lt_of_le_of_lt ha hb)
  apply spread_bit hb
  have hp : ((w i).1 == (w i).2 || (w i).1 < (w i).2 && fits l (w i).1 (w i).2 0) = true := by
    rcases ha.eq_or_lt with he | ht
    · simp [he]
    · simp [ht, fits_of (h.fork i hi ht.ne)]
  rw [ite_eq_left hp]
  exact unit_bit _

theorem view_bit (hs : c.1 ≤ c.2 ∧ c.2 < 12)
    (h : ∀ y, dot c y → Allow (fun i => l.getD i 0) x y (t+extra c)) :
    (view l x t).testBit (code c) = true := by
  have h1 := fits_of (h c.1 (.inl rfl))
  have h2 := fits_of (h c.2 (.inr rfl))
  rw [view, Nat.testBit_or, Bool.or_eq_true]
  by_cases he : c.1 = c.2
  · left
    rw [code, ite_eq_left he]
    apply spread_bit (lt_of_le_of_lt hs.1 hs.2)
    rw [extra, ite_eq_left he, Nat.add_zero] at h1
    rw [ite_eq_left h1]
    exact unit_bit _
  right
  rw [code, ite_eq_right he, Nat.testBit_and, Bool.and_eq_true]
  rw [extra, ite_eq_right he] at h1 h2
  constructor
  · apply spread_bit (lt_of_le_of_lt hs.1 hs.2)
    rw [ite_eq_left h1]
    apply raised
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hs.2
  · apply spread_bit hs.2
    rw [ite_eq_left h2, Nat.add_right_comm]
    apply raised
    apply spread_bit (lt_of_le_of_lt hs.1 hs.2)
    exact unit_bit _

theorem call_eq (f : ℕ → ℕ) (i : ℕ) : call f i = f i := by
  cases i <;> rfl

theorem ray_bit {b : Cell} (hs : c.1 ≤ c.2 ∧ c.2 < 12)
    (h : ∀ x y, dot b x → dot c y → Allow (fun i => l.getD i 0) x y (t+extra b+extra c)) :
    (ray l b t).testBit (code c) = true := by
  simp only [ray, call_eq, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨view_bit hs (fun y => h _ y (.inl rfl)), view_bit hs (fun y => h _ y (.inr rfl))⟩


theorem advance_bit (h : Valid (fun i => l.getD i 0) k q w) (hk : k ≤ 9)
    (hij : i < j) (hj : j < k) :
    (advance l q (code (w i))).testBit (156*(j-(i+1)) + code (w j)) = true := by
  have hi := lt_trans hij hj
  unfold advance
  dsimp only
  rw [read_code (h.small i hi)]
  apply spread_bit (show j-(i+1) < 8 by omega)
  apply raised
  rw [show j - (i+1) + 1 = j-i by omega]
  have hd := h.step i hi j hj hij
  have ha := ray_bit (b := w i) (t := j-i) (l := l) (h.small j hj)
    (fun x y hx hy => (hd x y hx hy).1)
  split
  · exact ha
  · next hq =>
    rw [Nat.testBit_and, Bool.and_eq_true, show q-(j-i) = q+i-j by omega]
    exact ⟨ha, ray_bit (h.small j hj) (fun x y hx hy => (hd x y hx hy).2 hq)⟩

theorem everyBit_of {f : ℕ → Bool} (h : everyBit f n m = true) (hi : m.testBit i = true) :
    f i = true := by
  have hm : m ≠ 0 := by
    intro he
    rw [he, Nat.zero_testBit] at hi
    contradiction
  induction n generalizing m with
  | zero =>
    rw [everyBit, beq_iff_eq] at h
    contradiction
  | succ n ih =>
    rw [everyBit, ite_eq_right hm, Bool.and_eq_true] at h
    have hle : i ≤ m.log2 := by
      by_contra! hlt
      rw [Nat.testBit_lt_two_pow ((Nat.log2_lt hm).mp hlt)] at hi
      contradiction
    rcases hle.eq_or_lt with he | ht
    · exact he.symm ▸ h.1
    have hp : (m % (1 <<< m.log2)).testBit i = true := by
      rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ht,hi⟩
    apply ih h.2 hp
    intro he
    rw [he, Nat.zero_testBit] at hp
    contradiction

end Chroma.Dozen.Listing
end

/- TileCover -/
section
namespace Chroma.Frame
open Finset Chroma.OS
variable {V : Type} {G : Frame V} {n i : ℕ} {v : ℕ → V}
  {d : ℕ → ℕ} {x : V} {S T : Finset V}

namespace TileSeed
variable (h : G.TileSeed n v d)
include h

theorem hit (hx : G.TileTip n v d i x) : ∃ y ∈ G.nb x, G.TileInner n v d y := by
  obtain ⟨hi,⟨di,rfl⟩|⟨di,r⟩|⟨di,p,r,e,_⟩⟩ := hx
  · exact ⟨_,h.cyc.edge i hi,.inl ⟨_,roll_lt h.cyc.pos i,(h.tiled.zero i hi di).2,rfl⟩⟩
  · exact ⟨_,G.symm r.edge,.inl ⟨i,hi,by omega,rfl⟩⟩
  exact ⟨_,G.symm e,.inr ⟨i,di,r⟩⟩

theorem inner_mem (hx : G.TileInner n v d x) : x ∈ G.verts := by
  rcases hx with ⟨i,hi,_,rfl⟩|⟨_,_,r⟩
  · exact G.src (h.cyc.edge i hi)
  exact G.sub r.edge

variable [DecidableEq V]

/-- At a finite vertex there is exactly one matched neighbour.
All other neighbours, including any chord at a Y, are terminals. -/
theorem mate (hx : G.TileInner n v d x) :
    ∃ y ∈ G.nb x, G.TileInner n v d y ∧
      ∀ z ∈ G.nb x, z ≠ y → ∃ j, G.TileTip n v d j z := by
  rcases hx with ⟨i,hi,di,rfl⟩|⟨i,di,r⟩
  · obtain ⟨p,r,row⟩ := h.ray hi
    obtain ⟨hb,_,eb,_⟩ := h.back_edge hi
    have hf := roll_lt h.cyc.pos i
    have ef := h.cyc.edge i hi
    have ds := h.tiled.small i hi
    have via (z : V) (hz : z ∈ G.nb (v i)) :
        z = v (behind n i) ∨ z = v (roll n i) ∨ z = p := by
      rwa [row,mem_insert,mem_insert,mem_singleton] at hz
    by_cases dy : d i = 1
    · have tip : G.TileTip n v d i p := ⟨hi,.inr (.inl ⟨dy,r⟩)⟩
      rcases h.tiled.one i hi dy with ⟨db,df⟩|⟨db,df⟩
      · refine ⟨_,ef,.inl ⟨_,hf,by omega,rfl⟩,?_⟩
        intro z hz ne
        rcases via z hz with rfl|e|rfl
        · exact ⟨_,hb,.inl ⟨db,rfl⟩⟩
        · exact (ne e).elim
        exact ⟨i,tip⟩
      refine ⟨_,eb,.inl ⟨_,hb,by omega,rfl⟩,?_⟩
      intro z hz ne
      rcases (via z hz).resolve_left ne with rfl|rfl
      · exact ⟨_,hf,.inl ⟨df,rfl⟩⟩
      exact ⟨i,tip⟩
    have dz : d i = 2 := by omega
    obtain ⟨db,df⟩ := h.tiled.two i hi dz
    refine ⟨_,r.edge,.inr ⟨i,dz,r⟩,?_⟩
    intro z hz ne
    rcases via z hz with rfl|rfl|e
    · exact ⟨_,hb,.inl ⟨db,rfl⟩⟩
    · exact ⟨_,hf,.inl ⟨df,rfl⟩⟩
    exact (ne e).elim
  refine ⟨_,G.symm r.edge,.inl ⟨i,r.index,by omega,rfl⟩,?_⟩
  exact fun z ez ne => ⟨i,r.index,.inr (.inr ⟨di,x,r,ez,ne⟩)⟩

theorem patch (ht : ∀ x, x ∈ T ↔ G.TileInner n v d x)
    (hs : ∀ x, x ∈ S ↔ x ∈ T ∨ ∃ i, G.TileTip n v d i x) : G.LampPatch S T := by
  have ts : T ⊆ S := fun x hx => (hs x).mpr (.inl hx)
  have sub : S ⊆ G.verts := by
    intro x hx
    rcases (hs x).mp hx with xt|⟨i,xi⟩
    · exact h.inner_mem ((ht x).mp xt)
    obtain ⟨_,e,_⟩ := h.hit xi
    exact G.src e
  have full (x : V) (xt : x ∈ T) : G.nb x ⊆ S := by
    obtain ⟨y,_,yt,out⟩ := h.mate ((ht x).mp xt)
    intro z ez
    by_cases ne : z = y
    · subst z
      exact ts ((ht y).mpr yt)
    exact (hs z).mpr (.inr (out z ez ne))
  have paired (x : V) (xt : x ∈ T) : (G.nb x ∩ T).card = 1 := by
    obtain ⟨y,e,yt,out⟩ := h.mate ((ht x).mp xt)
    refine card_eq_one.mpr ⟨y,Subset.antisymm ?_
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨e,(ht y).mpr yt⟩))⟩
    intro z hz
    obtain ⟨ez,zt⟩ := mem_inter.mp hz
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨i,zi⟩ := out z ez ne
    exact h.tip_excl zi ((ht z).mp zt)
  have nb (x : V) (xt : x ∈ T) : (G.restrict S).nb x = G.nb x :=
    (G.restrict_nb (ts xt)).trans (inter_eq_left.mpr (full x xt))
  have tip (x : V) (xs : x ∈ S) (xn : x ∉ T) : ∃ i, G.TileAnchor n v d i x := by
    obtain ⟨_,xi⟩ := ((hs x).mp xs).resolve_left xn
    exact h.anchor xi
  refine ⟨sub,⟨?_,?_,?_,?_⟩,full,paired⟩
  · rw [G.restrict_verts sub]
    exact ts
  · intro x xt
    rw [nb x xt,paired x xt]
  · intro x xt
    rw [nb x xt]
    have hc := card_sdiff_add_card_inter (G.nb x) T
    rw [paired x xt,h.cubic _ (sub (ts xt))] at hc
    omega
  intro x hx
  obtain ⟨xv,xn⟩ := mem_sdiff.mp hx
  have xs := (mem_inter.mp xv).2
  obtain ⟨i,a⟩ := tip x xs xn
  obtain ⟨y,ey,yt⟩ := h.hit a.tip
  refine ⟨?_,y,G.restrict_mem.mpr ⟨xs,ey,ts ((ht y).mpr yt)⟩⟩
  intro z ez
  obtain ⟨_,ez,zs⟩ := G.restrict_mem.mp ez
  by_contra zn
  obtain ⟨_,b⟩ := tip z zs zn
  exact h.independent a b ez

omit h in
theorem cover (ht : ∀ x, x ∈ T ↔ G.TileInner n v d x)
    (hs : ∀ x, x ∈ S ↔ x ∈ T ∨ ∃ i, G.TileTip n v d i x) :
    (range n).image v ⊆ S ∧ G.InBand ((range n).image v) S := by
  have root (i : ℕ) (hi : i < n) : v i ∈ (range n).image v :=
    mem_image_of_mem v (mem_range.mpr hi)
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply (hs _).mpr
    by_cases di : d i = 0
    · exact .inr ⟨i,mem_range.mp hi,.inl ⟨di,rfl⟩⟩
    exact .inl ((ht _).mpr (.inl ⟨i,mem_range.mp hi,di,rfl⟩))
  intro x hx
  rcases (hs x).mp hx with xt|⟨i,hi,⟨_,rfl⟩|⟨_,r⟩|⟨di,p,r,e,_⟩⟩
  · rcases (ht x).mp xt with ⟨i,hi,_,rfl⟩|⟨i,_,r⟩
    · exact .inl (root i hi)
    exact .inr (.inl ⟨_,root i r.index,G.symm r.edge⟩)
  · exact .inl (root i hi)
  · exact .inr (.inl ⟨_,root i hi,G.symm r.edge⟩)
  have ps := (hs p).mpr (.inl ((ht p).mpr (.inr ⟨i,di,r⟩)))
  exact .inr (.inr ⟨p,ps,G.symm e,_,root i hi,G.symm r.edge⟩)

end TileSeed

variable [DecidableEq V]

theorem InBand.connected (hb : G.InBand ((range n).image v) S)
    (hc : G.Circuit n v) (hs : (range n).image v ⊆ S) : (G.restrict S).Linked 1 := by
  apply ((G.restrict S).linked_one_iff_const).mpr
  intro P step u w hu hw
  have root (i : ℕ) (hi : i < n) : v i ∈ S := hs (mem_image_of_mem v (mem_range.mpr hi))
  have around : ∀ i < n, P (v 0) ↔ P (v i) := by
    apply roll_induct (P := fun i => P (v 0) ↔ P (v i)) hc.pos Iff.rfl
    intro i hi ih
    exact ih.trans (step (G.restrict_mem.mpr ⟨root _ hi,hc.edge i hi,root _ (roll_lt hc.pos i)⟩))
  have circle (x : V) (hx : x ∈ (range n).image v) : P (v 0) ↔ P x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact around _ (mem_range.mp hi)
  have all (x : V) (hx : x ∈ S) : P (v 0) ↔ P x := by
    rcases hb _ hx with he|⟨y,hy,e⟩|⟨p,hp,ep,y,hy,e⟩
    · exact circle x he
    · exact (circle y hy).trans (step (G.restrict_mem.mpr ⟨hs hy,G.symm e,hx⟩))
    exact (circle y hy).trans ((step (G.restrict_mem.mpr ⟨hs hy,G.symm e,hp⟩)).trans
      (step (G.restrict_mem.mpr ⟨hp,G.symm ep,hx⟩)))
  exact (all _ (mem_inter.mp hu).2).symm.trans (all _ (mem_inter.mp hw).2)

end Chroma.Frame
end

/- TilePatch -/
section
/-! The actual patch, retaining both the full list of possible terminal
occurrences and anchors that avoid the circuit along the exterior part. -/
namespace Chroma.Frame
open Finset Chroma.OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i : ℕ} {v : ℕ → V}
  {d : ℕ → ℕ} {x y : V} {S T : Finset V}

structure TileSpec (G : Frame V) (n : ℕ) (v : ℕ → V) (d : ℕ → ℕ)
    (S T : Finset V) : Prop where
  seed : G.TileSeed n v d
  large : 12 ≤ n
  even : n % 2 = 0
  patch : G.LampPatch S T
  linked : (G.restrict S).Linked 1
  cycle : (range n).image v ⊆ S
  band : G.InBand ((range n).image v) S
  inner : ∀ x, x ∈ T ↔ G.TileInner n v d x
  ends : ∀ x, x ∈ S \ T ↔ ∃ i, G.TileTip n v d i x

namespace TileSpec
variable (t : G.TileSpec n v d S T)
include t

theorem root (hi : i < n) : v i ∈ S :=
  t.cycle (mem_image_of_mem _ (mem_range.mpr hi))

theorem restricted : (G.restrict S).Circuit n v :=
  ⟨t.seed.cyc.size,t.seed.cyc.inj,fun i hi =>
    G.restrict_mem.mpr ⟨t.root hi,t.seed.cyc.edge _ hi,t.root (roll_lt t.seed.cyc.pos i)⟩⟩

theorem contains : (G.restrict S).ContainsEven := ⟨n,t.even,v,t.restricted⟩

theorem anchor (x : V) (hx : x ∈ S \ T) : ∃ i, G.TileAnchor n v d i x := by
  obtain ⟨_,a⟩ := (t.ends x).mp hx
  exact t.seed.anchor a

theorem exit (e : y ∈ G.nb x) (hx : x ∉ S) (hy : y ∈ S) : y ∈ S \ T :=
  mem_sdiff.mpr ⟨hy,fun yt => hx (t.patch.full _ yt (G.symm e))⟩

theorem center (di : d i = 2) (r : G.TileRay n v i x) : x ∈ T :=
  (t.inner x).mpr (.inr ⟨i,di,r⟩)

theorem terminal (a : G.TileTip n v d i x) : x ∈ S \ T := (t.ends x).mpr ⟨i,a⟩

end TileSpec

theorem TileSeed.spec (h : G.TileSeed n v d) (he : 12 ≤ n) (pe : n % 2 = 0) :
    ∃ S T, G.TileSpec n v d S T := by
  classical
  let T := G.verts.filter (G.TileInner n v d)
  let S := G.verts.filter (fun x => x ∈ T ∨ ∃ i, G.TileTip n v d i x)
  have ht (x : V) : x ∈ T ↔ G.TileInner n v d x :=
    ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨h.inner_mem hx,hx⟩⟩
  have hs (x : V) : x ∈ S ↔ x ∈ T ∨ ∃ i, G.TileTip n v d i x := by
    refine ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨?_,hx⟩⟩
    rcases hx with xt|⟨_,a⟩
    · exact (mem_filter.mp xt).1
    obtain ⟨_,e,_⟩ := h.hit a
    exact G.src e
  obtain ⟨hc,hb⟩ := TileSeed.cover ht hs
  refine ⟨S,T,h,he,pe,h.patch ht hs,hb.connected h.cyc hc,hc,hb,ht,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
    exact ((hs x).mp xs).resolve_left xn
  rintro ⟨i,a⟩
  exact mem_sdiff.mpr ⟨(hs x).mpr (.inr ⟨i,a⟩),fun xt => h.tip_excl a ((ht x).mp xt)⟩

theorem LongStage.tile_spec (h : G.LongStage) (hn : ¬ G.HasCircuit 3)
    (he : 12 ≤ n) (pe : n % 2 = 0) (c : G.Circuit n v) (hd : Tiled n d)
    (hp : G.FitsEars n v d) : ∃ S T, G.TileSpec n v d S T :=
  TileSeed.spec ⟨h.cubic,hn,c,hd,hp⟩ he pe

theorem LongStage.tile (h : G.LongStage) (hn : ¬ G.HasCircuit 3)
    (he : 12 ≤ n) (pe : n % 2 = 0) (c : G.Circuit n v) (hd : Tiled n d)
    (hp : G.FitsEars n v d) :
    ∃ S T, G.LampPatch S T ∧ (G.restrict S).Linked 1 ∧
      (range n).image v ⊆ S ∧ G.InBand ((range n).image v) S := by
  obtain ⟨S,T,t⟩ := h.tile_spec hn he pe c hd hp
  exact ⟨S,T,t.patch,t.linked,t.cycle,t.band⟩

end Chroma.Frame
end

/- TileAscent -/
section
/-! Choose one anchor for every actual terminal, always assigning
height d(i)+1. A Z middle vertex is assigned its own root, even if it
also touches a depth-zero vertex of the circuit. -/
namespace Chroma.Frame
open Finset Space
variable {V : Type} [DecidableEq V] {G : Frame V} {n i : ℕ} {v : ℕ → V}
  {d : ℕ → ℕ} {x : V} {S T : Finset V} {a : V → Tag}

structure TileAscent (G : Frame V) (n : ℕ) (v : ℕ → V) (d : ℕ → ℕ)
    (S T : Finset V) (a : V → Tag) : Prop extends G.Ascent S n v a where
  spec : G.TileSpec n v d S T
  hub : ∀ i, d i = 2 → ∀ p, G.TileRay n v i p → a p = ⟨i,2⟩
  anchor : ∀ x ∈ S \ T, G.TileAnchor n v d (a x).root x
  height : ∀ x ∈ S \ T, (a x).height = d (a x).root + 1

omit [DecidableEq V] in
theorem TileAnchor.ground (b : G.TileAnchor n v d i x) (di : d i = 0) : x = v i := by
  rcases b.tip.2 with ⟨_,e⟩|⟨di',_⟩|⟨di',_⟩
  · exact e
  · omega
  omega

namespace TileSpec

private def Role (G : Frame V) (n : ℕ) (v : ℕ → V) (d : ℕ → ℕ) (x : V) (z : Tag) : Prop :=
  (∃ i < n, d i ≠ 0 ∧ x = v i ∧ z = ⟨i,1⟩) ∨
    (∃ i, d i = 2 ∧ G.TileRay n v i x ∧ z = ⟨i,2⟩) ∨
    (∃ i, G.TileAnchor n v d i x ∧ z = ⟨i,d i+1⟩)

variable (t : G.TileSpec n v d S T)
include t

private theorem role_exists (x : V) : ∃ z, x ∈ S → Role G n v d x z := by
  by_cases xs : x ∈ S
  · by_cases xt : x ∈ T
    · rcases (t.inner x).mp xt with ⟨i,hi,di,e⟩|⟨i,di,r⟩
      · exact ⟨⟨i,1⟩,fun _ => .inl ⟨i,hi,di,e,rfl⟩⟩
      exact ⟨⟨i,2⟩,fun _ => .inr (.inl ⟨i,di,r,rfl⟩)⟩
    obtain ⟨i,b⟩ := t.anchor x (mem_sdiff.mpr ⟨xs,xt⟩)
    exact ⟨⟨i,d i+1⟩,fun _ => .inr (.inr ⟨i,b,rfl⟩)⟩
  exact ⟨⟨0,0⟩,fun e => (xs e).elim⟩

variable (ha : ∀ x ∈ S, Role G n v d x (a x))
include ha

private theorem role_root (hi : i < n) : a (v i) = ⟨i,1⟩ := by
  rcases ha _ (t.root hi) with ⟨j,hj,_,e,eq⟩|⟨j,dj,r,_⟩|⟨j,b,eq⟩
  · rw [eq,t.seed.cyc.inj (mem_range.mpr hi) (mem_range.mpr hj) e]
  · exact (t.seed.center_off dj r i hi rfl).elim
  have dj : d j = 0 := by_contra fun ne => b.avoid ne i hi rfl
  have ij := t.seed.cyc.inj (mem_range.mpr hi) (mem_range.mpr b.tip.1) (b.ground dj)
  rw [eq,ij,dj]

private theorem role_hub (di : d i = 2) (r : G.TileRay n v i x) : a x = ⟨i,2⟩ := by
  rcases ha _ (t.patch.inside (t.center di r)) with
      ⟨j,hj,_,e,_⟩|⟨j,dj,s,eq⟩|⟨j,b,_⟩
  · exact (t.seed.center_off di r j hj e).elim
  · have ij : i = j := by_contra fun ne => t.seed.center_sep di dj r s ne rfl
    rw [eq,ij]
  exact (t.seed.tip_ne_center b.tip di r rfl).elim

private theorem role_tip (hx : x ∈ S \ T) :
    G.TileAnchor n v d (a x).root x ∧ (a x).height = d (a x).root + 1 := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  rcases ha _ xs with ⟨i,hi,di,e,_⟩|⟨i,di,r,_⟩|⟨i,b,eq⟩
  · exact (xn ((t.inner x).mpr (.inl ⟨i,hi,di,e⟩))).elim
  · exact (xn (t.center di r)).elim
  rw [eq]
  exact ⟨b,rfl⟩

private theorem role_ascent : G.Ascent S n v a := by
  refine ⟨?_,fun _ hi => t.role_root ha hi,?_,?_⟩
  · intro x xs
    rcases ha _ xs with ⟨i,hi,_,_,eq⟩|⟨i,_,r,eq⟩|⟨i,b,eq⟩
    · rw [eq]
      exact ⟨hi,Nat.le_refl 1,show 1 ≤ 3 by decide⟩
    · rw [eq]
      exact ⟨r.index,show 1 ≤ 2 by decide,show 2 ≤ 3 by decide⟩
    rw [eq]
    have ds := t.seed.tiled.small _ b.tip.1
    exact ⟨b.tip.1,Nat.succ_pos _,Nat.succ_le_succ ds⟩
  · intro x xs h1
    rcases ha _ xs with ⟨i,_,_,e,eq⟩|⟨i,_,_,eq⟩|⟨i,b,eq⟩
    · rw [eq]
      exact e
    · rw [eq] at h1
      exact (show (2 : ℕ) ≠ 1 by decide) h1 |>.elim
    rw [eq] at h1 ⊢
    exact b.ground (Nat.succ.inj h1)
  intro x xs h2
  rcases ha _ xs with ⟨i,_,_,_,eq⟩|⟨i,di,r,eq⟩|⟨i,b,eq⟩
  · rw [eq] at h2
    contradiction
  · refine ⟨_,t.root r.index,G.symm r.edge,?_⟩
    rw [eq,t.role_root ha r.index]
    exact ⟨rfl,rfl⟩
  obtain ⟨hi,⟨di,_⟩|⟨di,r⟩|⟨di,p,r,e,_⟩⟩ := b.tip
  · rw [eq,di] at h2
    contradiction
  · refine ⟨_,t.root hi,G.symm r.edge,?_⟩
    rw [eq,t.role_root ha hi,di]
    exact ⟨rfl,rfl⟩
  refine ⟨_,t.patch.inside (t.center di r),G.symm e,?_⟩
  rw [eq,t.role_hub ha di r,di]
  exact ⟨rfl,rfl⟩

omit ha in
theorem ascent : ∃ a, G.TileAscent n v d S T a := by
  choose a ha using t.role_exists
  exact ⟨a,t.role_ascent ha,t,fun _ di _ r => t.role_hub ha di r,
    fun _ hx => (t.role_tip ha hx).1,fun _ hx => (t.role_tip ha hx).2⟩

end TileSpec
end Chroma.Frame
end

/- OctSize -/
section
/-! Size of a connected obstruction and small cuts in a long frame. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}

/-- A point, ring or surviving theta contributes at most three times its
boundary minus two. Only a triangle attains equality. -/
private theorem Thin.oct_size (ht : G.Thin) (hl : G.Linked 2) :
    G.verts.card + 6 ≤ 3 * G.holes ∧
    (G.verts.card + 6 = 3 * G.holes → G.verts.card = 3 ∧ G.holes = 3) := by
  rcases ht with hc | ⟨l,p,hv,ho⟩ | ⟨hh,R,ht⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp hc
    have hb := G.boundary_verts
    rw [hx,G.boundary_single] at hb
    omega
  · have hh := p.holes_len hv
    have hc := List.toFinset_card_of_nodup p.nodup
    rw [hv] at hc
    have hodd := Nat.odd_iff.mp ho
    obtain ⟨a,b,t,rfl,_⟩ := p
    simp only [List.length_cons] at hh hc hodd
    omega
  · have hj := ht.1
    have ha : G.joints.card ≤ G.verts.card := card_le_card (filter_subset _ _)
    have := hl.card_eq_holes_add_joints (hl.three_of_two (by omega))
    omega

/-- Summing over the blocks counts each bridge twice. At equality each
summand must have been exact. -/
private theorem BlocksThin.oct_size (ht : G.BlocksThin) (hl : G.Linked 1)
    (hn : G.verts.Nonempty) :
    G.verts.card + 6 ≤ 3 * G.holes ∧
    (G.verts.card + 6 = 3 * G.holes →
      ∀ T, G.Block T → T.card = 3 ∧ G.boundary T = 3) := by
  have block (T : Finset V) (ht' : G.Block T) :
      T.card + 6 ≤ 3 * G.boundary T ∧
      (T.card + 6 = 3 * G.boundary T → T.card = 3 ∧ G.boundary T = 3) := by
    have hb := (ht T ht').oct_size ht'.2.2.1
    rwa [G.restrict_verts ht'.2.1,G.holes_restrict ht'.2.1] at hb
  have le (T : Finset V) (hT : T ∈ G.blocks) := (block T (mem_blocks.mp hT)).1
  have pos := card_pos.mpr (G.blocks_nonempty hn)
  constructor
  · have he : (∑ T ∈ G.blocks, (T.card + 6)) ≤ ∑ T ∈ G.blocks, 3 * G.boundary T :=
      sum_le_sum le
    rw [sum_add_distrib,G.sum_card_blocks,sum_const,smul_eq_mul,← mul_sum,
      hl.sum_boundary_blocks hn] at he
    omega
  · intro h T hT
    apply (block T hT).2
    by_contra e
    have lt : (∑ U ∈ G.blocks, (U.card + 6)) < ∑ U ∈ G.blocks, 3 * G.boundary U :=
      sum_lt_sum le ⟨T,mem_blocks.mpr hT,lt_of_le_of_ne (block T hT).1 e⟩
    rw [sum_add_distrib,G.sum_card_blocks,sum_const,smul_eq_mul,← mul_sum,
      hl.sum_boundary_blocks hn] at lt
    omega

private theorem High.bad_order (h : G.High) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled) :
    S.card + 6 ≤ 3 * G.cross S ∧
    (S.card + 6 = 3 * G.cross S → S.card = 3 ∧ G.cross S = 3) := by
  have hn : (G.restrict S).verts.Nonempty := by
    by_contra e
    exact hb ⟨fun _ => 0,fun _ _ a => (e ⟨_,(G.restrict S).src a⟩).elim,
      fun _ a => (e ⟨_,a⟩).elim⟩
  have he := (h.blocksThin hs hl hb).oct_size hl hn
  rw [G.restrict_verts hs.1,G.holes_restrict hs.1,h.cubic.boundary hs.1] at he
  refine ⟨he.1,fun eq => ?_⟩
  obtain ⟨T,ht⟩ := (G.restrict S).blocks_nonempty hn
  replace ht := mem_blocks.mp ht
  obtain ⟨ct,bt⟩ := he.2 eq T ht
  by_cases et : T = (G.restrict S).verts
  · rw [et,G.restrict_verts hs.1] at ct
    omega
  obtain ⟨_,x,y,b,hx,hs'⟩ := hl.bridge_at_block ht et
  obtain ⟨U,⟨hu,hy⟩,_⟩ := (G.restrict S).unique_block ((G.restrict S).sub b.edge)
  have ne : T ≠ U := by
    rintro rfl
    exact (mem_sdiff.mp b.dst).2 (hs' hy)
  obtain ⟨cu,bu⟩ := he.2 eq U hu
  rw [G.boundary_restrict (ht.2.1.trans inter_subset_right)] at bt
  rw [G.boundary_restrict (hu.2.1.trans inter_subset_right)] at bu
  exact (h.toLevel.no_triangle_pair (ht.2.1.trans inter_subset_left)
    (hu.2.1.trans inter_subset_left) (ht.disjoint hu ne) ct cu bt bu hx hy
    (G.restrict_sub S _ b.edge)).elim

theorem LongStage.bad_size (h : G.LongStage) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled) :
    S.card + 6 ≤ 3 * G.cross S :=
  (h.toHigh.bad_order hs hl hb).1

theorem LongStage.bad_size_eq (h : G.LongStage) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled)
    (eq : S.card + 6 = 3 * G.cross S) : S.card = 3 ∧ G.cross S = 3 :=
  (h.toHigh.bad_order hs hl hb).2 eq

theorem LongStage.bad_size_lt (h : G.LongStage) (hs : S ⊂ G.verts)
    (hl : (G.restrict S).Linked 1) (hb : ¬ (G.restrict S).Filled)
    (hc : 3 < G.cross S) : S.card + 6 < 3 * G.cross S :=
  lt_of_le_of_ne (h.bad_size hs hl hb) fun eq => hc.ne' (h.bad_size_eq hs hl hb eq).2

/-- Any disconnected side with at most six exits consists of two
three-edge shores, each of order at most three. -/
theorem Level.six_linked (h : G.Level) (hs : S ⊆ G.verts) (lo : 7 ≤ S.card)
    (far : 4 ≤ (G.verts \ S).card) (hc : G.cross S ≤ 6) : (G.restrict S).Linked 1 := by
  by_contra hl
  obtain ⟨A,B,ha,hb,ca,cb,hn,he,_⟩ := h.split_cut hs far hl
  have small (T : Finset V) (ht : T ⊆ S) (h3 : G.cross T = 3) : T.card ≤ 3 := by
    have hz := far.trans (card_le_card (sdiff_subset_sdiff (Subset.refl G.verts) ht))
    have := h.small_shore (ht.trans hs) hz h3
    omega
  have := small A ha (by omega)
  have := small B hb (by omega)
  omega

theorem LongStage.fill_six (h : G.LongStage) (hs : S ⊆ G.verts)
    (lo : 6 ≤ S.card) (hi : S.card ≤ 10) (hc : G.cross S ≤ 6) :
    (G.restrict (G.verts \ S)).Filled := by
  have far : 4 ≤ (G.verts \ (G.verts \ S)).card := by
    rw [Finset.sdiff_sdiff_eq_self hs]
    omega
  have large : 12 ≤ (G.verts \ S).card := by
    have := card_sdiff_add_card_eq_card hs
    have := h.many
    omega
  have cut := G.cross_compl hs
  have hl := h.toLevel.six_linked sdiff_subset (by omega) far (by omega)
  have hp : G.verts \ S ⊂ G.verts := by
    refine ⟨sdiff_subset,fun e => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr e,card_empty] at far
    contradiction
  by_contra hb
  have := h.tight S hs lo (by omega)
  have := h.bad_size_lt hp hl hb (by omega)
  omega

end Chroma.Frame
end

/- OctSeven -/
section
/-! Seven exits suffice as well when the removed region has at most ten vertices. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}

/-- A split with seven exits would have one side of order one or three.
Adding it to the region leaves a forbidden small four-edge cut. -/
theorem LongStage.seven_linked (h : G.LongStage) (hs : S ⊆ G.verts)
    (lo : 5 ≤ S.card) (hi : S.card ≤ 10) (hc : G.cross S ≤ 7) :
    (G.restrict (G.verts \ S)).Linked 1 := by
  have far : 4 ≤ (G.verts \ (G.verts \ S)).card := by
    rw [Finset.sdiff_sdiff_eq_self hs]
    omega
  have hn := card_sdiff_add_card_eq_card hs
  have := h.many
  by_cases h6 : G.cross S ≤ 6
  · exact h.toLevel.six_linked sdiff_subset (by omega) far ((G.cross_compl hs).le.trans h6)
  have size : S.card ≤ 9 := by
    have := h.cubic.cross_parity hs
    omega
  by_contra hl
  obtain ⟨A,B,ha,hb,ca,cb,he,hc',hle⟩ := h.toLevel.split_cut sdiff_subset far hl
  rw [G.cross_compl hs] at hc'
  have hz := far.trans (card_le_card (sdiff_subset_sdiff (Subset.refl G.verts) ha))
  have := h.toLevel.small_shore (ha.trans sdiff_subset) hz (by omega)
  have hv := card_sdiff_add_card_eq_card (hb.trans sdiff_subset)
  have cut := h.tight (G.verts \ B) sdiff_subset (by omega) (by omega)
  rw [G.cross_compl (hb.trans sdiff_subset)] at cut
  omega

theorem LongStage.fill_seven (h : G.LongStage) (hs : S ⊆ G.verts)
    (lo : 5 ≤ S.card) (hi : S.card ≤ 10) (hc : G.cross S ≤ 7) :
    (G.restrict (G.verts \ S)).Filled := by
  have hl := h.seven_linked hs lo hi hc
  have hn := card_sdiff_add_card_eq_card hs
  have hp : G.verts \ S ⊂ G.verts :=
    ⟨sdiff_subset,fun e => by have := card_le_card e; omega⟩
  by_contra hb
  have he := h.toLevel.thin_small sdiff_subset hl (h.blocksThin hp hl hb)
    (by rw [G.holes_restrict sdiff_subset,h.cubic.boundary sdiff_subset,G.cross_compl hs]; exact hc)
  rw [G.holes_restrict sdiff_subset,h.cubic.boundary sdiff_subset,G.cross_compl hs] at he
  have := h.many
  omega

end Chroma.Frame
end

/- EarRuleProof -/
section
namespace Chroma.Frame
variable {V : Type} {G : Frame V} {n t : ℕ} {v : ℕ → V}

theorem NoEvenBelow.bound (h : G.NoEvenBelow n) (hc : G.HasCircuit t)
    (he : t % 2 = 0) : n ≤ t := le_of_not_gt fun hl => h t hl he hc

variable [DecidableEq V]

theorem Circuit.ear_rules (C : G.Circuit n v) (h : G.LongStage) (hn : 12 ≤ n)
    (he : n % 2 = 0) (htri : ¬ G.HasCircuit 3) (hmin : G.NoEvenBelow n) :
    EarRules n (G.ears n v) where
  legal := by
    rintro i j t ⟨ht,w,e⟩
    refine ⟨e.left,e.right,e.ne,e.pos,ht,?_⟩
    rw [Nat.add_comm]
    exact e.short C hn htri hmin ht
  flip := by
    rintro i j t ⟨ht,w,e⟩
    exact ⟨ht,_,e.swap⟩
  unique := by
    rintro i j t u ⟨ht,w,e⟩ ⟨hu,x,f⟩
    exact e.same f h C hn he htri hmin ht hu
  meet := by
    rintro i j k t u ⟨ht,w,e⟩ ⟨hu,x,f⟩ hjk
    have := e.fork f h C hn he htri hmin ht hu hjk
    have := e.pos
    have := f.pos
    omega
  apart := by
    rintro a b c d t u hab hbc hcd ⟨ht,w,e⟩ ⟨hu,x,f⟩
    have hd := e.disjoint f h C hn he htri hmin ht hu (by omega) (by omega) (by omega) (by omega)
    apply hmin.bound (C.apart_ears hab hbc hcd e f hd)
    have := e.parity C hn he htri hmin ht
    have := f.parity C hn he htri hmin hu
    have := f.right
    omega
  nested := by
    rintro a b c d t u hab hbc hcd ⟨ht,w,e⟩ ⟨hu,x,f⟩
    have hd := e.disjoint f h C hn he htri hmin ht hu (by omega) (by omega) (by omega) (by omega)
    apply hmin.bound (C.nested_ears hab hbc hcd e f hd)
    have := e.parity C hn he htri hmin ht
    have := f.parity C hn he htri hmin hu
    omega
  cross := by
    rintro a b c d t u hab hbc hcd ⟨ht,w,e⟩ ⟨hu,x,f⟩
    have hd := e.disjoint f h C hn he htri hmin ht hu (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hx,hy⟩ := C.cross_ears hab hbc hcd e f hd
    have := e.parity C hn he htri hmin ht
    have := f.parity C hn he htri hmin hu
    have := f.right
    exact ⟨hmin.bound hx (by omega),hmin.bound hy (by omega)⟩

end Chroma.Frame
end

/- BandReturn -/
section
namespace Chroma.Frame
open Finset Space
variable {V : Type} [DecidableEq V] {G : Frame V} {B S : Finset V}
  {x y u w : V} {t n i j : ℕ} {v : ℕ → V} {a : V → Tag}

theorem TrailIn.out_ear (p : G.TrailIn B u w t) (c : G.Circuit n v)
    (hB : ∀ i < n, v i ∉ B) (hi : i < n) (hj : j < n)
    (hu : u ∈ G.nb (v i)) (hw : w ∈ G.nb (v j)) (hne : v i ≠ v j) :
    G.HasCircuit (t+2 + arcGap n i j) := by
  have hx : v j ∉ insert (v i) B :=
    fun m => (mem_insert.mp m).elim (Ne.symm hne) (hB j hj)
  obtain ⟨z,h0,h1,hm,hs,he⟩ := ((p.first_out (hB i hi) hu).turn.first_out hx hw).turn
  have ce : G.Ear n v i j (t+2) z := by
    refine ⟨hi,hj,fun e => hne (congrArg v e),by omega,h0,h1,?_,he,?_,by omega⟩
    · intro k hk l hl
      exact hs _ (by have := mem_range.mp hk; omega) _ (by have := mem_range.mp hl; omega)
    intro k hk hk' l hl hz
    rcases mem_insert.mp (hm k (by omega)) with h|h
    · exact hk'.ne (hs k hk'.le _ le_rfl (h.trans h1.symm))
    rcases mem_insert.mp h with h|h
    · exact hk.ne' (hs k hk'.le 0 (by omega) (h.trans h0.symm))
    exact hB l hl (hz ▸ h)
  exact (ce.circuits c).1

omit [DecidableEq V] in
theorem NoEvenBelow.spacing (hf : G.NoEvenBelow n) {m : ℕ} (hc : G.HasCircuit m) :
    m % 2 = 1 ∨ n ≤ m := by
  by_cases h : m < n
  · left
    have : m % 2 ≠ 0 := fun e => hf m h e hc
    omega
  exact .inr (Nat.le_of_not_gt h)

namespace Ascent
variable (q : G.Ascent S n v a)
include q

theorem spaced (c : G.Circuit n v) (sub : (range n).image v ⊆ S) (hf : G.NoEvenBelow n)
    (p : G.TrailIn B u w t) (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ G.nb x) (hw : w ∈ G.nb y)
    (hne : u ≠ w ∨ x ≠ y) (xn : x ∉ B) (yn : y ∉ B)
    (guard : ∀ z ∈ B, z ∈ S → 2 ≤ (a z).height ∧ (a x).height ≤ (a z).height ∧
       (a y).height ≤ (a z).height) :
    Spaced n (a x) (a y) t := by
  induction hsum : (a x).height + (a y).height using Nat.strong_induction_on
      generalizing x y t B u w with
  | ind m ih =>
    have h₁ := (q.bounds x hx).2.1
    have h₂ := (q.bounds y hy).2.1
    by_cases he : x = y
    · subst y
      have hc := p.out_cycle xn hu hw (hne.resolve_right (not_not.mpr rfl))
      have := hf.spacing hc
      simp only [Spaced,arcGap,Nat.dist_self,min_eq_left (Nat.zero_le _)]
      omega
    by_cases one : (a x).height = 1 ∧ (a y).height = 1
    · have hB (i : ℕ) (hi : i < n) (h : v i ∈ B) : False := by
        have hd := (guard _ h (sub (mem_image_of_mem _ (mem_range.mpr hi)))).1
        rw [q.ground i hi] at hd
        exact (by decide : ¬ 2 ≤ 1) hd
      have ax := q.root _ hx one.1
      have ay := q.root _ hy one.2
      have hc := p.out_ear c hB (q.bounds _ hx).1 (q.bounds _ hy).1
        (by rwa [← ax]) (by rwa [← ay]) (by rwa [← ax,← ay])
      have := hf.spacing hc
      unfold Spaced
      omega
    rcases le_total (a y).height (a x).height with e|e
    · obtain ⟨z,hz,ez,eq,hd⟩ := q.down _ hx (by omega)
      have out : z ∉ insert x B := by
        intro hm
        rcases mem_insert.mp hm with h|h
        · exact G.ne ez h.symm
        have := (guard z h hz).2.1
        omega
      have out' : y ∉ insert x B := fun h => (mem_insert.mp h).elim (Ne.symm he) yn
      have bound : ∀ l ∈ insert x B, l ∈ S → 2 ≤ (a l).height ∧ (a z).height ≤ (a l).height ∧
          (a y).height ≤ (a l).height := by
        intro l hl ls
        rcases mem_insert.mp hl with rfl|h
        · omega
        have := guard l h ls
        omega
      have hne' : x ≠ w := by
        intro h
        obtain ⟨b,_,hw,m,_⟩ := p
        exact xn ((hw.trans h.symm) ▸ m t le_rfl)
      have hs := ih _ (show (a z).height + (a y).height < m by omega)
        (p.first_out xn hu) hz hy (G.symm ez) hw (.inl hne') out out' bound rfl
      unfold Spaced at hs ⊢
      rw [eq] at hs
      omega
    obtain ⟨z,hz,ez,eq,hd⟩ := q.down _ hy (by omega)
    have out : z ∉ insert y B := by
      intro hm
      rcases mem_insert.mp hm with h|h
      · exact G.ne ez h.symm
      have := (guard z h hz).2.2
      omega
    have out' : x ∉ insert y B := fun h => (mem_insert.mp h).elim he xn
    have bound : ∀ l ∈ insert y B, l ∈ S → 2 ≤ (a l).height ∧ (a x).height ≤ (a l).height ∧
        (a z).height ≤ (a l).height := by
      intro l hl ls
      rcases mem_insert.mp hl with rfl|h
      · omega
      have := guard l h ls
      omega
    have hne' : u ≠ y := by
      intro h
      obtain ⟨b,hu,_,m,_⟩ := p
      exact yn ((hu.trans h) ▸ m 0 (Nat.zero_le t))
    have hs := ih _ (show (a x).height + (a z).height < m by omega)
      (p.turn.first_out yn hw).turn hx hz hu (G.symm ez) (.inl hne') out' out bound rfl
    unfold Spaced at hs ⊢
    rw [eq] at hs
    omega

end Ascent

end Chroma.Frame
end

/- NearExist -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {B : Finset V} {x y : V}

/-- The reachable set is closed under taking neighbours. For an already
visited endpoint, truncate the simple path at its previous occurrence. -/
theorem trail_of_linked (hl : (G.restrict B).Linked 1)
    (hx : x ∈ (G.restrict B).verts) (hy : y ∈ (G.restrict B).verts) :
    ∃ t, G.TrailIn B x y t := by
  let P := fun a => ∃ t, G.TrailIn B x a t
  have step {a b : V} (e : b ∈ (G.restrict B).nb a) : P a → P b := by
    rintro ⟨t,u,hu,ha,hm,hi,he⟩
    by_cases hp : ∃ i ≤ t, u i = b
    · obtain ⟨i,hk,hb⟩ := hp
      exact ⟨i,u,hu,hb,fun _ h => hm _ (h.trans hk),
        fun _ h _ g => hi _ (h.trans hk) _ (g.trans hk),fun _ h => he _ (h.trans_le hk)⟩
    push Not at hp
    let w := fun k => if k ≤ t then u k else b
    have l {k : ℕ} (hk : k ≤ t) : w k = u k := ite_eq_left hk
    have r : w (t+1) = b := ite_eq_right (by omega)
    obtain ⟨_,hab,hb⟩ := G.restrict_mem.mp e
    refine ⟨t+1,w,(l (Nat.zero_le _)).trans hu,r,?_,?_,?_⟩
    · intro i hi'
      unfold w
      split
      · exact hm _ (by omega)
      exact hb
    · intro i hi' j hj eq
      unfold w at eq
      split_ifs at eq with h g g
      · exact hi _ h _ g eq
      · exact (hp _ h eq).elim
      · exact (hp _ g eq.symm).elim
      omega
    intro i hi'
    rw [l (by omega)]
    by_cases h : i = t
    · rw [h,r,ha]; exact hab
    rw [l (by omega)]
    exact he _ (by omega)
  have iff := ((G.restrict B).linked_one_iff_const.mp hl) P
    (fun _ _ e => ⟨step e, step ((G.restrict B).symm e)⟩) hx hy
  exact iff.mp ⟨0,fun _ => x,rfl,rfl,fun _ _ => (mem_inter.mp hx).2,
    by intros; omega,by intros; omega⟩

/-- Delete one vertex of the triangle. The remaining graph is connected,
so a simple path joins an old neighbour to its outside neighbour. -/
theorem LongStage.touches_cycle (h : G.LongStage) (h3 : G.HasCircuit 3) :
    ∃ n, 4 ≤ n ∧ ∃ v, G.Circuit n v ∧ G.Touches n v := by
  obtain ⟨v,c⟩ := h3
  have ht := c.tri_at c.pos
  let x := v 0
  change G.HasTri x at ht
  obtain ⟨a,xa,b,xb,ab⟩ := ht
  have hx := G.src xa
  have hab := G.ne ab
  have hf : ¬ G.nb x ⊆ {a,b} := by
    intro hs
    have eq := card_le_card hs
    rw [h.cubic x hx,card_pair hab] at eq
    omega
  obtain ⟨y,xy,hy⟩ := not_subset.mp hf
  simp only [mem_insert,mem_singleton,not_or] at hy
  have hay : y ∉ G.nb a := fun e => hy.2 (Moore.unique h.four_free (G.ne xa).symm
    xy xb (G.symm e) (G.symm ab))
  let B := G.verts.erase x
  have hl : (G.restrict B).Linked 1 := by
    apply h.linked.restrict_small_cross (erase_subset _ _)
    rw [← sdiff_singleton_eq_erase,G.cross_compl (singleton_subset_iff.mpr hx),
      G.cross_single,h.cubic x hx]
    decide
  have nb {z : V} (hz : z ∈ G.nb x) : z ∈ (G.restrict B).verts :=
    mem_inter.mpr ⟨G.sub hz,mem_erase.mpr ⟨(G.ne hz).symm,G.sub hz⟩⟩
  obtain ⟨t,p⟩ := trail_of_linked hl (nb xa) (nb xy)
  have hp : 2 ≤ t := by
    by_contra! hp
    obtain ⟨z,l,r,_,_,e⟩ := p
    interval_cases t
    · exact hy.1 (r.symm.trans l)
    apply hay
    rw [← l,← r]
    exact e 0 (by decide)
  obtain ⟨w,l,r,_,hi,he⟩ := p.first_out (notMem_erase _ _) xa
  refine ⟨t+2,by omega,w,⟨by omega,?_,?_⟩,0,by omega,?_⟩
  · intro i h₁ j h₂
    exact hi _ (Nat.le_of_lt_succ (mem_range.mp h₁)) _ (Nat.le_of_lt_succ (mem_range.mp h₂))
  · intro i hi'
    unfold roll
    split
    · exact he _ (by omega)
    rw [show i = t+1 by omega,r,l]
    exact G.symm xy
  rw [l]
  exact ⟨_,xa,_,xb,ab⟩

theorem LongStage.near (h : G.LongStage) (h3 : G.HasCircuit 3) :
    ∃ n v, G.Near n v := by
  classical
  have ex := h.touches_cycle h3
  let n := Nat.find ex
  obtain ⟨hn,u,du,hu⟩ := Nat.find_spec ex
  have best : ∃ k : ℕ, ∃ v, G.Circuit n v ∧ G.Touches n v ∧ n - (G.turns n v).card = k :=
    ⟨_,u,du,hu,rfl⟩
  obtain ⟨v,dv,hv,eq⟩ := Nat.find_spec best
  refine ⟨n,v,dv,hn,hv,?_,?_⟩
  · intro m hm lt w dw hw
    exact Nat.find_min ex lt ⟨hm,w,dw,hw⟩
  intro w dw hw
  have hs : Nat.find best ≤ n - (G.turns n w).card := Nat.find_min' best ⟨w,dw,hw,rfl⟩
  have hb : (G.turns n w).card ≤ n := (card_le_card (filter_subset _ _)).trans (card_range n).le
  omega

end Chroma.Frame
end
