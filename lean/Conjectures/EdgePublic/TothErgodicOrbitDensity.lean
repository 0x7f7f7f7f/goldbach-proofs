import Mathlib

namespace Orbit172
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section

abbrev X (d : ℕ) := Fin d → ℤ
abbrev E (d : ℕ) := X d × Fin d
abbrev T (β : ℝ) := Set.Ioc (0:ℝ) β
abbrev J (d : ℕ) (β : ℝ) := E d × T β
abbrev Y (d : ℕ) (β : ℝ) := J d β → ℕ
variable {d : ℕ} {β : ℝ}

def B (d R : ℕ) : Finset (X d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R:ℤ)) (R:ℤ))

def tr (x : X d) (e : E d) : E d := (x + e.1, e.2)
def sh (x : X d) (y : Y d β) : Y d β := fun i => y (tr x i.1,i.2)
def cyl (F : Finset (J d β)) (a : Y d β) : Set (Y d β) := {y | ∀ i ∈ F, y i = a i}
def cylinders (d : ℕ) (β : ℝ) : Set (Set (Y d β)) :=
  {A | ∃ F a, A = cyl F a}
def dens (A : Set (Y d β)) (R : ℕ) (y : Y d β) : ℝ :=
  (((B d R).filter (fun x => sh x y ∈ A)).card:ℝ)/(B d R).card
def converges (ν : Measure (Y d β)) (A : Set (Y d β)) :=
  ∀ᵐ y ∂ν, Tendsto (fun R => dens A R y) atTop (𝓝 (ν.real A))
def inv (ν : Measure (Y d β)) :=
  ∀ x : X d, MeasurePreserving (sh x) ν ν
def indep (ν : Measure (Y d β)) :=
  ∀ A ∈ cylinders d β, ∃ L : ℕ, ∀ x : X d, x ∉ B d L →
    ν.real (A ∩ (sh x ⁻¹' A)) = ν.real A * ν.real A
def maximal (ν : Measure (Y d β)) :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Set (Y d β), MeasurableSet A → ∀ t : ℝ, 0 < t →
    t * ν.real {y | ∃ R, t < dens A R y} ≤ C * ν.real A
def clocks {Ω : Type} (bells : E d → Ω → Finset ℝ) (ω : Ω) : Y d β :=
  fun i => ((bells i.1 ω).filter (fun u => 0 < u ∧ u ≤ (i.2:ℝ))).card
end
end Orbit172

namespace Orbit172.Events
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
variable {d : ℕ} {β : ℝ}

theorem pi (d : ℕ) (β : ℝ) : IsPiSystem (cylinders d β) := by
  rintro _ ⟨F,a,rfl⟩ _ ⟨G,b,rfl⟩ ⟨y,hy,hz⟩
  refine ⟨F ∪ G,y,?_⟩
  ext w
  constructor
  · rintro ⟨ha,hb⟩ i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (ha i hi).trans (hy i hi).symm
    · exact (hb i hi).trans (hz i hi).symm
  · intro h
    exact ⟨fun i hi => (h i (Finset.mem_union_left _ hi)).trans (hy i hi),
      fun i hi => (h i (Finset.mem_union_right _ hi)).trans (hz i hi)⟩

theorem gen (d : ℕ) (β : ℝ) :
    (inferInstance : MeasurableSpace (Y d β)) = MeasurableSpace.generateFrom (cylinders d β) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    apply measurable_iff_comap_le.mp
    let : MeasurableSpace (Y d β) := MeasurableSpace.generateFrom (cylinders d β)
    apply measurable_to_countable
    intro y
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{i},y,?_⟩
    ext w
    simp [cyl]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨F,a,rfl⟩
    unfold cyl
    simp_rw [ofPred_forall]
    exact MeasurableSet.biInter F.countable_toSet
      (fun i _ => measurableSet_eq_fun (measurable_pi_apply i) measurable_const)

def rank (s : Finset ℝ) (u : ℝ) : ℕ := (s.filter (· < u)).card

theorem rank_lt {s : Finset ℝ} {u : ℝ} (hu : u ∈ s) : rank s u < s.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun h => lt_irrefl u (Finset.mem_filter.mp (h hu)).2⟩

theorem rank_hits (s : Finset ℝ) (n : ℕ) (hn : n < s.card) :
    ∃ u ∈ s, rank s u = n := by
  let f : s → Fin s.card := fun u => ⟨rank s u.val, rank_lt u.property⟩
  have hf : StrictMono f := by
    intro u v huv
    change rank s u.val < rank s v.val
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun x _ h => h.trans huv), ?_⟩
    intro h
    exact lt_irrefl u.val (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨u.property,huv⟩))).2
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective,by simp⟩).2
  obtain ⟨u,hu⟩ := hs ⟨n,hn⟩
  exact ⟨u.val,u.property,congrArg Fin.val hu⟩

def probe (e : E d) (n : ℕ) (q : ℚ) (y : Y d β) : ℝ :=
  if h : (q:ℝ) ∈ Ioc (0:ℝ) β then if y (e,⟨q,h⟩) ≤ n then q else 0 else 0

def stamp (e : E d) (n : ℕ) (y : Y d β) : ℝ := ⨆ q : ℚ, probe e n q y

theorem stamp_meas (e : E d) (n : ℕ) : Measurable (stamp (β := β) e n) := by
  apply Measurable.iSup
  intro q
  unfold probe
  split
  · exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const
  · exact measurable_const

theorem stamp_eq {Ω : Type} (bells : E d → Ω → Finset ℝ)
    (hbells : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (ω : Ω) (e : E d) (u : ℝ) (hu : u ∈ bells e ω) :
    stamp e (rank (bells e ω) u) (clocks (β := β) bells ω) = u := by
  have h0 := (hbells e ω u hu).1
  have h1 := (hbells e ω u hu).2
  let n := rank (bells e ω) u
  let y := clocks (β := β) bells ω
  have hl (q : ℚ) : probe e n q y ≤ u := by
    unfold probe
    split
    · next h =>
      split
      · next hq =>
        by_contra! hn
        have he : n < y (e,⟨q,h⟩) := by
          apply Finset.card_lt_card
          constructor
          · intro v hv
            obtain ⟨ha,hv⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨ha,(hbells e ω v ha).1,(hv.trans hn).le⟩
          · intro hh
            exact lt_irrefl u (Finset.mem_filter.mp
              (hh (Finset.mem_filter.mpr ⟨hu,h0,hn.le⟩))).2
        exact he.not_ge hq
      · exact h0.le
    · exact h0.le
  apply le_antisymm (ciSup_le hl)
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨q,hq,hqu⟩ := exists_rat_btwn (show max 0 r < u from max_lt h0 hr)
  have hq' : (q:ℝ) ∈ Ioc (0:ℝ) β := ⟨(le_max_left _ _).trans_lt hq,hqu.le.trans h1⟩
  have hc : y (e,⟨q,hq'⟩) ≤ n := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨ha,_,hv⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨ha,hv.trans_lt hqu⟩
  have he : probe e n q y = q := by simp [probe,hq',hc]
  apply le_trans ((le_max_right 0 r).trans hq.le)
  rw [← he]
  exact le_ciSup (show BddAbove (range (fun q => probe e n q y)) from
    ⟨u,forall_mem_range.mpr hl⟩) q

def tip (e : E d) : X d := fun j => e.1 j + (if j = e.2 then 1 else 0)
def touches (e : E d) (x : X d) := x = e.1 ∨ x = tip e
def jump (s : E d → Finset ℝ) (p q : ℝ × X d) :=
  p.1 < q.1 ∧ (∀ e, touches e p.2 → ∀ u ∈ s e, p.1 < u → u < q.1 → False) ∧
    ∃ e, q.1 ∈ s e ∧ ((p.2 = e.1 ∧ q.2 = tip e) ∨ (p.2 = tip e ∧ q.2 = e.1))
def graph (β : ℝ) (s : E d → Finset ℝ) (x z : X d) :=
  ∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (jump s) (0,x) (a,z) ∧
     ∀ e, touches e z → ∀ u ∈ s e, u ≤ β → u ≤ a

abbrev Idx (d : ℕ) := Option (E d × ℕ)
abbrev Node (d : ℕ) := Idx d × X d

def tm (i : Idx d) (y : Y d β) : ℝ :=
  match i with
  | none => 0
  | some en => stamp en.1 en.2 y

def live (hb : 0 < β) (y : Y d β) (e : E d) (n : ℕ) : Prop :=
  n < y (e,⟨β,hb,le_rfl⟩)

def advance (hb : 0 < β) (y : Y d β) (p q : Node d) :=
  tm p.1 y < tm q.1 y ∧
    (∀ e, touches e p.2 → ∀ n, live hb y e n → tm p.1 y < stamp e n y → stamp e n y < tm q.1 y → False) ∧
    ∃ e, (∃ n, live hb y e n ∧ stamp e n y = tm q.1 y) ∧
      ((p.2 = e.1 ∧ q.2 = tip e) ∨ (p.2 = tip e ∧ q.2 = e.1))

def flow (hb : 0 < β) (y : Y d β) (u v : X d) :=
  ∃ i : Idx d, tm i y ≤ β ∧ Relation.ReflTransGen (advance hb y) (none,u) (i,v) ∧
    ∀ e, touches e v → ∀ n, live hb y e n → stamp e n y ≤ β → stamp e n y ≤ tm i y

def path {α : Type} (r : α → α → Prop) (x : α) : ℕ → α → Prop
  | 0, z => x = z
  | n+1, z => ∃ w, path r x n w ∧ r w z

def ev (d : ℕ) (hb : 0 < β) : Set (Y d β) :=
  {y | ∀ k : ℕ, 0 < k → ¬path (flow hb y) 0 k 0}

theorem mEx {α γ : Type} [MeasurableSpace α] [Countable γ] {f : α → γ → Prop}
    (h : ∀ i, MeasurableSet {a | f a i}) : MeasurableSet {a | ∃ i, f a i} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem mAll {α γ : Type} [MeasurableSpace α] [Countable γ] {f : α → γ → Prop}
    (h : ∀ i, MeasurableSet {a | f a i}) : MeasurableSet {a | ∀ i, f a i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem mFix {α : Type} [MeasurableSpace α] (p : Prop) : MeasurableSet { _a : α | p } := by
  by_cases h : p <;> simp [h]

theorem mAnd {α : Type} [MeasurableSpace α] {f g : α → Prop}
    (hf : MeasurableSet {a | f a}) (hg : MeasurableSet {a | g a}) :
    MeasurableSet {a | f a ∧ g a} := hf.inter hg

theorem mTm (i : Idx d) : Measurable (tm (β := β) i) := by
  rcases i with _|⟨e,n⟩
  · exact measurable_const
  · exact stamp_meas e n

theorem mLive (hb : 0 < β) (e : E d) (n : ℕ) :
    MeasurableSet {y : Y d β | live hb y e n} :=
  measurableSet_lt measurable_const (measurable_pi_apply _)

theorem mAdvance (hb : 0 < β) (p q : Node d) :
    MeasurableSet {y : Y d β | advance hb y p q} := by
  unfold advance
  refine mAnd (measurableSet_lt (mTm _) (mTm _)) (mAnd ?_ ?_)
  · refine mAll fun e => (mFix (α := Y d β) _).imp (mAll fun n => (mLive hb e n).imp ?_)
    exact (measurableSet_lt (mTm _) (stamp_meas e n)).imp
      ((measurableSet_lt (stamp_meas e n) (mTm _)).imp (mFix (α := Y d β) False))
  · refine mEx fun e => mAnd (mEx fun n => ?_) (mFix _)
    exact mAnd (mLive hb e n) (measurableSet_eq_fun (stamp_meas e n) (mTm _))

theorem mPath {α γ : Type} [MeasurableSpace α] [Countable γ] (r : α → γ → γ → Prop)
    (h : ∀ p q, MeasurableSet {a | r a p q}) (x : γ) (n : ℕ) (z : γ) :
    MeasurableSet {a | path (r a) x n z} := by
  induction n generalizing z with
  | zero => exact mFix (α := α) (x = z)
  | succ n ih =>
    simp only [path]
    exact mEx fun w => mAnd (ih w) (h w z)

theorem mRTC {α γ : Type} [MeasurableSpace α] [Countable γ] (r : α → γ → γ → Prop)
    (h : ∀ p q, MeasurableSet {a | r a p q}) (x z : γ) :
    MeasurableSet {a | Relation.ReflTransGen (r a) x z} := by
  have he : {a | Relation.ReflTransGen (r a) x z} = {a | ∃ n, path (r a) x n z} := by
    ext a
    change Relation.ReflTransGen (r a) x z ↔ ∃ n, path (r a) x n z
    constructor
    · intro hh
      induction hh with
      | refl => exact ⟨0,rfl⟩
      | tail _ hs ih =>
        obtain ⟨n,hn⟩ := ih
        exact ⟨n+1,_,hn,hs⟩
    · rintro ⟨n,hn⟩
      induction n generalizing z with
      | zero => rw [path] at hn; rw [hn]
      | succ n ih =>
        obtain ⟨p,hp,hq⟩ := hn
        exact (ih p hp).tail hq
  rw [he]
  exact mEx fun n => mPath r h x n z

theorem mFlow (hb : 0 < β) (u v : X d) :
    MeasurableSet {y : Y d β | flow hb y u v} := by
  unfold flow
  refine mEx fun i => mAnd (measurableSet_le (mTm i) measurable_const)
    (mAnd (mRTC (advance hb) (mAdvance hb) _ _) ?_)
  refine mAll fun e => (mFix (α := Y d β) _).imp (mAll fun n => (mLive hb e n).imp ?_)
  exact (measurableSet_le (stamp_meas e n) measurable_const).imp
    (measurableSet_le (stamp_meas e n) (mTm i))

theorem mEv (d : ℕ) (hb : 0 < β) : MeasurableSet (ev d hb) := by
  unfold ev
  exact mAll fun k => (mFix (α := Y d β) _).imp (mPath (flow hb) (mFlow hb) (0 : X d) k 0).compl

def realizes (hb : 0 < β) (y : Y d β) (s : E d → Finset ℝ) (x : X d) :=
  ∀ (e : E d) (r : ℝ), r ∈ s (tr x e) ↔ ∃ n, live hb y e n ∧ stamp e n y = r

theorem identify (hb : 0 < β) {Ω : Type} (bells : E d → Ω → Finset ℝ)
    (hbells : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) (ω : Ω) (x : X d) :
    realizes hb (sh x (clocks bells ω)) (fun e => bells e ω) x := by
  let g := fun e => bells (tr x e)
  have hg : ∀ e ω, ∀ u ∈ g e ω, 0 < u ∧ u ≤ β := fun e => hbells (tr x e)
  intro e r
  have hl (n : ℕ) : live hb (sh x (clocks bells ω)) e n ↔ n < (g e ω).card := by
    change n < ((g e ω).filter (fun u => 0 < u ∧ u ≤ β)).card ↔ _
    rw [Finset.filter_true_of_mem (hg e ω)]
  constructor
  · intro hu
    exact ⟨rank (g e ω) r, (hl _).mpr (rank_lt hu),stamp_eq g hg ω e r hu⟩
  · rintro ⟨n,hn,hr⟩
    obtain ⟨u,hu,hrk⟩ := rank_hits (g e ω) n ((hl n).mp hn)
    have hu' := stamp_eq g hg ω e u hu
    rw [hrk] at hu'
    rw [← hr]
    exact hu'.symm ▸ hu

theorem tr_all (x : X d) : Function.Surjective (tr x) := by
  rintro ⟨v,i⟩
  refine ⟨(v-x,i), ?_⟩
  simp [tr]

theorem tr_tip (x : X d) (e : E d) : tip (tr x e) = x + tip e := by
  ext j
  by_cases h : j = e.2 <;> simp [tip,tr,add_assoc,h]

theorem tr_touch (x u : X d) (e : E d) : touches (tr x e) (x+u) ↔ touches e u := by
  unfold touches
  rw [tr_tip]
  simp [tr]

def loc (x : X d) (y : Y d β) (p : Node d) : ℝ × X d := (tm p.1 y,x + p.2)

theorem jumps {hb : 0 < β} {y : Y d β} {s : E d → Finset ℝ} {x : X d}
    (h : realizes hb y s x) (p q : Node d) :
    advance hb y p q ↔ jump s (loc x y p) (loc x y q) := by
  unfold advance jump
  simp only [loc]
  apply and_congr_right
  intro _
  apply and_congr
  · constructor
    · intro ha e he r hr
      obtain ⟨f,rfl⟩ := tr_all x e
      obtain ⟨n,hn,rfl⟩ := (h f r).mp hr
      exact ha f ((tr_touch x _ f).mp he) n hn
    · intro ha e he n hn
      exact ha (tr x e) ((tr_touch x _ e).mpr he) _
        ((h e _).mpr ⟨n,hn,rfl⟩)
  · have hm (e : E d) : ((x+p.2 = (tr x e).1 ∧ x+q.2 = tip (tr x e)) ∨
        (x+p.2 = tip (tr x e) ∧ x+q.2 = (tr x e).1)) ↔
        ((p.2 = e.1 ∧ q.2 = tip e) ∨ (p.2 = tip e ∧ q.2 = e.1)) := by
      rw [tr_tip]
      simp [tr]
    constructor
    · rintro ⟨e,he,hh⟩
      exact ⟨tr x e,(h e _).mpr he,(hm e).mpr hh⟩
    · rintro ⟨e,he,hh⟩
      obtain ⟨f,rfl⟩ := tr_all x e
      exact ⟨f,(h f _).mp he,(hm f).mp hh⟩

theorem lift_path {hb : 0 < β} {y : Y d β} {s : E d → Finset ℝ} {x : X d}
    (h : realizes hb y s x) {p q : Node d} (ha : Relation.ReflTransGen (advance hb y) p q) :
    Relation.ReflTransGen (jump s) (loc x y p) (loc x y q) := by
  induction ha with
  | refl => exact .refl
  | tail _ hh ih => exact ih.tail ((jumps h _ _).mp hh)

theorem down_path {hb : 0 < β} {y : Y d β} {s : E d → Finset ℝ} {x : X d}
    (h : realizes hb y s x) (u : X d) {q : ℝ × X d}
    (ha : Relation.ReflTransGen (jump s) (0,x+u) q) :
    ∃ p : Node d, loc x y p = q ∧ Relation.ReflTransGen (advance hb y) (none,u) p := by
  induction ha with
  | refl => exact ⟨(none,u),rfl,.refl⟩
  | @tail r q _ hh ih =>
    obtain ⟨p,hp,ha⟩ := ih
    obtain ⟨e,he,_⟩ := hh.2.2
    obtain ⟨f,rfl⟩ := tr_all x e
    obtain ⟨n,_,hn⟩ := (h f q.1).mp he
    let v : Node d := (some (f,n),q.2-x)
    have hv : loc x y v = q := by
      simp [v,loc,tm,hn]
    refine ⟨v,hv,ha.tail ((jumps h p v).mpr ?_)⟩
    rw [hp,hv]
    exact hh

theorem flow_iff {hb : 0 < β} {y : Y d β} {s : E d → Finset ℝ} {x : X d}
    (h : realizes hb y s x) (u v : X d) :
    flow hb y u v ↔ graph β s (x+u) (x+v) := by
  constructor
  · rintro ⟨i,ht,hp,he⟩
    refine ⟨tm i y,ht,lift_path h hp,?_⟩
    intro e htouch r hr
    obtain ⟨f,rfl⟩ := tr_all x e
    obtain ⟨n,hn,rfl⟩ := (h f r).mp hr
    exact he f ((tr_touch x v f).mp htouch) n hn
  · rintro ⟨r,hr,hp,he⟩
    obtain ⟨⟨i,z⟩,hl,ha⟩ := down_path h u hp
    change (tm i y, x+z) = (r,x+v) at hl
    obtain ⟨hi,hz⟩ := Prod.mk.inj hl
    have hz' := add_left_cancel hz
    subst z
    subst r
    refine ⟨i,hr,ha,?_⟩
    intro e htouch n hn
    exact he (tr x e) ((tr_touch x v e).mpr htouch) _ ((h e _).mpr ⟨n,hn,rfl⟩)

theorem path_iff {hb : 0 < β} {y : Y d β} {s : E d → Finset ℝ} {x : X d}
    (h : realizes hb y s x) (π : X d → X d) (hπ : ∀ i j, π i = j ↔ graph β s i j)
    (n : ℕ) (v : X d) :
    path (flow hb y) 0 n v ↔ π^[n] x = x + v := by
  induction n generalizing v with
  | zero =>
    simp only [path, Function.iterate_zero_apply]
    constructor
    · rintro rfl; simp
    · intro hv
      exact add_left_cancel ((add_zero x).trans hv)
  | succ n ih =>
    rw [path,Function.iterate_succ_apply']
    constructor
    · rintro ⟨w,hw,hv⟩
      rw [(ih w).mp hw]
      exact (hπ _ _).mpr ((flow_iff h w v).mp hv)
    · intro hv
      let w := π^[n] x - x
      have hw : x+w = π^[n] x := by simp [w]
      refine ⟨w,(ih w).mpr hw.symm,(flow_iff h w v).mpr ((hπ _ _).mp ?_)⟩
      rw [hw]
      exact hv

theorem free_iff {hb : 0 < β} {y : Y d β} {s : E d → Finset ℝ} {x : X d}
    (h : realizes hb y s x) (π : X d → X d) (hπ : ∀ i j, π i = j ↔ graph β s i j) :
    (∀ k : ℕ, 0 < k → π^[k] x ≠ x) ↔ y ∈ ev d hb := by
  change _ ↔ ∀ k : ℕ, 0 < k → ¬path (flow hb y) 0 k 0
  simp only [path_iff h π hπ, add_zero, ne_eq]

end
end Orbit172.Events

namespace Orbit172.Law
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
variable {d : ℕ} {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {I : Type} [Fintype I]

def count (bells : E d → Ω → Finset ℝ) (e : E d) (s t : ℝ) (ω : Ω) : ℕ :=
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card

def prob (β : ℝ) (μ : Measure Ω) (bells : E d → Ω → Finset ℝ) : Prop :=
  ∀ (n : ℕ) (edge : Fin n → E d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count bells (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))

def atom (s t : ℝ) (b a : ℕ) : ℝ :=
  if b ≤ a then Real.exp (-(t-s)) * (t-s)^(a-b) / (Nat.factorial (a-b) : ℝ) else 0

def ev (bells : E d → Ω → Finset ℝ) (e : I → E d) (s t : I → ℝ) (b a : I → ℕ) : Set Ω :=
  {ω | ∀ i, count bells (e i) (s i) (t i) ω + b i = a i}

theorem joint (μ : Measure Ω) (bells : E d → Ω → Finset ℝ) (hp : prob β μ bells)
    (e : I → E d) (s t : I → ℝ) (b a : I → ℕ)
    (ht : ∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ β)
    (hd : ∀ i j, i ≠ j → e i = e j → t i ≤ s j ∨ t j ≤ s i) :
    μ.real (ev bells e s t b a) = ∏ i, atom (s i) (t i) (b i) (a i) := by
  by_cases h : ∀ i, b i ≤ a i
  · let p := (Fintype.equivFin I).symm
    have he : ev bells e s t b a =
        {ω | ∀ i, count bells (e (p i)) (s (p i)) (t (p i)) ω = a (p i) - b (p i)} := by
      ext ω
      constructor
      · intro hw i
        rw [← hw (p i), Nat.add_sub_cancel]
      · intro hw i
        obtain ⟨j,rfl⟩ := p.surjective i
        rw [hw j, Nat.sub_add_cancel (h _)]
    rw [he, ← Equiv.prod_comp p]
    have h1 := hp _ (fun i => e (p i)) (fun i => s (p i)) (fun i => t (p i))
      (fun i => a (p i) - b (p i)) (fun i => ht _)
      (fun i j hij => hd (p i) (p j) (p.injective.ne hij))
    simpa only [measureReal_def, atom, ite_eq_left (h _)] using h1
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have he : ev bells e s t b a = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro ω hw
      have := hw i
      omega
    rw [he, measureReal_empty]
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by unfold atom; rw [ite_eq_right (not_le.mpr hi)])).symm

omit [MeasurableSpace Ω] in
theorem splitCount (bells : E d → Ω → Finset ℝ) (e : E d) (ω : Ω)
    (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    count bells e s t ω + count bells e 0 s ω = count bells e 0 t ω := by
  unfold count
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu,hu',hu''⟩ | ⟨hu,hu',hu''⟩)
      · exact ⟨hu,hs.trans_lt hu',hu''⟩
      · exact ⟨hu,hu',hu''.trans ht⟩
    · rintro ⟨hu,hu',hu''⟩
      rcases lt_or_ge s u with h|h
      · exact Or.inl ⟨hu,h,hu''⟩
      · exact Or.inr ⟨hu,hu',h⟩
  · exact Finset.disjoint_left.mpr fun u h1 h2 =>
      (not_lt_of_ge (Finset.mem_filter.mp h2).2.2) (Finset.mem_filter.mp h1).2.1

def grid (e : I → E d) (t : I → ℝ) (a : I → ℕ) (s : I → ℝ) (b : I → ℕ) : Prop :=
  ∀ i, 0 ≤ s i ∧ s i < t i ∧
    (∀ j, e j = e i → t j < t i → t j ≤ s i) ∧
    ((s i = 0 ∧ b i = 0) ∨ ∃ j, e j = e i ∧ t j = s i ∧ a j = b i)

theorem gridExists (e : I → E d) (t : I → ℝ) (a : I → ℕ) (ht : ∀ i, 0 < t i) :
    ∃ s b, grid e t a s b := by
  have aux (i : I) : ∃ r : ℝ, ∃ k : ℕ, 0 ≤ r ∧ r < t i ∧
      (∀ j, e j = e i → t j < t i → t j ≤ r) ∧
      ((r = 0 ∧ k = 0) ∨ ∃ j, e j = e i ∧ t j = r ∧ a j = k) := by
    let S := Finset.univ.filter (fun j => e j = e i ∧ t j < t i)
    by_cases h : S.Nonempty
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S t h
      obtain ⟨he,hl⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨t j,a j,(ht j).le,hl,fun k hk hk' => hmax k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hk'⟩),Or.inr ⟨j,he,rfl,rfl⟩⟩
    · exact ⟨0,0,le_rfl,ht i,fun j hj hj' => False.elim
        (h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hj'⟩⟩),Or.inl ⟨rfl,rfl⟩⟩
  choose s b hs using aux
  exact ⟨s,b,hs⟩

def record (bells : E d → Ω → Finset ℝ) (e : I → E d) (t : I → ℝ) (a : I → ℕ) : Set Ω :=
  {ω | ∀ i, count bells (e i) 0 (t i) ω = a i}

omit [MeasurableSpace Ω] in
theorem splitEvent (bells : E d → Ω → Finset ℝ) (e : I → E d) (t : I → ℝ) (a : I → ℕ)
    (s : I → ℝ) (b : I → ℕ) (hs : grid e t a s b) (f : E d → E d) :
    record bells (f ∘ e) t a = ev bells (f ∘ e) s t b a := by
  ext ω
  have hstep (i : I) (hprev : ∀ j, t j < t i → count bells (f (e j)) 0 (t j) ω = a j) :
      count bells (f (e i)) (s i) (t i) ω + b i = count bells (f (e i)) 0 (t i) ω := by
    have hp : count bells (f (e i)) 0 (s i) ω = b i := by
      rcases (hs i).2.2.2 with ⟨h0,h1⟩ | ⟨j,he,ht,ha⟩
      · rw [h0,h1]
        simp [count, Finset.filter_eq_empty_iff]
      · rw [← he, ← ht, ← ha]
        exact hprev j (ht.trans_lt (hs i).2.1)
    rw [← hp]
    exact splitCount _ _ _ _ _ (hs i).1 (hs i).2.1.le
  constructor
  · intro h i
    exact (hstep i (fun j _ => h j)).trans (h i)
  · intro h i
    by_contra hi
    let S := Finset.univ.filter (fun j => count bells (f (e j)) 0 (t j) ω ≠ a j)
    have hne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S t hne
    have hp : ∀ k, t k < t j → count bells (f (e k)) 0 (t k) ω = a k := by
      intro k hk
      by_contra hbad
      exact (not_le.mpr hk) (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩))
    exact (Finset.mem_filter.mp hj).2 ((hstep j hp).symm.trans (h j))

omit [Fintype I] in
theorem separate (e : I → E d) (t : I → ℝ) (a : I → ℕ)
    (s : I → ℝ) (b : I → ℕ) (hs : grid e t a s b)
    (hinj : ∀ i j, e i = e j → t i = t j → i = j) :
    ∀ i j, i ≠ j → e i = e j → t i ≤ s j ∨ t j ≤ s i := by
  intro i j hij he
  rcases lt_trichotomy (t i) (t j) with hl|hl|hl
  · exact Or.inl ((hs j).2.2.1 i he hl)
  · exact False.elim (hij (hinj i j he hl))
  · exact Or.inr ((hs i).2.2.1 j he.symm hl)

theorem trInj (x : X d) : Function.Injective (tr x) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have h2 : k = l := congrArg Prod.snd h
  exact Prod.ext (add_left_cancel (congrArg Prod.fst h : x+i = x+j)) h2

theorem far (e : I → E d) : ∃ L : ℕ, ∀ x : X d, x ∉ B d L → ∀ i j, e i ≠ tr x (e j) := by
  let D := fun p : I × I × Fin d => ((e p.1).1 p.2.2 - (e p.2.1).1 p.2.2).natAbs
  let L := Finset.univ.sup D
  refine ⟨L, ?_⟩
  intro x hx i j h
  apply hx
  rw [B, Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have h1 : ((e i).1 k - (e j).1 k).natAbs ≤ L :=
    Finset.le_sup (f := D) (Finset.mem_univ (i,j,k))
  have h2 : (e i).1 k = x k + (e j).1 k := congrFun (congrArg Prod.fst h) k
  omega

theorem doubleEvent (μ : Measure Ω) (bells : E d → Ω → Finset ℝ) (hp : prob β μ bells)
    (e : I → E d) (s t : I → ℝ) (b a : I → ℕ)
    (ht : ∀ i, 0 ≤ s i ∧ s i < t i ∧ t i ≤ β)
    (hd : ∀ i j, i ≠ j → e i = e j → t i ≤ s j ∨ t j ≤ s i)
    (x : X d) (hx : ∀ i j, e i ≠ tr x (e j)) :
    μ.real (ev bells e s t b a ∩ ev bells (tr x ∘ e) s t b a) =
      (∏ i, atom (s i) (t i) (b i) (a i)) * (∏ i, atom (s i) (t i) (b i) (a i)) := by
  let p : I ⊕ I → I := Sum.elim id id
  let r : I ⊕ I → E d := Sum.elim e (tr x ∘ e)
  have he : ev bells e s t b a ∩ ev bells (tr x ∘ e) s t b a =
      ev bells r (s ∘ p) (t ∘ p) (b ∘ p) (a ∘ p) := by
    ext ω
    constructor
    · rintro ⟨h1,h2⟩ (i|i)
      · exact h1 i
      · exact h2 i
    · intro h
      exact ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  have hd' : ∀ i j, i ≠ j → r i = r j → (t ∘ p) i ≤ (s ∘ p) j ∨ (t ∘ p) j ≤ (s ∘ p) i := by
    rintro (i|i) (j|j) hij hr
    · exact hd i j (fun h => hij (congrArg Sum.inl h)) hr
    · exact False.elim (hx i j hr)
    · exact False.elim (hx j i hr.symm)
    · exact hd i j (fun h => hij (congrArg Sum.inr h)) (trInj x hr)
  rw [he, joint μ bells hp r (s ∘ p) (t ∘ p) (b ∘ p) (a ∘ p) (fun i => ht (p i)) hd', Fintype.prod_sum_type]
  rfl

theorem recordLaws (μ : Measure Ω) (bells : E d → Ω → Finset ℝ) (hp : prob β μ bells)
    (e : I → E d) (t : I → ℝ) (a : I → ℕ) (ht : ∀ i, t i ∈ Ioc 0 β)
    (hinj : ∀ i j, e i = e j → t i = t j → i = j) :
    (∀ x : X d, μ.real (record bells (tr x ∘ e) t a) = μ.real (record bells e t a)) ∧
    (∃ L : ℕ, ∀ x : X d, x ∉ B d L →
      μ.real (record bells e t a ∩ record bells (tr x ∘ e) t a) =
      μ.real (record bells e t a) * μ.real (record bells e t a)) := by
  obtain ⟨s,b,hs⟩ := gridExists e t a (fun i => (ht i).1)
  have h1 (i : I) : 0 ≤ s i ∧ s i < t i ∧ t i ≤ β :=
    ⟨(hs i).1, (hs i).2.1, (ht i).2⟩
  have hd := separate e t a s b hs hinj
  have he : record bells e t a = ev bells e s t b a := splitEvent bells e t a s b hs id
  have he' := splitEvent bells e t a s b hs
  constructor
  · intro x
    rw [he, he' (tr x), joint μ bells hp e _ _ _ _ h1 hd]
    exact joint μ bells hp _ _ _ _ _ h1 (fun i j hij hr => hd i j hij (trInj x hr))
  · obtain ⟨L,hL⟩ := far e
    refine ⟨L,?_⟩
    intro x hx
    rw [he, he' (tr x), joint μ bells hp e _ _ _ _ h1 hd]
    exact doubleEvent μ bells hp e s t b a h1 hd x (hL x hx)

theorem shMeas (x : X d) : Measurable (sh (β := β) x) :=
  Measurable.of_eval fun i => measurable_pi_apply (tr x i.1,i.2)

theorem cylMeas (F : Finset (J d β)) (a : Y d β) : MeasurableSet (cyl F a) := by
  have h : cyl F a = ⋂ i ∈ F, {y : Y d β | y i = a i} := by
    ext y
    simp [cyl]
  rw [h]
  exact F.measurableSet_biInter fun i _ =>
    (measurable_pi_apply (X := fun _ : J d β => ℕ) i) (measurableSet_singleton (a i))

theorem cylLaw (μ : Measure Ω) (bells : E d → Ω → Finset ℝ) (hp : prob β μ bells)
    (hc : Measurable (clocks (β := β) bells)) (F : Finset (J d β)) (a : Y d β) :
    let ν := μ.map (clocks (β := β) bells)
    (∀ x : X d, ν.real (sh x ⁻¹' cyl F a) = ν.real (cyl F a)) ∧
    (∃ L : ℕ, ∀ x : X d, x ∉ B d L →
      ν.real (cyl F a ∩ sh x ⁻¹' cyl F a) = ν.real (cyl F a) * ν.real (cyl F a)) := by
  let e := fun i : ↥F => i.val.1
  let t := fun i : ↥F => (i.val.2 : ℝ)
  let k := fun i : ↥F => a i.val
  have hi (i j : ↥F) (he : e i = e j) (ht : t i = t j) : i = j :=
    Subtype.ext (Prod.ext he (Subtype.ext ht))
  have h1 : clocks bells ⁻¹' cyl F a = record bells e t k := by
    ext ω
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i,hi⟩⟩
  have h2 (x : X d) : clocks bells ⁻¹' (sh x ⁻¹' cyl F a) =
      record bells (tr x ∘ e) t k := by
    ext ω
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i,hi⟩⟩
  obtain ⟨hs,L,hL⟩ := recordLaws μ bells hp e t k (fun i => i.val.2.property) hi
  have ha := cylMeas F a
  dsimp only
  constructor
  · intro x
    rw [map_measureReal_apply hc (ha.preimage (shMeas x)), map_measureReal_apply hc ha, h1, h2]
    exact hs x
  · refine ⟨L,?_⟩
    intro x hx
    rw [map_measureReal_apply hc (ha.inter (ha.preimage (shMeas x))),
      map_measureReal_apply hc ha, Set.preimage_inter, h1, h2]
    exact hL x hx

end

theorem law {d : ℕ} {β : ℝ} (_hb : 0 < β) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bells : E d → Ω → Finset ℝ)
    (_hbells : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hm : ∀ e s t, Measurable (count bells e s t)) (hprob : prob β μ bells)
    (hpi : IsPiSystem (cylinders d β))
    (hgen : (inferInstance : MeasurableSpace (Y d β)) =
      MeasurableSpace.generateFrom (cylinders d β)) :
    inv (μ.map (clocks (β := β) bells)) ∧ indep (μ.map (clocks (β := β) bells)) := by
  have hc : Measurable (clocks (β := β) bells) :=
    Measurable.of_eval fun i => hm i.1 0 i.2
  let ν := μ.map (clocks (β := β) bells)
  have hu : Set.univ ∈ cylinders d β := by
    refine ⟨∅,fun _ => 0,?_⟩
    ext y
    simp [cyl]
  constructor
  · intro x
    refine ⟨shMeas x, ?_⟩
    apply Measure.ext_of_generateFrom_of_iUnion (cylinders d β) (fun _ => univ)
      hgen hpi (Set.eq_univ_of_forall (fun y => Set.mem_iUnion.mpr ⟨0,Set.mem_univ y⟩))
      (fun _ => hu) (fun _ => measure_ne_top _ _)
    rintro _ ⟨F,a,rfl⟩
    rw [Measure.map_apply (shMeas x) (cylMeas F a)]
    exact (measureReal_eq_measureReal_iff (μ := ν) (ν := ν) (measure_ne_top _ _)
      (measure_ne_top _ _)).mp ((cylLaw μ bells hprob hc F a).1 x)
  · rintro _ ⟨F,a,rfl⟩
    exact (cylLaw μ bells hprob hc F a).2

end Orbit172.Law

namespace Orbit172.Maximal
open MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section

variable {d : ℕ} {β : ℝ}

theorem memB (x : X d) (R : ℕ) :
    x ∈ B d R ↔ ∀ i, -(R:ℤ) ≤ x i ∧ x i ≤ (R:ℤ) := by
  simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]

theorem cardB (d R : ℕ) : (B d R).card = (2*R+1)^d := by
  have h : ((R:ℤ) + 1 + (R:ℤ)).toNat = 2*R+1 := by omega
  simp [B, Fintype.card_piFinset, Int.card_Icc, h]

theorem card_pos (d R : ℕ) : (0:ℝ) < (B d R).card := by
  rw [cardB]
  positivity

theorem twice (d R : ℕ) :
    ((B d (2*R)).card : ℝ) ≤ (2:ℝ)^d * (B d R).card := by
  rw [cardB, cardB]
  exact_mod_cast (show (2*(2*R)+1)^d ≤ 2^d * (2*R+1)^d by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) d)

def cube (x : X d) (r : ℕ) := (B d r).image (fun a => x + a)

theorem card_cube (x : X d) (r : ℕ) : (cube x r).card = (B d r).card :=
  Finset.card_image_of_injective _ fun _ _ h => add_left_cancel h

theorem mem_cube (x w : X d) (r : ℕ) :
    w ∈ cube x r ↔ ∀ i, -(r:ℤ) ≤ w i - x i ∧ w i - x i ≤ (r:ℤ) := by
  rw [cube, Finset.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩ i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (memB u r).mp hu i
  · intro h
    exact ⟨w-x, (memB _ _).mpr h, add_sub_cancel _ _⟩

theorem self_cube (x : X d) (r : ℕ) : x ∈ cube x r := by
  rw [mem_cube]
  intro i
  omega

theorem separate (x w z : X d) (r s : ℕ) (hs : s ≤ r) (hw : w ∉ cube x (2*r))
    (hz : z ∈ cube w s) : z ∉ cube x r := by
  intro h
  apply hw
  rw [mem_cube]
  intro i
  have h1 := (mem_cube _ _ _).mp hz i
  have h2 := (mem_cube _ _ _).mp h i
  omega

theorem cube_sub (N : ℕ) (x : X d) (hx : x ∈ B d N) (r : ℕ) (hr : r ≤ N) :
    cube x r ⊆ B d (2*N) := by
  intro z hz
  rw [memB]
  intro i
  have h1 := (mem_cube _ _ _).mp hz i
  have h2 := (memB _ _).mp hx i
  omega

theorem greedy (t : ℝ) (ht : 0 < t) (r : X d → ℕ) (S H : Finset (X d))
    (h : ∀ x ∈ S, t * (B d (r x)).card ≤ ((H ∩ cube x (r x)).card : ℝ)) :
    t * S.card ≤ (2:ℝ)^d * H.card := by
  induction S using Finset.strongInductionOn generalizing H with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S r hne
    let U := cube x (2*r x)
    let V := cube x (r x)
    have hS : S \ U ⊂ S := by
      refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨x,hx,?_⟩
      exact fun hm => (Finset.mem_sdiff.mp hm).2 (self_cube x _)
    have hrest : t * (S \ U).card ≤ (2:ℝ)^d * (H \ V).card := by
      apply ih _ hS
      intro w hw
      obtain ⟨hwS,hwU⟩ := Finset.mem_sdiff.mp hw
      apply (h w hwS).trans
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzH,hzw⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨hzH, separate x w z _ _ (hmax w hwS) hwU hzw⟩, hzw⟩
    have hsize : ((S ∩ U).card : ℝ) ≤ (2:ℝ)^d * (B d (r x)).card := by
      apply le_trans _ (twice d (r x))
      rw [← card_cube x]
      exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hpiece : t * (S ∩ U).card ≤ (2:ℝ)^d * (H ∩ V).card := by
      apply (mul_le_mul_of_nonneg_left hsize ht.le).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h x hx) (by positivity)
    have hs : ((S \ U).card : ℝ) + (S ∩ U).card = S.card := by
      exact_mod_cast Finset.card_sdiff_add_card_inter S U
    have hh : ((H \ V).card : ℝ) + (H ∩ V).card = H.card := by
      exact_mod_cast Finset.card_sdiff_add_card_inter H V
    rw [← hs, ← hh, mul_add, mul_add]
    exact add_le_add hrest hpiece

def count (A : Set (Y d β)) (N : ℕ) (y : Y d β) : ℝ :=
  ((B d N).filter (fun x => sh x y ∈ A)).card

def bad (A : Set (Y d β)) (t : ℝ) (N : ℕ) :=
  {y | ∃ r, r ≤ N ∧ t < dens A r y}

theorem shift (x w : X d) (y : Y d β) : sh w (sh x y) = sh (x+w) y := by
  funext i
  simp only [sh, tr, add_assoc]

theorem near (A : Set (Y d β)) (N : ℕ) (y : Y d β) (x : X d) (hx : x ∈ B d N)
    (r : ℕ) (hr : r ≤ N) :
    (B d (2*N)).filter (fun v => sh v y ∈ A) ∩ cube x r =
      ((B d r).filter (fun w => sh w (sh x y) ∈ A)).image (fun a => x+a) := by
  rw [Finset.filter_inter, Finset.inter_eq_right.mpr (cube_sub N x hx r hr), cube,
    Finset.filter_image]
  simp only [shift]

theorem local_count (A : Set (Y d β)) (N : ℕ) (t : ℝ) (ht : 0 < t) (y : Y d β) :
    t * count (bad A t N) N y ≤ (2:ℝ)^d * count A (2*N) y := by
  let S := (B d N).filter (fun x => sh x y ∈ bad A t N)
  let H := (B d (2*N)).filter (fun x => sh x y ∈ A)
  have hw (x : X d) (hx : x ∈ S) : ∃ r, r ≤ N ∧ t < dens A r (sh x y) :=
    (Finset.mem_filter.mp hx).2
  choose! r hr hk using hw
  apply greedy t ht r S H
  intro x hx
  have he := near A N y x (Finset.mem_filter.mp hx).1 (r x) (hr x hx)
  change H ∩ cube x (r x) = _ at he
  rw [he, Finset.card_image_of_injective _ (show Function.Injective (fun a : X d => x+a)
    from fun _ _ h => add_left_cancel h)]
  exact ((lt_div_iff₀ (card_pos d (r x))).mp (hk x hx)).le

theorem count_eq (A : Set (Y d β)) (N : ℕ) :
    count A N = fun y => ∑ x ∈ B d N, (sh x ⁻¹' A).indicator (1 : Y d β → ℝ) y := by
  funext y
  simp only [count, Set.indicator, Set.mem_preimage, Pi.one_apply, Finset.sum_boole]

theorem measurable_dens (ν : Measure (Y d β)) (hinv : inv ν)
    (A : Set (Y d β)) (hA : MeasurableSet A) (N : ℕ) : Measurable (dens A N) := by
  change Measurable (fun y => count A N y / ((B d N).card : ℝ))
  rw [count_eq]
  apply Measurable.div_const
  exact Finset.measurable_fun_sum _ fun x _ =>
    measurable_const.indicator (hA.preimage (hinv x).measurable)

theorem measurable_bad (ν : Measure (Y d β)) (hinv : inv ν)
    (A : Set (Y d β)) (hA : MeasurableSet A) (t : ℝ) (N : ℕ) :
    MeasurableSet (bad A t N) := by
  rw [bad, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro r
  by_cases h : r ≤ N
  · simp only [h, true_and]
    exact measurableSet_lt measurable_const (measurable_dens ν hinv A hA r)
  · simp [h]

theorem mean (ν : Measure (Y d β)) [IsProbabilityMeasure ν] (hinv : inv ν)
    (A : Set (Y d β)) (hA : MeasurableSet A) (N : ℕ) :
    Integrable (count A N) ν ∧ (∫ y, count A N y ∂ν) = (B d N).card * ν.real A := by
  have hi (x : X d) (_hx : x ∈ B d N) :
      Integrable ((sh x ⁻¹' A).indicator (1 : Y d β → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator (hA.preimage (hinv x).measurable)
  rw [count_eq]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have he (x : X d) : (∫ y, (sh x ⁻¹' A).indicator (1 : Y d β → ℝ) y ∂ν) = ν.real A := by
    rw [integral_indicator_one (hA.preimage (hinv x).measurable)]
    exact (hinv x).measureReal_preimage hA.nullMeasurableSet
  simp_rw [he, Finset.sum_const, nsmul_eq_mul]

theorem finite_estimate (ν : Measure (Y d β)) [IsProbabilityMeasure ν] (hinv : inv ν)
    (A : Set (Y d β)) (hA : MeasurableSet A) (t : ℝ) (ht : 0 < t) (N : ℕ) :
    t * ν.real (bad A t N) ≤ (4:ℝ)^d * ν.real A := by
  obtain ⟨hi,he⟩ := mean ν hinv (bad A t N) (measurable_bad ν hinv A hA t N) N
  obtain ⟨hi',he'⟩ := mean ν hinv A hA (2*N)
  have h := integral_mono (hi.const_mul t) (hi'.const_mul ((2:ℝ)^d)) (local_count A N t ht)
  rw [integral_const_mul, integral_const_mul, he, he'] at h
  apply le_of_mul_le_mul_left _ (card_pos d N)
  calc
    _ = t * ((B d N).card * ν.real (bad A t N)) := by ring
    _ ≤ _ := h
    _ ≤ (2:ℝ)^d * ((2^d * (B d N).card) * ν.real A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (twice d N) measureReal_nonneg)
        (by positivity)
    _ = _ := by rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]; ring

theorem bound {d : ℕ} {β : ℝ} (ν : Measure (Y d β)) [IsProbabilityMeasure ν]
    (hinv : inv ν) : maximal ν := by
  refine ⟨(4:ℝ)^d, by positivity, ?_⟩
  intro A hA t ht
  have hm : Monotone (bad A t) := by
    intro i j hij y hy
    obtain ⟨r,hr,h⟩ := hy
    exact ⟨r, hr.trans hij, h⟩
  have he : {y | ∃ r, t < dens A r y} = ⋃ N, bad A t N := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨r,h⟩
      exact ⟨r,r,le_rfl,h⟩
    · rintro ⟨N,r,_,h⟩
      exact ⟨r,h⟩
  rw [he]
  have hlim : Tendsto (fun n => ν.real (bad A t n)) atTop (𝓝 (ν.real (⋃ n, bad A t n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop hm)
  exact le_of_tendsto' (hlim.const_mul t) (finite_estimate ν hinv A hA t ht)

end
end Orbit172.Maximal

namespace Orbit172.Erg
open MeasureTheory Filter Topology Set
open scoped Classical ENNReal
noncomputable section
variable {d : ℕ} {β : ℝ}

theorem size (d R : ℕ) : (B d R).card = (2 * R + 1)^d := by
  have hc : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2*R+1 := by omega
  simp [B, Fintype.card_piFinset, Int.card_Icc, hc]

theorem pos (d R : ℕ) : (0:ℝ) < (B d R).card := by
  rw [size]
  positivity

theorem shift (x z : X d) (y : Y d β) : sh (z-x) (sh x y) = sh z y := by
  funext i
  simp [sh, tr, ← add_assoc, add_sub_cancel]

def cost (p : ℝ) (U V : Set (Y d β)) (y : Y d β) : ℝ :=
  (U.indicator 1 y - p) * (V.indicator 1 y - p)

theorem cross (ν : Measure (Y d β)) [IsProbabilityMeasure ν] (p : ℝ)
    (U V : Set (Y d β)) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hpu : ν.real U = p) (hpv : ν.real V = p) :
    Integrable (cost p U V) ν ∧
    (∫ y, cost p U V y ∂ν) = ν.real (U ∩ V) - p*p := by
  have h : cost p U V = fun y => (U ∩ V).indicator (1 : Y d β → ℝ) y -
      p * U.indicator 1 y - p * V.indicator 1 y + p*p := by
    funext y
    by_cases hy : y ∈ U <;> by_cases hy' : y ∈ V <;> simp [cost, indicator, hy, hy'] <;> ring
  have hi (S : Set (Y d β)) (hs : MeasurableSet S) :
      Integrable (S.indicator (1 : Y d β → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hs
  have h1 := hi _ (hu.inter hv)
  have h2 := (hi _ hu).const_mul p
  have h3 := (hi _ hv).const_mul p
  have h4 := integrable_const (μ := ν) (p*p)
  rw [h]
  refine ⟨(((h1.sub' h2).sub' h3).add h4), ?_⟩
  dsimp only
  rw [integral_add ((h1.sub' h2).sub' h3) h4, integral_sub (h1.sub' h2) h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_indicator_one (hu.inter hv),
    integral_indicator_one hu, integral_indicator_one hv, integral_const, probReal_univ, one_smul,
    hpu, hpv]
  ring

theorem count (A : Set (Y d β)) (R : ℕ) (y : Y d β) :
    dens A R y = (∑ x ∈ B d R, (sh x ⁻¹' A).indicator (1 : Y d β → ℝ) y) /
      (B d R).card := by
  simp [dens, indicator, Finset.sum_boole]

theorem sqErr (p : ℝ) (A : Set (Y d β)) (R : ℕ) (y : Y d β) :
    (dens A R y - p)^2 = (∑ x ∈ B d R, ∑ z ∈ B d R,
      cost p (sh x ⁻¹' A) (sh z ⁻¹' A) y) / (B d R).card^2 := by
  have hh : dens A R y - p =
      (∑ x ∈ B d R, ((sh x ⁻¹' A).indicator (1 : Y d β → ℝ) y - p)) / (B d R).card := by
    rw [count, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ (pos d R).ne']
  rw [hh, div_pow, sq, Finset.sum_mul]
  simp only [Finset.mul_sum, cost]

theorem neighbor (x : X d) (R L : ℕ) :
    (∑ z ∈ B d R, if z - x ∈ B d L then (1:ℝ) else 0) ≤ (B d L).card := by
  rw [Finset.sum_boole]
  norm_cast
  apply Finset.card_le_card_of_injOn (fun z => z - x)
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro y _ z _ h
    exact sub_left_inj.mp h

theorem variance (ν : Measure (Y d β)) [IsProbabilityMeasure ν] (hinv : inv ν)
    (A : Set (Y d β)) (hA : MeasurableSet A) (L : ℕ)
    (hi : ∀ x : X d, x ∉ B d L → ν.real (A ∩ (sh x ⁻¹' A)) = ν.real A * ν.real A)
    (R : ℕ) : Integrable (fun y => (dens A R y - ν.real A)^2) ν ∧
    (∫ y, (dens A R y - ν.real A)^2 ∂ν) ≤ ((B d L).card:ℝ) / (B d R).card := by
  let W := fun x z : X d => cost (ν.real A) (sh x ⁻¹' A) (sh z ⁻¹' A)
  have hm (x : X d) := hA.preimage (hinv x).measurable
  have hp (x : X d) := (hinv x).measureReal_preimage hA.nullMeasurableSet
  have hW (x z : X d) := cross ν (ν.real A) _ _ (hm x) (hm z) (hp x) (hp z)
  have hbound (x z : X d) : (∫ y, W x z y ∂ν) ≤ if z-x ∈ B d L then (1:ℝ) else 0 := by
    dsimp only [W]
    rw [(hW x z).2]
    split_ifs with hz
    · exact (sub_le_self _ (mul_self_nonneg _)).trans measureReal_le_one
    · have heq : (sh x ⁻¹' A) ∩ (sh z ⁻¹' A) = sh x ⁻¹' (A ∩ (sh (z-x) ⁻¹' A)) := by
        ext y
        simp only [mem_inter_iff, mem_preimage, shift]
      rw [heq, (hinv x).measureReal_preimage (hA.inter (hm _)).nullMeasurableSet,
        hi _ hz, sub_self]
  have hint (x : X d) : Integrable (fun y => ∑ z ∈ B d R, W x z y) ν :=
    integrable_finsetSum _ fun z _ => (hW x z).1
  simp_rw [sqErr]
  constructor
  · exact (integrable_finsetSum _ (fun x _ => hint x)).div_const _
  rw [integral_div, integral_finsetSum _ (fun x _ => hint x)]
  have hh := pos d R
  have hsum (x : X d) : (∫ y, ∑ z ∈ B d R, W x z y ∂ν) ≤ (B d L).card := by
    rw [integral_finsetSum _ (fun z _ => (hW x z).1)]
    exact (Finset.sum_le_sum fun z _ => hbound x z).trans (neighbor x R L)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hsum x)) (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, sq, mul_div_mul_left _ _ hh.ne']

theorem inverse (d L : ℕ) (hd : 3 ≤ d) :
    Summable (fun R : ℕ => ((B d L).card:ℝ) / (B d R).card) := by
  have hs : Summable (fun n : ℕ => ((n:ℝ)^d)⁻¹) := Real.summable_nat_pow_inv.mpr (by omega)
  have hs' := ((summable_nat_add_iff 1).mpr hs).mul_left ((B d L).card:ℝ)
  apply hs'.of_nonneg_of_le (fun _ => by positivity)
  intro R
  rw [div_eq_mul_inv, size d R, Nat.cast_pow]
  have hc : ((R+1:ℕ):ℝ) ≤ ((2*R+1:ℕ):ℝ) := by exact_mod_cast (show R+1 ≤ 2*R+1 by omega)
  gcongr

theorem cylinder (hd : 3 ≤ d) (ν : Measure (Y d β)) [IsProbabilityMeasure ν]
    (hinv : inv ν) (hind : indep ν) (A : Set (Y d β)) (hc : A ∈ cylinders d β)
    (hA : MeasurableSet A) : converges ν A := by
  obtain ⟨L, hL⟩ := hind A hc
  let f := fun (R : ℕ) (y : Y d β) => (dens A R y - ν.real A)^2
  have hi (R : ℕ) : Integrable (f R) ν := (variance ν hinv A hA L hL R).1
  have hn (R : ℕ) (y : Y d β) : 0 ≤ f R y := sq_nonneg _
  have hInt : Summable (fun R => ∫ y, f R y ∂ν) :=
    (inverse d L hd).of_nonneg_of_le (fun R => integral_nonneg (hn R))
      (fun R => (variance ν hinv A hA L hL R).2)
  have he (R : ℕ) : eLpNorm (f R) 1 ν = ENNReal.ofReal (∫ y, f R y ∂ν) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hi R).1,
      ofReal_integral_eq_lintegral_ofReal (hi R) (ae_of_all _ (hn R))]
    exact lintegral_congr (fun y => Real.eNorm_of_nonneg (hn R y))
  have hs : (∑' R, eLpNorm (f R) 1 ν) ≠ ⊤ := by
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun R => integral_nonneg (hn R)) hInt]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hs] with y hy
  apply tendsto_sub_nhds_zero_iff.mp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hty : Tendsto (fun R => f R y) atTop (𝓝 0) := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using hy.tendsto_atTop_zero
  simpa only [f, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using hty.sqrt

theorem empty (ν : Measure (Y d β)) : converges ν ∅ := by
  exact ae_of_all _ fun _ => by simp [dens]

theorem complement (ν : Measure (Y d β)) [IsProbabilityMeasure ν]
    (A : Set (Y d β)) (hA : MeasurableSet A) (hc : converges ν A) :
    converges ν Aᶜ := by
  filter_upwards [hc] with y hy
  have h (R : ℕ) : dens Aᶜ R y = 1 - dens A R y := by
    rw [count, count]
    simp only [preimage_compl, indicator_compl, Pi.sub_apply, Pi.one_apply,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [sub_div, div_self (pos d R).ne']
  rw [probReal_compl_eq_one_sub hA]
  simp_rw [h]
  exact tendsto_const_nhds.sub hy

theorem combine (U V : Set (Y d β)) (h : Disjoint U V) (R : ℕ) (y : Y d β) :
    dens (U ∪ V) R y = dens U R y + dens V R y := by
  rw [count, count, count]
  have hd (x : X d) : Disjoint (sh x ⁻¹' U) (sh x ⁻¹' V) := h.preimage _
  simp only [preimage_union, indicator_union_of_disjoint (hd _), Finset.sum_add_distrib, add_div]

theorem finiteParts (ν : Measure (Y d β)) [IsProbabilityMeasure ν]
    (f : ℕ → Set (Y d β)) (hd : Pairwise (Function.onFun Disjoint f))
    (hm : ∀ i, MeasurableSet (f i)) (hf : ∀ i, converges ν (f i)) (s : Finset ℕ) :
    converges ν (⋃ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using empty ν
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have hu : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))
    have hdis : Disjoint (f a) (⋃ i ∈ s, f i) := by
      apply disjoint_iUnion_right.mpr
      intro i
      apply disjoint_iUnion_right.mpr
      intro hi
      exact hd (fun h => ha (h.symm ▸ hi))
    filter_upwards [hf a, ih] with y hy hy'
    rw [measureReal_union hdis hu (measure_ne_top ν _) (measure_ne_top ν _)]
    simp_rw [combine _ _ hdis]
    exact hy.add hy'

theorem exhaust (ν : Measure (Y d β)) [IsProbabilityMeasure ν]
    (f : ℕ → Set (Y d β)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ℕ, ν.real (⋃ i, f i) - ν.real (⋃ i ∈ s, f i) < ε := by
  let U (s : Finset ℕ) := ⋃ i ∈ s, f i
  have hmono : Monotone U := by
    intro s t hst y hy
    obtain ⟨i, hi, hy'⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨i, hst hi, hy'⟩
  have ht : Tendsto (fun s => ν.real (U s)) atTop (𝓝 (ν.real (⋃ i, f i))) := by
    rw [iUnion_eq_iUnion_finset f]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν (⋃ s, U s))).comp
      (tendsto_measure_iUnion_atTop hmono)
  obtain ⟨s, hs⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  exact ⟨s, sub_lt_comm.mp hs⟩

theorem approximate (ν : Measure (Y d β)) [IsProbabilityMeasure ν] (hmax : maximal ν)
    (A : Set (Y d β)) (hA : MeasurableSet A)
    (hap : ∀ η : ℝ, 0 < η → ∃ U ⊆ A, MeasurableSet U ∧ converges ν U ∧
      ν.real A - ν.real U < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ y ∂ν, ∀ᶠ R in atTop, dist (dens A R y) (ν.real A) < ε := by
  obtain ⟨C, hC, hb⟩ := hmax
  let t := ε/3
  have ht : 0 < t := by unfold t; positivity
  let bad : Set (Y d β) := {y | ¬ ∀ᶠ R in atTop, dist (dens A R y) (ν.real A) < ε}
  rw [ae_iff]
  change ν bad = 0
  apply (measureReal_eq_zero_iff (measure_ne_top ν bad)).mp
  by_contra hn
  have hp : 0 < ν.real bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨U, hU, hu, hc, hη⟩ := hap (min t (t * ν.real bad / C)) (by positivity)
  obtain ⟨hη₁, hη₂⟩ := lt_min_iff.mp hη
  have hle : ν.real U ≤ ν.real A := measureReal_mono hU (measure_ne_top ν _)
  have hsub : bad ≤ᵐ[ν] {y | ∃ R, t < dens (A \ U) R y} := by
    filter_upwards [hc] with y hy
    intro hybad
    by_contra hno
    have hsmall (R : ℕ) : dens (A \ U) R y ≤ t :=
      le_of_not_gt (fun h => hno ⟨R, h⟩)
    apply hybad
    filter_upwards [Metric.tendsto_nhds.mp hy t ht] with R hR
    have he : dens U R y + dens (A \ U) R y = dens A R y := by
      rw [← combine _ _ disjoint_sdiff_right, union_sdiff_cancel hU]
    have h0 : 0 ≤ dens (A \ U) R y := by unfold dens; positivity
    rw [Real.dist_eq, abs_lt] at hR ⊢
    have heps : t = ε/3 := rfl
    constructor <;> linarith [hsmall R]
  have hreal : ν.real bad ≤ ν.real {y | ∃ R, t < dens (A \ U) R y} :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)
  have hbound := (mul_le_mul_of_nonneg_left hreal ht.le).trans
    (hb (A \ U) (hA.diff hu) t ht)
  rw [measureReal_sdiff hU hu (measure_ne_top ν _)] at hbound
  exact (not_lt_of_ge hbound) ((lt_div_iff₀' hC).mp hη₂)

theorem union (ν : Measure (Y d β)) [IsProbabilityMeasure ν] (hmax : maximal ν)
    (f : ℕ → Set (Y d β)) (hd : Pairwise (Function.onFun Disjoint f))
    (hm : ∀ i, MeasurableSet (f i)) (hf : ∀ i, converges ν (f i)) :
    converges ν (⋃ i, f i) := by
  have hap (η : ℝ) (hη : 0 < η) :
      ∃ U ⊆ ⋃ i, f i, MeasurableSet U ∧ converges ν U ∧
        ν.real (⋃ i, f i) - ν.real U < η := by
    obtain ⟨s, hs⟩ := exhaust ν f η hη
    refine ⟨⋃ i ∈ s, f i, ?_, ?_, finiteParts ν f hd hm hf s, hs⟩
    · exact iUnion₂_subset (fun i _ => subset_iUnion _ i)
    · exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hm i))
  have hpoint (n : ℕ) := approximate ν hmax _ (MeasurableSet.iUnion hm) hap
    (1 / ((n:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hpoint] with y hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hy n).mono (fun _ h => h.trans hn)

theorem ergodic {d : ℕ} {β : ℝ} (hd : 3 ≤ d) (ν : Measure (Y d β)) [IsProbabilityMeasure ν]
    (hinv : inv ν) (hind : indep ν) (hmax : maximal ν) (hpi : IsPiSystem (cylinders d β))
    (hgen : (inferInstance : MeasurableSpace (Y d β)) = MeasurableSpace.generateFrom (cylinders d β))
    (A : Set (Y d β)) (hA : MeasurableSet A) : converges ν A := by
  refine MeasurableSpace.induction_on_inter (C := fun S _ => converges ν S) hgen hpi
    (empty ν) ?_ (complement ν) (union ν hmax) A hA
  intro S hS
  apply cylinder hd ν hinv hind S hS
  change @MeasurableSet (Y d β) (inferInstance : MeasurableSpace (Y d β)) S
  rw [hgen]
  exact MeasurableSpace.measurableSet_generateFrom hS

end
end Orbit172.Erg

namespace Orbit172.Push
open MeasureTheory Filter Topology Set
open scoped Classical

theorem zero_shift {d : ℕ} {β : ℝ} (y : Y d β) : sh 0 y = y := by
  funext i
  simp [sh, tr]

theorem transfer {d : ℕ} {β : ℝ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ys : Ω → Y d β) (hys : Measurable ys) (A : Set (Y d β))
    (hA : MeasurableSet A) (hc : converges (μ.map ys) A) (f : Ω → X d → Prop)
    (hf : ∀ᵐ ω ∂μ, ∀ x : X d, f ω x ↔ sh x (ys ω) ∈ A) :
    μ {ω | Filter.Tendsto (fun R => (((B d R).filter (f ω)).card:ℝ)/(B d R).card)
      Filter.atTop (nhds (μ {ω | f ω 0}).toReal)} = 1 := by
  have h0 : μ {ω | f ω 0} = μ (ys ⁻¹' A) := by
    apply measure_congr
    filter_upwards [hf] with ω hω
    change f ω 0 ↔ ys ω ∈ A
    simpa only [zero_shift] using hω 0
  have he : (μ {ω | f ω 0}).toReal = (μ.map ys).real A := by
    rw [measureReal_def, Measure.map_apply hys hA, h0]
  rw [he]
  refine Eq.trans (measure_congr ?_) (measure_univ (μ := μ))
  filter_upwards [hf, ae_of_ae_map hys.aemeasurable hc] with ω hω hlim
  refine iff_of_true ?_ (Set.mem_univ ω)
  apply hlim.congr'
  refine Eventually.of_forall fun R => ?_
  dsimp only [dens]
  rw [Finset.filter_congr (s := B d R) (fun x _ => hω x)]

end Orbit172.Push

theorem Conjectures.EdgePublic.TothErgodicOrbitDensity : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β →
let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let B := fun R : ℕ => Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R:ℤ)) (R:ℤ))
μ {ω | Filter.Tendsto (fun R => (((B R).filter (free ω)).card:ℝ)/(B R).card)
 Filter.atTop (nhds η)} = 1)) := by
  classical
  intro d hd β hb X E tip touches Ω instΩ μ instμ bells count hbells hm hprob quiet step π _hπ hg
  intro orbit _hit free η B
  let ys := Orbit172.clocks (β := β) bells
  have hys : Measurable ys := Measurable.of_eval fun i => hm i.1 0 i.2
  let ν := μ.map ys
  have hν : MeasureTheory.IsProbabilityMeasure ν := (MeasureTheory.Measure.isProbabilityMeasure_map_iff hys.aemeasurable).mpr instμ
  have hpi := Orbit172.Events.pi d β
  have hgen := Orbit172.Events.gen d β
  obtain ⟨hi,hdist⟩ := Orbit172.Law.law hb μ bells hbells hm hprob hpi hgen
  have hmax := Orbit172.Maximal.bound ν hi
  have hA := Orbit172.Events.mEv d hb
  have hc := Orbit172.Erg.ergodic hd ν hi hdist hmax hpi hgen (Orbit172.Events.ev d hb) hA
  refine Orbit172.Push.transfer μ ys hys _ hA hc free ?_
  have he : ∀ᵐ ω ∂μ, ∀ u v, π β ω u = v ↔ Orbit172.Events.graph β (fun e => bells e ω) u v :=
    MeasureTheory.ae_iff.mpr (hg β hb.le le_rfl)
  filter_upwards [he] with ω hw
  intro x
  exact Orbit172.Events.free_iff (Orbit172.Events.identify hb bells hbells ω x) (π β ω) hw
