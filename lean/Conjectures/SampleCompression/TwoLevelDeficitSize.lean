import Mathlib

/- Labeled two-point keys and PW3. The flip-set chain argument is adapted
   from the local SampleCompressionVCOne.lean. Pairs-only motivation:
   tangle-discovery/sample-compression-obstruction, pf/notes.md. -/
namespace SCPWSize
open Finset
open scoped Classical
noncomputable section
lemma equalIte {p : Prop} {d e : Decidable p} : @ite ℝ p d = @ite ℝ p e := by
  rw [Subsingleton.elim d e]
def vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
def Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
def Dual (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
      (p U : Finset (X × Bool) → ℝ) :=
    (∀ S ∈ F, 0 ≤ p S) ∧ ∀ T : Finset (X × Bool), ∀ f : X → Bool,
      (∑ S ∈ F, if T ⊆ S ∧ Fits f S then p S else 0) ≤ U T
def Layers (X : Type) (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
    ∀ j : ℕ, vc X {h | h ∈ H ∧ w h ≤ j} j
def Gap (A : ℕ) (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
    ∃ (z : ℝ) (F : Finset (Finset (X × Bool))) (c : Finset (X × Bool) → ℕ)
      (p U : Finset (X × Bool) → ℝ),
      0 < z ∧ z < 1 ∧
      (∀ S ∈ F, (∃ h ∈ H, Fits h S ∧ w h = c S) ∧
        ∀ h ∈ H, Fits h S → c S ≤ w h) ∧ Dual X F p U ∧
      (∑ T : Finset (X × Bool), z^T.card * U T) < ∑ S ∈ F, p S * z^(A*c S)
def Frac (X : Type) [Fintype X] (H : Set (X → Bool)) :=
    ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
      (∀ T, T.card = 2 → (∀ f, 0 ≤ q T f) ∧ (∑ f, q T f) ≤ 1) ∧
      ∀ S : Finset (X × Bool), (∃ h ∈ H, Fits h S) → 2 ≤ S.card →
        1 ≤ ∑ T ∈ S.powersetCard 2, ∑ f : X → Bool, if Fits f S then q T f else 0

abbrev Smp (X : Type) := Finset (X × Bool)
variable {X : Type} {H : Set (X → Bool)}

def flips (H : Set (X → Bool)) (base : X → Bool) (x : X) :
    Set (X → Bool) := {g | g ∈ H ∧ g x ≠ base x}

lemma bool_other (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma comparable (hd : vc X H 1) {base g : X → Bool}
    (hb : base ∈ H) (hg : g ∈ H) {x y : X}
    (hx : g x ≠ base x) (hy : g y ≠ base y) :
    flips H base x ⊆ flips H base y ∨ flips H base y ⊆ flips H base x := by
  classical
  by_contra hn
  have h₁ : ¬ flips H base x ⊆ flips H base y := fun h => hn (Or.inl h)
  have h₂ : ¬ flips H base y ⊆ flips H base x := fun h => hn (Or.inr h)
  obtain ⟨f, hf, hfy⟩ := Set.not_subset.mp h₁
  obtain ⟨j, hj, hjx⟩ := Set.not_subset.mp h₂
  have hfH : f ∈ H := hf.1
  have hjH : j ∈ H := hj.1
  have hfY : f y = base y := by
    by_contra h
    exact hfy ⟨hfH, h⟩
  have hjX : j x = base x := by
    by_contra h
    exact hjx ⟨hjH, h⟩
  have hne : x ≠ y := by
    intro he
    subst y
    exact h₁ (fun _ h => h)
  have fitPair (b : X → Bool) (w : X → Bool)
      (wx : w x = b x) (wy : w y = b y) :
      ∀ z ∈ ({x,y} : Finset X), w z = b z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact wx
    · exact wy
  have hs : (∀ b : X → Bool, ∃ h ∈ H, ∀ z ∈ ({x,y} : Finset X), h z = b z) := by
    intro b
    by_cases bx : b x = base x
    · by_cases by' : b y = base y
      · exact ⟨base, hb, fitPair b base bx.symm by'.symm⟩
      · exact ⟨j, hjH, fitPair b j (hjX.trans bx.symm) (bool_other _ _ _ hj.2 by')⟩
    · by_cases by' : b y = base y
      · exact ⟨f, hfH, fitPair b f (bool_other _ _ _ hf.2 bx) (hfY.trans by'.symm)⟩
      · exact ⟨g, hg, fitPair b g (bool_other _ _ _ hx bx) (bool_other _ _ _ hy by')⟩
  have h := hd {x,y} hs
  simp [hne] at h

lemma least_of_finite_chain {α : Type} {β : Type} (s : Finset α)
    (A : α → Set β) (hn : s.Nonempty)
    (hc : ∀ p ∈ s, ∀ q ∈ s, A p ⊆ A q ∨ A q ⊆ A p) :
    ∃ p ∈ s, ∀ q ∈ s, A p ⊆ A q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p,hp,hm⟩ := ih hs (fun q hq r hr => hc q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr))
      rcases hc a (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) with hap | hpa
      · refine ⟨a,Finset.mem_insert_self _ _, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact fun _ h => h
        · exact fun _ h => hm q hq (hap h)
      · refine ⟨p,Finset.mem_insert_of_mem hp, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpa
        · exact hm q hq
    · refine ⟨a,Finset.mem_insert_self _ _, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact fun _ h => h
      · exact (hs ⟨q,hq⟩).elim

def tiny (L : Set (X → Bool)) (a : X → Bool) (T : Smp X) (x : X) : Bool :=
  if ∃ p ∈ T, p.2 ≠ a p.1 ∧ flips L a p.1 ⊆ flips L a x then !a x else a x

lemma hitSmall {L : Set (X → Bool)} {a g : X → Bool} (ha : a ∈ L)
    (hd : vc X L 1) (S : Smp X) (hg : Fits g S)
    (hs : g ∈ L ∨ S.card ≤ 1) (ne : ¬ Fits a S) :
    ∃ T : Smp X, T ⊆ S ∧ T.card = 1 ∧ Fits (tiny L a T) S := by
  let P := S.filter fun p => p.2 ≠ a p.1
  have hn : P.Nonempty := by
    by_contra bad
    apply ne
    intro x b h
    by_contra hne
    exact bad ⟨(x,b),mem_filter.mpr ⟨h,Ne.symm hne⟩⟩
  have ch : ∀ p ∈ P, ∀ q ∈ P,
      flips L a p.1 ⊆ flips L a q.1 ∨ flips L a q.1 ⊆ flips L a p.1 := by
    intro p hp q hq
    obtain ⟨hp,hdp⟩ := mem_filter.mp hp
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    rcases hs with hl | h1
    · exact comparable hd ha hl ((hg _ _ hp) ▸ hdp) ((hg _ _ hq) ▸ hdq)
    · rw [Finset.card_le_one.mp h1 _ hp _ hq]
      exact Or.inl (Set.Subset.rfl)
  obtain ⟨p,hp,hmin⟩ := least_of_finite_chain P (fun p => flips L a p.1) hn ch
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  refine ⟨{p},singleton_subset_iff.mpr hp₁,card_singleton _,?_⟩
  intro x b hxb
  by_cases hb : b = a x
  · have hh : ¬ ∃ q ∈ ({p} : Smp X), q.2 ≠ a q.1 ∧ flips L a q.1 ⊆ flips L a x := by
      rintro ⟨q,hq,_,hsub⟩
      have he := mem_singleton.mp hq
      subst q
      rcases hs with hl | h1
      · have ht : g ∈ flips L a p.1 := ⟨hl, (hg _ _ hp₁) ▸ hp₂⟩
        exact (hsub ht).2 ((hg x b hxb).trans hb)
      · exact hp₂ (by rw [Finset.card_le_one.mp h1 _ hp₁ _ hxb]; exact hb)
    unfold tiny
    rw [ite_eq_right hh,hb]
  · have hh : ∃ q ∈ ({p} : Smp X), q.2 ≠ a q.1 ∧ flips L a q.1 ⊆ flips L a x :=
      ⟨p,mem_singleton_self _,hp₂,hmin (x,b) (mem_filter.mpr ⟨hxb,hb⟩)⟩
    unfold tiny
    rw [ite_eq_left hh]
    exact bool_other _ _ _ (by cases a x <;> decide) hb

lemma zeroRow {w : (X → Bool) → ℕ} (hl : Layers X H w) {a g : X → Bool}
    (ha : a ∈ H) (h0 : w a = 0) (hg : g ∈ H) (hg0 : w g = 0) : a = g := by
  funext x
  by_contra hne
  have h := hl 0 {x} (by
    intro f
    by_cases he : f x = g x
    · exact ⟨g,⟨hg,hg0.le⟩,by simpa using he.symm⟩
    · exact ⟨a,⟨ha,h0.le⟩,by simpa using bool_other _ _ _ hne he⟩)
  simp at h

variable [Fintype X]
def point (f g : X → Bool) : ℝ := if g = f then 1 else 0

def score (q : Smp X → (X → Bool) → ℝ) (T S : Smp X) :=
  ∑ f : X → Bool, if T ⊆ S ∧ Fits f S then q T f else 0

lemma pointHit {S T : Smp X} {q : Smp X → (X → Bool) → ℝ} {f : X → Bool}
    (h : q T = point f) (ht : T ⊆ S) (hf : Fits f S) : score q T S = 1 := by
  unfold score
  rw [h,Finset.sum_eq_single f]
  · simp [ht,hf,point]
  · intro g _ hg
    simp [point,hg]
  · simp

lemma weighted {F : Finset (Smp X)} {p U : Smp X → ℝ} {z : ℝ} (hz : 0 < z)
    (hd : Dual X F p U) (q : Smp X → (X → Bool) → ℝ)
    (hq : ∀ T, (∀ f, 0 ≤ q T f) ∧ (∑ f, q T f) ≤ 1)
    (c : Smp X → ℕ) (hs : ∀ S ∈ F, z^(1*c S) ≤ ∑ T : Smp X, z^T.card * score q T S) :
    (∑ S ∈ F, p S * z^(1*c S)) ≤ ∑ T : Smp X, z^T.card * U T := by
  calc
    _ ≤ ∑ S ∈ F, ∑ T : Smp X, z^T.card * (p S * score q T S) := by
      apply sum_le_sum
      intro S hS
      refine (mul_le_mul_of_nonneg_left (hs S hS) (hd.1 S hS)).trans_eq ?_
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply sum_le_sum
      intro T _
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
      have hu : 0 ≤ U T := by
        refine le_trans ?_ (hd.2 T (fun _ => false))
        apply sum_nonneg
        intro S hS
        split
        · exact hd.1 S hS
        · exact le_rfl
      unfold score
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine le_trans (b := ∑ f : X → Bool, U T * q T f) ?_ ?_
      · apply sum_le_sum
        intro f _
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd.2 T f) ((hq T).1 f))
        rw [Finset.sum_mul]
        apply sum_le_sum
        intro S _
        split <;> simp
      · rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left (hq T).2 hu

theorem exclude (hc : Frac X H) (w : (X → Bool) → ℕ)
    (hw : ∀ h ∈ H, w h ≤ 2) (all : ∀ j : ℕ, j ≤ 2 → ∃ h ∈ H, w h = j)
    (hl : Layers X H w) : ¬ Gap 1 X H w := by
  obtain ⟨q,hq,hcover⟩ := hc
  obtain ⟨a,ha,h0⟩ := all 0 (by decide)
  rintro ⟨z,F,c,p,U,hz,hz1,hmin,hd,hgap⟩
  let L := {h | h ∈ H ∧ w h ≤ 1}
  let r : Smp X → (X → Bool) → ℝ := fun T =>
    if T.card = 2 then q T else point (tiny L a T)
  have hr (T : Smp X) : (∀ f, 0 ≤ r T f) ∧ (∑ f, r T f) ≤ 1 := by
    by_cases h : T.card = 2
    · simpa only [r,ite_eq_left h] using hq T h
    simp only [r,ite_eq_right h]
    constructor
    · intro f
      unfold point
      split <;> norm_num
    · simp [point]
  apply (not_le_of_gt hgap)
  apply weighted hz hd r hr
  intro S hS
  rw [one_mul]
  have hpos (T : Smp X) : 0 ≤ z^T.card * score r T S := by
    apply mul_nonneg (pow_nonneg hz.le _) (sum_nonneg ?_)
    intro f _
    split
    · exact (hr T).1 f
    · exact le_rfl
  have used (T : Smp X) (hT : T ⊆ S) (ht : T.card < 2) (le : T.card ≤ c S)
      (hf : Fits (tiny L a T) S) :
      z^c S ≤ ∑ V : Smp X, z^V.card * score r V S := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun V => z^V.card * score r V S)
      (fun V _ => hpos V) (mem_univ T))
    rw [pointHit (q := r) (by simp [r,ht.ne]) hT hf,mul_one]
    exact pow_le_pow_of_le_one hz.le hz1.le le
  by_cases hbase : Fits a S
  · apply used ∅ (empty_subset _) (by simp) (by simp)
    simpa [Fits,tiny] using hbase
  obtain ⟨g,hg,hfit,hcost⟩ := (hmin S hS).1
  have hp : 1 ≤ c S := by
    by_contra! hn
    have he := zeroRow hl ha h0 hg (show w g = 0 by omega)
    exact hbase (he.symm ▸ hfit)
  by_cases hshort : w g ≤ 1 ∨ S.card ≤ 1
  · obtain ⟨T,hT,h1,hf⟩ := hitSmall (L := L) (a := a) ⟨ha,by omega⟩ (hl 1) S hfit
      (hshort.imp_left (fun h => ⟨hg,h⟩)) hbase
    exact used T hT (by omega) (by omega) hf
  push Not at hshort
  have he : c S = 2 := by have := hw g hg; omega
  rw [he]
  have sc := hcover S ⟨g,hg,hfit⟩ (by omega)
  refine le_trans (b := ∑ T ∈ S.powersetCard 2, z^T.card * score r T S) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun T _ _ => hpos T))
  calc
    z^2 = z^2 * 1 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left sc (by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro T hT
      obtain ⟨sub,ht⟩ := mem_powersetCard.mp hT
      simp [score,sub,r,ht]


/- For the 6-point boundary use Sauer--Shelah on the supports. -/
def supportOf (h : X → Bool) : Finset X := univ.filter (fun x => h x = true)

lemma smallDomain (K : Finset (X → Bool)) (hn : Fintype.card X ≤ 6)
    (hd : vc X (K : Set (X → Bool)) 2) : K.card ≤ 22 := by
  let P := K.image supportOf
  have hp : P.card = K.card := by
    apply card_image_of_injOn
    intro a _ b _ he
    funext x
    have hx : x ∈ supportOf a ↔ x ∈ supportOf b := by rw [he]
    simpa [supportOf] using hx
  have hv : P.vcDim ≤ 2 := by
    apply Finset.sup_le
    intro D hD
    apply hd D
    intro f
    obtain ⟨s,hs,he⟩ := (Finset.mem_shatterer.mp hD) (filter_subset (fun x => f x = true) D)
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hs
    refine ⟨h,hh,?_⟩
    intro x hx
    have he' : x ∈ D ∩ supportOf h ↔ x ∈ D.filter (fun y => f y = true) := by rw [he]
    simpa [supportOf,hx] using he'
  rw [← hp]
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  calc
    _ ≤ ∑ k ∈ Iic 2, (Fintype.card X).choose k :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_Iic.mpr ((mem_Iic.mp h).trans hv))
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ k ∈ Iic 2, Nat.choose 6 k := sum_le_sum fun k _ => Nat.choose_le_choose k hn
    _ ≤ 22 := by decide

def hits (K : Finset (X → Bool)) (S : Smp X) := K.filter fun f => Fits f S
def obs (S : Smp X) := S.image Prod.fst

omit [Fintype X] in
lemma subfit {S T : Smp X} {f : X → Bool} (hs : T ⊆ S) (hf : Fits f S) : Fits f T :=
  fun _ _ h => hf _ _ (hs h)

omit [Fintype X] in
lemma obs_size {S : Smp X} {g : X → Bool} (hg : Fits g S) : (obs S).card = S.card := by
  apply card_image_of_injOn
  rintro ⟨x,b⟩ hb ⟨y,c⟩ hc e
  change x = y at e
  subst y
  exact Prod.ext rfl ((hg x b hb).symm.trans (hg x c hc))

lemma size_le {S : Smp X} {g : X → Bool} (hg : Fits g S) : S.card ≤ Fintype.card X :=
  (obs_size hg).symm.le.trans (card_le_univ _)

lemma completions {S : Smp X} {g : X → Bool} (hg : Fits g S) :
    (hits univ S).card = 2^(Fintype.card X - S.card) := by
  let D := (obs S)ᶜ
  let take (h : X → Bool) := fun x : ↥D => h x
  let fill (u : ↥D → Bool) := fun x : X => if hx : x ∈ D then u ⟨x,hx⟩ else g x
  have hD (x : X) (b : Bool) (h : (x,b) ∈ S) : x ∉ D := by
    exact fun hx => (mem_compl.mp hx) (mem_image.mpr ⟨(x,b),h,rfl⟩)
  have key : (hits univ S).card = (univ : Finset (↥D → Bool)).card := by
    refine card_bij' (fun f _ => take f) (fun u _ => fill u)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro u _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x b hb
      simpa [fill,hD x b hb] using hg x b hb
    · intro f hf
      have h : Fits f S := (mem_filter.mp hf).2
      funext x
      by_cases hx : x ∈ D
      · simp [fill,take,hx]
      have hx' : x ∈ obs S := by simpa [D] using hx
      obtain ⟨⟨y,b⟩,hb,e⟩ := mem_image.mp hx'
      change y = x at e
      subst y
      simpa [fill,hx] using (hg x b hb).trans (h x b hb).symm
    · intro u _
      funext x
      simp [take,fill,x.property]
  rw [key,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  simp only [D,card_compl,obs_size hg]


def agree (h : X → Bool) (S : Smp X) := S.filter (fun p => h p.1 = p.2)

omit [Fintype X] in
lemma eqAgree (h : X → Bool) (S : Smp X) : (agree h S).card = S.card ↔ Fits h S := by
  constructor
  · intro he x b hx
    have he' : agree h S = S := eq_of_subset_of_card_le (filter_subset _ S : agree h S ⊆ S) he.ge
    exact (mem_filter.mp (show (x,b) ∈ agree h S by rw [he']; exact hx)).2
  · intro hf
    have he : agree h S = S := Finset.filter_true_of_mem fun p hp => hf _ _ hp
    rw [he]

omit [Fintype X] in
lemma incidence (K : Finset (X → Bool)) (S : Smp X) :
    ∑ T ∈ S.powersetCard 2, (hits K T).card =
      ∑ h ∈ K, (agree h S).card.choose 2 := by
  have each (h : X → Bool) :
      (S.powersetCard 2).filter (Fits h) = (agree h S).powersetCard 2 := by
    ext T
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨hT,hc⟩,hf⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hT hp,hf _ _ hp⟩,hc⟩
    · rintro ⟨hT,hc⟩
      exact ⟨⟨fun p hp => (mem_filter.mp (hT hp)).1,hc⟩,fun _ _ hp => (mem_filter.mp (hT hp)).2⟩
  calc
    _ = ∑ T ∈ S.powersetCard 2, ∑ h ∈ K, if Fits h T then 1 else 0 := by
      simp [Finset.sum_boole,hits]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_boole,each,Finset.card_powersetCard,Nat.cast_id]

def near (K : Finset (X → Bool)) (S : Smp X) :=
  K.filter (fun h => (agree h S).card+1 = S.card)

lemma nearBound (K : Finset (X → Bool)) {g : X → Bool} {S : Smp X} (hg : Fits g S) :
    (near K S).card ≤ S.card * 2^(Fintype.card X - S.card) := by
  let D (p : X × Bool) := hits univ (S.erase p) \ hits univ S
  have ds (p : X × Bool) (hp : p ∈ S) : (D p).card = 2^(Fintype.card X - S.card) := by
    have sub : hits univ S ⊆ hits univ (S.erase p) := by
      intro f hf
      exact mem_filter.mpr ⟨mem_univ _,subfit (erase_subset _ _) (mem_filter.mp hf).2⟩
    have hn := size_le hg
    have h1 := Finset.card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
    unfold D
    rw [card_sdiff_of_subset sub,completions hg,completions (subfit (erase_subset _ _) hg),
      card_erase_of_mem hp,show Fintype.card X - (S.card - 1) = Fintype.card X - S.card + 1 by omega,pow_succ]
    omega
  have hn : near K S ⊆ S.biUnion D := by
    intro h hh
    have hc := (mem_filter.mp hh).2
    have hnc : ¬ Fits h S := by rw [← eqAgree]; omega
    have sub : agree h S ⊆ S := filter_subset _ _
    have hne : (S \ agree h S).card = 1 := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨p,hp⟩ := card_eq_one.mp hne
    have hpS : p ∈ S := (mem_sdiff.mp (show p ∈ S \ agree h S by rw [hp]; simp)).1
    refine mem_biUnion.mpr ⟨p,hpS,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun hs => hnc (mem_filter.mp hs).2⟩⟩
    intro x b hx
    obtain ⟨hxp,hxs⟩ := mem_erase.mp hx
    by_contra hb
    have hx' : (x,b) ∈ S \ agree h S := mem_sdiff.mpr ⟨hxs,fun h => hb (mem_filter.mp h).2⟩
    rw [hp] at hx'
    exact hxp (mem_singleton.mp hx')
  refine (card_le_card hn).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl ds]
  simp


omit [Fintype X] in
lemma countCap (K : Finset (X → Bool)) (S : Smp X) (a b d : ℕ)
    (hb : (S.card - 2).choose 2 ≤ a)
    (hc : (S.card - 1).choose 2 ≤ a+b)
    (ht : S.card.choose 2 ≤ a+d) :
    (∑ T ∈ S.powersetCard 2, (hits K T).card) ≤
    K.card * a + (near K S).card * b + (hits K S).card * d := by
  rw [incidence]
  calc
    _ ≤ ∑ h ∈ K, (a + (if (agree h S).card + 1 = S.card then b else 0)
        + if Fits h S then d else 0) := by
      apply sum_le_sum
      intro h _
      have hl : (agree h S).card ≤ S.card := card_filter_le _ _
      rw [← eqAgree]
      split <;> split
      · omega
      · have he : (agree h S).card = S.card - 1 := by omega
        rw [he]; omega
      · rw [show (agree h S).card = S.card by omega]; omega
      · exact (Nat.choose_le_choose 2 (show (agree h S).card ≤ S.card - 2 by omega)).trans (by omega)
    _ = _ := by
      simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,near,hits]

lemma capArith (n m h t l tot : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (ht : 1 ≤ t)
    (hh : h ≤ 22) (he : h ≤ 21 ∨ n ≤ 6)
    (hn : l ≤ m * 2^(n-m)) (triv : tot ≤ m.choose 2 * h)
    (cap : ∀ a b d : ℕ, (m-2).choose 2 ≤ a → (m-1).choose 2 ≤ a+b →
      m.choose 2 ≤ a+d → tot ≤ h*a + l*b + t*d) :
    tot + 25 * 2^(m-2) ≤ m.choose 2 * t * 2^(m-2) + 25 * m.choose 2 := by
  by_cases big : 8 ≤ m
  · have high : 25 ≤ m.choose 2 * t :=
      le_trans (show 25 ≤ Nat.choose 8 2 * 1 by decide) (Nat.mul_le_mul (Nat.choose_le_choose 2 big) ht)
    have hl := Nat.mul_le_mul_right (2^(m-2)) high
    have hh' := triv.trans (Nat.mul_le_mul_left _ (le_trans hh (show 22 ≤ 25 by decide)))
    rw [Nat.mul_comm _ 25] at hh'
    omega
  have hsmall : m ≤ 7 := by omega
  by_cases mid : m = 5 ∨ m = 6
  · rcases he with h21 | h6
    · rcases mid with rfl|rfl
      · have := cap 6 0 4 (by decide) (by decide) (by decide)
        norm_num [Nat.choose] at *
        omega
      · have := cap 10 0 5 (by decide) (by decide) (by decide)
        norm_num [Nat.choose] at *
        omega
    · have hh' := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.sub_le_sub_right h6 m)))
      rcases mid with rfl|rfl
      · have := cap 3 3 7 (by decide) (by decide) (by decide)
        norm_num [Nat.choose] at *
        omega
      · have := cap 6 4 9 (by decide) (by decide) (by decide)
        norm_num [Nat.choose] at *
        omega
  have mc : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 7 := by omega
  rcases mc with rfl|rfl|rfl|rfl
  · have := cap 0 0 1 (by decide) (by decide) (by decide)
    norm_num [Nat.choose] at *
    omega
  · have := cap 1 0 2 (by decide) (by decide) (by decide)
    norm_num [Nat.choose] at *
    omega
  · have := cap 3 0 3 (by decide) (by decide) (by decide)
    norm_num [Nat.choose] at *
    omega
  · have := cap 15 0 6 (by decide) (by decide) (by decide)
    norm_num [Nat.choose] at *
    omega


/- For a realizable pair, put mass 1/25 on each matching row and spread
   the remaining mass uniformly over all functions extending the pair. -/
def mix (K : Finset (X → Bool)) (T : Smp X) (f : X → Bool) : ℝ :=
  if Fits f T then ((if f ∈ K then (1:ℝ) else 0) +
    (25 - ((hits K T).card:ℝ)) / 2^(Fintype.card X - 2)) / 25 else 0

lemma mixSum (K : Finset (X → Bool)) {g : X → Bool} {S T : Smp X} (hg : Fits g S)
    (sub : T ⊆ S) (hm : 2 ≤ S.card) :
    (∑ f : X → Bool, if Fits f S then mix K T f else 0) =
      (((hits K S).card:ℝ) + (25 - ((hits K T).card:ℝ)) / 2^(S.card-2))/25 := by
  let r := (25 - ((hits K T).card:ℝ)) / 2^(Fintype.card X - 2)
  have hf : (hits univ S).filter (fun f => f ∈ K) = hits K S := by
    ext
    simp [hits,and_comm]
  have n := size_le hg
  calc
    _ = ∑ f ∈ hits univ S, ((if f ∈ K then (1:ℝ) else 0) + r) / 25 := by
      unfold hits
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro f _
      by_cases hs : Fits f S
      · simp [hs,mix,subfit sub hs,r,hits]
      · simp [hs]
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_boole,hf,sum_const,nsmul_eq_mul,
        completions hg,Nat.cast_pow,Nat.cast_ofNat]
      congr 2
      dsimp [r]
      rw [show Fintype.card X - 2 = (Fintype.card X - S.card) + (S.card - 2) by omega,
        pow_add]
      field_simp

lemma mixValid (K : Finset (X → Bool)) (hk : K.card ≤ 22) (T : Smp X) (ht : T.card = 2) :
    (∀ f, 0 ≤ mix K T f) ∧ (∑ f, mix K T f) ≤ 1 := by
  constructor
  · intro f
    have h : (hits K T).card ≤ 25 := le_trans (card_filter_le _ _) (by omega)
    have h' : 0 ≤ (25:ℝ) - (hits K T).card := sub_nonneg.mpr (by exact_mod_cast h)
    unfold mix
    split
    · split <;> positivity
    · exact le_rfl
  · by_cases ht' : ∃ f, Fits f T
    · obtain ⟨g,hg⟩ := ht'
      have eq : (∑ f, mix K T f) = (∑ f, if Fits f T then mix K T f else 0) := by
        apply sum_congr rfl
        intro f _
        by_cases he : Fits f T <;> simp [mix,he]
      rw [eq,mixSum K hg (Finset.Subset.refl T) ht.ge,ht]
      norm_num
    · push Not at ht'
      simp [mix,ht']

lemma mixSufficient (K : Finset (X → Bool)) (S : Smp X) {g : X → Bool}
    (hg : Fits g S) (hm : 2 ≤ S.card)
    (ineq : (∑ T ∈ S.powersetCard 2, (hits K T).card) + 25 * 2^(S.card-2) ≤
       S.card.choose 2 * (hits K S).card * 2^(S.card-2) + 25 * S.card.choose 2) :
    1 ≤ ∑ T ∈ S.powersetCard 2, ∑ f : X → Bool, if Fits f S then mix K T f else 0 := by
  have hr : (∑ T ∈ S.powersetCard 2, ((hits K T).card:ℝ)) + 25 * 2^(S.card-2) ≤
      (S.card.choose 2:ℝ) * (hits K S).card * 2^(S.card-2) + 25 * S.card.choose 2 := by
    exact_mod_cast ineq
  have eq := Finset.sum_congr (rfl : S.powersetCard 2 = S.powersetCard 2)
    (fun T hT => mixSum K hg (mem_powersetCard.mp hT).1 hm)
  rw [eq,← sum_div,sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,card_powersetCard]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 25)).mpr
  rw [← sub_le_iff_le_add']
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hr]

theorem sizeBound : ∀ (Y : Type) [Fintype Y] (K : Set (Y → Bool)) (w : (Y → Bool) → ℕ),
    (∀ h ∈ K, w h ≤ 2) → (∀ j : ℕ, j ≤ 2 → ∃ h ∈ K, w h = j) →
    Layers Y K w → Gap 1 Y K w → 7 ≤ Fintype.card Y ∧ 22 ≤ Nat.card K := by
  intro Y inst K w hw hall hl gap
  by_contra bad
  classical
  let R := K.toFinset
  have sr : (R : Set (Y → Bool)) = K := Set.coe_toFinset _
  have cr : R.card = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Set.toFinset_card K
  have hsmall : R.card ≤ 21 ∨ Fintype.card Y ≤ 6 := by omega
  have hd : vc Y (R : Set (Y → Bool)) 2 := by
    have e : {h | h ∈ K ∧ w h ≤ 2} = K := Set.ext fun h => ⟨And.left,fun hh => ⟨hh,hw h hh⟩⟩
    rw [sr,← e]
    exact hl 2
  have hr : R.card ≤ 22 := hsmall.elim (fun h => by omega) (fun hn => smallDomain R hn hd)
  refine exclude (X := Y) (H := K) ?_ w hw hall hl gap
  refine ⟨mix R, mixValid R hr, ?_⟩
  rintro S ⟨g,hg,hfit⟩ hm
  have hmem : g ∈ R := by change g ∈ (R : Set (Y → Bool)); rwa [sr]
  have ht : 1 ≤ (hits R S).card := card_pos.mpr ⟨g,mem_filter.mpr ⟨hmem,hfit⟩⟩
  have hib : (∑ T ∈ S.powersetCard 2, (hits R T).card) ≤ S.card.choose 2 * R.card := by
    refine le_trans (b := ∑ _ ∈ S.powersetCard 2, R.card)
      (sum_le_sum fun _ _ => card_filter_le _ _) ?_
    simp [card_powersetCard]
  exact mixSufficient R S hfit hm
    (capArith _ _ _ _ _ _ hm (size_le hfit) ht hr hsmall (nearBound R hfit) hib (countCap R S))

end
end SCPWSize

theorem Conjectures.SampleCompression.TwoLevelDeficitSize : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
  let Dual (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
      (p U : Finset (X × Bool) → ℝ) :=
    (∀ S ∈ F, 0 ≤ p S) ∧ ∀ T : Finset (X × Bool), ∀ f : X → Bool,
      (∑ S ∈ F, if T ⊆ S ∧ Fits f S then p S else 0) ≤ U T
  let Layers (X : Type) (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
    ∀ j : ℕ, vc X {h | h ∈ H ∧ w h ≤ j} j
  let Gap (A : ℕ) (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
    ∃ (z : ℝ) (F : Finset (Finset (X × Bool))) (c : Finset (X × Bool) → ℕ)
      (p U : Finset (X × Bool) → ℝ),
      0 < z ∧ z < 1 ∧
      (∀ S ∈ F, (∃ h ∈ H, Fits h S ∧ w h = c S) ∧
        ∀ h ∈ H, Fits h S → c S ≤ w h) ∧ Dual X F p U ∧
      (∑ T : Finset (X × Bool), z^T.card * U T) < ∑ S ∈ F, p S * z^(A*c S)
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ),
      (∀ h ∈ H, w h ≤ 2) → (∀ j : ℕ, j ≤ 2 → ∃ h ∈ H, w h = j) →
      Layers X H w → Gap 1 X H w → 7 ≤ Fintype.card X ∧ 22 ≤ Nat.card H) := by
  convert SCPWSize.sizeBound using 0
  dsimp only [SCPWSize.vc, SCPWSize.Fits, SCPWSize.Dual, SCPWSize.Layers, SCPWSize.Gap]
  congr!
  exact SCPWSize.equalIte
