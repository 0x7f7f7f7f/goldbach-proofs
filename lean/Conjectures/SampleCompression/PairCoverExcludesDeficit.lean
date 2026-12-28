import Mathlib

/- Labeled two-point keys and PW3. The flip-set chain argument is adapted
   from the local SampleCompressionVCOne.lean. Pairs-only motivation:
   tangle-discovery/sample-compression-obstruction, pf/notes.md. -/
namespace SCPWPair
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
def Pairs (X : Type) (H : Set (X → Bool)) :=
    ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
      (∃ h ∈ H, Fits h S) → 2 ≤ S.card → ∃ T ∈ S.powersetCard 2, Fits (g T) S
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

lemma detFrac (hp : Pairs X H) : Frac X H := by
  obtain ⟨g,hg⟩ := hp
  refine ⟨fun T => point (g T), fun T _ => ⟨fun f => ?_,?_⟩,?_⟩
  · dsimp only [point]
    split <;> norm_num
  · simp [point]
  · intro S hs h2
    obtain ⟨T,hT,fit⟩ := hg S hs h2
    have he (U : Smp X) : (∑ f : X → Bool, if Fits f S then point (g U) f else 0) =
        if Fits (g U) S then (1:ℝ) else 0 := by
      unfold point
      rw [Finset.sum_eq_single (g U)]
      · simp
      · intro f _ hf
        simp [hf]
      · simp
    simp_rw [he]
    simpa [fit] using Finset.single_le_sum
      (f := fun U => if Fits (g U) S then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hT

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

theorem bridge : ∀ (Y : Type) [Fintype Y] (K : Set (Y → Bool)),
    (Pairs Y K → Frac Y K) ∧
    (Frac Y K → ∀ w : (Y → Bool) → ℕ,
      (∀ h ∈ K, w h ≤ 2) → (∀ j : ℕ, j ≤ 2 → ∃ h ∈ K, w h = j) →
      Layers Y K w → ¬ Gap 1 Y K w) :=
  fun _ _ _ => ⟨detFrac,exclude⟩

end
end SCPWPair

theorem Conjectures.SampleCompression.PairCoverExcludesDeficit : (by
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
  let Pairs (X : Type) (H : Set (X → Bool)) :=
    ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
      (∃ h ∈ H, Fits h S) → 2 ≤ S.card → ∃ T ∈ S.powersetCard 2, Fits (g T) S
  let Frac (X : Type) [Fintype X] (H : Set (X → Bool)) :=
    ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
      (∀ T, T.card = 2 → (∀ f, 0 ≤ q T f) ∧ (∑ f, q T f) ≤ 1) ∧
      ∀ S : Finset (X × Bool), (∃ h ∈ H, Fits h S) → 2 ≤ S.card →
        1 ≤ ∑ T ∈ S.powersetCard 2, ∑ f : X → Bool, if Fits f S then q T f else 0
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)),
    (Pairs X H → Frac X H) ∧
    (Frac X H → ∀ w : (X → Bool) → ℕ,
      (∀ h ∈ H, w h ≤ 2) → (∀ j : ℕ, j ≤ 2 → ∃ h ∈ H, w h = j) →
      Layers X H w → ¬ Gap 1 X H w)) := by
  convert SCPWPair.bridge using 0
  dsimp only [SCPWPair.vc, SCPWPair.Fits, SCPWPair.Dual, SCPWPair.Layers, SCPWPair.Gap, SCPWPair.Pairs, SCPWPair.Frac]
  congr! <;> exact SCPWPair.equalIte
