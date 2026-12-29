import Mathlib

namespace SCBoundedOverlapAnchorsLocal

namespace BoundedOverlap
open Finset
open scoped Classical
abbrev Row (X : Type) := X → Bool
abbrev Sample (X : Type) := Finset (X × Bool)
variable {X : Type}

def Fits (h : Row X) (S : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ S → h x = b

def Realized (G : Set (Row X)) (S : Sample X) : Prop :=
  ∃ h ∈ G, Fits h S

def Consistent (G : Set (Row X)) (L : Sample X → Row X) : Prop :=
  ∀ S, Realized G S → L S ∈ G ∧ Fits (L S) S

def Covers (f : Row X) (T : Sample X) : Prop :=
  ∀ p ∈ T, f p.1 = true

def Overlap (G : Set (Row X)) (r : ℕ) : Prop :=
  ∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∀ D : Finset X,
    (∀ x ∈ D, f x = true ∧ g x = true) → D.card ≤ r

def pos (S : Sample X) := S.filter (fun p => p.2 = true)
def err (h : Row X) (S : Sample X) := S.filter (fun p => h p.1 ≠ p.2)

lemma common {G : Set (Row X)} {r : ℕ} (bd : Overlap G r)
    {f g : Row X} (hf : f ∈ G) (hg : g ∈ G) (ne : f ≠ g)
    {S T : Sample X} (real : Realized G S) (sub : T ⊆ S)
    (first : Covers f T) (second : Covers g T) : T.card ≤ r := by
  obtain ⟨h,_,fit⟩ := real
  have inj : Set.InjOn Prod.fst (↑T : Set (X × Bool)) := by
    intro a ha b hb e
    apply Prod.ext e
    exact (fit _ _ (sub ha)).symm.trans ((congrArg h e).trans (fit _ _ (sub hb)))
  rw [← card_image_of_injOn inj]
  apply bd f hf g hg ne
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact ⟨first p hp,second p hp⟩

variable [Fintype X]
def valid (G : Set (Row X)) (K : Sample X) (h : Row X) := h ∈ G ∧ Fits h K
def after (G : Set (Row X)) (ρ : Row X → ℕ) (K : Sample X) (h : Row X) :=
  valid G K h ∧ ∀ g ∈ G, Covers g K → ρ g < ρ h

def Rule (G : Set (Row X)) (ρ : Row X → ℕ) (K : Sample X) (h : Row X) :=
  if ∃ g, after G ρ K g then after G ρ K h else valid G K h

lemma minimum (ρ : Row X → ℕ) {A : Row X → Prop} (h : ∃ f, A f) :
    ∃ f, A f ∧ ∀ g, A g → ρ f ≤ ρ g := by
  let D := univ.filter A
  have hd : D.Nonempty := by
    obtain ⟨f,hf⟩ := h
    exact ⟨f, mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,m,l⟩ := exists_min_image D ρ hd
  exact ⟨f,(mem_filter.mp m).2,fun g hg => l g (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

lemma learner (G : Set (Row X)) (ρ : Row X → ℕ) :
    ∃ L : Sample X → Row X, Consistent G L ∧
    ∀ K, Realized G K → Rule G ρ K (L K) ∧
        ∀ g, Rule G ρ K g → ρ (L K) ≤ ρ g := by
  have each : ∀ K : Sample X, ∃ h, Realized G K →
      Rule G ρ K h ∧ ∀ g, Rule G ρ K g → ρ h ≤ ρ g := by
    intro K
    by_cases real : Realized G K
    · have ex : ∃ h, Rule G ρ K h := by
        by_cases a : ∃ g, after G ρ K g
        · simpa only [Rule, ite_eq_left a] using a
        · simpa only [Rule, ite_eq_right a] using (show ∃ h, valid G K h from real)
      obtain ⟨h,ok⟩ := minimum ρ ex
      exact ⟨h,fun _ => ok⟩
    · exact ⟨fun _ => false,fun x => (real x).elim⟩
  choose L hl using each
  refine ⟨L,?_,hl⟩
  intro K real
  have ok := (hl K real).1
  unfold Rule at ok
  split at ok
  · exact ok.1
  · exact ok

omit [Fintype X] in
lemma posfit {g : Row X} {S : Sample X} (ok : Fits g S) : Covers g (pos S) := by
  intro p hp
  exact (ok _ _ (mem_filter.mp hp).1).trans (mem_filter.mp hp).2

omit [Fintype X] in
lemma coverfit {g : Row X} {S : Sample X} (ok : Covers g (pos S)) : Fits g (pos S) := by
  intro x b h
  exact (ok _ h).trans (mem_filter.mp h).2.symm

lemma close {G : Set (Row X)} {ρ : Row X → ℕ}
    (inj : Function.Injective ρ) {K : Sample X} {h g : Row X}
    (ok : Rule G ρ K h) (small : ∀ f, Rule G ρ K f → ρ h ≤ ρ f)
    (good : Rule G ρ K g)
    (earlier : ∀ f, Rule G ρ K f → ¬ ρ f < ρ g) : h = g :=
  inj (le_antisymm (small _ good) (le_of_not_gt (earlier _ ok)))

theorem bounded (G : Set (Row X)) (r : ℕ) (bd : Overlap G r) :
    ∃ L : Sample X → Row X, Consistent G L ∧
      ∀ S, Realized G S → ∃ K ⊆ S, K.card ≤ r+1 ∧ (err (L K) S).card ≤ 2*r := by
  let ρ : Row X → ℕ := fun f => (Fintype.equivFin (Row X) f).val
  have inj : Function.Injective ρ := fun _ _ eq =>
    (Fintype.equivFin (Row X)).injective (Fin.ext eq)
  obtain ⟨L,ok,rule⟩ := learner G ρ
  refine ⟨L,ok,?_⟩
  intro S real
  obtain ⟨h,hh,fit⟩ := real
  have real : Realized G S := ⟨h,hh,fit⟩
  have posSub : pos S ⊆ S := filter_subset _ _
  have res : ∀ K ⊆ S, Realized G K :=
    fun _ sub => ⟨h,hh,fun x b hx => fit x b (sub hx)⟩
  have he : (err h S).card ≤ 2*r := by
    have hz : err h S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (mem_filter.mp hp).2 (fit _ _ (mem_filter.mp hp).1)
    simp [hz]
  by_cases many : r+1 ≤ (pos S).card
  · obtain ⟨K,kp,sz⟩ := exists_subset_card_eq many
    have sub := kp.trans posSub
    obtain ⟨mem,agree⟩ := ok K (res K sub)
    refine ⟨K,sub,sz.le,?_⟩
    have eq : L K = h := by
      by_contra ne
      have small := common bd mem hh ne real sub
        (fun p hp => (agree _ _ hp).trans (mem_filter.mp (kp hp)).2)
        (fun p hp => posfit fit p (kp hp))
      omega
    rwa [eq]
  let Nice := fun g => g ∈ G ∧ Covers g (pos S) ∧ (err g S).card ≤ 2*r
  obtain ⟨g,⟨hg,gp,ge⟩,first⟩ := minimum ρ (A := Nice) ⟨h,hh,posfit fit,he⟩
  let early := fun f => f ∈ G ∧ Covers f (pos S) ∧ ρ f < ρ g
  by_cases prev : ∃ f, early f
  · let D := univ.filter early
    have hd : D.Nonempty := by
      obtain ⟨f,hf⟩ := prev
      exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
    obtain ⟨f,fd,last⟩ := exists_max_image D ρ hd
    obtain ⟨hf,fp,lt⟩ := (mem_filter.mp fd).2
    have big : 2*r < (err f S).card := by
      by_contra! small
      exact (not_lt_of_ge (first f ⟨hf,fp,small⟩)) lt
    have eneg : ∀ p ∈ err f S, p.2 = false := by
      intro p hp
      apply Bool.eq_false_iff.mpr
      intro pt
      exact (mem_filter.mp hp).2
        ((fp p (mem_filter.mpr ⟨(mem_filter.mp hp).1,pt⟩)).trans pt.symm)
    have ecov : Covers f (err f S) := by
      intro p hp
      have ne := (mem_filter.mp hp).2
      rw [eneg p hp] at ne
      cases e : f p.1
      · exact (ne e).elim
      · rfl
    let T := (err f S).filter (fun p => ¬ g p.1 = true)
    have es : err f S ⊆ S := filter_subset _ _
    have te : T ⊆ err f S := filter_subset _ _
    have large : r+1 ≤ T.card := by
      let C := (err f S).filter (fun p => g p.1 = true)
      have ce : C ⊆ err f S := filter_subset _ _
      have small := common bd hf hg (fun e => (ne_of_lt lt) (congrArg ρ e))
        real (ce.trans es) (fun p hp => ecov p (ce hp)) (fun _ hp => (mem_filter.mp hp).2)
      have add : C.card + T.card = (err f S).card := card_filter_add_card_filter_not _
      omega
    obtain ⟨K,pk,ku,sz⟩ := exists_subsuperset_card_eq
      (show pos S ⊆ pos S ∪ T from subset_union_left)
      (show (pos S).card ≤ r+1 by omega)
      (large.trans (card_le_card subset_union_right))
    have sub := ku.trans (union_subset posSub (te.trans es))
    have fc : Covers f K := by
      intro p hp
      rcases mem_union.mp (ku hp) with m|m
      · exact fp p m
      · exact ecov p (te m)
    have ag : after G ρ K g := by
      refine ⟨⟨hg,?_⟩,?_⟩
      · intro x b hx
        rcases mem_union.mp (ku hx) with m|m
        · exact coverfit gp x b m
        · exact (Bool.eq_false_iff.mpr (mem_filter.mp m).2).trans (eneg _ (te m)).symm
      · intro u hu uK
        by_cases eq : f = u
        · rwa [← eq]
        have sm := common bd hf hu eq real sub fc uK
        omega
    obtain ⟨hl,least⟩ := rule K (res K sub)
    have ex : ∃ u, after G ρ K u := ⟨g,ag⟩
    have eq : L K = g := by
      apply close inj hl least
      · exact (by simp only [Rule,ite_eq_left ex];exact ag)
      · intro z hz l
        simp only [Rule,ite_eq_left ex] at hz
        have zp : Covers z (pos S) := fun p hp =>
          (hz.1.2 _ _ (pk hp)).trans (mem_filter.mp hp).2
        have zd : z ∈ D := mem_filter.mpr ⟨mem_univ _,hz.1.1,zp,l⟩
        exact (not_lt_of_ge (last z zd)) (hz.2 f hf fc)
    exact ⟨K,sub,sz.le,by rwa [eq]⟩
  · have none : ¬ ∃ f, after G ρ (pos S) f := by
      rintro ⟨f,⟨hf,fitf⟩,too⟩
      exact (lt_irrefl _) (too f hf
        (fun p hp => (fitf _ _ hp).trans (mem_filter.mp hp).2))
    obtain ⟨hl,least⟩ := rule (pos S) (res _ posSub)
    have eq : L (pos S) = g := by
      apply close inj hl least
      · simp only [Rule,ite_eq_right none]
        exact ⟨hg,coverfit gp⟩
      · intro z hz lt
        simp only [Rule,ite_eq_right none] at hz
        exact prev ⟨z,hz.1,(fun p hp => (hz.2 _ _ hp).trans (mem_filter.mp hp).2),lt⟩
    exact ⟨pos S,posSub,by omega,by rwa [eq]⟩

end BoundedOverlap

end SCBoundedOverlapAnchorsLocal

theorem Conjectures.SampleCompression.BoundedOverlapAnchors : (by
  classical
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let real {X : Type} (G : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ G, fits h S
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real G U → L U ∈ G ∧ fits (L U) U
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (t : ℕ),
    (∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∀ D : Finset X,
      (∀ x ∈ D, f x = true ∧ g x = true) → D.card ≤ t) →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real G S → ∃ K ⊆ S, K.card ≤ t+1 ∧
        (S.filter (fun p => L K p.1 ≠ p.2)).card ≤ 2*t) := by
  dsimp only
  intro X fin G t h
  let _ := Fintype.ofFinite X
  exact SCBoundedOverlapAnchorsLocal.BoundedOverlap.bounded G t h
