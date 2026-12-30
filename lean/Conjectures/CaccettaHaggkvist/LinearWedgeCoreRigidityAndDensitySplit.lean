import Mathlib
import Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination

/- The structural argument uses the verified OutdegreeTwoElimination theorem
   of the Goldbach Proofs Caccetta-Haggkvist project on a two-copy graph.
   The source of the layer framework is FirstSubdiagonalOrder and its Core,
   CGandGameEngineLearner/goldbach-proofs at 3fc98eb18820ff82dc1faabb086a9291d225cea4.
   The proof counts reachable pairs and then selects four mutually linked targets
   by successively removing vertices with the fewest missing connections. -/

noncomputable section
open scoped Classical
namespace DenseC
variable {V : Type} [Fintype V] (D : V → V → Prop)
def row (x : V) := Finset.univ.filter (D x)
def walk (t : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧ ∀ i < t, D (f i) (f (i + 1))
def cycle (len : ℕ) : Prop :=
  ∃ f : Fin len → V, Function.Injective f ∧
    ∀ i, D (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
def J (i : ℕ) (Z : Finset V) :=
  Finset.univ.filter (fun v => ∃ t < i, ∃ z ∈ Z, walk D t z v)
def L (i : ℕ) (Z : Finset V) := J D i Z \ J D (i - 1) Z
def extOut (S : Finset V) :=
  Finset.univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, D x y)
def strong (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x = y ∨ ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧
    (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))
def Family (q r H : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun F : Finset V =>
    strong D F ∧ q + 1 ≤ F.card ∧ F.card ≤ r + H ∧ (extOut D F).card = r - 1)
def P (q r H : ℕ) (i : ℕ) (Z : Finset V) :=
  ((Family D q r H).filter (fun F => F ⊆ J D (i - 1) Z)).card
variable (wit : Finset V → ℕ → Option (Finset V))
def validWit (q r H : ℕ) : Prop :=
  (∀ (Z : Finset V) (j : ℕ) (F : Finset V), 2 ≤ j → wit Z j = some F →
    F ∈ Family D q r H ∧ F ⊆ L D (j - 1) Z ∧ extOut D F = L D j Z) ∧
  (∀ (Z : Finset V) (j : ℕ), 2 ≤ j →
    (∃ F ∈ Family D q r H, F ⊆ L D (j - 1) Z ∧ extOut D F = L D j Z) → (wit Z j).isSome = true)
def A (i : ℕ) (Z : Finset V) :=
  ((Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)).card
def B4 (q r H T : ℕ) (F : Finset V) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ T →
    i * r - 1 ≤ (J D i (extOut D F)).card + A wit i (extOut D F) ∧
    (J D i (extOut D F)).card + P D q r H i (extOut D F) ≤ i * r - 1 + H
def presc (T : ℕ) (F E : Finset V) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ T - 1 ∧ wit (extOut D F) (p + 1) = some E
end DenseC
end

noncomputable section
open scoped Classical
namespace DenseC
variable {V : Type} [Fintype V] (D : V → V → Prop)
def R (t : ℕ) (v : V) :=
  Finset.univ.filter (fun w => ∃ d ∈ Finset.Icc 1 t, walk D d v w)
def U (t : ℕ) (F : Finset V) :=
  Finset.univ.filter (fun v => F ⊆ R D (t - 1) v)
def retained (q r H T : ℕ) (F : Finset V) : Prop :=
  (J D T (extOut D F)).card + P D q r H T (extOut D F) < T * r - 1 + H
def FullBound (q r H C : ℕ) : Prop :=
  ∀ F ∈ Family D q r H, (F.filter (fun v => ¬ (extOut D F ⊆ row D v))).card ≤ C
def ReturnBound (q r H T : ℕ) : Prop :=
  ∀ F ∈ Family D q r H, Disjoint F (J D (T + 2) (extOut D F))
def DisjFamily (q r H : ℕ) : Prop :=
  ∀ F ∈ Family D q r H, ∀ E ∈ Family D q r H, F ≠ E → Disjoint F E
def GainBound (q r H s : ℕ) (t₁ t₂ : ℕ) : Prop :=
  ∀ gain : V → ℕ,
    (∀ v : V, (∀ F ∈ Family D q r H, v ∉ F) →
      q * r + gain v ≤ (R D t₁ v).card + (R D t₂ v).card +
        ((Family D q r H).filter (fun F => v ∈ U D t₁ F)).card +
        ((Family D q r H).filter (fun F => v ∈ U D t₂ F)).card) →
    (∑ v ∈ Finset.univ.filter (fun v => ∀ F ∈ Family D q r H, v ∉ F), gain v) ≤
      (s - 1) * q * (Family D q r H).card
variable (wit : Finset V → ℕ → Option (Finset V))
def u (r : ℕ) (i : ℕ) (Z : Finset V) : ℤ :=
  ((J D i Z).card : ℤ) + (A wit i Z : ℤ) - (((i - 1) * r + Z.card : ℕ) : ℤ)
def SeedSurplus (r H T : ℕ) : Prop :=
  ∀ (Z : Finset V), 1 ≤ Z.card → Z.card ≤ r →
    ∀ (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ T + 1 →
      0 ≤ u D wit r i Z ∧ min (H : ℤ) (u D wit r i Z) ≤ u D wit r j Z
end DenseC
end

namespace DenseC

open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop}

omit [Fintype V] in
theorem arc_join {x y z : V} {a b : ℕ}
    (ha : walk D a x y) (hb : walk D b y z) : walk D (a+b) x z := by
  obtain ⟨f, hf, hf', hfd⟩ := ha
  obtain ⟨g, hg, hg', hgd⟩ := hb
  refine ⟨fun i => if i < a then f i else g (i-a), ?_, ?_, ?_⟩
  · dsimp only
    split
    · exact hf
    · have : a = 0 := by omega
      rw [this] at hf'
      simpa only [Nat.zero_sub] using hg.trans (hf'.symm.trans hf)
  · dsimp only
    rw [ite_eq_right (by omega), show a+b-a = b by omega, hg']
  · intro i hi
    dsimp only
    by_cases h : i < a
    · rw [ite_eq_left h]
      split
      · exact hfd i h
      · have hx : i+1 = a := by omega
        rw [hx, Nat.sub_self, hg, ← hf', ← hx]
        exact hfd i h
    · rw [ite_eq_right h, ite_eq_right (by omega), show i+1-a = (i-a)+1 by omega]
      exact hgd (i-a) (by omega)

omit [Fintype V] in
theorem arc_step {x y : V} (h : D x y) : walk D 1 x y := by
  refine ⟨fun i => if i = 0 then x else y, rfl, rfl, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact h

end DenseC

namespace DenseC

variable {V : Type} {D : V → V → Prop} {q : ℕ}

private theorem walk_segment {f : ℕ → V} {i j : ℕ} (hij : i < j)
    (he : f i = f j) (hstep : ∀ a < j, D (f a) (f (a+1))) :
    walk D (j-i) (f i) (f i) := by
  refine ⟨fun a => f (i+a),rfl,?_,?_⟩
  · change f (i+(j-i)) = f i
    rw [Nat.add_sub_of_le hij.le,he]
  · intro a ha
    exact hstep (i+a) (by omega)

theorem no_closed_walk (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    {t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) {x : V} (hw : walk D t x x) : False := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    obtain ⟨f,hstart,hend,hstep⟩ := hw
    have ht2 : 2 ≤ t := by
      by_contra! h
      have hone : t = 1 := by omega
      subst t
      have ha : D (f 0) (f 1) := hstep 0 (by decide)
      rw [hstart,hend] at ha
      exact hloop x ha
    have distinct (i j : ℕ) (hij : i < j) (hj : j < t) (he : f i = f j) : False := by
      exact ih (j-i) (by omega) (by omega) (by omega)
        (walk_segment hij he (fun a ha => hstep a (ha.trans hj)))
    apply hcyc t ht2 htq
    refine ⟨fun i => f i.val,?_,?_⟩
    · intro i j hij
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (distinct _ _ h j.isLt hij).elim
      · exact Fin.ext h
      · exact (distinct _ _ h i.isLt hij.symm).elim
    · intro i
      change D (f i.val) (f ((i.val+1) % t))
      have hi := hstep i.val i.isLt
      by_cases hb : i.val+1 < t
      · rw [Nat.mod_eq_of_lt hb]
        exact hi
      have he : i.val+1=t := by omega
      rw [he,hend] at hi
      rw [he,Nat.mod_self,hstart]
      exact hi

theorem small_sink (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    {S : Finset V} (hne : S.Nonempty) (hle : S.card ≤ q) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ D x y := by
  classical
  by_contra! h
  obtain ⟨z,hz⟩ := hne
  have hsucc : ∀ x : S, ∃ y : S, D x.val y.val := by
    intro x
    obtain ⟨y,hy,he⟩ := h x.val x.property
    exact ⟨⟨y,hy⟩,he⟩
  choose σ hs using hsucc
  let f : ℕ → S := fun i => σ^[i] ⟨z,hz⟩
  have step (i : ℕ) : D (f i).val (f (i+1)).val := by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact hs _
  obtain ⟨i,j,hij,hr⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (S.card+1) => f i.val) (by simp)
  have clash (a b : ℕ) (hab : a < b) (hb : b ≤ S.card) (he : f a = f b) : False := by
    have w := walk_segment (D:=D) (f:=fun n => (f n).val) hab
      (congrArg Subtype.val he) (fun i _ => step i)
    exact no_closed_walk hloop hcyc (t:=b-a) (by omega) (by omega) w
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt|hgt
  · exact clash i.val j.val hlt (by omega) hr
  · exact clash j.val i.val hgt (by omega) hr.symm

end DenseC

open scoped Classical

namespace DenseC

theorem wedge_A_le {V : Type} (wit : Finset V → ℕ → Option (Finset V))
    (Z : Finset V) (i : ℕ) :
    ((Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)).card ≤ i-1 := by
  apply le_trans (Finset.card_filter_le _ _)
  rw [Nat.card_Icc]
  omega

end DenseC

namespace DenseC
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {wit : Finset V → ℕ → Option (Finset V)}
  {q r H i j T : ℕ} {Z : Finset V}

theorem entry_mono (h : i ≤ j) : J D i Z ⊆ J D j Z := by
  intro x hx
  obtain ⟨t,ht,p⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht.trans_le h,p⟩

def Entries (wit : Finset V → ℕ → Option (Finset V)) (i : ℕ) (Z : Finset V) :=
  (Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)

noncomputable def Rooms (D : V → V → Prop) (q r H i : ℕ) (Z : Finset V) :=
  (Family D q r H).filter (fun F => F ⊆ J D (i - 1) Z)

def extracted (wit : Finset V → ℕ → Option (Finset V)) (Z : Finset V) (a : ℕ) :=
  (wit Z a).getD ∅

omit [Fintype V] in
theorem entry_extract {a : ℕ} (ha : a ∈ Entries wit j Z) :
    wit Z a = some (extracted wit Z a) := by
  have := (Finset.mem_filter.mp ha).2
  unfold extracted
  cases h : wit Z a with
  | none => simp [h] at this
  | some e => rfl

theorem entry_info (hw : validWit D wit q r H) {a : ℕ} (ha : a ∈ Entries wit j Z) :
    extracted wit Z a ∈ Rooms D q r H j Z ∧
      ∀ i, extracted wit Z a ∈ Rooms D q r H i Z → a ≤ i := by
  obtain ⟨h₂,hj⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hF,hL,_⟩ := hw.1 Z a _ h₂ (entry_extract ha)
  refine ⟨Finset.mem_filter.mpr ⟨hF,?_⟩,?_⟩
  · exact fun v hv => entry_mono (Nat.sub_le_sub_right hj 1) (Finset.mem_sdiff.mp (hL hv)).1
  · intro i hi
    have hl := (Finset.mem_filter.mp hF).2.2.1
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (extracted wit Z a).card by omega)
    by_contra hn
    exact (Finset.mem_sdiff.mp (hL hx)).2
      (entry_mono (show i-1 ≤ a-1-1 by omega) ((Finset.mem_filter.mp hi).2 hx))

theorem entry_inj (hw : validWit D wit q r H) {a b : ℕ}
    (ha : a ∈ Entries wit j Z) (hb : b ∈ Entries wit j Z)
    (he : extracted wit Z a = extracted wit Z b) : a = b := by
  have atIndex {p : ℕ} (hp : p ∈ Entries wit j Z) : p ∈ Entries wit p Z := by
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp₁).1,le_rfl⟩,hp₂⟩
  apply le_antisymm
  · apply (entry_info hw ha).2
    rw [he]
    exact (entry_info hw (atIndex hb)).1
  · apply (entry_info hw hb).2
    rw [← he]
    exact (entry_info hw (atIndex ha)).1

theorem entry_le_P (hw : validWit D wit q r H) (i : ℕ) (Z : Finset V) :
    A wit i Z ≤ P D q r H i Z := by
  change (Entries wit i Z).card ≤ (Rooms D q r H i Z).card
  exact Finset.card_le_card_of_injOn (extracted wit Z) (fun _ ha => (entry_info hw ha).1)
    (fun _ ha _ hb he => entry_inj hw ha hb he)

end DenseC

namespace DenseC
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {wit : Finset V → ℕ → Option (Finset V)}
  {q r H i j T : ℕ} {Z F : Finset V}

theorem entry_gap (hw : validWit D wit q r H) (hij : i ≤ j) (Z : Finset V) :
    P D q r H i Z + A wit j Z ≤ P D q r H j Z + A wit i Z := by
  have hs : Entries wit i Z ⊆ Entries wit j Z := by
    intro a ha
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₂,hi⟩ := Finset.mem_Icc.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₂,hi.trans hij⟩,he⟩
  have ht : Rooms D q r H i Z ⊆ Rooms D q r H j Z := by
    intro E hE
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_filter.mpr ⟨he,hi.trans (entry_mono (Nat.sub_le_sub_right hij 1))⟩
  have hi : (Entries wit j Z \ Entries wit i Z).card ≤
      (Rooms D q r H j Z \ Rooms D q r H i Z).card := by
    apply Finset.card_le_card_of_injOn (extracted wit Z)
    · intro a ha
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hex,himpl⟩ := entry_info hw hp
      refine Finset.mem_sdiff.mpr ⟨hex,fun h => hn ?_⟩
      obtain ⟨hl,he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1,himpl i h⟩,he⟩
    · exact fun _ ha _ hb he =>
        entry_inj hw (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 he
  change (Rooms D q r H i Z).card + (Entries wit j Z).card ≤
    (Rooms D q r H j Z).card + (Entries wit i Z).card
  have h₁ := Finset.card_sdiff_add_card_eq_card hs
  have h₂ := Finset.card_sdiff_add_card_eq_card ht
  omega

theorem entry_retained (hw : validWit D wit q r H)
    (hs : SeedSurplus D wit r H T) (hr : 2 ≤ r) (ht : 1 ≤ T)
    (hf : F ∈ Family D q r H) (h : retained D q r H T F) :
    B4 D wit q r H T F ∧ P D q r H T (extOut D F) ≤ A wit T (extOut D F) + H := by
  have hc := (Finset.mem_filter.mp hf).2.2.2.2
  have hh := hs (extOut D F) (by omega) (by omega)
  have heq (a : ℕ) (ha : 1 ≤ a) : (a-1)*r + (extOut D F).card = a*r-1 := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right r ha
    rw [one_mul] at this
    omega
  have hl := entry_le_P hw T (extOut D F)
  have ht₀ := (hh T T ht le_rfl (by omega)).1
  unfold retained at h
  unfold u at ht₀
  rw [heq T ht] at ht₀
  refine ⟨?_, by omega⟩
  intro a ha hat
  obtain ⟨ha₀,ha₁⟩ := hh a T ha hat (by omega)
  have hgap := entry_gap hw hat (extOut D F)
  unfold u at ha₀ ha₁
  rw [heq a ha] at ha₀ ha₁
  rw [heq T ht] at ha₁
  constructor
  · omega
  · omega

end DenseC

namespace DenseC
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {wit : Finset V → ℕ → Option (Finset V)} {q r H T : ℕ} {F : Finset V}

def link (D : V → V → Prop) (wit : Finset V → ℕ → Option (Finset V))
    (T : ℕ) (F E : Finset V) := ∃ a, presc D wit T F E a

theorem link_loss (hw : validWit D wit q r H) (hs : SeedSurplus D wit r H T)
    (hr : 2 ≤ r) (ht : 1 ≤ T) (hF : F ∈ Family D q r H) (h : retained D q r H T F) :
    ((Family D q r H).filter (fun E => ¬ link D wit T F E)).card ≤
      (Family D q r H).card - P D q r H T (extOut D F) + H := by
  have hcount : A wit T (extOut D F) ≤
      ((Family D q r H).filter (fun E => link D wit T F E)).card := by
    change (Entries wit T (extOut D F)).card ≤ _
    apply Finset.card_le_card_of_injOn (extracted wit (extOut D F))
    · intro a ha
      have hf := (Finset.mem_filter.mp (entry_info hw ha).1).1
      obtain ⟨ha₂,hat⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      refine Finset.mem_filter.mpr ⟨hf, a-1, by omega, by omega, ?_⟩
      rw [show a-1+1 = a by omega]
      exact entry_extract ha
    · exact fun _ ha _ hb he => entry_inj hw ha hb he
  have hgap := (entry_retained hw hs hr ht hF h).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := Family D q r H)
    (fun E => link D wit T F E)
  omega

end DenseC

namespace DenseC

open scoped Classical

variable {V : Type} {D : V → V → Prop} {q : ℕ} {F : Finset V}

theorem chain_steps (hstrong : strong D F) (hlarge : 1 < F.card)
    (x : V) (hx : x ∈ F) :
    (∃ z ∈ F, D x z) ∧ (∃ z ∈ F, D z x) := by
  obtain ⟨y,hy,hne⟩ := Finset.exists_mem_ne hlarge x
  obtain h | ⟨m,hm,f,hf,_,hmem,hedge⟩ := hstrong x hx y hy
  · exact (hne h.symm).elim
  obtain h | ⟨n,hn,g,_,hg,hmem',hedge'⟩ := hstrong y hy x hx
  · exact (hne h).elim
  refine ⟨⟨f 1, hmem 1 (by omega), ?_⟩, ⟨g (n-1), hmem' (n-1) (by omega), ?_⟩⟩
  · rw [← hf]
    exact hedge 0 hm
  · have h := hedge' (n-1) (by omega)
    rwa [show n-1+1=n by omega, hg] at h

private theorem chain_build {A : V → V → Prop} {x : V} (hx : x ∈ F)
    (hs : ∀ y ∈ F, ∃ z ∈ F, A y z) :
    ∃ f : ℕ → V, f 0 = x ∧ (∀ i, f i ∈ F) ∧ ∀ i, A (f i) (f (i+1)) := by
  have hh (y : ↥F) : ∃ z : ↥F, A y.val z.val := by
    obtain ⟨z,hz,h⟩ := hs _ y.property
    exact ⟨⟨z,hz⟩,h⟩
  choose next hn using hh
  let g : ℕ → ↥F := Nat.rec ⟨x,hx⟩ (fun _ v => next v)
  exact ⟨fun i => (g i).val, rfl, fun i => (g i).property, fun i => hn (g i)⟩

private theorem chain_rev {f : ℕ → V} (hs : ∀ i, D (f (i+1)) (f i)) {a b : ℕ}
    (hle : a ≤ b) : walk D (b-a) (f b) (f a) := by
  refine ⟨fun i => f (b-i), rfl, ?_, ?_⟩
  · dsimp only
    rw [show b-(b-a)=a by omega]
  · intro i hi
    have h := hs (b-(i+1))
    rwa [show b-(i+1)+1=b-i by omega] at h

private theorem chain_fwd {f : ℕ → V} (hs : ∀ i, D (f i) (f (i+1))) {a b : ℕ}
    (hle : a ≤ b) : walk D (b-a) (f a) (f b) := by
  refine ⟨fun i => f (a+i), rfl, ?_, fun i _ => hs (a+i)⟩
  dsimp only
  rw [show a+(b-a)=b by omega]

variable [Fintype V]

theorem row_core_upper (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hstrong : strong D F) (hlarge : q+1 ≤ F.card) {x : V} (hx : x∈F) :
    ((row D x) ∩ F).card + q ≤ F.card := by
  by_cases h0 : q = 0
  · simpa only [h0, Nat.add_zero] using
      (Finset.card_le_card ((Finset.inter_subset_right : row D x ∩ F ⊆ F)))
  obtain ⟨f,hf,hm,hs⟩ := chain_build (A := fun y z => D z y) hx
    (fun y hy => (chain_steps hstrong (by omega) y hy).2)
  have distinct (a b : ℕ) (h : a < b) (hb : b < q) (he : f a = f b) : False := by
    have hw := chain_rev hs h.le
    rw [he] at hw
    exact no_closed_walk hloop hcyc (by omega) (by omega) hw
  let S := (Finset.range q).image f
  have hS : S.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i j h (Finset.mem_range.mp hj) he).elim
    · exact h
    · exact (distinct j i h (Finset.mem_range.mp hi) he.symm).elim
  have hsub : S ⊆ F \ (row D x ∩ F) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sdiff.mpr ⟨hm i, ?_⟩
    intro h
    have hd := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
    have hrev := chain_rev hs (Nat.zero_le i)
    rw [hf] at hrev
    have hh := Finset.mem_range.mp hi
    exact no_closed_walk hloop hcyc (by omega) (by omega) (arc_join (arc_step hd) hrev)
  have hbound := Finset.card_le_card hsub
  have hsub' := (Finset.inter_subset_right : row D x ∩ F ⊆ F)
  rw [hS, Finset.card_sdiff_of_subset hsub'] at hbound
  omega

theorem reach_core_lower (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hstrong : strong D F) (hlarge : q+1 ≤ F.card) {x : V} (hx : x∈F)
    {t : ℕ} (ht : t ≤ q) : t ≤ ((R D t x) ∩ F).card := by
  by_cases h0 : t = 0
  · exact h0 ▸ Nat.zero_le _
  obtain ⟨f,hf,hm,hs⟩ := chain_build (A := D) hx
    (fun y hy => (chain_steps hstrong (by omega) y hy).1)
  have distinct (a b : ℕ) (h : a < b) (hb : b ≤ t) (he : f a = f b) : False := by
    have hw := chain_fwd hs h.le
    rw [he] at hw
    exact no_closed_walk hloop hcyc (by omega) (by omega) hw
  let S := (Finset.Icc 1 t).image f
  have hS : S.card = t := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i j h (Finset.mem_Icc.mp hj).2 he).elim
    · exact h
    · exact (distinct j i h (Finset.mem_Icc.mp hi).2 he.symm).elim
  have hsub : S ⊆ R D t x ∩ F := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have hw := chain_fwd hs (Nat.zero_le i)
    rw [hf, Nat.sub_zero] at hw
    refine Finset.mem_inter.mpr ⟨?_, hm i⟩
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, hw⟩
  exact hS.ge.trans (Finset.card_le_card hsub)

end DenseC

namespace DenseC

open scoped Classical

variable {V : Type} {D : V → V → Prop} {q r H C T : ℕ} {F : Finset V}

/-- A 2-outregular lower bound on a graph that projects to the original graph. -/
private theorem two_lift_bound {Z : Type} [Fintype Z] [Nonempty Z]
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (π : Z → V) (h : ∀ x : Z, ∃ y z : Z, y ≠ z ∧ D (π x) (π y) ∧ D (π x) (π z)) :
    2*q+1 ≤ Fintype.card Z := by
  let A := fun x y : Z => D (π x) (π y)
  have hd (x : Z) : 2 ≤ (Finset.univ.filter (A x)).card := by
    obtain ⟨y,z,hyz,hxy,hxz⟩ := h x
    exact Finset.one_lt_card.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩,
      z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, hyz⟩
  obtain ⟨m, hm, hbound, f, _, he⟩ :=
    Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination Z A
      ⟨by decide, fun x => hloop (π x), hd⟩
  by_contra hn
  let g : ℕ → V := fun i => π (f ⟨i % m,Nat.mod_lt _ (by omega)⟩)
  have hw : walk D m (g 0) (g 0) := by
    refine ⟨g, rfl, ?_, ?_⟩
    · simp only [g, Nat.mod_self, Nat.zero_mod]
    · intro i hi
      have hs := he ⟨i,hi⟩
      dsimp only [g]
      simp only [Nat.mod_eq_of_lt hi]
      exact hs
  exact no_closed_walk hloop hcyc (by omega) (by omega) hw

variable [Fintype V]

private theorem bad_two (hr : 2 ≤ r) (hdeg : ∀ x, r ≤ (row D x).card)
    (hsize : (extOut D F).card = r-1) {x : V} (hx : x ∈ F)
    (hbad : ¬ extOut D F ⊆ row D x) :
    2 ≤ (row D x ∩ F).card := by
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hbad
  have hsub : row D x ⊆ (row D x ∩ F) ∪ (extOut D F).erase z := by
    intro y hy
    by_cases hf : y ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy,hf⟩)
    refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
    · rintro rfl
      exact hz' hy
    · simp only [extOut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hf,x,hx,(Finset.mem_filter.mp hy).2⟩
  have h := (hdeg x).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  rw [Finset.card_erase_of_mem hz, hsize] at h
  omega

theorem core_full (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hdeg : ∀ x, r ≤ (row D x).card) (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hnum : 2*(r+H) ≤ 2*q+C) : FullBound D q r H C := by
  intro F hF
  obtain ⟨hs,hlo,hhi,hsize⟩ := (Finset.mem_filter.mp hF).2
  let G := F.filter (fun x => extOut D F ⊆ row D x)
  have hex (x : ↥G) : ∃ z : ↥F, D x.val z.val := by
    obtain ⟨z,hz,hd⟩ := (chain_steps hs (by omega) x.val
      (Finset.mem_filter.mp x.property).1).1
    exact ⟨⟨z,hz⟩,hd⟩
  choose next hnext using hex
  let π : ↥F ⊕ ↥G → V := Sum.elim (fun x => x.val) (fun x => (next x).val)
  have hπ (x : ↥F ⊕ ↥G) : π x ∈ F := by
    cases x with
    | inl x => exact x.property
    | inr x => exact (next x).property
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let : Nonempty (↥F ⊕ ↥G) := ⟨Sum.inl ⟨x,hx⟩⟩
  have h := two_lift_bound hloop hcyc π (by
    intro z
    by_cases hf : extOut D F ⊆ row D (π z)
    · let y : ↥G := ⟨π z, Finset.mem_filter.mpr ⟨hπ z,hf⟩⟩
      exact ⟨Sum.inl (next y), Sum.inr y, by simp, hnext y, hnext y⟩
    · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (bad_two hr hdeg hsize (hπ z) hf)
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_inter.mp ha
      obtain ⟨hb₁,hb₂⟩ := Finset.mem_inter.mp hb
      exact ⟨Sum.inl ⟨a,ha₂⟩, Sum.inl ⟨b,hb₂⟩, by simp [hab],
        (Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp hb₁).2⟩)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at h
  have hc := Finset.card_filter_add_card_filter_not (s := F)
    (fun v => extOut D F ⊆ row D v)
  dsimp only [G] at h
  omega

end DenseC

namespace DenseC
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop}
  {q r H C T : ℕ} {F E : Finset V}

private theorem full_among (hfull : FullBound D q r H C) (hf : F ∈ Family D q r H)
    {S : Finset V} (hsub : S ⊆ F) (hsize : C < S.card) :
    ∃ z ∈ S, extOut D F ⊆ row D z := by
  by_contra! h
  have hh : S ⊆ F.filter (fun v => ¬ extOut D F ⊆ row D v) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨hsub hz, h z hz⟩
  exact Nat.not_lt_of_ge ((Finset.card_le_card hh).trans (hfull F hf)) hsize

theorem core_full_exit (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hfull : FullBound D q r H C) (hc : C+1 ≤ q)
    (hf : F ∈ Family D q r H) {x z : V} (hx : x ∈ F) (hz : z ∈ extOut D F) :
    ∃ t, 1 ≤ t ∧ t ≤ C+2 ∧ walk D t x z := by
  obtain ⟨hs,hlarge,_⟩ := (Finset.mem_filter.mp hf).2
  have hh := reach_core_lower hloop hcyc hs hlarge hx hc
  obtain ⟨y,hy,hf'⟩ := full_among hfull hf Finset.inter_subset_right hh
  have hreach := (Finset.mem_inter.mp hy).1
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hreach
  obtain ⟨t,ht,hw⟩ := hreach
  have hd := (Finset.mem_filter.mp (hf' hz)).2
  exact ⟨t+1, by omega, Nat.succ_le_succ (Finset.mem_Icc.mp ht).2,
    arc_join hw (arc_step hd)⟩

theorem core_return (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hfull : FullBound D q r H C) (hnum : C+T+3 ≤ q) :
    ReturnBound D q r H T := by
  intro F hf
  refine Finset.disjoint_left.mpr ?_
  intro x hx hj
  simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨t,ht,z,hz,hw⟩ := hj
  obtain ⟨n,hn,hn',he⟩ := core_full_exit hloop hcyc hfull (by omega) hf hx hz
  exact no_closed_walk hloop hcyc (by omega) (by omega) (arc_join he hw)

private theorem core_inside (hs : strong D F) {x : V} (hx : x ∈ F) (he : x ∈ E)
    (hn : ∀ z ∈ F, z ∉ extOut D E) : F ⊆ E := by
  intro y hy
  obtain h | ⟨t,_,f,hf,hf',hm,hd⟩ := hs x hx y hy
  · exact h ▸ he
  have aux (i : ℕ) (hi : i ≤ t) : f i ∈ E := by
    induction i with
    | zero => rwa [hf]
    | succ i ih =>
      by_contra h
      apply hn (f (i+1)) (hm _ hi)
      simp only [extOut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h,f i,ih (by omega),hd i hi⟩
  simpa only [hf'] using aux t le_rfl

private theorem core_crossing (hfull : FullBound D q r H C) (hc : C ≤ q)
    (hf : F ∈ Family D q r H) (he : E ∈ Family D q r H)
    (hne : F ≠ E) {x : V} (hxf : x ∈ F) (hxe : x ∈ E) :
    ∃ z ∈ F, z ∈ extOut D E := by
  by_contra! hn
  obtain ⟨hs,hlarge,_,hfsize⟩ := (Finset.mem_filter.mp hf).2
  obtain ⟨hs',_,_,hesize⟩ := (Finset.mem_filter.mp he).2
  have hsub := core_inside hs hxf hxe hn
  obtain ⟨z,hz,hz'⟩ := full_among hfull he hsub (by omega)
  have hout : extOut D E ⊆ extOut D F := by
    intro y hy
    have hh := (Finset.mem_filter.mp hy).2.1
    simp only [extOut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hh (hsub h), z, hz, (Finset.mem_filter.mp (hz' hy)).2⟩
  have hEq := Finset.eq_of_subset_of_card_le hout (by omega)
  apply hne
  refine Finset.Subset.antisymm hsub (core_inside hs' hxe hxf ?_)
  intro w hw
  rw [← hEq]
  exact fun h => (Finset.mem_filter.mp h).2.1 hw

theorem core_disjoint (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hfull : FullBound D q r H C) (hnum : 2*C+4 ≤ q) :
    DisjFamily D q r H := by
  intro F hf E he hne
  refine Finset.disjoint_left.mpr ?_
  intro x hxf hxe
  obtain ⟨y,hy,hy'⟩ := core_crossing hfull (by omega) hf he hne hxf hxe
  obtain ⟨z,hz,hz'⟩ := core_crossing hfull (by omega) he hf hne.symm hxe hxf
  obtain ⟨m,hm,hm',hma⟩ := core_full_exit hloop hcyc hfull (by omega) hf hy hz'
  obtain ⟨n,hn,hn',hnb⟩ := core_full_exit hloop hcyc hfull (by omega) he hz hy'
  exact no_closed_walk hloop hcyc (by omega) (by omega) (arc_join hma hnb)

end DenseC

namespace DenseC

open scoped Classical

theorem reach_total {V : Type} [Fintype V] {D : V → V → Prop} {q r t b : ℕ}
    (hcard : Fintype.card V ≤ q*r) (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l) (htb : t+b=q) :
    (∑ v : V, ((R D t v).card + (R D b v).card)) + Fintype.card V ≤
      Fintype.card V * (q*r) := by
  let B : V → Finset V := fun v => Finset.univ.filter (fun w => v ∈ R D b w)
  have inv (v w : V) : w ∈ B v ↔ v ∈ R D b w := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  have out (v w : V) (k : ℕ) (h : w ∈ R D k v) :
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ walk D i v w := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at h
    obtain ⟨i,⟨hi,hi'⟩,hw⟩ := h
    exact ⟨i,hi,hi',hw⟩
  have bound (v : V) : (R D t v).card + (B v).card + 1 ≤ q*r := by
    have hd : Disjoint (R D t v) (B v) := by
      refine Finset.disjoint_left.mpr ?_
      intro w hw hz
      obtain ⟨i,hi,hi',h₁⟩ := out v w t hw
      obtain ⟨j,hj,hj',h₂⟩ := out w v b ((inv v w).mp hz)
      exact no_closed_walk hloop hcyc (by omega) (by omega) (arc_join h₁ h₂)
    have hn : v ∉ R D t v ∪ B v := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i,hi,hi',hw⟩ := out v v t h
        exact no_closed_walk hloop hcyc hi (by omega) hw
      · obtain ⟨i,hi,hi',hw⟩ := out v v b ((inv v v).mp h)
        exact no_closed_walk hloop hcyc hi (by omega) hw
    rw [← Finset.card_union_of_disjoint hd, ← Finset.card_insert_of_notMem hn]
    exact (Finset.card_le_univ _).trans hcard
  have swap : (∑ v : V, (B v).card) = ∑ v : V, (R D b v).card := by
    simp only [B, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)
  simp only [Finset.sum_add_distrib, swap, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at h
  rwa [Finset.sum_add_distrib]

end DenseC

namespace DenseC

open scoped Classical
open Finset

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {q s r H T C K : ℕ}

theorem dens_exit {F : Finset V} {t : ℕ} {x y : V} (hx : x ∈ F)
    (hy : y ∉ F) (hw : walk D t x y) :
    ∃ d < t, ∃ z ∈ extOut D F, walk D d z y := by
  induction t generalizing x with
  | zero =>
    obtain ⟨f,hx',hy',_⟩ := hw
    exact (hy (hy' ▸ (hx'.symm ▸ hx : f 0 ∈ F))).elim
  | succ t ih =>
    obtain ⟨f,hx',hy',hfd⟩ := hw
    have hs : walk D t (f 1) y :=
      ⟨fun j => f (j+1),rfl,hy',fun j hj => hfd (j+1) (by omega)⟩
    by_cases h : f 1 ∈ F
    · obtain ⟨d,hd,z,hz,hwz⟩ := ih h hs
      exact ⟨d,by omega,z,hz,hwz⟩
    · have h1 := hfd 0 (by omega)
      rw [hx'] at h1
      exact ⟨t,by omega,f 1,mem_filter.mpr ⟨mem_univ _,h,x,hx,h1⟩,hs⟩

theorem dens_cover (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬cycle D l) (hT : T ≤ q)
    (hdisj : DisjFamily D q r H)
    {F E : Finset V} (hF : F ∈ Family D q r H) (hE : E ∈ Family D q r H)
    {v : V} (hv : v ∈ F) (hu : v ∈ U D T E) :
    E ⊆ J D (T-1) (extOut D F) := by
  have hU := (mem_filter.mp hu).2
  have hne : F ≠ E := by
    rintro rfl
    have hR := hU hv
    simp only [R,mem_filter,mem_univ,true_and] at hR
    obtain ⟨d,hd,hw⟩ := hR
    have hd' := mem_Icc.mp hd
    exact no_closed_walk hloop hcyc hd'.1 (by omega) hw
  intro y hy
  have hR := hU hy
  simp only [R,mem_filter,mem_univ,true_and] at hR
  obtain ⟨d,hd,hw⟩ := hR
  have hny : y ∉ F := fun hh => disjoint_left.mp (hdisj _ hF _ hE hne) hh hy
  obtain ⟨l,hl,z,hz,hw'⟩ := dens_exit hv hny hw
  exact mem_filter.mpr ⟨mem_univ _,l,lt_of_lt_of_le hl (mem_Icc.mp hd).2,z,hz,hw'⟩

theorem dens_column (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬cycle D l) (hT : T ≤ q)
    (hdisj : DisjFamily D q r H)
    {E : Finset V} (hE : E ∈ Family D q r H) :
    (q+1)*((Family D q r H).filter (fun F => ¬ E ⊆ J D (T-1) (extOut D F))).card
      + (U D T E).card ≤ Fintype.card V := by
  let X := (Family D q r H).filter (fun F => ¬ E ⊆ J D (T-1) (extOut D F))
  have hp : (X : Set (Finset V)).PairwiseDisjoint (fun F => F) := by
    intro F hF G hG hne
    exact hdisj F (mem_filter.mp hF).1 G (mem_filter.mp hG).1 hne
  have hu : Disjoint (X.biUnion (fun F => F)) (U D T E) := by
    refine disjoint_left.mpr ?_
    intro v hv hu
    obtain ⟨F,hF,hvF⟩ := mem_biUnion.mp hv
    obtain ⟨hf,hn⟩ := mem_filter.mp hF
    exact hn (dens_cover hloop hcyc hT hdisj hf hE hvF hu)
  have hlo : (q+1)*X.card ≤ (X.biUnion (fun F => F)).card := by
    rw [card_biUnion hp,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun F hF => (mem_filter.mp (mem_filter.mp hF).1).2.2.1
  apply le_trans (Nat.add_le_add_right hlo _)
  rw [← card_union_of_disjoint hu]
  exact card_le_univ _

theorem dens_transpose {α : Type} (S : Finset α) (f : α → α → Prop) [DecidableRel f] :
    (∑ x ∈ S, (S.card - (S.filter (f x)).card)) =
      ∑ y ∈ S, (S.filter (fun x => ¬f x y)).card := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, if ¬f x y then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [sum_boole, Nat.cast_id]
      have := card_filter_add_card_filter_not (s := S) (f x)
      omega
    _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]

theorem dens_defect (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬cycle D l) (hT : T ≤ q)
    (hdisj : DisjFamily D q r H) :
    (q+1)*(∑ F ∈ Family D q r H, ((Family D q r H).card - P D q r H T (extOut D F))) +
        (∑ E ∈ Family D q r H, (U D T E).card) ≤
        (Family D q r H).card * Fintype.card V := by
  unfold P
  rw [dens_transpose (Family D q r H) (fun F E => E ⊆ J D (T-1) (extOut D F)),
      mul_sum,← sum_add_distrib,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun E hE => dens_column hloop hcyc hT hdisj hE)


theorem dens_num {M bad loss UT UK : ℕ} (hqs : 20000*s ≤ q) (hs : 2 ≤ s)
    (hr : r=q+s) (hH : H=8*s) (hC : C=20*s) (hK : 50*s≤K)
    (hcost : (q+1)*(q-2)*M + (q-C)*H*bad ≤ UT+UK)
    (hpair : UT+UK ≤ M*(q*r)) (hshort : UK ≤ M*(K*r+q))
    (hdef : (q+1)*loss + UT ≤ M*(q*r)) :
    5*bad ≤ M ∧ 10*loss ≤ 11*M*K := by
  subst r H C
  have hq : 2 ≤ q := by omega
  have hF : 5*(q*(q+s)) ≤ 5*((q+1)*(q-2)) + (q-20*s)*(8*s) := by
    zify [hq,show 20*s ≤ q by omega] at hqs hs ⊢
    nlinarith only [hqs,hs,mul_le_mul_of_nonneg_right hqs (by omega : (0:ℤ) ≤ s),
      mul_le_mul_of_nonneg_right hs (by omega : (0:ℤ) ≤ q),sq_nonneg ((s:ℤ)-2)]
  have hL : 10*(q*(q+s)+K*(q+s)+q) ≤ 10*((q+1)*(q-2)) + 11*K*(q+1) := by
    zify [hq] at hqs hs hK ⊢
    nlinarith only [hqs,hs,hK,mul_le_mul_of_nonneg_right hqs (by omega : (0:ℤ) ≤ K),
      mul_le_mul_of_nonneg_right hK (by omega : (0:ℤ) ≤ q),
      mul_le_mul_of_nonneg_right hs (by omega : (0:ℤ) ≤ q)]
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (q-20*s)*(8*s) by
      exact Nat.mul_pos (by omega) (by omega))
    nlinarith only [hcost,hpair,Nat.mul_le_mul_right M hF]
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q+1 by omega)
    have hlo : (q+1)*(q-2)*M ≤ UT+UK := by omega
    nlinarith only [hlo,hdef,hshort,Nat.mul_le_mul_right M hL]


theorem dens_mass (hqs : 20000*s ≤ q) (hs : 2 ≤ s)
    (hr : r=q+s) (hH : H=8*s) (hC : C=20*s) (hK : 50*s≤K) (hT : T ≤ q)
    (hcard : Fintype.card V ≤ q*r)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬cycle D l)
    (hdisj : DisjFamily D q r H)
    (hcost : (q+1)*(q-2)*(Family D q r H).card +
      (q-C)*H*((Family D q r H).filter (fun E => ¬retained D q r H T E)).card ≤
      ∑ E ∈ Family D q r H, ((U D T E).card + (U D K E).card))
    (hpair : ∀ E ∈ Family D q r H, (U D T E).card+(U D K E).card ≤ q*r)
    (hshort : ∀ E ∈ Family D q r H, (U D K E).card ≤ K*r+q) :
    5*((Family D q r H).filter (fun E => ¬retained D q r H T E)).card ≤ (Family D q r H).card ∧
    10*(∑ F ∈ Family D q r H, ((Family D q r H).card - P D q r H T (extOut D F))) ≤
      11*(Family D q r H).card*K := by
  have hp := sum_le_sum hpair
  have hk := sum_le_sum hshort
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hp
  rw [sum_const,smul_eq_mul] at hk
  rw [sum_add_distrib] at hcost
  have hd := (dens_defect hloop hcyc hT hdisj).trans
    (Nat.mul_le_mul_left (Family D q r H).card hcard)
  exact dens_num hqs hs hr hH hC hK hcost hp hk hd

end DenseC

namespace DenseC

open scoped Classical
open Finset

theorem dens_upper {V : Type} [Fintype V] {D : V → V → Prop} {q r H : ℕ}
    (hcard : Fintype.card V ≤ q*r) (hdisj : DisjFamily D q r H) (hr : 1 ≤ r) :
    (Family D q r H).card ≤ r-1 := by
  have hp : (Family D q r H : Set (Finset V)).PairwiseDisjoint (fun F => F) := by
    intro F hF E hE hne
    exact hdisj F hF E hE hne
  have hhi := (card_le_univ ((Family D q r H).biUnion (fun F => F))).trans hcard
  rw [card_biUnion hp] at hhi
  have hlo : (q+1)*(Family D q r H).card ≤ ∑ F ∈ Family D q r H, F.card := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun F hF => (mem_filter.mp hF).2.2.1
  by_contra! hh
  have h1 := Nat.mul_le_mul_left (q+1) (show r ≤ (Family D q r H).card by omega)
  rw [Nat.add_mul,one_mul] at h1
  omega

end DenseC

namespace DenseC

open scoped Classical
open Finset

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {wit : Finset V → ℕ → Option (Finset V)} {F : Finset V}
  {q r H T t b s : ℕ}

theorem dens_U_bound (hcard : Fintype.card V ≤ q*r) (hr : 2 ≤ r)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬cycle D l)
    (hw : SeedSurplus D wit r H T) (hret : ReturnBound D q r H T)
    (hF : F ∈ Family D q r H) (ht : 1 ≤ t) (hb : 1 ≤ b)
    (_htt : t ≤ T) (hbt : b ≤ T) (htb : t+b=q) :
    (U D t F).card + t + r ≤ t*r := by
  have hFq := (mem_filter.mp hF).2.2.1
  have hZ := (mem_filter.mp hF).2.2.2.2
  have hFJ : Disjoint F (J D (b+1) (extOut D F)) := by
    apply Disjoint.mono_right _ (hret F hF)
    intro x hx
    obtain ⟨d,hd,z,hz,hwz⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,d,by omega,z,hz,hwz⟩
  have hFU : Disjoint F (U D t F) := by
    refine disjoint_left.mpr ?_
    intro x hx hu
    have hR := (mem_filter.mp hu).2 hx
    simp only [R,mem_filter,mem_univ,true_and] at hR
    obtain ⟨d,hd,hwx⟩ := hR
    have hh := mem_Icc.mp hd
    exact no_closed_walk hloop hcyc hh.1 (by omega) hwx
  have hJU : Disjoint (J D (b+1) (extOut D F)) (U D t F) := by
    refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨d,hd,z,hz,hwz⟩ := (mem_filter.mp hx).2
    obtain ⟨y,hy,hyz⟩ := (mem_filter.mp hz).2.2
    have hR := (mem_filter.mp hu).2 hy
    simp only [R,mem_filter,mem_univ,true_and] at hR
    obtain ⟨l,hl,hxy⟩ := hR
    have hh := mem_Icc.mp hl
    exact no_closed_walk hloop hcyc (t:=1+d+l) (by omega) (by omega)
      (arc_join (arc_join (arc_step hyz) hwz) hxy)
  have hsum := (card_le_univ (F ∪ J D (b+1) (extOut D F) ∪ U D t F)).trans hcard
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hFU,hJU⟩),
    card_union_of_disjoint hFJ,← htb,Nat.add_mul] at hsum
  have hsur := (hw (extOut D F) (by omega) (by omega) (b+1) (b+1)
    (by omega) (by omega) (by omega)).1
  unfold u at hsur
  rw [Nat.add_sub_cancel,hZ] at hsur
  have hA : A wit (b+1) (extOut D F) ≤ b+1-1 := wedge_A_le _ _ _
  omega

theorem dens_U_pair (hcard : Fintype.card V ≤ q*r) (hr : 2 ≤ r)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬cycle D l)
    (hw : SeedSurplus D wit r H T) (hret : ReturnBound D q r H T)
    (hF : F ∈ Family D q r H) (ht : 1 ≤ t) (hb : 1 ≤ b)
    (htt : t ≤ T) (hbt : b ≤ T) (htb : t+b=q)
    (hrs : r=q+s) (hs : 2 ≤ s) :
    (U D t F).card + (U D b F).card ≤ (q+1)*(q-2)+(s-1)*q := by
  have ht' := dens_U_bound hcard hr hloop hcyc hw hret hF ht hb htt hbt htb
  have hb' := dens_U_bound hcard hr hloop hcyc hw hret hF hb ht hbt htt (by omega)
  have hsum : t*r+b*r = q*r := by rw [← Nat.add_mul,htb]
  have hi : q*r ≤ (q+1)*(q-2)+(s-1)*q + q + 2*r := by
    zify [show 2 ≤ q by omega,show 1 ≤ s by omega] at hrs hr hs ⊢
    nlinarith only [hrs,hr,hs,congrArg (fun u : ℤ => u*q) hrs]
  omega

end DenseC

namespace DenseC

theorem order_four {α : Type} {W : Finset α} {p : α → ℕ} {K : ℕ}
    (hw : W.card = 4)
    (hfar : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → p a + K + 1 < p b ∨ p b + K + 1 < p a) :
    ∃ A B C D : α, A ∈ W ∧ B ∈ W ∧ C ∈ W ∧ D ∈ W ∧
      p A < p B ∧ p B + K + 1 < p C ∧ p C < p D := by
  classical
  obtain ⟨A,hA,hminA⟩ := Finset.exists_min_image W p (Finset.card_pos.mp (by omega))
  have hw₁ : (W.erase A).card = 3 := by rw [Finset.card_erase_of_mem hA,hw]
  obtain ⟨B,hB,hminB⟩ := Finset.exists_min_image (W.erase A) p (Finset.card_pos.mp (by omega))
  have hw₂ : ((W.erase A).erase B).card = 2 := by rw [Finset.card_erase_of_mem hB,hw₁]
  obtain ⟨C,hC,hminC⟩ := Finset.exists_min_image ((W.erase A).erase B) p (Finset.card_pos.mp (by omega))
  have hw₃ : (((W.erase A).erase B).erase C).card = 1 := by rw [Finset.card_erase_of_mem hC,hw₂]
  obtain ⟨D,hD⟩ := Finset.card_pos.mp (by omega : 0 < (((W.erase A).erase B).erase C).card)
  obtain ⟨hBA,hBW⟩ := Finset.mem_erase.mp hB
  obtain ⟨hCB,hC₁⟩ := Finset.mem_erase.mp hC
  have hCW := (Finset.mem_erase.mp hC₁).2
  obtain ⟨hDC,hD₂⟩ := Finset.mem_erase.mp hD
  have hDW := (Finset.mem_erase.mp (Finset.mem_erase.mp hD₂).2).2
  refine ⟨A,B,C,D,hA,hBW,hCW,hDW,?_,?_,?_⟩
  · have := hminA B hBW
    have h := hfar A hA B hBW hBA.symm
    omega
  · have := hminB C hC₁
    have h := hfar B hBW C hCW hCB.symm
    omega
  · have := hminC D hD₂
    have h := hfar C hCW D hDW hDC.symm
    omega

end DenseC

namespace DenseC

open scoped Classical
open Finset

theorem dens_cost_sum {V : Type} [Fintype V] (G : Finset (Finset V))
    (hdis : ∀ F ∈ G, ∀ E ∈ G, F ≠ E → Disjoint F E)
    (gain cost : V → ℕ) (bonus : Finset V → ℕ) (k m c : ℕ)
    (hext : ∀ v, (∀ F ∈ G, v ∉ F) → k + gain v ≤ cost v)
    (hint : ∀ F ∈ G, F.card*k + m + c * bonus F ≤ ∑ v ∈ F, cost v) :
    Fintype.card V*k + (∑ v ∈ Finset.univ.filter (fun v => ∀ F ∈ G, v ∉ F), gain v) +
    m*G.card + c*(∑ F ∈ G, bonus F) ≤ ∑ x : V, cost x := by
  let X := G.biUnion (fun F => F)
  let Y := Finset.univ.filter (fun v => ∀ F ∈ G, v ∉ F)
  have hp : (G : Set (Finset V)).PairwiseDisjoint (fun F => F) := by
    intro F hF E hE hne
    exact hdis F hF E hE hne
  have hxy : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro v hx hy
    obtain ⟨F,hF,hv⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hy).2 F hF hv
  have hu : X ∪ Y = Finset.univ := by
    apply eq_univ_of_forall
    intro v
    by_cases h : v ∈ X
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun F hF hv =>
      h (mem_biUnion.mpr ⟨F,hF,hv⟩)⟩)
  have he := sum_le_sum (s := Y) (fun v hv => hext v (mem_filter.mp hv).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at he
  have hi : X.card*k + m*G.card + c*(∑ F ∈ G, bonus F) ≤ ∑ v ∈ X, cost v := by
    unfold X
    rw [card_biUnion hp,sum_biUnion hp,sum_mul,mul_sum,mul_comm m,← smul_eq_mul,← sum_const,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum hint
  have hsize : Fintype.card V = X.card + Y.card := by
    rw [← card_union_of_disjoint hxy,hu,card_univ]
  change Fintype.card V*k+(∑ v ∈ Y, gain v)+m*G.card+c*(∑ F ∈ G, bonus F) ≤ _
  rw [hsize,Nat.add_mul,← hu,sum_union hxy]
  omega

end DenseC

namespace DenseC
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {q r H C T t b : ℕ}
  {wit : Finset V → ℕ → Option (Finset V)}

noncomputable def gainCov (D : V → V → Prop) (q r H t : ℕ) (x : V) :=
  ((Family D q r H).filter (fun F => x ∈ U D t F)).card

noncomputable def gainCost (D : V → V → Prop) (q r H t b : ℕ) (x : V) :=
  (R D t x).card + (R D b x).card + gainCov D q r H t x + gainCov D q r H b x

theorem gain_seed (hs : SeedSurplus D wit r H T) {Z : Finset V}
    (hz : 1 ≤ Z.card) (hzr : Z.card ≤ r) (ht : 1 ≤ t) (htt : t ≤ T + 1) :
    (t - 1)*r + Z.card ≤ (J D t Z).card + A wit t Z := by
  have hp := (hs Z hz hzr t t ht le_rfl htt).1
  unfold u at hp
  omega

theorem gain_J_sub {x : V} {Z : Finset V} (hz : Z ⊆ row D x) :
    J D t Z ⊆ R D t x := by
  intro y hy
  obtain ⟨i,hi,z,hz',hw⟩ := (Finset.mem_filter.mp hy).2
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨1+i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    arc_join (arc_step (Finset.mem_filter.mp (hz hz')).2) hw⟩

theorem gain_P_sub {x : V} {Z : Finset V} (hz : Z ⊆ row D x) :
    P D q r H t Z ≤ gainCov D q r H t x := by
  apply Finset.card_le_card
  intro E hE
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp hE
  exact Finset.mem_filter.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'.trans (gain_J_sub hz)⟩⟩

theorem gain_base (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hr : 1 ≤ r) (hdeg : ∀ x, r ≤ (row D x).card) (ht : 1 ≤ t) (htt : t ≤ T)
    (x : V) : t*r ≤ (R D t x).card + gainCov D q r H t x := by
  obtain ⟨Z,hz,hzc⟩ := Finset.exists_subset_card_eq (hdeg x)
  have h := gain_seed hs (Z:=Z) (by omega) (by omega) ht (by omega)
  rw [hzc,show (t-1)*r + r = t*r by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]] at h
  exact h.trans (Nat.add_le_add (Finset.card_le_card (gain_J_sub hz))
    ((entry_le_P hw _ _).trans (gain_P_sub hz)))

theorem gain_inner (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hret : ReturnBound D q r H T) {F : Finset V} (hF : F ∈ Family D q r H)
    {x : V} (hx : x ∈ F) {Z : Finset V} (hz : Z ⊆ row D x) (hzo : Z ⊆ extOut D F)
    (htq : t ≤ q) (htt : t ≤ T) : t + (J D t Z).card ≤ (R D t x).card := by
  have hfg := (Finset.mem_filter.mp hF).2
  have hir := reach_core_lower hloop hcyc hfg.1 hfg.2.1 hx htq
  have hdis : Disjoint (R D t x ∩ F) (J D t Z) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨i,hi,z,hz',hl⟩ := (Finset.mem_filter.mp hy').2
    exact Finset.disjoint_left.mp (hret F hF) (Finset.mem_inter.mp hy).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,by omega,z,hzo hz',hl⟩)
  apply (Nat.add_le_add_right hir _).trans
  rw [← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left (gain_J_sub hz))

theorem gain_thin (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hdeg : ∀ x, r ≤ (row D x).card) (hret : ReturnBound D q r H T) (hq : H+1 ≤ q)
    {F : Finset V} (hF : F ∈ Family D q r H) {x : V} (hx : x ∈ F)
    (ht : 1 ≤ t) (htq : t ≤ q) (htt : t ≤ T) :
    t*r+t ≤ (R D t x).card + gainCov D q r H t x + (F.card-q) := by
  obtain ⟨hst,hl,hu,hout⟩ := (Finset.mem_filter.mp hF).2
  let Z := row D x \ F
  have hz : Z ⊆ row D x := Finset.sdiff_subset
  have hzo : Z ⊆ extOut D F := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hy).2,
      x,hx,(Finset.mem_filter.mp (hz hy)).2⟩
  have hz' := Finset.card_le_card hzo
  have hxl := row_core_upper hloop hcyc hst hl hx
  have hzc : Z.card + (row D x ∩ F).card = (row D x).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdx := hdeg x
  have h₁ := gain_seed hs (Z:=Z) (by omega) (by omega) ht (by omega)
  have h₂ := (entry_le_P hw t Z).trans (gain_P_sub hz)
  have h₃ := gain_inner hloop hcyc hret hF hx hz hzo htq htt
  have h₄ : (t-1)*r + r = t*r := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  omega

theorem gain_full (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hr : 2 ≤ r) (hret : ReturnBound D q r H T) {F : Finset V} (hF : F ∈ Family D q r H)
    {x : V} (hx : x ∈ F) (hz : extOut D F ⊆ row D x) (ht : 1 ≤ t) (htq : t ≤ q)
    (htt : t ≤ T) {e : ℕ} (he : e = 0 ∨ t = T ∧ ¬ retained D q r H T F ∧ e = H) :
    t*r+t+e ≤ (R D t x).card + gainCov D q r H t x + 1 := by
  have hout := (Finset.mem_filter.mp hF).2.2.2.2
  have h₁ := gain_seed hs (Z:=extOut D F) (by omega) (by omega) ht (by omega)
  have h₂ := (entry_le_P hw t _).trans (gain_P_sub hz)
  have h₃ := gain_inner hloop hcyc hret hF hx hz (Finset.Subset.refl _) htq htt
  have h₄ : (t-1)*r + r = t*r := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  rcases he with he | ⟨htT,hbad,he⟩
  · omega
  · rw [← htT] at hbad
    unfold retained at hbad
    have h₅ := gain_P_sub (q:=q) (r:=r) (H:=H) (t:=t) hz
    omega

end DenseC

namespace DenseC
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {q r H C T t b : ℕ}
  {wit : Finset V → ℕ → Option (Finset V)}

theorem gain_arith {f e k val a : ℕ} (hl : q+1 ≤ f) (hc : 2*C+2 ≤ q) (ha : a ≤ C)
    (hv : f*(k + (q-2) + e) ≤ val + a*(2*(f-q-1)+e)) :
    f*k + (q+1)*(q-2) + (q-C)*e ≤ val := by
  have h₁ := Nat.mul_le_mul_right (2*(f-q-1)+e) ha
  have h₂ := Nat.mul_le_mul_right (f-q-1) (show 2*C ≤ q-2 by omega)
  have h₃ := Nat.mul_le_mul_right e (show q ≤ f by omega)
  have h₄ := congrArg (fun y => y*(q-2)) (show f-q-1 + (q+1) = f by omega)
  have h₅ := congrArg (fun y => y*e) (show q-C + C = q by omega)
  linarith only [hv,h₁,h₂,h₃,h₄,h₅]

theorem gain_core (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hdeg : ∀ x, r ≤ (row D x).card) (hret : ReturnBound D q r H T) (hq : H+1 ≤ q)
    (hr : 2 ≤ r) (hf : FullBound D q r H C) (hc : 2*C+2 ≤ q) (ht : 1 ≤ t)
    (hb : 1 ≤ b) (htt : t ≤ T) (hbt : b ≤ T) (htb : t+b=q)
    {F : Finset V} (hF : F ∈ Family D q r H) {e : ℕ}
    (he : e = 0 ∨ t = T ∧ ¬ retained D q r H T F ∧ e = H) :
    F.card*(q*r) + (q+1)*(q-2) + (q-C)*e ≤ ∑ x ∈ F, gainCost D q r H t b x := by
  have hl := (Finset.mem_filter.mp hF).2.2.1
  have htr : t*r + b*r = q*r := by rw [← Nat.add_mul, htb]
  have hpt (x : V) (hx : x ∈ F) :
      q*r + (q-2) + e ≤ gainCost D q r H t b x +
        (if ¬ (extOut D F ⊆ row D x) then 2*(F.card-q-1)+e else 0) := by
    unfold gainCost
    split
    · have h₁ := gain_thin hs hw hloop hcyc hdeg hret hq hF hx ht (by omega) htt
      have h₂ := gain_thin hs hw hloop hcyc hdeg hret hq hF hx hb (by omega) hbt
      omega
    · next hn =>
        have hz := not_not.mp hn
        have h₁ := gain_full hs hw hloop hcyc hr hret hF hx hz ht (by omega) htt he
        have h₂ := gain_full hs hw hloop hcyc hr hret hF hx hz hb (by omega) hbt
          (e:=0) (Or.inl rfl)
        omega
  apply gain_arith hl hc (hf F hF)
  have hh := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hh
  simpa only [Nat.mul_add] using hh

end DenseC

namespace DenseC
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {q r H C T t b : ℕ}
  {wit : Finset V → ℕ → Option (Finset V)}

theorem gain_cov_swap :
    (∑ v : V, gainCov D q r H t v) = ∑ F ∈ Family D q r H, (U D t F).card := by
  simp only [gainCov, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem gain_total (hcard : Fintype.card V ≤ q*r) (hloop : ∀ x, ¬ D x x)
    (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l) (htb : t+b=q) :
    (∑ v : V, gainCost D q r H t b v) + Fintype.card V ≤ Fintype.card V*(q*r) +
    ∑ F ∈ Family D q r H, ((U D t F).card + (U D b F).card) := by
  have hh := reach_total hcard hloop hcyc htb
  simp only [gainCost, Finset.sum_add_distrib, gain_cov_swap] at hh ⊢
  omega

theorem gain_global (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hdeg : ∀ x, r ≤ (row D x).card) (hret : ReturnBound D q r H T) (hq : H+1 ≤ q)
    (hr : 2 ≤ r) (hf : FullBound D q r H C) (hc : 2*C+2 ≤ q) (ht : 1 ≤ t)
    (hb : 1 ≤ b) (htt : t ≤ T) (hbt : b ≤ T) (htb : t+b=q)
    (hd : DisjFamily D q r H) (hcard : Fintype.card V ≤ q*r)
    (gain : V → ℕ) (bonus : Finset V → ℕ)
    (hext : ∀ x, (∀ F ∈ Family D q r H, x ∉ F) → q*r+gain x ≤ gainCost D q r H t b x)
    (he : ∀ F ∈ Family D q r H, bonus F = 0 ∨ t = T ∧ ¬retained D q r H T F ∧ bonus F = H) :
    Fintype.card V + (∑ v ∈ Finset.univ.filter (fun v => ∀ F ∈ Family D q r H, v ∉ F), gain v)
    + (q+1)*(q-2)*(Family D q r H).card + (q-C)*(∑ F ∈ Family D q r H, bonus F) ≤
    ∑ F ∈ Family D q r H, ((U D t F).card + (U D b F).card) := by
  have h₁ := dens_cost_sum _ hd gain (gainCost D q r H t b) bonus (q*r) ((q+1)*(q-2))
    (q-C) hext (fun F hF => gain_core hs hw hloop hcyc hdeg hret hq hr hf hc ht hb htt hbt htb hF (he F hF))
  have h₂ := gain_total (H:=H) hcard hloop hcyc htb
  omega

theorem gain_bound {s : ℕ} (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hdeg : ∀ x, r ≤ (row D x).card) (hret : ReturnBound D q r H T) (hq : H+1 ≤ q)
    (hr : 2 ≤ r) (hf : FullBound D q r H C) (hc : 2*C+2 ≤ q) (ht : 1 ≤ t)
    (hb : 1 ≤ b) (htt : t ≤ T) (hbt : b ≤ T) (htb : t+b=q)
    (hd : DisjFamily D q r H) (hcard : Fintype.card V ≤ q*r)
    (hrs : r = q+s) (hs₂ : 2 ≤ s) : GainBound D q r H s t b := by
  intro gain hext
  have h₁ := gain_global hs hw hloop hcyc hdeg hret hq hr hf hc ht hb htt hbt htb hd hcard
    gain (fun _ => 0) hext (fun _ _ => Or.inl rfl)
  have h₂ := Finset.sum_le_sum (s:=Family D q r H) (fun _ hF =>
    dens_U_pair hcard hr hloop hcyc hs hret hF ht hb htt hbt htb hrs hs₂)
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Nat.add_mul] at h₂
  omega

theorem gain_strength (hs : SeedSurplus D wit r H T) (hw : validWit D wit q r H)
    (hloop : ∀ x, ¬ D x x) (hcyc : ∀ l, 2 ≤ l → l ≤ q → ¬ cycle D l)
    (hdeg : ∀ x, r ≤ (row D x).card) (hret : ReturnBound D q r H T) (hq : H+1 ≤ q)
    (hr : 2 ≤ r) (hf : FullBound D q r H C) (hc : 2*C+2 ≤ q) (ht : 1 ≤ T)
    (hb : 1 ≤ b) (htt : T ≤ T) (hbt : b ≤ T) (htb : T+b=q)
    (hd : DisjFamily D q r H) (hcard : Fintype.card V ≤ q*r) :
    Fintype.card V + (q+1)*(q-2)*(Family D q r H).card +
    (q-C)*H*((Family D q r H).filter (fun F => ¬retained D q r H T F)).card ≤
    ∑ F ∈ Family D q r H, ((U D T F).card + (U D b F).card) := by
  have hext (x : V) (_ : ∀ F ∈ Family D q r H, x ∉ F) :
      q*r + 0 ≤ gainCost D q r H T b x := by
    have h₁ := gain_base hs hw (by omega) hdeg ht htt x
    have h₂ := gain_base hs hw (by omega) hdeg hb hbt x
    have h₃ : T*r + b*r = q*r := by rw [← Nat.add_mul,htb]
    unfold gainCost
    omega
  have h := gain_global hs hw hloop hcyc hdeg hret hq hr hf hc ht hb htt hbt htb hd hcard
    (fun _ => 0) (fun F => if ¬retained D q r H T F then H else 0) hext
    (by
      intro F _
      split
      · next hn => exact Or.inr ⟨rfl,hn,rfl⟩
      · exact Or.inl rfl)
  simp only [Finset.sum_const_zero, Nat.add_zero, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul] at h
  convert h using 2
  ring

end DenseC

namespace DenseC
open scoped Classical

theorem gain_nonempty {V : Type} [Fintype V] {D : V → V → Prop} {q r H C T b : ℕ}
    (hn : 0 < Fintype.card V)
    (h : Fintype.card V + (q+1)*(q-2)*(Family D q r H).card +
      (q-C)*H*((Family D q r H).filter (fun F => ¬retained D q r H T F)).card ≤
      ∑ F ∈ Family D q r H, ((U D T F).card + (U D b F).card)) :
    1 ≤ (Family D q r H).card := by
  by_contra! he
  have hf := Finset.card_eq_zero.mp (show (Family D q r H).card = 0 by omega)
  rw [hf,Finset.sum_empty] at h
  omega

end DenseC

namespace DenseC
open scoped Classical
open Finset

theorem prune_square {n l x b w : ℕ} (hw : b + l^2 ≤ w)
    (hc : (n+1) * w < (x+l)^2) : n*b < x^2 := by
  by_cases hn : n = 0
  · subst n
    have hx : 0 < x := by
      by_contra! z
      have : x = 0 := by omega
      rw [this, zero_add, zero_add, one_mul] at hc
      omega
    rw [zero_mul]
    positivity
  by_contra! he
  have hp : 0 < n := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left hc hp
  have h₂ := Nat.mul_le_mul_left (n*(n+1)) hw
  have h₃ := Nat.mul_le_mul_left (n+1) he
  have h₄ := two_mul_le_add_sq x (n*l)
  linarith only [h₁,h₂,h₃,h₄]

variable {α : Type} {S : Finset α} {R : α → α → Prop}
theorem select_clique (irr : ∀ a, ¬ R a a) (sym : ∀ a b, R a b → R b a)
    (w : α → ℕ) (n : ℕ) (S : Finset α)
    (bound : ∀ a ∈ S, (S.filter fun b => ¬ R a b).card ≤ w a)
    (density : n * (∑ x ∈ S, w x) < S.card ^ 2) :
    ∃ T ⊆ S, T.card = n+1 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → R a b := by
  induction n generalizing S with
  | zero =>
    have ne : S.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, card_empty] at density
      omega
    obtain ⟨x,hx⟩ := ne
    exact ⟨{x},singleton_subset_iff.mpr hx,card_singleton _, by simp⟩
  | succ n ih =>
    have ne : S.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at density
      omega
    obtain ⟨x,hx,hmin⟩ := S.exists_min_image w ne
    let U := S.filter (R x)
    let B := S.filter fun y => ¬ R x y
    have hB : B.card ^ 2 ≤ ∑ y ∈ B, w y := by
      rw [sq, ← smul_eq_mul]
      exact B.card_nsmul_le_sum w B.card fun y hy =>
        (bound x hx).trans (hmin y (mem_filter.mp hy).1)
    have hc : U.card + B.card = S.card := card_filter_add_card_filter_not _
    have hw : (∑ y ∈ U, w y) + B.card ^ 2 ≤ ∑ y ∈ S, w y :=
      (Nat.add_le_add (le_refl _) hB).trans_eq (sum_filter_add_sum_filter_not S (R x) w)
    rw [← hc] at density
    obtain ⟨T,ht,htn,hr⟩ := ih U (fun y hy =>
      (card_le_card (filter_subset_filter (fun b => ¬ R y b) (filter_subset (R x) S))).trans
        (bound y (mem_filter.mp hy).1)) (prune_square hw density)
    have hout : x ∉ T := fun h => irr x (mem_filter.mp (ht h)).2
    refine ⟨insert x T, insert_subset hx (ht.trans (filter_subset _ _)),
      by rw [card_insert_of_notMem hout,htn], ?_⟩
    intro y hy z hz hne
    rcases mem_insert.mp hy with rfl|hty <;> rcases mem_insert.mp hz with rfl|htz
    · exact (hne rfl).elim
    · exact (mem_filter.mp (ht htz)).2
    · exact sym _ _ (mem_filter.mp (ht hty)).2
    · exact hr y hty z htz hne

end DenseC

namespace DenseC
open scoped Classical
open Finset

theorem room_arith {K M G S L m : ℕ} (hk : 100 ≤ K) (hb : 24*K ≤ M)
    (hg : 4*M ≤ 5*G) (hcost : 10*L ≤ 13*M*K) (hm : G*m ≤ L) (he : S+m=G) :
    3 * (L + L + S * (2*K+3)) < S^2 := by
  have hmk : 3*m ≤ 5*K := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h (show 0<G by omega)
    linarith only [hh, hcost, hm, Nat.mul_le_mul_right K hg, Nat.zero_le (M*K)]
  have h₁ : 4*M ≤ 5*S + 9*K := by omega
  have h₂ : 17*K ≤ S := by omega
  have hp : 0 < K*K := Nat.mul_pos (by omega) (by omega)
  linarith only [hp,hcost,Nat.mul_le_mul_right K h₁, Nat.mul_le_mul_right K h₂,
    Nat.mul_le_mul_right S h₂, Nat.mul_le_mul_right S hk]

variable {α : Type}
noncomputable def misses (S : Finset α) (R : α → α → Prop) (x : α) :=
  (S.filter fun y => ¬ R x y).card

theorem miss_co (S : Finset α) (R : α → α → Prop) (x : α) :
    (S.filter (R x)).card + misses S R x = S.card := card_filter_add_card_filter_not _

theorem miss_sub {S G : Finset α} (h : S ⊆ G) (R : α → α → Prop) :
    (∑ x ∈ S, misses S R x) ≤ ∑ x ∈ G, misses G R x := by
  apply le_trans _ (Finset.sum_le_sum_of_subset h)
  exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ h)

theorem miss_flip (S : Finset α) (R : α → α → Prop) :
    (∑ x ∈ S, misses S (fun x y => R y x) x) = ∑ x ∈ S, misses S R x := by
  refine (dens_transpose S R).symm.trans ?_
  apply sum_congr rfl
  intro x _
  have := miss_co S R x
  omega

def linkedFar (R : α → α → Prop) (p : α → ℕ) (K : ℕ) (a b : α) :=
  R a b ∧ R b a ∧ (p a + K + 1 < p b ∨ p b + K + 1 < p a)

theorem miss_far {p : α → ℕ} {S : Finset α}
    (h : Set.InjOn p ↑S) (K : ℕ) (R : α → α → Prop) (a : α) :
    misses S (linkedFar R p K) a ≤
      misses S R a + misses S (fun x y => R y x) a + (2*K+3) := by
  let L := S.filter fun b => ¬ R a b
  let G := S.filter fun b => ¬ R b a
  let B := S.filter fun b => p b ∈ Finset.Icc (p a - (K+1)) (p a + K + 1)
  have hs : (S.filter fun b => ¬ linkedFar R p K a b) ⊆ L ∪ G ∪ B := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    by_cases hx : R a b
    · by_cases hy : R b a
      · have hna : ¬ p a+K+1 < p b := fun hz => h₂ ⟨hx,hy,Or.inl hz⟩
        have hnb : ¬ p b+K+1 < p a := fun hz => h₂ ⟨hx,hy,Or.inr hz⟩
        exact mem_union_right _ (mem_filter.mpr ⟨h₁,mem_Icc.mpr (by omega)⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h₁,hy⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h₁,hx⟩))
  have hbound : B.card ≤ 2*K+3 := by
    apply le_trans (Finset.card_le_card_of_injOn (s:=B)
      (t:=Finset.Icc (p a - (K+1)) (p a + K + 1)) p
      (fun _ hb => (mem_filter.mp hb).2) (h.mono (show (B : Set α) ⊆ ↑S from filter_subset _ _)))
    rw [Nat.card_Icc]
    omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hbound))

end DenseC

namespace DenseC
open scoped Classical
open Finset

theorem targets {α : Type} {G : Finset α} {p : α → ℕ} {K M : ℕ} {R : α → α → Prop}
    {a : α} (hk : 100 ≤ K) (hb : 24*K ≤ M) (hg : 4*M ≤ 5*G.card)
    (hcost : 10*(∑ x ∈ G, misses G R x) ≤ 13*M*K)
    (hmin : ∀ b ∈ G, misses G R a ≤ misses G R b)
    (h : Set.InjOn p ↑(G.filter (R a))) :
    ∃ W ⊆ G.filter (R a), W.card = 4 ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → linkedFar R p K x y := by
  let S := G.filter (R a)
  let B := ∑ x ∈ G, misses G R x
  have hm : G.card * misses G R a ≤ B := G.card_nsmul_le_sum (misses G R) _ hmin
  have hd := room_arith hk hb hg hcost hm (miss_co G R a)
  have hsubset : S ⊆ G := filter_subset _ _
  have htot : (∑ x ∈ S, misses S (linkedFar R p K) x) ≤ B + B + S.card*(2*K+3) := by
    apply le_trans (sum_le_sum (s:=S) (fun x _ => miss_far h K R x))
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,miss_flip S R]
    have hb' := miss_sub hsubset R
    exact Nat.add_le_add (Nat.add_le_add hb' hb') (le_refl _)
  have hirr : ∀ x, ¬ linkedFar R p K x x := by
    rintro x ⟨_,_,hv⟩
    omega
  have hsym : ∀ x y, linkedFar R p K x y → linkedFar R p K y x :=
    fun _ _ hxy => ⟨hxy.2.1,hxy.1,hxy.2.2.symm⟩
  exact select_clique hirr hsym (misses S (linkedFar R p K)) 3 S (fun _ _ => le_rfl)
    ((Nat.mul_le_mul_left 3 htot).trans_lt hd)

variable {V : Type} [Fintype V] {D : V → V → Prop} {wit : Finset V → ℕ → Option (Finset V)}
    {q r H T K m : ℕ}

theorem lost_total (hw : validWit D wit q r H) (hs : SeedSurplus D wit r H T)
    (hr : 2 ≤ r) (ht : 1 ≤ T) (hsmall : 5*H ≤ K)
    (hloss : 10*(∑ F ∈ Family D q r H, ((Family D q r H).card - P D q r H T (extOut D F))) ≤
      11*(Family D q r H).card*K) :
    let G := (Family D q r H).filter (retained D q r H T)
    10*(∑ F ∈ G, misses G (link D wit T) F) ≤ 13*(Family D q r H).card*K := by
  intro G
  let M := Family D q r H
  have hg : G ⊆ M := filter_subset _ _
  have hsum : (∑ F ∈ G, misses G (link D wit T) F) ≤
      ∑ F ∈ M, (M.card - P D q r H T (extOut D F) + H) := by
    apply le_trans _ (sum_le_sum_of_subset hg)
    apply sum_le_sum
    intro F hF
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hF
    exact (card_le_card (filter_subset_filter _ hg)).trans (link_loss hw hs hr ht h₁ h₂)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hsum
  unfold M at hsum
  linarith only [hsum,hloss,Nat.mul_le_mul_left (Family D q r H).card hsmall]

end DenseC

namespace DenseC
open scoped Classical
open Finset

theorem finish_split :
    ∀ {V : Type} [Fintype V] {D : V → V → Prop}
      {wit : Finset V → ℕ → Option (Finset V)} {q r H T K m : ℕ},
      validWit D wit q r H → SeedSurplus D wit r H T → 2 ≤ r → 1 ≤ T →
      100 ≤ K → 5*H ≤ K → K = 50*m → 1 ≤ (Family D q r H).card →
      5*((Family D q r H).filter (fun E => ¬retained D q r H T E)).card ≤
        (Family D q r H).card →
      10*(∑ F ∈ Family D q r H, ((Family D q r H).card - P D q r H T (extOut D F))) ≤
        11*(Family D q r H).card*K →
      (( (Family D q r H).card < 1200 * m ∧ ∃ F ∈ Family D q r H, retained D q r H T F) ∨
        (1200 * m ≤ (Family D q r H).card ∧
          ∃ D₀ D₁ D₂ D₃ D₄ : Finset V, ∃ p₁ p₂ p₃ p₄ : ℕ,
            D₀ ∈ Family D q r H ∧ D₁ ∈ Family D q r H ∧ D₂ ∈ Family D q r H ∧
            D₃ ∈ Family D q r H ∧ D₄ ∈ Family D q r H ∧
            D₁ ≠ D₂ ∧ D₁ ≠ D₃ ∧ D₁ ≠ D₄ ∧ D₂ ≠ D₃ ∧ D₂ ≠ D₄ ∧ D₃ ≠ D₄ ∧
            presc D wit T D₀ D₁ p₁ ∧ presc D wit T D₀ D₂ p₂ ∧
            presc D wit T D₀ D₃ p₃ ∧ presc D wit T D₀ D₄ p₄ ∧
            p₁ < p₂ ∧ p₂ + K + 1 < p₃ ∧ p₃ < p₄ ∧
            B4 D wit q r H T D₁ ∧ B4 D wit q r H T D₂ ∧
            B4 D wit q r H T D₃ ∧ B4 D wit q r H T D₄ ∧
            ∀ F ∈ [D₁, D₂, D₃, D₄], ∀ E ∈ [D₁, D₂, D₃, D₄], F ≠ E →
              (∃ p : ℕ, presc D wit T F E p) ∨
              (∃ p : ℕ, presc D wit T E F p ∧ p ≤ K + 1))) := by
  intro V _ D wit q r H T K m hw hs hr ht hk hsmall hm hpos hbad hloss
  let G := (Family D q r H).filter (retained D q r H T)
  have hg : 4*(Family D q r H).card ≤ 5*G.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Family D q r H) (retained D q r H T)
    unfold G
    omega
  have hne : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A,ha,hmin⟩ := G.exists_min_image (misses G (link D wit T)) hne
  obtain ⟨hA,ha'⟩ := mem_filter.mp ha
  by_cases small : (Family D q r H).card < 1200*m
  · exact Or.inl ⟨small,A,hA,ha'⟩
  refine Or.inr ⟨by omega,?_⟩
  let S := G.filter (link D wit T A)
  have hp : ∀ E : Finset V, ∃ a, E ∈ S → presc D wit T A E a := by
    intro E
    by_cases he : E ∈ S
    · obtain ⟨a,ht'⟩ := (mem_filter.mp he).2
      exact ⟨a,fun _ => ht'⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose p hpresc using hp
  have hinj : Set.InjOn p ↑S := by
    intro E hE F hF he
    have hi := (hpresc E hE).2.2
    rw [he, (hpresc F hF).2.2] at hi
    exact (Option.some.inj hi).symm
  have hcost := lost_total hw hs hr ht hsmall hloss
  obtain ⟨W, hwS, hw4, hwR⟩ := targets hk (by omega : 24*K ≤ (Family D q r H).card)
    hg hcost hmin hinj
  obtain ⟨X,Y,Z,B,hx,hy,hz,hb,hxy,hyz,hzb⟩ :=
    order_four (K:=K) (p:=p) hw4 (fun x hx y hy ne => (hwR x hx y hy ne).2.2)
  have good {E : Finset V} (he : E ∈ W) : E ∈ Family D q r H ∧ B4 D wit q r H T E := by
    obtain ⟨hE,hret⟩ := mem_filter.mp (mem_filter.mp (hwS he)).1
    exact ⟨hE, (entry_retained hw hs hr ht hE hret).1⟩
  have neq {E F : Finset V} (h : p E < p F) : E ≠ F := fun e => h.ne (congrArg p e)
  refine ⟨A,X,Y,Z,B,p X,p Y,p Z,p B,hA,(good hx).1,(good hy).1,(good hz).1,(good hb).1,
    neq hxy, neq (by omega), neq (by omega), neq (by omega), neq (by omega), neq hzb,
    hpresc X (hwS hx),hpresc Y (hwS hy),hpresc Z (hwS hz),hpresc B (hwS hb),
    hxy,hyz,hzb,(good hx).2,(good hy).2,(good hz).2,(good hb).2,?_⟩
  have inside : ∀ F ∈ [X,Y,Z,B], F ∈ W := by
    intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl|rfl|rfl|rfl <;> assumption
  exact fun F hF E hE ne => Or.inl (hwR F (inside F hF) E (inside E hE) ne).1

end DenseC

theorem Conjectures.CaccettaHaggkvist.LinearWedgeCoreRigidityAndDensitySplit : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) (q s : ℕ),
    10 ^ 9 ≤ q → 2 ≤ s → 20000 * s ≤ q →
    let r := q + s
    let b := Nat.sqrt (q - 1) + 1
    let m := b + s
    let H := 8 * s
    let C := 20 * s
    let K := 50 * m
    let T := q - K
    let row (x : V) := Finset.univ.filter (D x)
    let walk (t : ℕ) (x y : V) : Prop :=
      ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧ ∀ i < t, D (f i) (f (i + 1))
    let cycle (len : ℕ) : Prop :=
      ∃ f : Fin len → V, Function.Injective f ∧
        ∀ i, D (f i) (f ⟨(i.val + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let J (i : ℕ) (Z : Finset V) :=
      Finset.univ.filter (fun v => ∃ t < i, ∃ z ∈ Z, walk t z v)
    let L (i : ℕ) (Z : Finset V) := J i Z \ J (i - 1) Z
    let extOut (S : Finset V) :=
      Finset.univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, D x y)
    let strong (S : Finset V) : Prop :=
      ∀ x ∈ S, ∀ y ∈ S, x = y ∨ ∃ t : ℕ, 0 < t ∧ ∃ f : ℕ → V, f 0 = x ∧ f t = y ∧
        (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))
    let Family : Finset (Finset V) :=
      Finset.univ.filter (fun F : Finset V =>
        strong F ∧ q + 1 ≤ F.card ∧ F.card ≤ r + H ∧ (extOut F).card = r - 1)
    let P (i : ℕ) (Z : Finset V) :=
      (Family.filter (fun F => F ⊆ J (i - 1) Z)).card
    let R (t : ℕ) (v : V) :=
      Finset.univ.filter (fun w => ∃ d ∈ Finset.Icc 1 t, walk d v w)
    let U (t : ℕ) (F : Finset V) :=
      Finset.univ.filter (fun v => F ⊆ R (t - 1) v)
    let retained (F : Finset V) : Prop :=
      (J T (extOut F)).card + P T (extOut F) < T * r - 1 + H
    let FullBound : Prop :=
      ∀ F ∈ Family, (F.filter (fun v => ¬ (extOut F ⊆ row v))).card ≤ C
    let ReturnBound : Prop :=
      ∀ F ∈ Family, Disjoint F (J (T + 2) (extOut F))
    let DisjFamily : Prop :=
      ∀ F ∈ Family, ∀ E ∈ Family, F ≠ E → Disjoint F E
    let GainBound (t₁ t₂ : ℕ) : Prop :=
      ∀ gain : V → ℕ,
        (∀ v : V, (∀ F ∈ Family, v ∉ F) →
          q * r + gain v ≤ (R t₁ v).card + (R t₂ v).card +
            (Family.filter (fun F => v ∈ U t₁ F)).card +
            (Family.filter (fun F => v ∈ U t₂ F)).card) →
        (∑ v ∈ Finset.univ.filter (fun v => ∀ F ∈ Family, v ∉ F), gain v) ≤
          (s - 1) * q * Family.card
    (∀ x, ¬ D x x) → (∀ x, r ≤ (row x).card) →
    (∀ len, 2 ≤ len → len ≤ q → ¬ cycle len) →
    Fintype.card V ≤ q * r →
    ∀ wit : Finset V → ℕ → Option (Finset V),
      let validWit : Prop :=
        (∀ (Z : Finset V) (j : ℕ) (F : Finset V), 2 ≤ j → wit Z j = some F →
          F ∈ Family ∧ F ⊆ L (j - 1) Z ∧ extOut F = L j Z) ∧
        (∀ (Z : Finset V) (j : ℕ), 2 ≤ j →
          (∃ F ∈ Family, F ⊆ L (j - 1) Z ∧ extOut F = L j Z) → (wit Z j).isSome = true)
      let A (i : ℕ) (Z : Finset V) :=
        ((Finset.Icc 2 i).filter (fun j => (wit Z j).isSome = true)).card
      let u (i : ℕ) (Z : Finset V) : ℤ :=
        ((J i Z).card : ℤ) + (A i Z : ℤ) - (((i - 1) * r + Z.card : ℕ) : ℤ)
      let SeedSurplus : Prop :=
        ∀ (Z : Finset V), 1 ≤ Z.card → Z.card ≤ r →
          ∀ (i j : ℕ), 1 ≤ i → i ≤ j → j ≤ T + 1 →
            0 ≤ u i Z ∧ min (H : ℤ) (u i Z) ≤ u j Z
      let B4 (F : Finset V) : Prop :=
        ∀ (i : ℕ), 1 ≤ i → i ≤ T →
          i * r - 1 ≤ (J i (extOut F)).card + A i (extOut F) ∧
          (J i (extOut F)).card + P i (extOut F) ≤ i * r - 1 + H
      let presc (F E : Finset V) (p : ℕ) : Prop :=
        1 ≤ p ∧ p ≤ T - 1 ∧ wit (extOut F) (p + 1) = some E
      validWit → SeedSurplus →
      FullBound ∧ ReturnBound ∧ DisjFamily ∧
      1 ≤ Family.card ∧ Family.card ≤ q + s - 1 ∧
      (∀ t₁ t₂ : ℕ, K ≤ t₁ → t₁ ≤ T → K ≤ t₂ → t₂ ≤ T → t₁ + t₂ = q → GainBound t₁ t₂) ∧
      ((Family.card < 1200 * m ∧ ∃ F ∈ Family, retained F) ∨
        (1200 * m ≤ Family.card ∧
          ∃ D₀ D₁ D₂ D₃ D₄ : Finset V, ∃ p₁ p₂ p₃ p₄ : ℕ,
            D₀ ∈ Family ∧ D₁ ∈ Family ∧ D₂ ∈ Family ∧ D₃ ∈ Family ∧ D₄ ∈ Family ∧
            D₁ ≠ D₂ ∧ D₁ ≠ D₃ ∧ D₁ ≠ D₄ ∧ D₂ ≠ D₃ ∧ D₂ ≠ D₄ ∧ D₃ ≠ D₄ ∧
            presc D₀ D₁ p₁ ∧ presc D₀ D₂ p₂ ∧ presc D₀ D₃ p₃ ∧ presc D₀ D₄ p₄ ∧
            p₁ < p₂ ∧ p₂ + K + 1 < p₃ ∧ p₃ < p₄ ∧
            B4 D₁ ∧ B4 D₂ ∧ B4 D₃ ∧ B4 D₄ ∧
            ∀ F ∈ [D₁, D₂, D₃, D₄], ∀ E ∈ [D₁, D₂, D₃, D₄], F ≠ E →
              (∃ p : ℕ, presc F E p) ∨ (∃ p : ℕ, presc E F p ∧ p ≤ K + 1)))) := by
  classical
  intro V _ _ D q s hq htwo hwide r b m H C K T
  have hb : 200 * b ≤ q := by
    unfold b
    have ht := Nat.sqrt_le (q-1)
    by_cases h : Nat.sqrt (q-1) < 400
    · omega
    have hl := Nat.mul_le_mul_right (Nat.sqrt (q-1)) (not_lt.mp h)
    omega
  have hmid : 2*K ≤ q := by unfold K m; omega
  have hk : 100 ≤ K := by unfold K m; omega
  have hsmall : 5*H ≤ K := by unfold H K m; omega
  have hK : 50*s ≤ K := by unfold K m; omega
  have ht : 1 ≤ T := by unfold T; omega
  have hkt : K ≤ T := by unfold T; omega
  have htk : T+K = q := by unfold T; omega
  have hr : 2 ≤ r := by unfold r; omega
  have hC : 2*C+4 ≤ q := by unfold C; omega
  have hH : H+1 ≤ q := by unfold H; omega
  have hct : C+T+3 ≤ q := by unfold C; omega
  have hfullNum : 2*(r+H) ≤ 2*q+C := by unfold r H C; omega
  intro _row _walk _cycle _J _L _extOut _strong _Family _P _R _U _retained
    _full _return _disj _gain hloop hdeg hcyc hcard wit _valid _A _u _seed _B4 _presc hw hs
  have fam : _Family = DenseC.Family D q r H := by
    ext F
    simp only [_Family, DenseC.Family, Finset.mem_filter]
    rfl
  simp only [_valid, fam] at hw
  have hw' : DenseC.validWit D wit q r H := hw
  have hs' : DenseC.SeedSurplus D wit r H T := hs
  have hf := DenseC.core_full hloop hcyc hdeg (by omega) hr hfullNum
  have hret := DenseC.core_return hloop hcyc hf hct
  have hd := DenseC.core_disjoint hloop hcyc hf hC
  have hupper := DenseC.dens_upper hcard hd (by omega)
  have hg (t₁ t₂ : ℕ) (hl₁ : K ≤ t₁) (hu₁ : t₁ ≤ T)
      (hl₂ : K ≤ t₂) (hu₂ : t₂ ≤ T) (htot : t₁+t₂ = q) :
      DenseC.GainBound D q r H s t₁ t₂ :=
    DenseC.gain_bound hs' hw' hloop hcyc hdeg hret hH hr hf (by omega)
      (by omega) (by omega) hu₁ hu₂ htot hd hcard rfl htwo
  have hcost := DenseC.gain_strength hs' hw' hloop hcyc hdeg hret hH hr hf
    (by omega) ht (by omega : 1 ≤ K) le_rfl hkt htk hd hcard
  have hpos := DenseC.gain_nonempty Fintype.card_pos hcost
  have hpair (E : Finset V) (he : E ∈ DenseC.Family D q r H) :
      (DenseC.U D T E).card + (DenseC.U D K E).card ≤ q*r := by
    have h₁ := DenseC.dens_U_bound hcard hr hloop hcyc hs' hret he ht
      (by omega : 1 ≤ K) le_rfl hkt htk
    have h₂ := DenseC.dens_U_bound hcard hr hloop hcyc hs' hret he
      (by omega : 1 ≤ K) ht hkt le_rfl (by omega)
    have hsum : T*r + K*r = q*r := by rw [← Nat.add_mul, htk]
    omega
  have hshort (E : Finset V) (he : E ∈ DenseC.Family D q r H) :
      (DenseC.U D K E).card ≤ K*r+q := by
    have h₂ := DenseC.dens_U_bound hcard hr hloop hcyc hs' hret he
      (by omega : 1 ≤ K) ht hkt le_rfl (by omega)
    omega
  obtain ⟨hbad, hloss⟩ := DenseC.dens_mass hwide htwo (r := r) (H := H) (C := C)
    rfl rfl rfl hK (by omega : T ≤ q) hcard hloop hcyc hd
    (le_trans (Nat.add_le_add (Nat.le_add_left _ _) le_rfl) hcost) hpair hshort
  have hsplit := DenseC.finish_split hw' hs' hr ht hk hsmall (rfl : K = 50*m) hpos hbad hloss
  simp only [_full, _return, _disj, _gain, _retained, _B4, _P, fam]
  exact ⟨hf, hret, hd, hpos, hupper, hg, hsplit⟩
