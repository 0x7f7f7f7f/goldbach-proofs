import Mathlib

namespace FVD
noncomputable section
open scoped Classical

def fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ x b, (x,b) ∈ S → h x = b
def star {X : Type} (H : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
  ∀ p ∈ W, ∃ h ∈ H, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
def law {X : Type} (K : Finset (X × Bool)) (w : Finset (X × Bool) → ℝ) : Prop :=
  (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1
def score {X : Type} (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
    (w : Finset (X × Bool) → ℝ) (p : X × Bool) :=
  ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
def test {X : Type} (H : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
    (K S : Finset (X × Bool)) (w : Finset (X × Bool) → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ S, star H K W → r < W.card → ∃ p ∈ W, (3:ℝ)/4 ≤ score L K w p
def real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ h ∈ H, fits h S
def admissible {X : Type} (H : Set (X → Bool)) : Prop :=
  (∀ f ∈ H, ∀ g ∈ H, f ≠ g → ∀ x y, f x = true → g x = true →
    f y = true → g y = true → x = y) ∧
  ∃ R : Fin 4 → X → Bool, Function.Injective R ∧ (∀ i, R i ∈ H) ∧
    ∀ i j, i ≠ j → ∀ x, R i x = true → R j x = false
def works {X : Type} (H : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
  (∀ U, real H U → L U ∈ H ∧ fits (L U) U) ∧
  ∀ S, real H S → ∃ K ⊆ S, K.card ≤ 2 ∧
    ∃ w, law K w ∧ ∀ p ∈ S, (3:ℝ)/4 ≤ score L K w p

def row4 (i : Fin 20) (x : Fin 16) : Bool :=
  let bits : Fin 20 → ℕ := ![4369,8738,17476,34952,33825,18450,8580,4680,10305,5250,33300,16680,17025,33090,6180,9240,15,240,3840,61440]
  (bits i).testBit x.val

def H4 : Set (Fin 16 → Bool) := Set.range row4
abbrev Samp := Finset (Fin 16 × Bool)
abbrev Tab := Samp → Fin 16 → Bool
def Cons (L : Tab) := ∀ U, real H4 U → L U ∈ H4 ∧ fits (L U) U
def Pass (f : Fin 16 → Bool) (S K : Samp) :=
  ∀ W ⊆ S, star H4 K W → 2 < W.card → ∃ p ∈ W, f p.1 = p.2
def Neg4 (S : Samp) := ∀ p ∈ S, p.2 = false
def Small (f : Fin 16 → Bool) (S K : Samp) :=
  (S.filter fun p => p ∉ K ∧ f p.1 ≠ p.2).card ≤ 2



set_option maxHeartbeats 400000 in
set_option maxRecDepth 6000 in
theorem a4OwnInj : Function.Injective row4 := by
  have h : ∀ i j : Fin 20, i ≠ j → ∃ x : Fin 16, row4 i x ≠ row4 j x := by
    decide +kernel
  intro i j eq
  by_contra hn
  obtain ⟨x,hx⟩ := h i j hn
  exact hx (congrFun eq x)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 6000 in
theorem a4OwnPair : ∀ i j : Fin 20, i ≠ j →
    (Finset.univ.filter fun x : Fin 16 => row4 i x = true ∧ row4 j x = true).card ≤ 1 := by
  decide +kernel

set_option maxHeartbeats 400000 in
theorem a4OwnAdm : admissible H4 := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne x y hix hjx hiy hjy
    have hij : i ≠ j := fun e => hne (congrArg row4 e)
    exact Finset.card_le_one.mp (a4OwnPair i j hij) x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hix,hjx⟩) y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiy,hjy⟩)
  · let f : Fin 4 → Fin 20 := fun i => ⟨i.val,by omega⟩
    refine ⟨fun i => row4 (f i), ?_,fun i => ⟨f i,rfl⟩,?_⟩
    · intro i j hij
      exact Fin.ext (congrArg (fun a : Fin 20 => a.val) (a4OwnInj hij))
    · unfold f
      decide +kernel

theorem a4OwnVC {X : Type} (H : Set (X → Bool)) (ha : admissible H) (D : Finset X)
    (hd : ∀ g : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = g x) : D.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨f,hf,ef⟩ := hd (fun _ => true)
  obtain ⟨g,hg,eg⟩ := hd (fun t => if t = z then false else true)
  have hfg : f ≠ g := by
    intro he
    have hez := ef z hz
    rw [he, eg z hz] at hez
    simp at hez
  exact hxy (ha.1 f hf g hg hfg x y (ef x hx) (by simpa [hxz] using eg x hx)
    (ef y hy) (by simpa [hyz] using eg y hy))


theorem smallPass4 (f : Fin 16 → Bool) (S K : Samp) (hc : Small f S K) : Pass f S K := by
  intro W hw hs ht
  by_contra! he
  apply (Nat.not_le_of_lt ht)
  refine (Finset.card_le_card ?_).trans hc
  intro p hp
  obtain ⟨g, _, hg, _, hne⟩ := hs p hp
  exact Finset.mem_filter.mpr ⟨hw hp, fun h => hne (hg p.1 p.2 h), he p hp⟩

theorem posPass4 (L : Tab) (hl : Cons L) (S : Samp) (hr : real H4 S) (hn : ¬ Neg4 S) :
    ∃ K ⊆ S, K.card ≤ 1 ∧ Pass (L K) S K := by
  unfold Neg4 at hn
  push Not at hn
  obtain ⟨⟨x,b⟩,hx,hb⟩ := hn
  change b ≠ false at hb
  have eb : b = true := by simpa using hb
  subst b
  let K : Samp := {(x,true)}
  have hk : K ⊆ S := Finset.singleton_subset_iff.mpr hx
  obtain ⟨f,hf,hfit⟩ := hr
  obtain ⟨hL,hfitL⟩ := hl K ⟨f,hf,fun y c h => hfit y c (hk h)⟩
  have hfx := hfit x true hx
  have hlx := hfitL x true (Finset.mem_singleton_self _)
  refine ⟨K,hk,by simp [K],?_⟩
  intro W hw hstar hc
  by_contra! hbad
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
  have hxp : x ≠ p.1 := by
    intro h
    apply hbad p hp
    exact ((congrArg (L K) h.symm).trans hlx).trans
      (((congrArg f h.symm).trans hfx).symm.trans (hfit p.1 p.2 (hw hp)))
  cases e : p.2 with
  | false =>
    obtain ⟨g,hg,kg,eg,bg⟩ := hstar p hp
    have ng : L K ≠ g := fun h => hbad q hq (h.symm ▸ eg q hq hpq.symm)
    exact hxp (a4OwnAdm.1 _ hL _ hg ng x p.1 hlx (kg x true (Finset.mem_singleton_self _))
      (by simpa [e] using hbad p hp) (by simpa [e] using bg))
  | true =>
    obtain ⟨g,hg,kg,eg,bg⟩ := hstar q hq
    have ng : f ≠ g := fun h => bg (h ▸ hfit q.1 q.2 (hw hq))
    exact hxp (a4OwnAdm.1 _ hf _ hg ng x p.1 hfx (kg x true (Finset.mem_singleton_self _))
      ((hfit p.1 p.2 (hw hp)).trans e) ((eg p hp hpq).trans e))

theorem tabExtend4 (d : ℕ) (A : Tab)
    (ha : ∀ U, Neg4 U → U.card ≤ d → real H4 U → A U ∈ H4 ∧ fits (A U) U) :
    ∃ L : Tab, Cons L ∧ ∀ U, Neg4 U → U.card ≤ d → L U = A U := by
  let L : Tab := fun U => if Neg4 U ∧ U.card ≤ d then A U
    else if h : real H4 U then Classical.choose h else fun _ => false
  refine ⟨L,?_,fun U hn hd => if_pos ⟨hn,hd⟩⟩
  intro U h
  unfold L
  split
  · rename_i h'
    exact ha U h'.1 h'.2 h
  · exact Classical.choose_spec h



def a4LLine (i : Fin 20) : Finset (Fin 16 × Bool) :=
  Finset.univ.filter fun p => p.2 = false ∧ row4 i p.1 = true
def a4LPencil (x : Fin 16) : Finset (Fin 20) :=
  Finset.univ.filter fun i => row4 i x = true

set_option maxHeartbeats 400000 in
theorem a4LStar (ha : admissible H4) (i j : Fin 20) (hne : row4 i ≠ row4 j)
    (K : Finset (Fin 16 × Bool)) (hk : K.card ≤ 1) (hneg : ∀ p ∈ K, p.2 = false) (hfit : fits (row4 j) K) :
    ∃ W : Finset (Fin 16 × Bool),
      (∀ p ∈ W, p.2 = false ∧ row4 i p.1 = false ∧ row4 j p.1 = true) ∧
      star H4 K W ∧ 2 < W.card := by
  let T := a4LLine j
  let C := T.filter (fun p => row4 i p.1 = true)
  let W := T \ C
  have hr (a : Fin 20) : row4 a ∈ H4 := ⟨a,rfl⟩
  have hline (p) (hp : p ∈ T) : p.2 = false ∧ row4 j p.1 = true :=
    (Finset.mem_filter.mp hp).2
  have hW (p) (hp : p ∈ W) : p.2 = false ∧ row4 i p.1 = false ∧ row4 j p.1 = true := by
    obtain ⟨ht,hc⟩ := Finset.mem_sdiff.mp hp
    refine ⟨(hline p ht).1,?_,(hline p ht).2⟩
    have hn : row4 i p.1 ≠ true := fun h => hc (Finset.mem_filter.mpr ⟨ht,h⟩)
    simpa using hn
  refine ⟨W,hW,?_,?_⟩
  · intro p hp
    let U := a4LPencil p.1 \ {j}
    have hcard : ∀ x, (a4LPencil x).card = 5 := by decide +kernel
    have hu : 1 < U.card := by
      have h : (a4LPencil p.1).card ≤ U.card + ({j} : Finset (Fin 20)).card :=
        Finset.card_le_card_sdiff_add_card
      rw [hcard, Finset.card_singleton] at h
      omega
    have hmem (a) (ha : a ∈ U) : row4 a p.1 = true ∧ a ≠ j := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp ha
      exact ⟨(Finset.mem_filter.mp h).2, by simpa using h'⟩
    have hex : ∃ a ∈ U, ∀ q ∈ K, row4 a q.1 = false := by
      by_contra! hn
      obtain ⟨a,ha',b,hb',hab⟩ := Finset.one_lt_card.mp hu
      obtain ⟨q,hq,he⟩ := hn a ha'
      obtain ⟨z,hz,hf⟩ := hn b hb'
      have eq := Finset.card_le_one.mp hk q hq z hz
      subst z
      have h1 : row4 a q.1 = true := by simpa using he
      have h2 : row4 b q.1 = true := by simpa using hf
      have e := ha.1 _ (hr a) _ (hr b) (a4OwnInj.ne hab) q.1 p.1 h1 h2
        (hmem a ha').1 (hmem b hb').1
      have ep : q = p := Prod.ext e ((hneg q hq).trans (hW p hp).1.symm)
      have he' := hfit p.1 p.2 (ep ▸ hq)
      rw [(hW p hp).1,(hW p hp).2.2] at he'
      contradiction
    obtain ⟨a,ha',he⟩ := hex
    refine ⟨row4 a,hr a,?_,?_,?_⟩
    · intro x b hb
      exact (he (x,b) hb).trans (hneg (x,b) hb).symm
    · intro q hq hn
      rw [(hW q hq).1]
      have h : row4 a q.1 ≠ true := by
        intro hq'
        have e := ha.1 _ (hr a) _ (hr j) (a4OwnInj.ne (hmem a ha').2)
          q.1 p.1 hq' (hW q hq).2.2 (hmem a ha').1 (hW p hp).2.2
        exact hn (Prod.ext e ((hW q hq).1.trans (hW p hp).1.symm))
      simpa using h
    · rw [(hmem a ha').1,(hW p hp).1]
      decide
  · have hc : C.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro p hp q hq
      obtain ⟨ht,hi⟩ := Finset.mem_filter.mp hp
      obtain ⟨ht',hi'⟩ := Finset.mem_filter.mp hq
      exact Prod.ext (ha.1 _ (hr i) _ (hr j) hne p.1 q.1 hi (hline p ht).2 hi'
        (hline q ht').2) ((hline p ht).1.trans (hline q ht').1.symm)
    have hcard : ∀ a, (a4LLine a).card = 4 := by decide +kernel
    have hj : T.card = 4 := hcard j
    have h1 : T.card ≤ (T \ C).card + C.card := Finset.card_le_card_sdiff_add_card
    change T.card ≤ W.card + C.card at h1
    omega
theorem a4LMissing (hinj : Function.Injective row4)
    (L : Finset (Fin 16 × Bool) → Fin 16 → Bool) : ∃ i : Fin 20,
    ∀ U : Finset (Fin 16 × Bool), U.card ≤ 1 → (∀ p ∈ U, p.2 = false) → row4 i ≠ L U := by
  classical
  let M := Finset.univ.image (fun x : Fin 16 => L {(x,false)})
  have hM : M.card ≤ 16 := Finset.card_image_le.trans (by simp)
  have hB : (insert (L ∅) M).card ≤ 17 :=
    (Finset.card_insert_le _ _).trans (by omega)
  by_contra! h
  have hsub : Finset.univ.image row4 ⊆ insert (L ∅) M := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨U,hU,hu,he⟩ := h i
    rw [he]
    by_cases h0 : U = ∅
    · rw [h0]
      exact Finset.mem_insert_self _ _
    have h1 : U.card = 1 := le_antisymm hU (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
    obtain ⟨⟨x,b⟩,rfl⟩ := Finset.card_eq_one.mp h1
    have hb : b = false := hu (x,b) (by simp)
    subst b
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hs := (Finset.card_le_card hsub).trans hB
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] at hs
  omega

theorem a4Lower (ha : admissible H4) (L : Tab) (hl : Cons L)
    (hw : ∀ S, real H4 S → ∃ K ⊆ S, K.card ≤ 1 ∧ Pass (L K) S K) : False := by
  obtain ⟨i,hi⟩ := a4LMissing a4OwnInj L
  let S : Samp := Finset.univ.filter fun p => p.2 = false ∧ row4 i p.1 = false
  have hs (p) : p ∈ S ↔ p.2 = false ∧ row4 i p.1 = false := by simp [S]
  have hf : fits (row4 i) S := by
    intro x b hb
    obtain ⟨e,h⟩ := (hs _).mp hb
    exact h.trans e.symm
  obtain ⟨K,hK,hk,hpass⟩ := hw S ⟨row4 i,⟨i,rfl⟩,hf⟩
  have hneg : ∀ p ∈ K, p.2 = false := fun p hp => ((hs p).mp (hK hp)).1
  obtain ⟨⟨j,hj⟩,hfit⟩ := hl K ⟨row4 i,⟨i,rfl⟩,fun x b hb => hf x b (hK hb)⟩
  have hn := hi K hk hneg
  rw [← hj] at hn hfit hpass
  obtain ⟨W,hW,hstar,hcard⟩ := a4LStar ha i j hn K hk hneg hfit
  have hWS : W ⊆ S := fun p hp => (hs p).mpr ⟨(hW p hp).1,(hW p hp).2.1⟩
  obtain ⟨p,hp,e⟩ := hpass W hWS hstar hcard
  rw [(hW p hp).1,(hW p hp).2.2] at e
  contradiction




theorem a4Sub : ∃ L : Tab,
    (∀ K, Neg4 K → K.card ≤ 1 → real H4 K → L K ∈ H4 ∧ fits (L K) K) ∧
    ∀ S, real H4 S → Neg4 S → ∃ K ⊆ S, K.card ≤ 1 ∧ ∃ U ⊆ K, Small (L U) S K := by
  classical
  have pick (U : Samp) : ∃ f, real H4 U → f ∈ H4 ∧ fits f U := by
    by_cases hu : real H4 U
    · obtain ⟨f,hf,he⟩ := hu
      exact ⟨f,fun _ => ⟨hf,he⟩⟩
    · exact ⟨row4 0,fun h => (hu h).elim⟩
  choose J hj using pick
  let L : Tab := fun U =>
    if U = ∅ then row4 0 else
    if U = {(0,false)} then row4 1 else
    if U = {(4,false)} then row4 2 else
    if U = {(8,false)} then row4 3 else J U
  refine ⟨L,?_,?_⟩
  · intro K _ _ hK
    unfold L
    split_ifs with h0 h1 h2 h3
    · subst K
      exact ⟨⟨0,rfl⟩,by simp [fits]⟩
    · subst K
      exact ⟨⟨1,rfl⟩,by simp [fits]; decide⟩
    · subst K
      exact ⟨⟨2,rfl⟩,by simp [fits]; decide⟩
    · subst K
      exact ⟨⟨3,rfl⟩,by simp [fits]; decide⟩
    · exact hj _ hK
  rintro S ⟨_,⟨i,rfl⟩,hfit⟩ hneg
  let R : Samp := {(0,false),(4,false),(8,false),(12,false)}
  by_cases hfull : R ⊆ S
  · have good (p : Fin 16 × Bool) (hp : p ∈ R) (he : L {p} = row4 i) :
        ∃ K ⊆ S, K.card ≤ 1 ∧ ∃ U ⊆ K, Small (L U) S K := by
      refine ⟨{p},Finset.singleton_subset_iff.mpr (hfull hp),by simp,{p},Finset.Subset.refl _,?_⟩
      rw [he]
      have hz : (S.filter fun q => q ∉ ({p} : Samp) ∧ row4 i q.1 ≠ q.2) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hq,_,heq⟩ := Finset.mem_filter.mp hq
        exact heq (hfit q.1 q.2 hq)
      unfold Small
      rw [hz]
      simp
    have hc : ∀ j : Fin 20, row4 j 0 = false → row4 j 4 = false →
        row4 j 8 = false → row4 j 12 = false → j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases hc i (hfit 0 false (hfull (by simp [R]))) (hfit 4 false (hfull (by simp [R])))
        (hfit 8 false (hfull (by simp [R]))) (hfit 12 false (hfull (by simp [R]))) with
        rfl | rfl | rfl
    · exact good (0,false) (by simp [R]) (by simp [L])
    · exact good (4,false) (by simp [R]) (by simp [L])
    · exact good (8,false) (by simp [R]) (by simp [L])
  let E := S.filter fun p => row4 0 p.1 ≠ p.2
  have hes : E ⊆ S := Finset.filter_subset _ _
  have her : E ⊆ R := by
    have ht : ∀ x : Fin 16, row4 0 x ≠ false → (x,false) ∈ R := by decide
    rintro ⟨x,b⟩ h
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp h
    have hb : b = false := hneg (x,b) hx
    subst b
    exact ht x he
  have he : E.card < 4 := by
    have hc : R.card = 4 := by decide
    rw [← hc]
    exact Finset.card_lt_card ⟨her,fun h => hfull (h.trans hes)⟩
  have hL : L ∅ = row4 0 := by simp [L]
  by_cases hn : E.Nonempty
  · obtain ⟨p,hp⟩ := hn
    refine ⟨{p},Finset.singleton_subset_iff.mpr (hes hp),by simp,∅,Finset.empty_subset _,?_⟩
    rw [hL]
    unfold Small
    apply le_trans (b := (E.erase p).card)
    · apply Finset.card_le_card
      intro q hq
      obtain ⟨hq,hqp,hneq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_erase.mpr ⟨by simpa using hqp,Finset.mem_filter.mpr ⟨hq,hneq⟩⟩
    · rw [Finset.card_erase_of_mem hp]
      omega
  · refine ⟨∅,Finset.empty_subset _,by simp,∅,Finset.empty_subset _,?_⟩
    rw [hL]
    have he0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [Small]
    change E.card ≤ 2
    simp [he0]





lemma a4RigReal (ha : admissible H4) (K : Samp) (hn : Neg4 K) (hk : K.card ≤ 2) :
    real H4 K := by
  obtain ⟨R,_,hR,hd⟩ := ha.2
  by_contra h
  have hit (i : Fin 4) : ∃ p : ↥K, R i p.val.1 = true := by
    by_contra he
    apply h
    refine ⟨R i,hR i,?_⟩
    intro x b hx
    have hf : R i x ≠ true := fun e => he ⟨⟨(x,b),hx⟩,e⟩
    exact (Bool.eq_false_iff.mpr hf).trans (hn _ hx).symm
  choose p hp using hit
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hf := hd i j hne _ (hp i)
    rw [hij,hp] at hf
    contradiction
  have hc := Fintype.card_le_of_injective p hi
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  omega

set_option maxHeartbeats 400000 in
theorem a4Rigid (ha : admissible H4) :
    ∃ L : Tab, (∀ K, Neg4 K → K.card ≤ 2 → L K ∈ H4 ∧ fits (L K) K) ∧
      ∀ S, real H4 S → Neg4 S → ∃ K ⊆ S, K.card ≤ 2 ∧ Small (L K) S K := by
  classical
  let nextI (j : Fin 20) : Fin 20 := ⟨min 19 (j.val + 1),by omega⟩
  let covers (K : Samp) (j : Fin 20) := ∀ p ∈ K, row4 j p.1 = true
  let sel (K : Samp) : Fin 20 := if K = ∅ then 0 else
    if h : ∃ j, covers K j then nextI h.choose else 0
  let L : Tab := fun K => if fits (row4 (sel K)) K then row4 (sel K) else
    if h : real H4 K then h.choose else row4 0
  have useSel (K : Samp) (hf : fits (row4 (sel K)) K) : L K = row4 (sel K) := if_pos hf
  have inH (i : Fin 20) : row4 i ∈ H4 := ⟨i,rfl⟩
  refine ⟨L,?_,?_⟩
  · intro K hn hk
    have hk' := a4RigReal ha K hn hk
    by_cases hf : fits (row4 (sel K)) K
    · rw [useSel K hf]
      exact ⟨inH _,hf⟩
    · unfold L
      rw [if_neg hf,dif_pos hk']
      exact hk'.choose_spec
  · rintro S ⟨_,⟨a,rfl⟩,hf⟩ hn
    let errors (i : Fin 20) := S.filter (fun p => row4 i p.1 ≠ p.2)
    let t := Finset.univ.filter (fun i => (errors i).card ≤ 2)
    have ht : t.Nonempty := by
      refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      have he : errors a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p h =>
        (Finset.mem_filter.mp h).2 (hf _ _ (Finset.mem_filter.mp h).1)
      simp [he]
    let i := t.min' ht
    have small (K : Samp) : Small (row4 i) S K := by
      apply le_trans _ (show (errors i).card ≤ 2 from (Finset.mem_filter.mp (t.min'_mem ht)).2)
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hs,_,he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hs,he⟩
    by_cases hi : i.val = 0
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      have he : sel ∅ = i := by simp [sel,show i = 0 from Fin.ext hi]
      rw [useSel _ (by simp [fits]),he]
      exact small _
    let j : Fin 20 := ⟨i.val-1,by omega⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    have hsuc : nextI j = i := by
      apply Fin.ext
      change min 19 (i.val - 1 + 1) = i.val
      omega
    have hj : 2 < (errors j).card := by
      by_contra! h
      have hm : i ≤ j := t.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact hji.not_ge hm
    have pos (p) (hp : p ∈ errors j) : p ∈ S ∧ row4 j p.1 = true := by
      obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
      rw [hn _ hm] at hp'
      exact ⟨hm,by simpa using hp'⟩
    let good (p : Fin 16 × Bool) := row4 i p.1 = false
    have hlt : ((errors j).filter (fun p => ¬ good p)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hp',he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq',hf'⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpS,hjp⟩ := pos p hp'
      obtain ⟨hqS,hjq⟩ := pos q hq'
      exact Prod.ext (ha.1 _ (inH j) _ (inH i) (a4OwnInj.ne hji.ne) _ _
        hjp (by simpa [good] using he) hjq (by simpa [good] using hf')) ((hn _ hpS).trans (hn _ hqS).symm)
    have hgt : 1 < ((errors j).filter good).card := by
      have ht' := Finset.card_filter_add_card_filter_not (s := errors j) good
      omega
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hp',hip⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq',hiq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpS,hjp⟩ := pos p hp'
    obtain ⟨hqS,hjq⟩ := pos q hq'
    let K : Samp := {p,q}
    have hne : K ≠ ∅ := by simp [K]
    have hcov : ∃ b, covers K b := by
      refine ⟨j,?_⟩
      intro u hu
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hjp
      · exact hjq
    have heq : hcov.choose = j := by
      apply a4OwnInj
      by_contra h
      have he := ha.1 _ (inH hcov.choose) _ (inH j) h _ _
        (hcov.choose_spec p (by simp [K])) hjp (hcov.choose_spec q (by simp [K])) hjq
      exact hpq (Prod.ext he ((hn _ hpS).trans (hn _ hqS).symm))
    have hsel : sel K = i := by
      unfold sel
      rw [if_neg hne,dif_pos hcov,heq,hsuc]
    have fit : fits (row4 (sel K)) K := by
      rw [hsel]
      intro x b hx
      have hh : ∀ z ∈ K, row4 i z.1 = false := by
        change ∀ z ∈ K, good z
        simp [K,hip,hiq]
      have hKS : K ⊆ S := Finset.insert_subset_iff.mpr ⟨hpS,Finset.singleton_subset_iff.mpr hqS⟩
      exact (hh _ hx).trans (hn _ (hKS hx)).symm
    refine ⟨K,Finset.insert_subset_iff.mpr ⟨hpS,Finset.singleton_subset_iff.mpr hqS⟩,
      (Finset.card_insert_le _ _).trans (by simp),?_⟩
    rw [useSel _ fit,hsel]
    exact small _


end
end FVD


theorem Conjectures.SampleCompression.AffineFourAnchorSeparation : (by
  classical
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let real {X : Type} (G : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ G, fits h S
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real G U → L U ∈ G ∧ fits (L U) U
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let bits : Fin 20 → ℕ := ![4369,8738,17476,34952,33825,18450,8580,4680,10305,5250,33300,16680,17025,33090,6180,9240,15,240,3840,61440]
  let H : Set (Fin 16 → Bool) :=
    Set.range (fun (i : Fin 20) (x : Fin 16) => (bits i).testBit x.val)
  let vc2 := ∀ D : Finset (Fin 16),
    (∀ g : Fin 16 → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = g x) → D.card ≤ 2
  let weighted (k : ℕ) : Prop :=
    ∃ L : Finset (Fin 16 × Bool) → Fin 16 → Bool, consistent H L ∧
      ∀ S, real H S → ∃ K ⊆ S, K.card ≤ k ∧
        ∃ w : Finset (Fin 16 × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star H K W → 2 < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let rigid (k : ℕ) : Prop :=
    ∃ L : Finset (Fin 16 × Bool) → Fin 16 → Bool, consistent H L ∧
      ∀ S, real H S → ∃ K ⊆ S, K.card ≤ k ∧
        ∀ W ⊆ S, star H K W → 2 < W.card → ∃ p ∈ W, L K p.1 = p.2
  let subkey : Prop :=
    ∃ L : Finset (Fin 16 × Bool) → Fin 16 → Bool, consistent H L ∧
      ∀ S, real H S → ∃ K ⊆ S, K.card ≤ 1 ∧ ∃ U ⊆ K,
        ∀ W ⊆ S, star H K W → 2 < W.card → ∃ p ∈ W, L U p.1 = p.2
  exact vc2 ∧ ¬ rigid 1 ∧ rigid 2 ∧ subkey ∧ weighted 1) := by
  classical
  intro fits real consistent star bits H vc2 weighted rigid subkey
  have ha := FVD.a4OwnAdm
  have hsub : subkey := by
    obtain ⟨A,ha',hg⟩ := FVD.a4Sub
    obtain ⟨L,hl,he⟩ := FVD.tabExtend4 1 A ha'
    refine ⟨L,hl,?_⟩
    intro S hr
    by_cases hn : FVD.Neg4 S
    · obtain ⟨K,hk,hkc,U,hu,hg'⟩ := hg S hr hn
      refine ⟨K,hk,hkc,U,hu,?_⟩
      have he' := he U (fun p hp => hn p (hk (hu hp))) ((Finset.card_le_card hu).trans hkc)
      rw [he']
      exact FVD.smallPass4 _ _ _ hg'
    · obtain ⟨K,hk,hkc,hg'⟩ := FVD.posPass4 L hl S hr hn
      exact ⟨K,hk,hkc,K,Finset.Subset.refl _,hg'⟩
  refine ⟨FVD.a4OwnVC _ ha, ?_, ?_, hsub, ?_⟩
  · rintro ⟨L, hl, h⟩
    exact FVD.a4Lower ha L hl h
  · obtain ⟨A,ha',hg⟩ := FVD.a4Rigid ha
    obtain ⟨L,hl,he⟩ := FVD.tabExtend4 2 A (fun U hn hc _ => ha' U hn hc)
    refine ⟨L,hl,?_⟩
    intro S hr
    by_cases hn : FVD.Neg4 S
    · obtain ⟨K,hk,hkc,hg'⟩ := hg S hr hn
      refine ⟨K,hk,hkc,?_⟩
      rw [he K (fun p hp => hn p (hk hp)) hkc]
      exact FVD.smallPass4 _ _ _ hg'
    · obtain ⟨K,hk,hkc,hg'⟩ := FVD.posPass4 L hl S hr hn
      exact ⟨K,hk,by omega,hg'⟩
  · obtain ⟨L,hl,h⟩ := hsub
    refine ⟨L,hl,?_⟩
    intro S hr
    obtain ⟨K,hk,hkc,U,hu,hg⟩ := h S hr
    have hp := Finset.mem_powerset.mpr hu
    refine ⟨K,hk,hkc,fun V => if U = V then 1 else 0,⟨?_,?_⟩,?_⟩
    · intro V _
      by_cases e : U = V <;> simp [e]
    · simp [hp]
    intro W hw hs hc
    obtain ⟨p,hp',hpu⟩ := hg W hw hs hc
    refine ⟨p,hp',?_⟩
    rw [Finset.sum_eq_single_of_mem U hp]
    · norm_num [hpu]
    · intro V _ hV
      simp [Ne.symm hV]

