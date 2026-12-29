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



theorem fvPos {X : Type} [Finite X] (H : Set (X → Bool)) (ha : admissible H) :
    ∃ L : Finset (X × Bool) → X → Bool, (∀ U, real H U → L U ∈ H ∧ fits (L U) U) ∧
    ∀ S, real H S → (∃ p ∈ S, p.2 = true) → ∃ K ⊆ S, K.card ≤ 2 ∧
      (∃ p ∈ K, p.2 = true) ∧ fits (L K) S := by
  classical
  letI := Fintype.ofFinite X
  let lines (x : X) : Finset (X → Bool) := Finset.univ.filter (fun g => g ∈ H ∧ g x = true)
  have mem (x : X) (g : X → Bool) : g ∈ lines x ↔ g ∈ H ∧ g x = true := by simp [lines]
  choose σ hσ _ using fun x : X => (lines x).exists_cycleOn
  have nextmem (x : X) (g : X → Bool) (hg : g ∈ lines x) : σ x g ∈ lines x :=
    (hσ x).1.mapsTo hg
  let pref (U : Finset (X × Bool)) (g : X → Bool) : Prop :=
    ∃ (x y : X) (b : X → Bool), U = {(x,true),(y,false)} ∧ b ∈ lines x ∧
      b y = true ∧ g = σ x b ∧ fits g U
  have pick (U : Finset (X × Bool)) : ∃ g : X → Bool,
      (real H U → g ∈ H ∧ fits g U) ∧ ((∃ h, pref U h) → pref U g) := by
    by_cases h : ∃ h, pref U h
    · obtain ⟨g,hg⟩ := h
      refine ⟨g, ?_, fun _ => hg⟩
      obtain ⟨x,y,b,_,hb,_,rfl,hu⟩ := hg
      exact fun _ => ⟨((mem x _).mp (nextmem x b hb)).1,hu⟩
    · by_cases hr : real H U
      · obtain ⟨g,hg,hu⟩ := hr
        exact ⟨g, fun _ => ⟨hg,hu⟩, fun he => (h he).elim⟩
      · exact ⟨fun _ => false,fun he => (hr he).elim,fun he => (h he).elim⟩
  choose L hl hp using pick
  refine ⟨L,hl,?_⟩
  rintro S ⟨q,hq,hfit⟩ ⟨⟨x,v⟩,hx,hv⟩
  change v = true at hv
  subst v
  have hqx := hfit x true hx
  have subreal (U : Finset (X × Bool)) (hu : U ⊆ S) : real H U :=
    ⟨q,hq,fun y b hy => hfit y b (hu hy)⟩
  by_cases htwo : ∃ y, (y,true) ∈ S ∧ x ≠ y
  · obtain ⟨y,hy,hxy⟩ := htwo
    let K : Finset (X × Bool) := {(x,true),(y,true)}
    have hs : K ⊆ S := by simp [K,Finset.insert_subset_iff,hx,hy]
    refine ⟨K,hs,(Finset.card_insert_le _ _).trans (by simp),⟨(x,true),by simp [K],rfl⟩,?_⟩
    obtain ⟨hk,hkf⟩ := hl K (subreal K hs)
    have he : L K = q := by
      by_contra hne
      exact hxy (ha.1 _ hk _ hq hne x y (hkf x true (by simp [K])) hqx
        (hkf y true (by simp [K])) (hfit y true hy))
    rw [he]
    exact hfit
  let U : Finset (X × Bool) := {(x,true)}
  have hu : U ⊆ S := by simp [U,hx]
  by_cases huS : fits (L U) S
  · exact ⟨U,hu,by simp [U],⟨(x,true),by simp [U],rfl⟩,huS⟩
  obtain ⟨hr,hrf⟩ := hl U (subreal U hu)
  have hrl := (mem x _).mpr ⟨hr,hrf x true (by simp [U])⟩
  have hql := (mem x _).mpr ⟨hq,hqx⟩
  have edge : ∃ b ∈ lines x, ¬ fits b S ∧ fits (σ x b) S := by
    by_contra hno
    have bad (n : ℕ) : (σ x ^ n) (L U) ∈ lines x ∧ ¬ fits ((σ x ^ n) (L U)) S := by
      induction n with
      | zero => simpa using And.intro hrl huS
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨nextmem x _ ih.1,fun hg => hno ⟨_,ih.1,ih.2,hg⟩⟩
    obtain ⟨n,_,he⟩ := (hσ x).exists_pow_eq hrl hql
    exact (bad n).2 (by rw [he]; exact hfit)
  obtain ⟨b,hb,hbad,hgood⟩ := edge
  simp only [fits,not_forall,not_imp] at hbad
  obtain ⟨y,l,hy,hne⟩ := hbad
  have hlab : l = false := by
    cases l with
    | false => rfl
    | true =>
      have e : x = y := by by_contra hn; exact htwo ⟨y,hy,hn⟩
      exact (hne (e ▸ ((mem x _).mp hb).2)).elim
  subst l
  have hby : b y = true := by simpa using hne
  have hxy : x ≠ y := by
    intro e
    subst y
    exact Bool.noConfusion (hqx.symm.trans (hfit x false hy))
  let K : Finset (X × Bool) := {(x,true),(y,false)}
  have hs : K ⊆ S := by simp [K,Finset.insert_subset_iff,hx,hy]
  refine ⟨K,hs,(Finset.card_insert_le _ _).trans (by simp),⟨(x,true),by simp [K],rfl⟩,?_⟩
  have pr : pref K (σ x b) := ⟨x,y,b,rfl,hb,hby,rfl,fun z a hz => hgood z a (hs hz)⟩
  obtain ⟨x',y',b',he,hb',hby',he',_⟩ := hp K ⟨_,pr⟩
  have ex : x = x' := by
    have h : (x,true) ∈ K := by simp [K]
    rw [he] at h
    simpa using h
  have ey : y = y' := by
    have h : (y,false) ∈ K := by simp [K]
    rw [he] at h
    simpa using h
  subst x' y'
  have eb : b = b' := by
    by_contra hne
    exact hxy (ha.1 _ ((mem x _).mp hb).1 _ ((mem x _).mp hb').1 hne x y
      ((mem x _).mp hb).2 ((mem x _).mp hb').2 hby hby')
  rw [he',← eb]
  exact hgood


def exRow (i : Fin 30) (x : Fin 25) : Bool :=
  if i.val < 4 then decide (x.val / 5 = i.val) else decide (x.val + 4 = i.val)

def exR (i : Fin 4) := exRow ⟨i.val, by omega⟩
def exBlock (i : Fin 4) : Finset (Fin 25 × Bool) :=
  Finset.univ.filter fun p => p.2 = false ∧ exR i p.1 = true

set_option maxHeartbeats 400000 in
set_option maxRecDepth 5000 in
theorem exInj : Function.Injective exRow := by
  have h : ∀ i j : Fin 30, i ≠ j → ∃ x : Fin 25, exRow i x ≠ exRow j x := by
    decide +kernel
  intro i j e
  by_contra hn
  obtain ⟨x,hx⟩ := h i j hn
  exact hx (congrFun e x)

theorem exAdm : admissible (Set.range exRow) := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h x y hx hx' hy hy'
    have hn : i ≠ j := fun h' => h (congrArg exRow h')
    unfold exRow at hx hx' hy hy'
    split_ifs at hx hx' hy hy' <;> simp only [decide_eq_true_eq] at * <;> omega
  · refine ⟨exR,fun i j e => Fin.ext (congrArg (fun z : Fin 30 => z.val) (exInj e)),fun i => ⟨_,rfl⟩,?_⟩
    intro i j hn x
    simp only [exR,exRow,if_pos i.isLt,if_pos j.isLt,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

set_option maxHeartbeats 400000 in
theorem fvEx (h : ∀ (X : Type) [Finite X] (H : Set (X → Bool)), admissible H →
    ∀ R : Fin 4 → X → Bool, (∀ i, R i ∈ H) →
    (∀ i j, i ≠ j → ∀ x, R i x = true → R j x = false) →
    ∃ L, works H L ∧ ∀ U : Finset (X × Bool), U.card ≤ 2 →
      (∀ p ∈ U, p.2 = false) → ∃ i, L U = R i) :
    ∃ H : Set (Fin 25 → Bool), H.ncard = 30 ∧ admissible H ∧
      ∃ L, works H L ∧ ∃ S, real H S ∧
        ∀ K ⊆ S, K.card ≤ 2 → ∀ w, law K w → test H L K S w 2 →
          4 ≤ (K.powerset.filter fun U => 0 < w U).card := by
  let H := Set.range exRow
  have hcard : H.ncard = 30 := by
    unfold H
    rw [Set.ncard_range_of_injective exInj]
    simp
  have hd : ∀ i j, i ≠ j → ∀ x, exR i x = true → exR j x = false := by decide +kernel
  obtain ⟨L,hL,hs⟩ := h (Fin 25) H exAdm exR (fun i => ⟨_,rfl⟩) hd
  let S : Finset (Fin 25 × Bool) := Finset.univ.filter (fun p => p.2 = false)
  have hS (p : Fin 25 × Bool) : p ∈ S ↔ p.2 = false := by simp [S]
  refine ⟨H,hcard,exAdm,L,hL,S,⟨exRow 29,⟨29,rfl⟩,?_⟩,?_⟩
  · intro x b hb
    have he : b = false := (hS _).mp hb
    rw [he]
    exact (show ∀ y : Fin 25, exRow 29 y = false by decide +kernel) x
  intro K hK hKc w hw ht
  have small (U) (hU : U ∈ K.powerset) : w U ≤ 1 / 4 := by
    have hUK := Finset.mem_powerset.mp hU
    obtain ⟨i,hi⟩ := hs U ((Finset.card_le_card hUK).trans hKc)
      (fun p hp => (hS p).mp (hK (hUK hp)))
    let W := exBlock i \ K
    have hm (p) (hp : p ∈ W) : p.2 = false ∧ exR i p.1 = true :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hWS : W ⊆ S := fun p hp => (hS p).mpr (hm p hp).1
    have hW : star H K W := by
      intro p hp
      let j : Fin 30 := ⟨p.1.val+4,by omega⟩
      have hx (x : Fin 25) : exRow j x = true ↔ x = p.1 := by
        simp [exRow,j,Fin.ext_iff]
      have hneq (x : Fin 25) (hn : x ≠ p.1) : exRow j x = false := by
        simpa using mt (hx x).mp hn
      refine ⟨exRow j,⟨j,rfl⟩,?_,?_,?_⟩
      · intro x b hb
        have he : b = false := (hS _).mp (hK hb)
        rw [he]
        apply hneq
        intro e
        have hadd : (x,b) = p := Prod.ext e (he.trans (hm p hp).1.symm)
        exact (Finset.mem_sdiff.mp hp).2 (hadd ▸ hb)
      · intro q hq hn
        rw [(hm q hq).1]
        exact hneq _ (fun e => hn (Prod.ext e ((hm q hq).1.trans (hm p hp).1.symm)))
      · rw [(hm p hp).1,(hx _).mpr rfl]
        decide
    have hwc : 2 < W.card := by
      have h5 : ∀ j, (exBlock j).card = 5 := by decide +kernel
      have hh : (exBlock i).card ≤ W.card + K.card := Finset.card_le_card_sdiff_add_card
      rw [h5] at hh
      omega
    obtain ⟨p,hp,hsc⟩ := ht W hWS hW hwc
    have hbad : L U p.1 ≠ p.2 := by rw [hi,(hm p hp).1,(hm p hp).2]; decide
    have he : score L K w p + w U ≤ 1 := by
      have hsingle : (∑ T ∈ K.powerset, if T = U then w U else 0) = w U := by simp [hU]
      unfold score
      conv_lhs => rhs; rw [← hsingle]
      rw [← Finset.sum_add_distrib,← hw.2]
      refine Finset.sum_le_sum fun T hT => ?_
      by_cases e : T = U
      · simp [e,hbad]
      · rw [if_neg e,add_zero]
        split
        · exact le_rfl
        · exact hw.1 T hT
    linarith
  let T := K.powerset.filter fun U => 0 < w U
  have hsT : ∑ U ∈ T, w U = 1 := by
    unfold T
    rw [Finset.sum_filter_of_ne (fun U hU hn => lt_of_le_of_ne (hw.1 _ hU) (Ne.symm hn)),hw.2]
  have hle : (1 : ℝ) ≤ (T.card : ℝ) * (1 / 4 : ℝ) := by
    calc
      _ = ∑ U ∈ T, w U := hsT.symm
      _ ≤ ∑ _U ∈ T, (1 / 4 : ℝ) := Finset.sum_le_sum fun U hU => small U (Finset.mem_filter.mp hU).1
      _ = _ := by simp
  have hr : (4 : ℝ) ≤ T.card := by linarith
  exact_mod_cast hr


variable {X : Type}

def neg (S : Finset (X × Bool)) := ∀ p ∈ S, p.2 = false
def hit (R : Fin 4 → X → Bool) (S : Finset (X × Bool)) (i : Fin 4) :=
  ∃ p ∈ S, R i p.1 = true

def fvIndex (R : Fin 4 → X → Bool) (S : Finset (X × Bool)) : Fin 4 :=
  if hit R S 0 then (if hit R S 1 then 3 else 1)
  else if hit R S 1 ∧ ¬ hit R S 2 then 2 else 0

lemma fvMiss (R : Fin 4 → X → Bool)
    (hd : ∀ i j, i ≠ j → ∀ x, R i x = true → R j x = false)
    (S : Finset (X × Bool)) (hs : S.card ≤ 2) : ¬ hit R S (fvIndex R S) := by
  unfold fvIndex
  by_cases h0 : hit R S 0
  · rw [if_pos h0]
    by_cases h1 : hit R S 1
    · rw [if_pos h1]
      obtain ⟨x,hx,hx'⟩ := h0
      obtain ⟨y,hy,hy'⟩ := h1
      rintro ⟨z,hz,hz'⟩
      have hxy : x ≠ y := by rintro rfl; simp [hd 0 1 (by decide) _ hx'] at hy'
      have hxz : x ≠ z := by rintro rfl; simp [hd 0 3 (by decide) _ hx'] at hz'
      have hyz : y ≠ z := by rintro rfl; simp [hd 1 3 (by decide) _ hy'] at hz'
      have hh : ({x,y,z} : Finset (X × Bool)) ⊆ S := by rw [Finset.insert_subset_iff, Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨hx,hy,hz⟩
      have hbad := (Finset.card_le_card hh).trans hs
      simp [hxy,hxz,hyz] at hbad
    · rw [if_neg h1]
      exact h1
  · rw [if_neg h0]
    split
    · exact (by assumption : hit R S 1 ∧ ¬ hit R S 2).2
    · exact h0

lemma fvVotes (L : Finset (X × Bool) → X → Bool) (K S : Finset (X × Bool))
    (q : Fin 4 → Finset (X × Bool)) (hq : ∀ i, q i ⊆ K)
    (hp : ∀ p ∈ S, ∃ i, ∀ j, j ≠ i → L (q j) p.1 = p.2) :
    ∃ w, law K w ∧ ∀ p ∈ S, (3:ℝ)/4 ≤ score L K w p := by
  let w := fun U : Finset (X × Bool) => ∑ i : Fin 4, if U = q i then (1:ℝ)/4 else 0
  have hw (T : Finset (Finset (X × Bool))) :
      (∑ U ∈ T, w U) = ∑ i : Fin 4, if q i ∈ T then (1:ℝ)/4 else 0 := by
    unfold w
    rw [Finset.sum_comm]
    simp
  have hq' (i) := Finset.mem_powerset.mpr (hq i)
  refine ⟨w, ⟨fun U _ => ?_, ?_⟩, ?_⟩
  · unfold w
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  · rw [hw]
    norm_num [hq']
  · intro p hps
    obtain ⟨i,hi⟩ := hp p hps
    unfold score
    rw [← Finset.sum_filter, hw, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hsub : (∑ j ∈ Finset.univ.erase i,
        if q j ∈ K.powerset.filter (fun U => L U p.1 = p.2) then (1:ℝ)/4 else 0) = 3/4 := by
      calc
        _ = ∑ _j ∈ Finset.univ.erase i, (1:ℝ)/4 := by
          refine Finset.sum_congr rfl fun j hj => if_pos ?_
          exact Finset.mem_filter.mpr ⟨hq' j,hi j (Finset.mem_erase.mp hj).1⟩
        _ = _ := by norm_num [Finset.card_erase_of_mem]
    rw [hsub]
    exact le_add_of_nonneg_right (by split <;> norm_num)

lemma fvDirect (L : Finset (X × Bool) → X → Bool) (K S : Finset (X × Bool))
    (hp : fits (L K) S) :
    ∃ w, law K w ∧ ∀ p ∈ S, (3:ℝ)/4 ≤ score L K w p :=
  fvVotes L K S (fun _ => K) (fun _ => Finset.Subset.refl K)
    (fun p h => ⟨0,fun _ _ => hp p.1 p.2 h⟩)



lemma fvNeg (L : Finset (X × Bool) → X → Bool) (R : Fin 4 → X → Bool)
    (hd : ∀ i j, i ≠ j → ∀ x, R i x = true → R j x = false)
    (hl : ∀ U : Finset (X × Bool), U.card ≤ 2 → neg U → L U = R (fvIndex R U))
    (S : Finset (X × Bool)) (hs : neg S) :
    ∃ K ⊆ S, K.card ≤ 2 ∧ ∃ w, law K w ∧ ∀ p ∈ S, (3:ℝ)/4 ≤ score L K w p := by
  have nh (U : Finset (X × Bool)) (hu : U ⊆ S) : neg U := fun p h => hs p (hu h)
  have h0 : L ∅ = R 0 := by
    rw [hl _ (by simp) (nh _ (Finset.empty_subset _))]
    simp [fvIndex,hit]
  by_cases hs0 : hit R S 0
  case neg =>
    refine ⟨∅,Finset.empty_subset _,by simp,fvDirect L _ _ ?_⟩
    rw [h0]
    intro x b h
    have hx : R 0 x ≠ true := fun e => hs0 ⟨(x,b),h,e⟩
    exact (Bool.eq_false_iff.mpr hx).trans (hs (x,b) h).symm
  obtain ⟨x,hx,hx0⟩ := hs0
  have h1 : L {x} = R 1 := by
    rw [hl _ (by simp) (nh _ (Finset.singleton_subset_iff.mpr hx))]
    simp [fvIndex,hit,hx0,hd 0 1 (by decide) _ hx0]
  by_cases hs1 : hit R S 1
  case neg =>
    refine ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,fvDirect L _ _ ?_⟩
    rw [h1]
    intro z b h
    have hz : R 1 z ≠ true := fun e => hs1 ⟨(z,b),h,e⟩
    exact (Bool.eq_false_iff.mpr hz).trans (hs (z,b) h).symm
  obtain ⟨y,hy,hy1⟩ := hs1
  have h2 : L {y} = R 2 := by
    rw [hl _ (by simp) (nh _ (Finset.singleton_subset_iff.mpr hy))]
    simp [fvIndex,hit,hy1,hd 1 0 (by decide) _ hy1,hd 1 2 (by decide) _ hy1]
  have hks : ({x,y} : Finset (X × Bool)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have hkc : ({x,y} : Finset (X × Bool)).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have h3 : L {x,y} = R 3 := by
    rw [hl _ hkc (nh _ hks)]
    have a : hit R {x,y} 0 := ⟨x,by simp,hx0⟩
    have b : hit R {x,y} 1 := ⟨y,by simp,hy1⟩
    simp [fvIndex,a,b]
  let q : Fin 4 → Finset (X × Bool) := ![∅,{x},{y},{x,y}]
  have hq (i) : q i ⊆ {x,y} := by fin_cases i <;> simp [q]
  have hq' (i) : L (q i) = R i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  refine ⟨{x,y},hks,hkc,fvVotes L _ S q hq ?_⟩
  intro p hp
  by_cases hh : ∃ i, R i p.1 = true
  · obtain ⟨i,hi⟩ := hh
    exact ⟨i,fun j hj => by rw [hq',hd i j hj.symm _ hi,hs p hp]⟩
  · exact ⟨0,fun j _ => by
      rw [hq',hs p hp]
      exact Bool.eq_false_iff.mpr fun e => hh ⟨j,e⟩⟩



theorem fvAll (X : Type) [Finite X] (H : Set (X → Bool)) (ha : admissible H)
    (R : Fin 4 → X → Bool) (hR : ∀ i, R i ∈ H)
    (hd : ∀ i j, i ≠ j → ∀ x, R i x = true → R j x = false) :
    ∃ L, works H L ∧ ∀ U : Finset (X × Bool), U.card ≤ 2 →
      (∀ p ∈ U, p.2 = false) → ∃ i, L U = R i := by
  obtain ⟨M,hM,hpos⟩ := fvPos H ha
  let L (U : Finset (X × Bool)) := if U.card ≤ 2 ∧ neg U then R (fvIndex R U) else M U
  have hl (U : Finset (X × Bool)) (hc : U.card ≤ 2) (hn : neg U) :
      L U = R (fvIndex R U) := if_pos ⟨hc,hn⟩
  refine ⟨L,⟨?_,?_⟩,fun U hc hn => ⟨_,hl U hc hn⟩⟩
  · intro U hu
    unfold L
    split
    · rename_i h
      refine ⟨hR _,?_⟩
      intro x b hx
      have hf : R (fvIndex R U) x ≠ true := fun e => fvMiss R hd U h.1 ⟨(x,b),hx,e⟩
      exact (Bool.eq_false_iff.mpr hf).trans (h.2 (x,b) hx).symm
    · exact hM U hu
  · intro S hs
    by_cases hp : ∃ p ∈ S, p.2 = true
    · obtain ⟨K,hk,hc,⟨p,hp',ht⟩,hfit⟩ := hpos S hs hp
      have hbad : ¬ (K.card ≤ 2 ∧ neg K) := fun h => by
        have hf := h.2 p hp'
        simp [ht] at hf
      refine ⟨K,hk,hc,fvDirect L _ _ ?_⟩
      unfold L
      rw [if_neg hbad]
      exact hfit
    · exact fvNeg L R hd hl S (fun p h => Bool.eq_false_iff.mpr fun e => hp ⟨p,h,e⟩)

end
end FVD



theorem Conjectures.SampleCompression.FourVoteDisjointLines : (by
  classical
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (H : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ H, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let law {X : Type} (K : Finset (X × Bool)) (w : Finset (X × Bool) → ℝ) : Prop :=
    (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1
  let score {X : Type} (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
      (w : Finset (X × Bool) → ℝ) (p : X × Bool) :=
    ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let test {X : Type} (H : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (K S : Finset (X × Bool)) (w : Finset (X × Bool) → ℝ) (r : ℕ) : Prop :=
    ∀ W ⊆ S, star H K W → r < W.card → ∃ p ∈ W, (3:ℝ)/4 ≤ score L K w p
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, fits h S
  let admissible {X : Type} (H : Set (X → Bool)) : Prop :=
    (∀ f ∈ H, ∀ g ∈ H, f ≠ g → ∀ x y, f x = true → g x = true →
      f y = true → g y = true → x = y) ∧
    ∃ R : Fin 4 → X → Bool, Function.Injective R ∧ (∀ i, R i ∈ H) ∧
      ∀ i j, i ≠ j → ∀ x, R i x = true → R j x = false
  let works {X : Type} (H : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    (∀ U, real H U → L U ∈ H ∧ fits (L U) U) ∧
    ∀ S, real H S → ∃ K ⊆ S, K.card ≤ 2 ∧
      ∃ w, law K w ∧ ∀ p ∈ S, (3:ℝ)/4 ≤ score L K w p
  exact (∀ (X : Type), Finite X → ∀ H : Set (X → Bool), admissible H → ∃ L, works H L) ∧
    (∃ H : Set (Fin 25 → Bool), H.ncard = 30 ∧ admissible H ∧
      ∃ L, works H L ∧ ∃ S, real H S ∧
        ∀ K ⊆ S, K.card ≤ 2 → ∀ w, law K w → test H L K S w 2 →
          4 ≤ (K.powerset.filter fun U => 0 < w U).card)) := by
  classical
  constructor
  · intro X hfin H ha
    obtain ⟨R,_,hR,hd⟩ := ha.2
    obtain ⟨L,hL,_⟩ := FVD.fvAll X H ha R hR hd
    exact ⟨L,hL⟩
  · exact FVD.fvEx FVD.fvAll

