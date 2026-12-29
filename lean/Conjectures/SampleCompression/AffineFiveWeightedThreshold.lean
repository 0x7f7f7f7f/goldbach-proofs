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




namespace FVD
noncomputable section
open scoped Classical
def row5 (i : Fin 30) (x : Fin 25) : Bool :=
  let bits : Fin 30 → ℕ := ![1082401,2164802,4329604,8659208,17318416,31,992,31744,1015808,32505856,17043521,8521776,4261384,2146564,1581186,4720897,16850980,2360464,8425986,1196104,8470657,2625576,16909570,4235344,1313284,2236929,4472866,8913988,16812168,1118480]
  (bits i).testBit x.val

def H5 : Set (Fin 25 → Bool) := Set.range row5




set_option maxHeartbeats 400000 in
set_option maxRecDepth 6000 in
theorem a5Inj : Function.Injective row5 := by
  have h : ∀ i j : Fin 30, i ≠ j → ∃ x : Fin 25, row5 i x ≠ row5 j x := by
    decide +kernel
  intro i j eq
  by_contra hn
  obtain ⟨x,hx⟩ := h i j hn
  exact hx (congrFun eq x)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 6000 in
theorem a5Pair : ∀ i j : Fin 30, i ≠ j →
    (Finset.univ.filter fun x : Fin 25 => row5 i x = true ∧ row5 j x = true).card ≤ 1 := by
  decide +kernel

set_option maxHeartbeats 400000 in
theorem a5Adm : admissible H5 := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne x y hix hjx hiy hjy
    have hij : i ≠ j := fun e => hne (congrArg row5 e)
    exact Finset.card_le_one.mp (a5Pair i j hij) x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hix,hjx⟩) y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiy,hjy⟩)
  · let f : Fin 4 → Fin 30 := fun i => ⟨i.val,by omega⟩
    refine ⟨fun i => row5 (f i), ?_,fun i => ⟨f i,rfl⟩,?_⟩
    · intro i j hij
      exact Fin.ext (congrArg (fun a : Fin 30 => a.val) (a5Inj hij))
    · unfold f
      decide +kernel




theorem a5VC {X : Type} (H : Set (X → Bool)) (ha : admissible H) (D : Finset X)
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

theorem a5Missing (hinj : Function.Injective row5)
    (L : Finset (Fin 25 × Bool) → Fin 25 → Bool) : ∃ i : Fin 30,
    ∀ U : Finset (Fin 25 × Bool), U.card ≤ 1 → (∀ p ∈ U, p.2 = false) → row5 i ≠ L U := by
  classical
  let M := Finset.univ.image (fun x : Fin 25 => L {(x,false)})
  have hM : M.card ≤ 25 := Finset.card_image_le.trans (by simp)
  have hB : (insert (L ∅) M).card ≤ 26 :=
    (Finset.card_insert_le _ _).trans (by omega)
  by_contra! h
  have hsub : Finset.univ.image row5 ⊆ insert (L ∅) M := by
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





def a5Line (i : Fin 30) : Finset (Fin 25 × Bool) :=
  Finset.univ.filter fun p => p.2 = false ∧ row5 i p.1 = true
def a5Pencil (x : Fin 25) : Finset (Fin 30) :=
  Finset.univ.filter fun i => row5 i x = true

set_option maxHeartbeats 400000 in
set_option maxRecDepth 5000 in
theorem a5StarInj : Function.Injective row5 := by
  have h : ∀ i j : Fin 30, i ≠ j → ∃ x, row5 i x ≠ row5 j x := by decide +kernel
  intro i j e
  by_contra hn
  obtain ⟨x,hx⟩ := h i j hn
  exact hx (congrFun e x)

set_option maxHeartbeats 400000 in
theorem a5Star (ha : admissible H5) (i j : Fin 30) (hne : row5 i ≠ row5 j)
    (K : Finset (Fin 25 × Bool)) (hk : K.card ≤ 1) (hneg : ∀ p ∈ K, p.2 = false) :
    ∃ W : Finset (Fin 25 × Bool),
      (∀ p ∈ W, p.2 = false ∧ row5 i p.1 = false ∧ row5 j p.1 = true) ∧
      star H5 K W ∧ 2 < W.card := by
  let T := a5Line j
  let C := T.filter (fun p => row5 i p.1 = true)
  let W := (T \ C) \ K
  have hr (a : Fin 30) : row5 a ∈ H5 := ⟨a,rfl⟩
  have hline (p) (hp : p ∈ T) : p.2 = false ∧ row5 j p.1 = true :=
    (Finset.mem_filter.mp hp).2
  have hW (p) (hp : p ∈ W) : p.2 = false ∧ row5 i p.1 = false ∧ row5 j p.1 = true := by
    obtain ⟨ht,hc⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1
    refine ⟨(hline p ht).1,?_,(hline p ht).2⟩
    have hn : row5 i p.1 ≠ true := fun h => hc (Finset.mem_filter.mpr ⟨ht,h⟩)
    simpa using hn
  refine ⟨W,hW,?_,?_⟩
  · intro p hp
    let U := a5Pencil p.1 \ {j}
    have hcard : ∀ x, (a5Pencil x).card = 6 := by decide +kernel
    have hu : 1 < U.card := by
      have h : (a5Pencil p.1).card ≤ U.card + ({j} : Finset (Fin 30)).card :=
        Finset.card_le_card_sdiff_add_card
      rw [hcard, Finset.card_singleton] at h
      omega
    have hmem (a) (ha : a ∈ U) : row5 a p.1 = true ∧ a ≠ j := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp ha
      exact ⟨(Finset.mem_filter.mp h).2, by simpa using h'⟩
    have hex : ∃ a ∈ U, ∀ q ∈ K, row5 a q.1 = false := by
      by_contra! hn
      obtain ⟨a,ha',b,hb',hab⟩ := Finset.one_lt_card.mp hu
      obtain ⟨q,hq,he⟩ := hn a ha'
      obtain ⟨z,hz,hf⟩ := hn b hb'
      have eq := Finset.card_le_one.mp hk q hq z hz
      subst z
      have h1 : row5 a q.1 = true := by simpa using he
      have h2 : row5 b q.1 = true := by simpa using hf
      have e := ha.1 _ (hr a) _ (hr b) (a5StarInj.ne hab) q.1 p.1 h1 h2
        (hmem a ha').1 (hmem b hb').1
      have ep : q = p := Prod.ext e ((hneg q hq).trans (hW p hp).1.symm)
      exact (Finset.mem_sdiff.mp hp).2 (ep ▸ hq)
    obtain ⟨a,ha',he⟩ := hex
    refine ⟨row5 a,hr a,?_,?_,?_⟩
    · intro x b hb
      exact (he (x,b) hb).trans (hneg (x,b) hb).symm
    · intro q hq hn
      rw [(hW q hq).1]
      have h : row5 a q.1 ≠ true := by
        intro hq'
        have e := ha.1 _ (hr a) _ (hr j) (a5StarInj.ne (hmem a ha').2)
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
    have hcard : ∀ a, (a5Line a).card = 5 := by decide +kernel
    have hj : T.card = 5 := hcard j
    have h1 : T.card ≤ (T \ C).card + C.card := Finset.card_le_card_sdiff_add_card
    have h2 : (T \ C).card ≤ W.card + K.card := Finset.card_le_card_sdiff_add_card
    omega


end
end FVD


theorem Conjectures.SampleCompression.AffineFiveWeightedThreshold : (by
  classical
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let real {X : Type} (G : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ G, fits h S
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real G U → L U ∈ G ∧ fits (L U) U
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let bits : Fin 30 → ℕ := ![1082401,2164802,4329604,8659208,17318416,31,992,31744,1015808,32505856,17043521,8521776,4261384,2146564,1581186,4720897,16850980,2360464,8425986,1196104,8470657,2625576,16909570,4235344,1313284,2236929,4472866,8913988,16812168,1118480]
  let H : Set (Fin 25 → Bool) :=
    Set.range (fun (i : Fin 30) (x : Fin 25) => (bits i).testBit x.val)
  let vc2 := ∀ D : Finset (Fin 25),
    (∀ g : Fin 25 → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = g x) → D.card ≤ 2
  let weighted (k : ℕ) : Prop :=
    ∃ L : Finset (Fin 25 × Bool) → Fin 25 → Bool, consistent H L ∧
      ∀ S, real H S → ∃ K ⊆ S, K.card ≤ k ∧
        ∃ w : Finset (Fin 25 × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star H K W → 2 < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  exact vc2 ∧ ¬ weighted 1 ∧ weighted 2) := by
  classical
  intro fits real consistent star bits H vc2 weighted
  have ha : FVD.admissible FVD.H5 := FVD.a5Adm
  refine ⟨FVD.a5VC FVD.H5 ha, ?_, ?_⟩
  · rintro ⟨L, hl, hwork⟩
    obtain ⟨i, hi⟩ := FVD.a5Missing FVD.a5Inj L
    let S : Finset (Fin 25 × Bool) :=
      Finset.univ.filter fun p => p.2 = false ∧ FVD.row5 i p.1 = false
    have hs (p) : p ∈ S ↔ p.2 = false ∧ FVD.row5 i p.1 = false := by simp [S]
    have hreal : real H S := by
      refine ⟨FVD.row5 i, ⟨i,rfl⟩, ?_⟩
      intro x b hxb
      obtain ⟨hb, hx⟩ := (hs (x,b)).mp hxb
      exact hx.trans hb.symm
    obtain ⟨K, hk, hkc, w, ⟨hn, ht⟩, htest⟩ := hwork S hreal
    have hneg (p) (hp : p ∈ K) := ((hs p).mp (hk hp)).1
    have small (U) (hu : U ∈ K.powerset) : w U ≤ 1 / 4 := by
      have hu' := Finset.mem_powerset.mp hu
      have hr : real H U := by
        obtain ⟨f,hf,hh⟩ := hreal
        exact ⟨f,hf,fun x b hx => hh x b (hk (hu' hx))⟩
      obtain ⟨j, hj⟩ := (hl U hr).1
      change FVD.row5 j = L U at hj
      have hij : FVD.row5 i ≠ FVD.row5 j := by
        rw [hj]
        exact hi U ((Finset.card_le_card hu').trans hkc) (fun p hp => hneg p (hu' hp))
      obtain ⟨W, hw, hstar, hwc⟩ := FVD.a5Star ha i j hij K hkc hneg
      have hws : W ⊆ S := fun p hp => (hs p).mpr ⟨(hw p hp).1, (hw p hp).2.1⟩
      obtain ⟨p, hp, hscore⟩ := htest W hws hstar hwc
      have hbad : L U p.1 ≠ p.2 := by
        rw [← hj, (hw p hp).2.2, (hw p hp).1]
        decide
      have hh : (∑ V ∈ K.powerset, if L V p.1 = p.2 then w V else 0) + w U ≤ 1 := by
        have he : (∑ V ∈ K.powerset, if V = U then w U else 0) = w U := by simp [hu]
        conv_lhs => rhs; rw [← he]
        rw [← Finset.sum_add_distrib, ← ht]
        refine Finset.sum_le_sum fun V hv => ?_
        by_cases heq : V = U
        · simp [heq, hbad]
        · rw [if_neg heq, add_zero]
          split
          · exact le_rfl
          · exact hn V hv
      linarith only [hh, hscore]
    have hsum := Finset.sum_le_sum small
    rw [ht, Finset.sum_const, nsmul_eq_mul] at hsum
    have hc : (K.powerset.card : ℝ) ≤ 2 := by
      exact_mod_cast (show K.powerset.card ≤ 2 by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by decide) hkc)
    linarith only [hsum, hc]
  · obtain ⟨R, _, hR, hd⟩ := ha.2
    obtain ⟨L, ⟨hl, hwork⟩, _⟩ := FVD.fvAll (Fin 25) FVD.H5 ha R hR hd
    refine ⟨L, hl, ?_⟩
    intro S hS
    obtain ⟨K, hk, hkc, w, hw, hp⟩ := hwork S hS
    refine ⟨K, hk, hkc, w, hw, ?_⟩
    intro W hW _ hc
    obtain ⟨p, h⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    exact ⟨p, h, hp p (hW h)⟩

