import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section
open Finset

namespace ExchangeQuota

variable {α : Type*} [DecidableEq α]

def Good (R : α → α → Prop) (X : Finset α) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ¬R u v

def excess (R : α → α → Prop) [DecidableRel R] (X T : Finset α) : ℕ :=
  ∑ x ∈ X \ T, ((T.filter (R x)).card - 2)

def Fits (R : α → α → Prop) [DecidableRel R] (X T : Finset α) : Prop :=
  2 * X.card + excess R X T < 2 * T.card

def Step (X Y : Finset α) : Prop :=
  X.card = Y.card ∧ (X \ Y).card ≤ 1

variable {R : α → α → Prop} [DecidableRel R] {X Y Z T : Finset α}

omit [DecidableEq α] in
theorem count_both (A B : Finset α) :
    (∑ x ∈ A, (B.filter (R x)).card) =
    ∑ y ∈ B, (A.filter (fun x => R x y)).card := by
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, if R x y then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp
    _ = ∑ y ∈ B, ∑ x ∈ A, if R x y then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter]
      simp

theorem thin (h : Fits R X T) :
    ∃ y ∈ T \ X, ((X \ T).filter (fun x => R x y)).card ≤ 1 := by
  by_contra! hf
  have low : 2 * (T \ X).card ≤ ∑ y ∈ T \ X, ((X \ T).filter (fun x => R x y)).card := by
    calc
      _ = ∑ _y ∈ T \ X, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun y hy => hf y hy
  rw [← count_both] at low
  have high : (∑ x ∈ X \ T, ((T \ X).filter (R x)).card) ≤
      2 * (X \ T).card + excess R X T := by
    calc
      _ ≤ ∑ x ∈ X \ T, (2 + ((T.filter (R x)).card - 2)) := by
        apply sum_le_sum
        intro x _
        have le : ((T \ X).filter (R x)).card ≤ (T.filter (R x)).card :=
          card_le_card (filter_subset_filter _ sdiff_subset)
        omega
      _ = _ := by rw [sum_add_distrib]; simp [excess, Nat.mul_comm]
  have h₁ := card_sdiff_add_card_inter X T
  have h₂ := card_sdiff_add_card_inter T X
  rw [inter_comm] at h₂
  unfold Fits at h
  omega

theorem move (sym : ∀ x y, R x y → R y x) (gx : Good R X) (gt : Good R T)
    (h : Fits R X T) (hn : ¬X ⊆ T) :
    ∃ Y, Good R Y ∧ Step X Y ∧ Y ⊆ X ∪ T ∧
      (Y \ T).card + 1 = (X \ T).card ∧ Fits R Y T := by
  obtain ⟨y, hy, hc⟩ := thin h
  obtain ⟨yt, yx⟩ := mem_sdiff.mp hy
  have pick : ∃ x ∈ X \ T, ∀ z ∈ X, R z y → z = x := by
    by_cases hb : ∃ x ∈ X, R x y
    · obtain ⟨x, hx, hxy⟩ := hb
      have xt : x ∈ X \ T := mem_sdiff.mpr ⟨hx, fun hxt => gt x hxt y yt hxy⟩
      refine ⟨x, xt, ?_⟩
      intro z hz hzy
      have zt : z ∈ X \ T := mem_sdiff.mpr ⟨hz, fun hzt => gt z hzt y yt hzy⟩
      exact card_le_one_iff.mp hc (mem_filter.mpr ⟨zt,hzy⟩) (mem_filter.mpr ⟨xt,hxy⟩)
    · obtain ⟨x, hx⟩ := sdiff_nonempty.mpr hn
      exact ⟨x, hx, fun z hz hzy => (hb ⟨z,hz,hzy⟩).elim⟩
  obtain ⟨x, hx, unique⟩ := pick
  have xx := (mem_sdiff.mp hx).1
  let V := X.erase x
  let W := insert y V
  have hv : V ⊆ X := erase_subset _ _
  have wc : W.card = X.card := by
    unfold W
    rw [card_insert_of_notMem (fun hvy => yx (hv hvy))]
    exact card_erase_add_one xx
  have no (z : α) (hz : z ∈ V) : ¬R z y :=
    fun hzy => (mem_erase.mp hz).1 (unique z (hv hz) hzy)
  have gw : Good R W := by
    intro u hu v hv'
    rcases mem_insert.mp hu with e | huV
    · rw [e]
      rcases mem_insert.mp hv' with f | hvV
      · rw [f]
        exact gt _ yt _ yt
      · exact fun hzy => no _ hvV (sym _ _ hzy)
    · rcases mem_insert.mp hv' with f | hvV
      · rw [f]
        exact no _ huV
      · exact gx _ (hv huV) _ (hv hvV)
  have diff : W \ T = (X \ T).erase x := by
    ext z
    by_cases hz : z = y
    · subst z
      simp [yt]
    · simp only [W, V, mem_sdiff, mem_insert, mem_erase, hz, false_or, and_assoc]
  have step : Step X W := by
    refine ⟨wc.symm, ?_⟩
    have sub : X \ W ⊆ {x} := by
      intro z hz
      obtain ⟨zx, zw⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra zne
      exact zw (mem_insert_of_mem (mem_erase.mpr ⟨zne,zx⟩))
    simpa using card_le_card sub
  have sub : W ⊆ X ∪ T := by
    intro z hz
    rcases mem_insert.mp hz with hz | hz
    · exact mem_union_right _ (hz.symm ▸ yt)
    · exact mem_union_left _ (hv hz)
  have le : excess R W T ≤ excess R X T := by
    unfold excess
    rw [diff]
    exact sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨W, gw, step, sub, ?_, ?_⟩
  · rw [diff]
    exact card_erase_add_one hx
  · unfold Fits at h ⊢
    omega

end ExchangeQuota
end

section
open Finset

namespace ExchangeQuota

variable {α : Type*} [DecidableEq α]

def Valid (R : α → α → Prop) (A : Finset α) (k : ℕ) (X : Finset α) : Prop :=
  Good R X ∧ X ⊆ A ∧ X.card = k

inductive Walk (R : α → α → Prop) (A : Finset α) (k : ℕ) :
    Finset α → Finset α → ℕ → Prop
  | stay {X} : Valid R A k X → Walk R A k X X 0
  | single {X Y} : Valid R A k X → Valid R A k Y → Step X Y → Walk R A k X Y 1
  | join {X Y Z m n} : Walk R A k X Y m → Walk R A k Y Z n → Walk R A k X Z (m+n)

variable {R : α → α → Prop} {A X Y Z T : Finset α} {k n : ℕ}

theorem diff_eq (h : X.card = Y.card) : (X \ Y).card = (Y \ X).card := by
  have a := card_sdiff_add_card_inter X Y
  have b := card_sdiff_add_card_inter Y X
  rw [inter_comm] at b
  omega

theorem Step.symm (p : Step X Y) : Step Y X :=
  ⟨p.1.symm, by rw [← diff_eq p.1]; exact p.2⟩

theorem Walk.back (p : Walk R A k X Y n) : Walk R A k Y X n := by
  induction p with
  | stay h => exact .stay h
  | single u v w => exact .single v u w.symm
  | join _ _ ih jh => rw [Nat.add_comm]; exact .join jh ih

theorem Walk.finish (p : Walk R A k X Y n) : Valid R A k Y := by
  induction p with
  | stay h => exact h
  | single _ v _ => exact v
  | join _ _ _ jh => exact jh

theorem Walk.value (p : Walk R A k X Y n) (f : Finset α → ℤ)
    (lip : ∀ U V, Valid R A k U → Valid R A k V → Step U V → f V ≤ f U + 1)
    (v : ℤ) (lo : f X ≤ v) (hi : v ≤ f Y) : ∃ Z, Valid R A k Z ∧ f Z = v := by
  induction p with
  | stay h => exact ⟨_, h, le_antisymm lo hi⟩
  | @single U V hu hv s =>
    have hl := lip U V hu hv s
    by_cases eq : f U = v
    · exact ⟨U,hu,eq⟩
    · exact ⟨V,hv,by omega⟩
  | @join U V W m t _ _ ih jh =>
    rcases le_total v (f V) with h | h
    · exact ih lo h
    · exact jh h hi

theorem inside {X : Finset α} (u : Valid R A k X) (v : Valid R A k Y) (xt : X ⊆ T) (yt : Y ⊆ T)
    (gt : Good R T) : Walk R A k X Y (X \ Y).card := by
  have eq : X.card = Y.card := u.2.2.trans v.2.2.symm
  by_cases sub : X ⊆ Y
  · have xy := eq_of_subset_of_card_le sub eq.ge
    subst Y
    simpa using (Walk.stay u)
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr sub
  have hn : (Y \ X).Nonempty := card_pos.mp (by
    rw [← diff_eq eq]
    exact card_pos.mpr ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := hn
  obtain ⟨yy,yx⟩ := mem_sdiff.mp hy
  let W := insert y (X.erase x)
  have wc : W.card = X.card := by
    unfold W
    rw [card_insert_of_notMem (fun h => yx (mem_erase.mp h).2)]
    exact card_erase_add_one (mem_sdiff.mp hx).1
  have wt : W ⊆ T := insert_subset (yt yy) (Subset.trans (erase_subset _ _) xt)
  have wa : W ⊆ A := insert_subset (v.2.1 yy) (Subset.trans (erase_subset _ _) u.2.1)
  have w : Valid R A k W :=
    ⟨fun a ha b hb => gt a (wt ha) b (wt hb), wa, wc.trans u.2.2⟩
  have st : Step X W := by
    refine ⟨wc.symm, ?_⟩
    have sub' : X \ W ⊆ {x} := by
      intro z hz
      obtain ⟨zx,zw⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra zne
      exact zw (mem_insert_of_mem (mem_erase.mpr ⟨zne,zx⟩))
    simpa using card_le_card sub'
  have diff : W \ Y = (X \ Y).erase x := by
    ext z
    by_cases hz : z = y
    · subst z
      simp [yy]
    · simp only [W, mem_sdiff, mem_insert, mem_erase, hz, false_or, and_assoc]
  have less : (W \ Y).card+1 = (X \ Y).card := by
    rw [diff]
    exact card_erase_add_one hx
  have hrest := inside w v wt yt gt
  rw [← less, Nat.add_comm]
  exact .join (.single u w st) hrest
termination_by (X \ Y).card
decreasing_by exact Nat.lt_of_succ_le less.le

variable [DecidableRel R]

theorem approach {X : Finset α} (sym : ∀ x y, R x y → R y x) (u : Valid R A k X) (ta : T ⊆ A)
    (gt : Good R T) (h : Fits R X T) : ∃ Z ⊆ T, Walk R A k X Z (X \ T).card := by
  by_cases sub : X ⊆ T
  · refine ⟨X,sub,?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty]
    exact .stay u
  obtain ⟨Y,gy,st,yu,dc,hy⟩ := move sym u.1 gt h sub
  have v : Valid R A k Y :=
    ⟨gy,Subset.trans yu (union_subset u.2.1 ta), st.1.symm.trans u.2.2⟩
  obtain ⟨Z,zt,route⟩ := approach sym v ta gt hy
  refine ⟨Z,zt,?_⟩
  rw [← dc, Nat.add_comm]
  exact .join (.single u v st) route
termination_by (X \ T).card
decreasing_by omega

theorem bridge (sym : ∀ x y, R x y → R y x) (u : Valid R A k X) (v : Valid R A k Y)
    (ta : T ⊆ A) (gt : Good R T) (hx : Fits R X T) (hy : Fits R Y T) :
    ∃ m ≤ (X \ T).card + (Y \ T).card + min k (T.card - k), Walk R A k X Y m := by
  obtain ⟨U,ut,a⟩ := approach sym u ta gt hx
  obtain ⟨V,vt,b⟩ := approach sym v ta gt hy
  have h := inside a.finish b.finish ut vt gt
  have le : (U \ V).card ≤ min k (T.card-k) := by
    apply le_min
    · exact (card_le_card sdiff_subset).trans_eq a.finish.2.2
    · have lt : (U \ V).card ≤ (T \ V).card :=
        card_le_card (sdiff_subset_sdiff ut (Subset.refl _))
      rwa [card_sdiff_of_subset vt,b.finish.2.2] at lt
  exact ⟨_,by omega, .join (.join a h) b.back⟩

end ExchangeQuota
end

section
open Finset

namespace ExchangeQuota

variable {α β : Type*} [DecidableEq α]
variable {R : α → α → Prop} {A X Y T : Finset α} {k : ℕ}

theorem mark_upper (P : α → Prop) [DecidablePred P] (h : Step X Y) :
    ((Y.filter P).card : ℤ) ≤ (X.filter P).card + 1 := by
  have sub : Y.filter P ⊆ X.filter P ∪ (Y \ X) := by
    intro y hy
    obtain ⟨yy, hp⟩ := mem_filter.mp hy
    by_cases hx : y ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hp⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨yy,hx⟩)
  have n := (card_le_card sub).trans (card_union_le _ _)
  have l := h.symm.2
  omega

variable [DecidableRel R]

theorem count_interval (sym : ∀ x y, R x y → R y x) (u : Valid R A k X) (v : Valid R A k Y)
    (ta : T ⊆ A) (gt : Good R T) (hx : Fits R X T) (hy : Fits R Y T)
    (P : α → Prop) [DecidablePred P] (n : ℕ) (lo : (X.filter P).card ≤ n)
    (hi : n ≤ (Y.filter P).card) : ∃ Z, Valid R A k Z ∧ (Z.filter P).card = n := by
  obtain ⟨m,_,p⟩ := bridge sym u v ta gt hx hy
  obtain ⟨Z,w,hz⟩ := p.value (fun S => ((S.filter P).card : ℤ))
    (fun _ _ _ _ h => mark_upper P h) n (by exact_mod_cast lo) (by exact_mod_cast hi)
  exact ⟨Z,w,by exact_mod_cast hz⟩

theorem all_amounts (sym : ∀ x y, R x y → R y x) (gx : Good R X) (gt : Good R T)
    (h : Fits R X T) (hd : Disjoint X T) (n : ℕ) (hn : n ≤ X.card) :
    ∃ Z, Valid R (X ∪ T) X.card Z ∧ (Z.filter (· ∈ T)).card = n := by
  have u : Valid R (X ∪ T) X.card X := ⟨gx,subset_union_left,rfl⟩
  obtain ⟨Y,yt,p⟩ := approach sym u subset_union_right gt h
  have eq : Y.filter (· ∈ T) = Y := filter_true_of_mem fun _ hy => yt hy
  have em : X.filter (· ∈ T) = ∅ := filter_eq_empty_iff.mpr (fun _ hx => disjoint_left.mp hd hx)
  obtain ⟨Z,w,hz⟩ := p.value (fun S => ((S.filter (· ∈ T)).card : ℤ))
    (fun _ _ _ _ l => mark_upper (· ∈ T) l) n (by simp [em]) (by
      rw [eq, p.finish.2.2]
      exact_mod_cast hn)
  exact ⟨Z,w,by exact_mod_cast hz⟩

theorem fits_of_cost (d : α → ℕ)
    (cover : ∀ x ∈ X, (T.filter (R x)).card ≤ d x)
    (tight : (∑ x ∈ X, max 2 (d x)) < 2 * T.card) : Fits R X T := by
  have le : excess R X T ≤ ∑ x ∈ X, (d x - 2) := by
    unfold excess
    refine (sum_le_sum_of_subset (f := fun x => (T.filter (R x)).card-2)
      (show X \ T ⊆ X from sdiff_subset)).trans ?_
    exact sum_le_sum fun x hx => Nat.sub_le_sub_right (cover x hx) 2
  have eq : (∑ x ∈ X, max 2 (d x)) = 2 * X.card + ∑ x ∈ X, (d x - 2) := by
    calc
      _ = ∑ x ∈ X, (2 + (d x - 2)) := sum_congr rfl fun x _ => by omega
      _ = _ := by rw [sum_add_distrib]; simp [Nat.mul_comm]
  unfold Fits
  omega

theorem fits_two (cover : ∀ x ∈ X, (T.filter (R x)).card ≤ 2)
    (less : X.card < T.card) : Fits R X T :=
  fits_of_cost (fun _ => 2) cover (by simp [Nat.mul_comm, less])

omit [DecidableEq α] in
theorem resource_count (s : α → Finset β)
    (hit : ∀ x y, R x y → ∃ z ∈ s x, z ∈ s y)
    (pack : ∀ y ∈ T, ∀ w ∈ T, ∀ z ∈ s y, z ∈ s w → y = w)
    (x : α) : (T.filter (R x)).card ≤ (s x).card := by
  classical
  let U := T.filter (R x)
  have assign (y : α) (hy : y ∈ U) : ∃ z ∈ s x, z ∈ s y :=
    hit x y (mem_filter.mp hy).2
  by_cases h : U.Nonempty
  · obtain ⟨y0,hy0⟩ := h
    obtain ⟨z0,_,_⟩ := assign y0 hy0
    let f (y : α) := if hy : y ∈ U then (assign y hy).choose else z0
    have good (y : α) (hy : y ∈ U) : f y ∈ s x ∧ f y ∈ s y := by
      simp only [f, dite_eq_left hy]
      exact (assign y hy).choose_spec
    apply card_le_card_of_injOn f
    · intro y hy
      exact (good y hy).1
    · intro u hu v hv e
      exact pack u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 (f u)
        (good u hu).2 (e.symm ▸ (good v hv).2)
  · change U.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

theorem fits_packing (s : α → Finset β)
    (hit : ∀ x y, R x y → ∃ z ∈ s x, z ∈ s y)
    (pack : ∀ y ∈ T, ∀ w ∈ T, ∀ z ∈ s y, z ∈ s w → y = w)
    (tight : (∑ x ∈ X, max 2 (s x).card) < 2 * T.card) : Fits R X T :=
  fits_of_cost (fun x => (s x).card) (fun x _ => resource_count s hit pack x) tight

theorem fits_uniform (s : α → Finset β)
    (hit : ∀ x y, R x y → ∃ z ∈ s x, z ∈ s y)
    (pack : ∀ y ∈ T, ∀ w ∈ T, ∀ z ∈ s y, z ∈ s w → y = w)
    (d : ℕ) (low : 2 ≤ d) (width : ∀ x ∈ X, (s x).card ≤ d)
    (tight : X.card * d < 2 * T.card) : Fits R X T := by
  apply fits_packing s hit pack
  calc
    _ ≤ ∑ _x ∈ X, d := sum_le_sum fun x hx => max_le low (width x hx)
    _ < _ := by simpa using tight

end ExchangeQuota
end

theorem Conjectures.Goldbach.ResourcePackingInterpolation :
  (by
  classical
  exact ∀ (α β : Type) [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (A X Y T : Finset α) (s : α → Finset β) (P : α → Prop) [DecidablePred P] (k n : ℕ),
    let ok := fun S : Finset α => ∀ u ∈ S, ∀ v ∈ S, ¬R u v
    let cost := fun S : Finset α => ∑ x ∈ S, max 2 (s x).card
    (∀ u v, R u v → R v u) → (∀ u v, R u v → ∃ z ∈ s u, z ∈ s v) →
    (∀ u ∈ T, ∀ v ∈ T, ∀ z ∈ s u, z ∈ s v → u = v) →
    X ⊆ A → Y ⊆ A → T ⊆ A → ok X → ok Y → ok T → X.card = k → Y.card = k →
    cost X < 2*T.card → cost Y < 2*T.card →
    (X.filter P).card ≤ n → n ≤ (Y.filter P).card →
    ∃ Z : Finset α, ok Z ∧ Z ⊆ A ∧ Z.card = k ∧ (Z.filter P).card = n) := by
  classical
  intro α β _ R _ A X Y T s P _ k n ok cost sym hit pack subx suby subt gx gy gt nx ny ex ey a b
  obtain ⟨Z,⟨gz,subz,nz⟩,h⟩ :=
    ExchangeQuota.count_interval (R:=R) (A:=A) (X:=X) (Y:=Y) (T:=T) (k:=k)
      sym ⟨gx,subx,nx⟩ ⟨gy,suby,ny⟩ subt gt
      (ExchangeQuota.fits_packing s hit pack ex) (ExchangeQuota.fits_packing s hit pack ey) P n a b
  exact ⟨Z,gz,subz,nz,h⟩
