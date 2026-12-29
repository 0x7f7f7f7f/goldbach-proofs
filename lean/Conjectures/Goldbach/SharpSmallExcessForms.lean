import Mathlib
namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
def Irr (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ) : Prop :=
    0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u

def Form (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ) : Prop := by
  classical
  exact
      let m := (s.card : ℤ)
      let n := (u.card : ℤ)
      (∃ y : ℤ, ∃ c : ι → ℤ, ∃ k ∈ u,
        0 < y ∧ IsCoprime n y ∧ (∀ i ∈ s, 0 ≤ c i ∧ a i = n+c i*y) ∧
        (∀ j ∈ u.erase k, b j = y) ∧ y ≤ b k ∧ b k = P-(n-1)*y ∧ P = m*n+(∑ i ∈ s, c i)*y) ∨
      (∃ x y : ℤ, ∃ c : ι → ℤ, ∃ d : κ → ℤ, 0 < y ∧ y < x ∧ IsCoprime y x ∧
        (∀ i ∈ s, 0 ≤ c i ∧ 0 < a i ∧ a i = x-c i*y) ∧
        (∀ j ∈ u, 0 ≤ d j ∧ b j = y+d j*x) ∧
        x = n+(∑ i ∈ s, c i) ∧ y = m-(∑ j ∈ u, d j) ∧
        P = m*n+(∑ i ∈ s, c i)*(∑ j ∈ u, d j))
end SharpGrid

namespace SharpGrid

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

theorem flip (h : Irr s u a b P) : Irr u s b a P := by
  obtain ⟨hp,ha,hb,hA,hB,h⟩ := h
  refine ⟨hp,hb,ha,hB,hA,?_⟩
  intro Y hY X hX he
  exact (h X hX Y hY he.symm).imp And.symm And.symm

theorem drop [DecidableEq ι] [DecidableEq κ] (h : Irr s u a b P)
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u) (hlt : a i < b j) :
    Irr (s.erase i) u a (Function.update b j (b j - a i)) (P - a i) := by
  obtain ⟨hp,ha,hb,hA,hB,h⟩ := h
  have upd (Y : Finset κ) :
      (∑ l ∈ Y, Function.update b j (b j-a i) l) = (∑ l ∈ Y, b l) - if j ∈ Y then a i else 0 := by
    have eq (l : κ) : Function.update b j (b j-a i) l = b l - if j = l then a i else 0 := by
      by_cases he : l = j
      · subst l; simp
      simp [he, Ne.symm he]
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  have hbp : b j ≤ P := by
    rw [← hB]
    simpa using Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.singleton_subset_iff.mpr hj) (f := b) (fun l hl _ => (hb l hl).le)
  refine ⟨by omega,fun k hk => ha _ (Finset.mem_erase.mp hk).2,?_,?_,?_,?_⟩
  · intro l hl
    by_cases he : l = j
    · subst l; rw [Function.update_self]; omega
    rw [Function.update_of_ne he]
    exact hb l hl
  · have he := Finset.sum_erase_add s a hi
    omega
  · rw [upd,ite_eq_left hj,hB]
  intro X hX Y hY he
  have hnot : i ∉ X := fun hx => Finset.notMem_erase i s (hX hx)
  have hsub := hX.trans (Finset.erase_subset i s)
  rw [upd] at he
  by_cases hmem : j ∈ Y
  · rw [ite_eq_left hmem] at he
    obtain ⟨_,hy⟩ | ⟨hx,hy⟩ := h (insert i X) (Finset.insert_subset hi hsub) Y hY (by
      rw [Finset.sum_insert hnot]
      omega)
    · exact (Finset.notMem_empty j (hy ▸ hmem)).elim
    right
    exact ⟨by rw [← hx,Finset.erase_insert hnot],hy⟩
  rw [ite_eq_right hmem,sub_zero] at he
  rcases h X hsub Y hY he with hem | ⟨hx,_⟩
  · exact Or.inl hem
  exact (hnot (hx.symm ▸ hi)).elim

theorem unequal (h : Irr s u a b P) {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u)
    (he : a i = b j) : s.card = 1 ∧ u.card = 1 := by
  obtain ⟨_,_,_,_,_,hr⟩ := h
  rcases hr {i} (Finset.singleton_subset_iff.mpr hi) {j} (Finset.singleton_subset_iff.mpr hj)
    (by simpa using he) with ⟨hx,_⟩|⟨hx,hy⟩
  · simp at hx
  simp [← hx,← hy]

end SharpGrid

namespace SharpGrid

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

def Hit (s : Finset ι) (a : ι → ℤ) (x : ℤ) : Prop :=
  ∃ Z ⊆ s, ∑ i ∈ Z, a i = x

def Path (s : Finset ι) (a : ι → ℤ) (S : Finset ℤ) : Prop :=
  S.card = s.card ∧
  (∀ x ∈ S, 0 ≤ x ∧ x < ∑ i ∈ s, a i) ∧
  (∀ x ∈ S, Hit s a x) ∧
  ∀ x ∈ S, ∀ y ∈ S, x < y → Hit s a (y-x)

variable {S T : Finset ℤ}

theorem prepend [DecidableEq ι] (hp : Path s a S) {i : ι}
    (hi : i ∉ s) (ha : 0 < a i) (hb : 0 ≤ ∑ j ∈ s, a j) :
    Path (insert i s) a (insert 0 (S.image (fun z => a i + z))) := by
  have h0 : 0 ∉ S.image (fun z => a i + z) := by
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have := (hp.2.1 z hz).1
    omega
  have hs (z : ℤ) (hz : z ∈ S) : Hit (insert i s) a (a i + z) := by
    obtain ⟨V,hV,he⟩ := hp.2.2.1 z hz
    exact ⟨insert i V, Finset.insert_subset_insert i hV,
      by rw [Finset.sum_insert (fun h => hi (hV h)), he]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _
      (show Function.Injective (fun z : ℤ => a i + z) from fun _ _ h => add_left_cancel h),
      hp.1, Finset.card_insert_of_notMem hi]
  · intro z hz
    rw [Finset.sum_insert hi]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · omega
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      have := hp.2.1 w hw
      omega
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨∅,Finset.empty_subset _,Finset.sum_empty⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact hs w hw
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
        have := (hp.2.1 w hw).1
        omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [sub_zero]
      exact hs v hv
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨Z,hZ,he⟩ := hp.2.2.2 w hw v hv (by omega)
      exact ⟨Z,hZ.trans (Finset.subset_insert _ _),by omega⟩

theorem chain (ha : ∀ i ∈ s, 0 < a i) : ∃ S, Path s a S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Path]⟩
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 < a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    obtain ⟨S,hS⟩ := ih hs
    exact ⟨_, prepend hS hi (ha i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun j hj => (hs j hj).le)⟩

theorem initial (ha : ∀ i ∈ s, 0 < a i) {i : ι} (hi : i ∈ s) :
    ∃ S, Path s a S ∧ 0 ∈ S ∧ ∀ z ∈ S, z = 0 ∨ a i ≤ z := by
  classical
  have hs : ∀ j ∈ s.erase i, 0 < a j := fun j hj => ha j (Finset.mem_of_mem_erase hj)
  obtain ⟨S,hS⟩ := chain hs
  have ht := prepend hS (Finset.notMem_erase i s) (ha i hi)
    (Finset.sum_nonneg fun j hj => (hs j hj).le)
  rw [Finset.insert_erase hi] at ht
  refine ⟨_,ht,Finset.mem_insert_self _ _,?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with h | h
  · exact Or.inl h
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (le_add_of_nonneg_right (hS.2.1 v hv).1)

theorem exchange (ha : ∀ i ∈ s, 0 < a i) {i l : ι} (hi : i ∈ s) (hl : l ∈ s)
    (hgt : a l < a i) :
    ∃ S, a l ∉ S ∧ a i ∉ S ∧ Path s a (insert (a l) S) ∧ Path s a (insert (a i) S) := by
  classical
  have hne : i ≠ l := by rintro rfl; omega
  let V := (s.erase i).erase l
  have hvs : V ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have haV : ∀ j ∈ V, 0 < a j := fun j hj => ha j (hvs hj)
  obtain ⟨T,hT⟩ := chain haV
  let S := insert 0 (T.image (fun z => a i + a l + z))
  have hmiss (x : ℤ) (hx : 0 < x) (hle : x < a i + a l) : x ∉ S := by
    intro hxS
    rcases Finset.mem_insert.mp hxS with h | h
    · omega
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      have := (hT.2.1 z hz).1
      omega
  have hi' := ha i hi
  have hl' := ha l hl
  refine ⟨S,hmiss _ hl' (by omega),hmiss _ hi' (by omega),?_,?_⟩
  all_goals
    have hiv : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hlv : l ∉ V := Finset.notMem_erase _ _
    have hv0 : 0 ≤ ∑ j ∈ V, a j := Finset.sum_nonneg fun j hj => (haV j hj).le
    have he : insert i (insert l V) = s := by
      unfold V
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm,hl⟩), Finset.insert_erase hi]
  · have ht := prepend (prepend hT hiv hi' hv0)
      (show l ∉ insert i V by simp [hne.symm,hlv]) hl' (by rw [Finset.sum_insert hiv]; omega)
    rw [Finset.insert_comm l i, he, Finset.image_insert, Finset.image_image, add_zero,
      Finset.insert_comm 0] at ht
    simpa only [S,Function.comp_def,← add_assoc, add_comm (a l) (a i)] using ht
  · have ht := prepend (prepend hT hlv hl' hv0)
      (show i ∉ insert l V by simp [hne,hiv]) hi' (by rw [Finset.sum_insert hlv]; omega)
    rw [he, Finset.image_insert, Finset.image_image, add_zero, Finset.insert_comm 0] at ht
    simpa only [S,Function.comp_def,← add_assoc] using ht

def wrap (P : ℤ) (x : ℤ × ℤ) : ℤ :=
  if x.1+x.2 < P then x.1+x.2 else x.1+x.2-P

theorem wrap_hit (hT : Path u b T) (hu : (∑ j ∈ u, b j) = P)
    {x x' y y' : ℤ} (hx : 0 ≤ x) (hx' : x' < P) (hy : y ∈ T) (hy' : y' ∈ T)
    (hlt : x < x') (he : wrap P (x,y) = wrap P (x',y')) : Hit u b (x'-x) := by
  classical
  have h1 := hT.2.1 y hy
  have h2 := hT.2.1 y' hy'
  have hc : x' - x = y - y' ∨ x' - x = P - (y' - y) := by
    simp only [wrap] at he
    split_ifs at he <;> omega
  rcases hc with hc | hc
  · rw [hc]
    exact hT.2.2.2 y' hy' y hy (by omega)
  · obtain ⟨Z,hZ,hz⟩ := hT.2.2.2 y hy y' hy' (by omega)
    refine ⟨u \ Z,Finset.sdiff_subset,?_⟩
    have hh := Finset.sum_sdiff (f := b) hZ
    omega

theorem separated (h : Irr s u a b P) (hS : Path s a S) {x x' : ℤ}
    (hx : x ∈ S) (hx' : x' ∈ S) (hlt : x < x') : ¬ Hit u b (x'-x) := by
  obtain ⟨X,hX,he⟩ := hS.2.2.2 x hx x' hx' hlt
  rintro ⟨Y,hY,hf⟩
  rcases h.2.2.2.2.2 X hX Y hY (he.trans hf.symm) with h0 | h1
  · rw [h0.1, Finset.sum_empty] at he
    omega
  · rw [h1.1] at he
    have := (hS.2.1 x hx).1
    have := (hS.2.1 x' hx').2
    omega

theorem injective_grid (hT : Path u b T) (hu : (∑ j ∈ u, b j) = P)
    (hs : ∀ x ∈ S, 0 ≤ x ∧ x < P)
    (hd : ∀ x ∈ S, ∀ x' ∈ S, x < x' → ¬Hit u b (x'-x)) :
    Set.InjOn (wrap P) ↑(S ×ˢ T) := by
  rintro ⟨x,y⟩ hxy ⟨x',y'⟩ hxy' he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hxy'
  change x ∈ S at hx
  change x' ∈ S at hx'
  change y ∈ T at hy
  change y' ∈ T at hy'
  rcases lt_trichotomy x x' with h | h | h
  · exact (hd x hx x' hx' h <|
      wrap_hit hT hu (hs x hx).1 (hs x' hx').2 hy hy' h he).elim
  · have h1 := hT.2.1 y hy
    have h2 := hT.2.1 y' hy'
    simp only [wrap] at he
    exact Prod.ext h (show y = y' by split_ifs at he <;> omega)
  · exact (hd x' hx' x hx h <|
      wrap_hit hT hu (hs x' hx').1 (hs x hx).2 hy' hy h he.symm).elim

theorem grid_info (hT : Path u b T) (hu : (∑ j ∈ u, b j) = P)
    (hs : ∀ x ∈ S, 0 ≤ x ∧ x < P)
    (hd : ∀ x ∈ S, ∀ x' ∈ S, x < x' → ¬Hit u b (x'-x)) :
    (S ×ˢ T).image (wrap P) ⊆ Finset.Ico 0 P ∧
    ((S ×ˢ T).image (wrap P)).card = S.card * u.card := by
  constructor
  · intro r hr
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    have h1 := hs x hx
    have h2 := hT.2.1 y hy
    simp only [Finset.mem_Ico, wrap]
    split_ifs <;> omega
  · rw [Finset.card_image_iff.mpr (injective_grid hT hu hs hd), Finset.card_product, hT.1]

theorem packed (hp : 0 < P) (hT : Path u b T) (hu : (∑ j ∈ u, b j) = P)
    (hs : ∀ x ∈ S, 0 ≤ x ∧ x < P)
    (hd : ∀ x ∈ S, ∀ x' ∈ S, x < x' → ¬Hit u b (x'-x)) :
    (S.card : ℤ) * u.card ≤ P := by
  obtain ⟨hsub,hcard⟩ := grid_info hT hu hs hd
  have h := Finset.card_le_card hsub
  rw [hcard, Int.card_Ico, sub_zero] at h
  have h' : ((S.card * u.card : ℕ) : ℤ) ≤ P.toNat := by exact_mod_cast h
  rw [Nat.cast_mul] at h'
  omega

theorem mass (h : Irr s u a b P) : (s.card : ℤ)*u.card ≤ P := by
  obtain ⟨S,hS⟩ := chain h.2.1
  obtain ⟨T,hT⟩ := chain h.2.2.1
  rw [← hS.1]
  exact packed h.1 hT h.2.2.2.2.1 (by rw [← h.2.2.2.1]; exact hS.2.1)
    (fun _ hx _ hy => separated h hS hx hy)

theorem gap (h : Irr s u a b P) (he : P < (s.card : ℤ)*u.card + u.card)
    {i l : ι} (hi : i ∈ s) (hl : l ∈ s) (hgt : a l < a i) :
    ∃ T ⊆ u, ∑ j ∈ T, b j = a i - a l := by
  obtain ⟨S,hlS,hiS,hL,hI⟩ := exchange h.2.1 hi hl hgt
  obtain ⟨T,hT⟩ := chain h.2.2.1
  change Hit u b (a i - a l)
  by_contra hn
  let V := insert (a l) (insert (a i) S)
  have hv (x : ℤ) (hx : x ∈ V) : 0 ≤ x ∧ x < P := by
    rw [← h.2.2.2.1]
    rcases Finset.mem_insert.mp hx with hxl | hxi
    · exact hL.2.1 x (Finset.mem_insert.mpr (Or.inl hxl))
    · exact hI.2.1 x hxi
  have hd (x : ℤ) (hx : x ∈ V) (y : ℤ) (hy : y ∈ V) (hlt : x < y) :
      ¬ Hit u b (y-x) := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with hyl | hy
      · omega
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hn
      exact separated h hL (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy) hlt
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases Finset.mem_insert.mp hx with hxi | hx
        · omega
        exact separated h hL (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) hlt
      exact separated h hI hx hy hlt
  have hle := packed h.1 hT h.2.2.2.2.1 hv hd
  have hmiss : a l ∉ insert (a i) S := by simp [ne_of_lt hgt,hlS]
  rw [show V = insert (a l) (insert (a i) S) from rfl, Finset.card_insert_of_notMem hmiss,
    hI.1, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hle
  exact (not_lt_of_ge hle) he

theorem flat (h : Irr s u a b P) (he : P = (s.card : ℤ) * u.card)
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u) (hij : a i < b j)
    (hmax : ∀ l ∈ s, a l ≤ a i) : ∀ l ∈ s, a l = a i := by
  intro l hl
  by_contra hn
  have hgt := lt_of_le_of_ne (hmax l hl) hn
  obtain ⟨S,_,haiS,hL,hI⟩ := exchange h.2.1 hi hl hgt
  obtain ⟨T,hT,h0,hbig⟩ := initial h.2.2.1 hj
  have hLs : ∀ x ∈ insert (a l) S, 0 ≤ x ∧ x < P := by
    rw [← h.2.2.2.1]
    exact hL.2.1
  have hIs : ∀ x ∈ insert (a i) S, 0 ≤ x ∧ x < P := by
    rw [← h.2.2.2.1]
    exact hI.2.1
  have hai := hIs (a i) (Finset.mem_insert_self _ _)
  obtain ⟨hsub,hcard⟩ := grid_info hT h.2.2.2.2.1 hLs
    (fun _ hx _ hy => separated h hL hx hy)
  have hall := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard,hL.1,Int.card_Ico,sub_zero,he,← Nat.cast_mul,Int.toNat_natCast])
  have hmem : a i ∈ ((insert (a l) S) ×ˢ T).image (wrap P) := by
    rw [hall,Finset.mem_Ico]
    exact hai
  obtain ⟨⟨x,y⟩,hxy,hval⟩ := Finset.mem_image.mp hmem
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  change x ∈ insert (a l) S at hx
  change y ∈ T at hy
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have hyP := (hT.2.1 y hy).2
    rw [h.2.2.2.2.1] at hyP
    have hchoice := hbig y hy
    have hal := h.2.1 l hl
    simp only [wrap] at hval
    split_ifs at hval <;> omega
  · have hinj := injective_grid hT h.2.2.2.2.1 hIs
      (fun _ hx _ hy => separated h hI hx hy)
    have hpair : (x,y) = (a i,0) := hinj
      (Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hx,hy⟩)
      (Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,h0⟩) (by
        rw [hval]
        simp [wrap,hai.2])
    have hxi : x = a i := congrArg Prod.fst hpair
    rw [hxi] at hx
    exact haiS hx

end SharpGrid

namespace SharpReverse

theorem empty_of_zero {ι : Type} (s : Finset ι) (a : ι → ℤ)
    (ha : ∀ i ∈ s, 0 < a i) (X : Finset ι) (hX : X ⊆ s)
    (h : (∑ i ∈ X, a i) = 0) : X = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hn
  exact (Finset.sum_pos (fun i hi => ha i (hX hi)) hn).ne h.symm

theorem full_of_sum {ι : Type} (s : Finset ι) (a : ι → ℤ)
    (ha : ∀ i ∈ s, 0 < a i) (X : Finset ι) (hX : X ⊆ s)
    (h : (∑ i ∈ X, a i) = ∑ i ∈ s, a i) : X = s := by
  classical
  have hz : (∑ i ∈ s \ X, a i) = 0 := by
    have e := Finset.sum_sdiff (f := a) hX
    omega
  exact Finset.Subset.antisymm hX (Finset.sdiff_eq_empty_iff_subset.mp
    (empty_of_zero s a ha _ Finset.sdiff_subset hz))

theorem missing {ι κ : Type} (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ)
    (y : ℤ) (c : ι → ℤ) (k : κ) (hk : k ∈ u)
    (hy : 0 < y) (hcp : IsCoprime (u.card:ℤ) y)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ a i = (u.card:ℤ)+c i*y)
    (hb : ∀ j ∈ u, j ≠ k → b j = y)
    (X : Finset ι) (hX : X ⊆ s) (Y : Finset κ) (hY : Y ⊆ u)
    (hk' : k ∉ Y) (h : (∑ i ∈ X, a i) = ∑ j ∈ Y, b j) : X = ∅ ∧ Y = ∅ := by
  have hlt : (Y.card:ℤ) < u.card := by
    exact_mod_cast Finset.card_lt_card ((Finset.ssubset_iff_of_subset hY).mpr ⟨k,hk,hk'⟩)
  have hb' : (∑ j ∈ Y, b j) = (Y.card:ℤ)*y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun j hj => hb j (hY hj) (by
      rintro rfl
      exact hk' hj)), Finset.sum_const, nsmul_eq_mul]
  have ha' : (∑ i ∈ X, a i) = (X.card:ℤ)*u.card+(∑ i ∈ X, c i)*y := by
    rw [Finset.sum_congr rfl (g := fun i => (u.card:ℤ)+c i*y) (fun i hi => (hc i (hX hi)).2),
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_mul]
  have hdv : y ∣ (X.card:ℤ) := by
    apply hcp.symm.dvd_of_dvd_mul_right
    refine ⟨(Y.card:ℤ) - ∑ i ∈ X, c i, ?_⟩
    rw [ha',hb'] at h
    linear_combination h
  have he : X = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hne
    have hcard := Int.le_of_dvd (show 0 < (X.card:ℤ) by exact_mod_cast Finset.card_pos.mpr hne) hdv
    have hsum : 0 ≤ ∑ i ∈ X, c i := Finset.sum_nonneg (fun i hi => (hc i (hX hi)).1)
    rw [ha',hb'] at h
    nlinarith [mul_le_mul_of_nonneg_right hcard (Int.natCast_nonneg u.card),
      mul_nonneg hsum hy.le, mul_lt_mul_of_pos_right hlt hy]
  refine ⟨he,?_⟩
  have hzero : (Y.card:ℤ)*y = 0 := by rw [← hb',← h,he,Finset.sum_empty]
  exact Finset.card_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp hzero).resolve_right hy.ne')

theorem reverse : (by
  classical
  exact let form := fun (ι κ : Type) (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) =>
      let m := (s.card : ℤ)
      let n := (u.card : ℤ)
      (∃ y : ℤ, ∃ c : ι → ℤ, ∃ k ∈ u,
        0 < y ∧ IsCoprime n y ∧ (∀ i ∈ s, 0 ≤ c i ∧ a i = n+c i*y) ∧
        (∀ j ∈ u.erase k, b j = y) ∧ y ≤ b k ∧ b k = P-(n-1)*y ∧ P = m*n+(∑ i ∈ s, c i)*y) ∨
      (∃ x y : ℤ, ∃ c : ι → ℤ, ∃ d : κ → ℤ, 0 < y ∧ y < x ∧ IsCoprime y x ∧
        (∀ i ∈ s, 0 ≤ c i ∧ 0 < a i ∧ a i = x-c i*y) ∧
        (∀ j ∈ u, 0 ≤ d j ∧ b j = y+d j*x) ∧
        x = n+(∑ i ∈ s, c i) ∧ y = m-(∑ j ∈ u, d j) ∧
        P = m*n+(∑ i ∈ s, c i)*(∑ j ∈ u, d j))
    ∀ (ι κ : Type) (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ),
    let m := (s.card : ℤ)
    let n := (u.card : ℤ)
    let irr := 0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u
    ∀ E : ℤ, P = m*n+E → 0 < E → E < m → E < n → form ι κ s a u b P →
      irr ∧ ((∃ i ∈ s, m+n-E < a i) ∨ (∃ j ∈ u, m+n-E < b j))) := by
  intro form ι κ s u a b P m n irr E he he0 hem hen hform
  classical
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hp : 0 < P := by rw [he]; positivity
  rcases hform with ⟨y,c,k,hk,hy,hcp,hc,hb,hbk,hkval,hpval⟩ |
    ⟨x,y,c,d,hy,hyx,hcp,hc,hd,hx,hyval,hpval⟩
  · have ha0 : ∀ i ∈ s, 0 < a i := by
      intro i hi
      have h := hc i hi
      change 0 ≤ c i ∧ a i = n+c i*y at h
      rw [h.2]
      exact add_pos_of_pos_of_nonneg hn (mul_nonneg h.1 hy.le)
    have hb' : ∀ j ∈ u, j ≠ k → b j = y := by
      intro j hj hne
      exact hb j (Finset.mem_erase.mpr ⟨hne,hj⟩)
    have hb0 : ∀ j ∈ u, 0 < b j := by
      intro j hj
      by_cases h : j = k
      · subst j
        exact hy.trans_le hbk
      rw [hb' j hj h]
      exact hy
    have haP : (∑ i ∈ s, a i) = P := by
      rw [Finset.sum_congr rfl (g := fun i => n+c i*y) (fun i hi => (hc i hi).2),
        Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
      exact hpval.symm
    have hbP : (∑ j ∈ u, b j) = P := by
      have heq : ((u.erase k).card:ℤ) = n-1 := by
        have := Finset.card_erase_add_one hk
        unfold n
        omega
      rw [← Finset.sum_erase_add u b hk,
        Finset.sum_congr rfl (g := fun _ => y) hb,
        Finset.sum_const,nsmul_eq_mul,heq,hkval]
      exact add_sub_cancel _ _
    refine ⟨⟨hp,ha0,hb0,haP,hbP,?_⟩,Or.inr ⟨k,hk,?_⟩⟩
    · intro X hX Y hY h
      by_cases hmem : k ∈ Y
      · right
        have hsub : (∑ i ∈ s \ X, a i) = ∑ j ∈ u \ Y, b j := by
          have h₁ := Finset.sum_sdiff (f := a) hX
          have h₂ := Finset.sum_sdiff (f := b) hY
          omega
        obtain ⟨hx,hy'⟩ := missing s u a b y c k hk hy hcp hc hb'
          _ Finset.sdiff_subset _ Finset.sdiff_subset
          (fun hh => (Finset.mem_sdiff.mp hh).2 hmem) hsub
        exact ⟨Finset.Subset.antisymm hX (Finset.sdiff_eq_empty_iff_subset.mp hx),
          Finset.Subset.antisymm hY (Finset.sdiff_eq_empty_iff_subset.mp hy')⟩
      exact Or.inl (missing s u a b y c k hk hy hcp hc hb' X hX Y hY hmem h)
    change P = m*n + (∑ i ∈ s, c i)*y at hpval
    change b k = P - (n-1)*y at hkval
    have hcy : E = (∑ i ∈ s, c i)*y := by omega
    have hle : y ≤ E := Int.le_of_dvd he0 ⟨_,hcy.trans (mul_comm _ _)⟩
    nlinarith [mul_nonneg (show 0 ≤ m-1-y by omega) (show 0 ≤ n-1 by omega)]
  · let C := ∑ i ∈ s, c i
    let D := ∑ j ∈ u, d j
    change x = n+C at hx
    change y = m-D at hyval
    change P = m*n + C*D at hpval
    have hcd : E = C*D := by omega
    have hc0 : 0 ≤ C := Finset.sum_nonneg fun i hi => (hc i hi).1
    have hd0 : 0 ≤ D := Finset.sum_nonneg fun j hj => (hd j hj).1
    have hcp' : 0 < C := by
      by_contra! h
      have : C = 0 := by omega
      rw [this,zero_mul] at hcd
      omega
    have hdp : 0 < D := by
      by_contra! h
      have : D = 0 := by omega
      rw [this,mul_zero] at hcd
      omega
    have ha0 : ∀ i ∈ s, 0 < a i := fun i hi => (hc i hi).2.1
    have hb0 : ∀ j ∈ u, 0 < b j := by
      intro j hj
      rw [(hd j hj).2]
      exact add_pos_of_pos_of_nonneg hy (mul_nonneg (hd j hj).1 (hy.trans hyx).le)
    have hsuma (X : Finset ι) (hX : X ⊆ s) :
        (∑ i ∈ X, a i) = (X.card:ℤ)*x - (∑ i ∈ X, c i)*y := by
      rw [Finset.sum_congr rfl (g := fun i => x-c i*y) (fun i hi => (hc i (hX hi)).2.2),
        Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
    have hsumb (Y : Finset κ) (hY : Y ⊆ u) :
        (∑ j ∈ Y, b j) = (Y.card:ℤ)*y + (∑ j ∈ Y, d j)*x := by
      rw [Finset.sum_congr rfl (g := fun j => y+d j*x) (fun j hj => (hd j (hY hj)).2),
        Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
    have haP : (∑ i ∈ s, a i) = P := by
      rw [hsuma s (Finset.Subset.refl s)]
      change m*x-C*y = P
      rw [hx,hyval,hpval]
      ring
    have hbP : (∑ j ∈ u, b j) = P := by
      rw [hsumb u (Finset.Subset.refl u)]
      change n*y+D*x = P
      rw [hx,hyval,hpval]
      ring
    refine ⟨⟨hp,ha0,hb0,haP,hbP,?_⟩,?_⟩
    · intro X hX Y hY h
      have hdv : x ∣ (Y.card:ℤ)+(∑ i ∈ X, c i) := by
        apply hcp.symm.dvd_of_dvd_mul_left
        refine ⟨(X.card:ℤ)-(∑ j ∈ Y, d j),?_⟩
        rw [hsuma X hX,hsumb Y hY] at h
        linear_combination -h
      by_cases h0 : Y = ∅
      · left
        subst Y
        rw [Finset.sum_empty] at h
        exact ⟨empty_of_zero s a ha0 X hX h,rfl⟩
      have hypos : 0 < (Y.card:ℤ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hlo : 0 ≤ ∑ i ∈ X, c i := Finset.sum_nonneg fun i hi => (hc i (hX hi)).1
      have hhi : (∑ i ∈ X, c i) ≤ C := Finset.sum_le_sum_of_subset_of_nonneg hX
        (fun i hi _ => (hc i hi).1)
      have hle := Int.le_of_dvd (by omega) hdv
      have heq : Y = u := by
        apply Finset.eq_of_subset_of_card_le hY
        unfold n at hx
        omega
      right
      exact ⟨full_of_sum s a ha0 X hX (by rw [h,heq,hbP,haP]), heq⟩
    obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ u, d j) ≠ 0 from hdp.ne')
    refine Or.inr ⟨j,hj,?_⟩
    have hjpos := (hd j hj).1
    rw [(hd j hj).2]
    nlinarith [mul_nonneg (show 0 ≤ C-1 by omega) hd0,
      mul_nonneg (show 0 ≤ d j-1 by omega) (hy.trans hyx).le]

end SharpReverse

namespace SharpBoundary

theorem boundary : (by
  classical
  exact let form := fun (ι κ : Type) (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) =>
      let m := (s.card : ℤ)
      let n := (u.card : ℤ)
      (∃ y : ℤ, ∃ c : ι → ℤ, ∃ k ∈ u,
        0 < y ∧ IsCoprime n y ∧ (∀ i ∈ s, 0 ≤ c i ∧ a i = n+c i*y) ∧
        (∀ j ∈ u.erase k, b j = y) ∧ y ≤ b k ∧ b k = P-(n-1)*y ∧ P = m*n+(∑ i ∈ s, c i)*y) ∨
      (∃ x y : ℤ, ∃ c : ι → ℤ, ∃ d : κ → ℤ, 0 < y ∧ y < x ∧ IsCoprime y x ∧
        (∀ i ∈ s, 0 ≤ c i ∧ 0 < a i ∧ a i = x-c i*y) ∧
        (∀ j ∈ u, 0 ≤ d j ∧ b j = y+d j*x) ∧
        x = n+(∑ i ∈ s, c i) ∧ y = m-(∑ j ∈ u, d j) ∧
        P = m*n+(∑ i ∈ s, c i)*(∑ j ∈ u, d j))
    (∀ t : ℕ, 3 ≤ t → let s := Finset.range t
      let P := (t:ℤ)*t+t
      ∃ a b : ℕ → ℤ, 0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ s, 0 < b j) ∧
        (∑ i ∈ s, a i) = P ∧ (∑ j ∈ s, b j) = P ∧
        (∀ X ⊆ s, ∀ Y ⊆ s, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
          X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = s) ∧ ¬ (form ℕ ℕ s a s b P ∨ form ℕ ℕ s b s a P))) := by
  intro form t ht s P
  have ht0 : 0 < (t : ℤ) := by omega
  have hs : s.card = t := Finset.card_range t
  have hzero : 0 ∈ s := Finset.mem_range.mpr (by omega)
  let a : ℕ → ℤ := fun i => t + if i = 0 then (t : ℤ) else 0
  let b : ℕ → ℤ := fun _ => (t : ℤ) + 1
  have ha (i : ℕ) : (t : ℤ) ≤ a i := by unfold a; split <;> omega
  have hb (i : ℕ) : (t : ℤ) ≤ b i := by unfold b; omega
  have ha0 (i : ℕ) : 0 < a i := lt_of_lt_of_le ht0 (ha i)
  have hsumA : (∑ i ∈ s, a i) = P := by
    simp [a, Finset.sum_add_distrib, hs, hzero, P]
  have hsumB : (∑ i ∈ s, b i) = P := by
    simp [b, hs, P, mul_add]
  refine ⟨a,b,by unfold P; positivity,fun i _ => ha0 i,
    fun i _ => lt_of_lt_of_le ht0 (hb i),hsumA,hsumB,?_,?_⟩
  · intro X hX Y hY he
    have hdiv : (t : ℤ) ∣ (Y.card : ℤ) := by
      have hd : (t : ℤ) ∣ ∑ i ∈ X, a i := by
        apply Finset.dvd_sum
        intro i _
        unfold a
        split <;> simp
      rw [he] at hd
      have hval : (∑ i ∈ Y, b i) = (Y.card : ℤ) * t + Y.card := by
        simp [b,mul_add]
      rw [hval] at hd
      simpa using dvd_sub hd (dvd_mul_left (t : ℤ) (Y.card : ℤ))
    by_cases hy : Y = ∅
    · left
      refine ⟨?_,hy⟩
      rw [hy, Finset.sum_empty] at he
      by_contra hx
      exact (Finset.sum_pos (fun i _ => ha0 i) (Finset.nonempty_iff_ne_empty.mpr hx)).ne' he
    · right
      have hyc : 0 < (Y.card : ℤ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hy)
      have hle := Int.le_of_dvd hyc hdiv
      have hyf := Finset.eq_of_subset_of_card_le hY (by omega)
      refine ⟨?_,hyf⟩
      rw [hyf, hsumB] at he
      by_contra hx
      have hne : (s \ X).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hx (Finset.Subset.antisymm hX h))
      have hpos := Finset.sum_pos (fun i _ => ha0 i) hne
      have hh := Finset.sum_sdiff hX (f := a)
      rw [he, hsumA] at hh
      linarith only [hh,hpos]
  · have noform (u v : ℕ → ℤ) (hv : ∀ i, (t : ℤ) ≤ v i) : ¬ form ℕ ℕ s u s v P := by
      intro hh
      dsimp only [form] at hh
      rw [hs] at hh
      rcases hh with ⟨y,c,k,_,_,hc,_,hk,_,_,he⟩ | ⟨x,y,c,d,hy,_,_,_,hd,_,hy',he⟩
      · have hdiv : y ∣ (t : ℤ) := by
          unfold P at he
          exact ⟨∑ i ∈ s, c i, (add_left_cancel he).trans (mul_comm _ _)⟩
        have hunit := Int.isUnit_iff.mp (hc.symm.isUnit_of_dvd hdiv)
        obtain ⟨j,hj,hjk⟩ := Finset.exists_mem_ne (s := s) (by omega) k
        let _ : DecidableEq ℕ := fun a b => Classical.propDecidable (a = b)
        have hval := hk j (by rw [Finset.mem_erase]; exact ⟨hjk,hj⟩)
        have hle := hv j
        omega
      · have hdn : (∑ j ∈ s, d j) ≠ 0 := by
          intro hz
          unfold P at he
          rw [hz, mul_zero] at he
          omega
        have hdn0 : 0 ≤ ∑ j ∈ s, d j := Finset.sum_nonneg fun j hj => (hd j hj).1
        have hle : ∑ _j ∈ s, (1:ℤ) ≤ ∑ j ∈ s, d j := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hn,hv'⟩ := hd j hj
          by_contra! hz
          rw [show d j = 0 by omega, zero_mul, add_zero] at hv'
          have hw := hv j
          omega
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hs] at hle
        omega
    exact not_or.mpr ⟨noform a b hb, noform b a ha⟩

end SharpBoundary

namespace SharpGrid

theorem orient {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ}
    (hP : P = (s.card:ℤ)*u.card+E) (he : 0 < E) (hem : E < (s.card:ℤ))
    (hen : E < (u.card:ℤ)) (hf : Form s u a b P) :
    (∀ i ∈ s, a i ≤ (u.card:ℤ)+E) ∧ (∃ j ∈ u, ∀ i ∈ s, a i < b j) := by
  classical
  rcases hf with ⟨y,c,k,hk,hy,_,ha,_,_,hbk,hpc⟩ | ⟨x,y,c,d,hy,hyx,_,ha,hb,hx,_,hpc⟩
  · have hc : ∀ i ∈ s, 0 ≤ c i := fun i hi => (ha i hi).1
    have hE : E = (∑ i ∈ s, c i) * y := by omega
    have hc1 : 1 ≤ ∑ i ∈ s, c i := by
      by_contra! hle
      have := mul_nonpos_of_nonpos_of_nonneg (show (∑ i ∈ s, c i) ≤ 0 by omega) hy.le
      omega
    have hyE : y ≤ E := hE ▸ (by simpa using mul_le_mul_of_nonneg_right hc1 hy.le)
    have hbound (i : ι) (hi : i ∈ s) : a i ≤ (u.card:ℤ)+E := by
      rw [(ha i hi).2,hE]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Finset.single_le_sum hc hi) hy.le) _
    refine ⟨hbound,k,hk,fun i hi => lt_of_le_of_lt (hbound i hi) ?_⟩
    have hmn := mul_le_mul_of_nonneg_right (show y + 1 ≤ (s.card:ℤ) by omega) (he.trans hen).le
    nlinarith only [hmn,hP,hbk,hy]
  · have hc : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg fun i hi => (ha i hi).1
    have hd : 0 ≤ ∑ j ∈ u, d j := Finset.sum_nonneg fun j hj => (hb j hj).1
    have hE : E = (∑ i ∈ s, c i) * (∑ j ∈ u, d j) := by omega
    have hdn : (∑ j ∈ u, d j) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hE
      omega
    have hcE : (∑ i ∈ s, c i) ≤ E := by
      rw [hE]
      exact le_mul_of_one_le_right hc (by omega)
    have hbound (i : ι) (hi : i ∈ s) : a i ≤ x := by
      rw [(ha i hi).2.2]
      exact sub_le_self _ (mul_nonneg (ha i hi).1 hy.le)
    obtain ⟨j,hj,hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdn
    refine ⟨fun i hi => (hbound i hi).trans (by omega),j,hj,fun i hi =>
      lt_of_le_of_lt (hbound i hi) ?_⟩
    have hdn' := (hb j hj).1
    have hle := le_mul_of_one_le_left (hy.trans hyx).le (show 1 ≤ d j by omega)
    rw [(hb j hj).2]
    omega

end SharpGrid

namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
theorem posTwo [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ}
    (hi : i ∈ s) (hj : j ∈ u) (hx : ∀ l ∈ s, a l ≤ a i)
    {E : ℤ} (hP : P = (s.card:ℤ)*u.card + E)
    (hem : E < (s.card:ℤ)) (hc : (u.card:ℤ) < a i)
    (hg : ∀ l ∈ s, a l < a i → ∃ T ⊆ u, ∑ k ∈ T, b k = a i - a l)
    (hpos : a i - (u.card:ℤ) < E)
    {x y : ℤ} {c : ι → ℤ} {d : κ → ℤ} (hy : 0 < y) (hyx : y < x)
    (hcop : IsCoprime y x)
    (ha : ∀ l ∈ s.erase i, 0 ≤ c l ∧ 0 < a l ∧ a l = x-c l*y)
    (hb : ∀ k ∈ u, 0 ≤ d k ∧ Function.update b j (b j-a i) k = y+d k*x)
    (hx' : x = (u.card:ℤ)+(∑ l ∈ s.erase i, c l))
    (hy' : y = ((s.erase i).card:ℤ)-(∑ k ∈ u, d k))
    (hP' : P-a i = ((s.erase i).card:ℤ)*u.card+
      (∑ l ∈ s.erase i, c l)*(∑ k ∈ u, d k)) :
    Form s u a b P := by
  let C := ∑ l ∈ s.erase i, c l
  let D := ∑ k ∈ u, d k
  change x = (u.card:ℤ)+C at hx'
  change y = ((s.erase i).card:ℤ)-D at hy'
  change P-a i = ((s.erase i).card:ℤ)*u.card+C*D at hP'
  have hm : ((s.erase i).card:ℤ)+1 = s.card := by exact_mod_cast Finset.card_erase_add_one hi
  have hE : E = a i - (u.card:ℤ) + C*D := by
    linear_combination hP' - hP + (u.card:ℤ)*hm
  have hprod : 0 < C*D := by omega
  have hC : C ≤ C*D := Int.le_of_dvd hprod ⟨D,rfl⟩
  have hD : D ≤ C*D := Int.le_of_dvd hprod ⟨C,mul_comm _ _⟩
  have hsmall : C < ((s.erase i).card:ℤ) := by omega
  have hz : ∃ l ∈ s.erase i, c l = 0 := by
    by_contra! hn
    have hh : (∑ _l ∈ s.erase i, (1:ℤ)) ≤ C := by
      apply Finset.sum_le_sum
      intro l hl
      have := (ha l hl).1
      have := hn l hl
      omega
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    omega
  obtain ⟨l,hl,hcl⟩ := hz
  have hal : a l = x := by rw [(ha l hl).2.2,hcl,zero_mul,sub_zero]
  have hl' := (Finset.mem_erase.mp hl).2
  have heq : a i = x := by
    have hxl := hx l hl'
    by_contra hne
    obtain ⟨T,hT,hbT⟩ := hg l hl' (by omega)
    have hTne : T.Nonempty := by
      by_contra! h
      rw [h,Finset.sum_empty] at hbT
      omega
    have lower (k : κ) (hk : k ∈ u) : y ≤ b k := by
      obtain ⟨hdk,he⟩ := hb k hk
      have hm0 := mul_nonneg hdk (hy.trans hyx).le
      by_cases hkj : k = j
      · subst k
        rw [Function.update_self] at he
        omega
      rw [Function.update_of_ne hkj] at he
      omega
    obtain ⟨k,hk⟩ := hTne
    have hle : b k ≤ ∑ r ∈ T, b r := by
      simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hk)
        (f := b) (fun r hr _ => hy.le.trans (lower r (hT hr)))
    have hc0 : 0 ≤ C := Finset.sum_nonneg fun r hr => (ha r hr).1
    have hcne : C ≠ 0 := left_ne_zero_of_mul hprod.ne'
    have hbk := lower k (hT hk)
    omega
  let c' := Function.update c i 0
  let d' := Function.update d j (d j+1)
  have hcc : (∑ l ∈ s, c' l) = C := by
    rw [← Finset.sum_erase_add s c' hi]
    unfold c'
    rw [Finset.sum_update_of_notMem (Finset.notMem_erase _ _),Function.update_self,add_zero]
  have hdd : (∑ k ∈ u, d' k) = D+1 := by
    rw [← Finset.sum_erase_add u d' hj]
    unfold d' D
    rw [Finset.sum_update_of_notMem (Finset.notMem_erase _ _),Function.update_self,
      ← Finset.sum_erase_add u d hj]
    ring
  right
  refine ⟨x,y,c',d',hy,hyx,hcop,?_,?_,?_,?_,?_⟩
  · intro l hl
    by_cases hli : l = i
    · subst l
      simp [c',heq,hy.trans hyx]
    rw [show c' l = c l from Function.update_of_ne hli _ _]
    exact ha l (Finset.mem_erase.mpr ⟨hli,hl⟩)
  · intro k hk
    obtain ⟨hd,he⟩ := hb k hk
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at he
      simp only [d',Function.update_self]
      exact ⟨by omega,by rw [add_mul,one_mul]; omega⟩
    rw [Function.update_of_ne hkj] at he
    rw [show d' k = d k from Function.update_of_ne hkj _ _]
    exact ⟨hd,he⟩
  · rw [hcc]
    exact hx'
  · rw [hdd]
    omega
  rw [hcc,hdd,hP,mul_add,mul_one]
  omega

theorem posException [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ}
    (h : Irr s u a b P) (hi : i ∈ s) (hj : j ∈ u) (hx : ∀ l ∈ s, a l ≤ a i)
    (hlt : a i < b j) (hmi : (s.erase i).Nonempty)
    (hg : ∀ l ∈ s, a l < a i → ∃ T ⊆ u, ∑ k ∈ T, b k = a i - a l)
    {y : ℤ} {c : ι → ℤ}
    (hy : 0 < y) (hcop : IsCoprime (u.card:ℤ) y)
    (ha : ∀ l ∈ s.erase i, 0 ≤ c l ∧ a l = (u.card:ℤ)+c l*y)
    (hb : ∀ k ∈ u.erase j, Function.update b j (b j-a i) k = y)
    (hbj : y ≤ Function.update b j (b j-a i) j)
    (hbj' : Function.update b j (b j-a i) j = P-a i-((u.card:ℤ)-1)*y) :
    Form s u a b P := by
  have hbb : ∀ k ∈ u.erase j, b k = y := by
    intro k hk
    have he := hb k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1] at he
    exact he
  rw [Function.update_self] at hbj hbj'
  obtain ⟨l,hl⟩ := hmi
  have hl' := (Finset.mem_erase.mp hl).2
  have he : ∃ z : ℤ, 0 ≤ z ∧ a i = (u.card:ℤ)+z*y := by
    obtain ⟨hcl,hal⟩ := ha l hl
    rcases (hx l hl').eq_or_lt with he|hlx
    · exact ⟨c l,hcl,he.symm.trans hal⟩
    obtain ⟨T,hT,hTsum⟩ := hg l hl' hlx
    have hn : j ∉ T := by
      intro hjT
      have hle : b j ≤ ∑ k ∈ T, b k := by
        simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hjT)
          (f := b) (fun k hk _ => (h.2.2.1 k (hT hk)).le)
      have hpos := h.2.1 l hl'
      omega
    have hsum : (∑ k ∈ T, b k) = (T.card:ℤ)*y := by
      rw [Finset.sum_congr rfl (g := fun _ => y) (fun k hk => hbb k
        (Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hk,hT hk⟩)),
        Finset.sum_const,nsmul_eq_mul]
    exact ⟨c l + T.card,by omega,by rw [add_mul]; omega⟩
  obtain ⟨z,hz,haz⟩ := he
  let c' := Function.update c i z
  have hc' : ∀ l ∈ s, 0 ≤ c' l ∧ a l = (u.card:ℤ)+c' l*y := by
    intro r hr
    by_cases hri : r = i
    · subst r
      simpa [c'] using And.intro hz haz
    rw [show c' r = c r from Function.update_of_ne hri _ _]
    exact ha r (Finset.mem_erase.mpr ⟨hri,hr⟩)
  left
  refine ⟨y,c',j,hj,hy,hcop,hc',by simpa only [Finset.mem_erase] using hbb,?_,by omega,?_⟩
  · have hi0 := h.2.1 i hi
    omega
  rw [← h.2.2.2.1,Finset.sum_congr rfl (g := fun r => (u.card:ℤ)+c' r*y)
    (fun r hr => (hc' r hr).2),Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.sum_mul]

theorem posNumeric (m n x y P E : ℤ) (hP : P = m*n+E) (hem : E < m) (hen : E < n)
    (hc : n < x) (hpos : x-n < E) (hy : 0 < y) (hyE : y ≤ E-(x-n))
    (hcomp : P-x-(n-1)*y ≤ x+y) :
    m = 3 ∧ E = 2 ∧ x = n+1 ∧ y = 1 := by
  have hh : (m-1-y)*n ≤ n+(x-n)-(E-(x-n)) := by linarith
  have ht : m-1-y ≤ 1 := by
    by_contra! hb
    have hk := mul_le_mul_of_nonneg_right (show 2 ≤ m-1-y by omega) (show 0 ≤ n by omega)
    omega
  have hk := mul_le_mul_of_nonneg_right (show 1 ≤ m-1-y by omega) (show 0 ≤ n by omega)
  omega

theorem posRegular [DecidableEq ι] [DecidableEq κ] {i : ι} {j k : κ} (h : Irr s u a b P)
    (hi : i ∈ s) (hj : j ∈ u) (hk : k ∈ u) (hkj : k ≠ j)
    (hx : ∀ l ∈ s, a l ≤ a i) (hz : ∀ q ∈ u, b q ≤ b j)
    {E : ℤ} (hP : P = (s.card:ℤ)*u.card + E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ)) (hc : (u.card:ℤ) < a i)
    (hpos : a i - (u.card:ℤ) < E)
    {y C : ℤ} (hy : 0 < y)
    (hb : ∀ q ∈ u.erase k, Function.update b j (b j-a i) q = y)
    (hbk : Function.update b j (b j-a i) k = P-a i-((u.card:ℤ)-1)*y)
    (hP' : P-a i = ((s.erase i).card:ℤ)*u.card+C*y) :
    Form s u a b P := by
  have hm : ((s.erase i).card:ℤ)+1 = s.card := by exact_mod_cast Finset.card_erase_add_one hi
  have hE : E-(a i-(u.card:ℤ)) = C*y := by
    linear_combination hP' - hP + (u.card:ℤ)*hm
  have hyE : y ≤ E-(a i-(u.card:ℤ)) :=
    Int.le_of_dvd (by omega) ⟨C,hE.trans (mul_comm _ _)⟩
  have hbj := hb j (Finset.mem_erase.mpr ⟨Ne.symm hkj,hj⟩)
  rw [Function.update_self] at hbj
  rw [Function.update_of_ne hkj] at hbk
  have hkj' := hz k hk
  obtain ⟨hm3,he2,hx1,hy1⟩ := posNumeric s.card u.card (a i) y P E
    hP hem hen hc hpos hy hyE (by omega)
  have hbk' : b k = a i+1 := by rw [hbk,hy1,hP,hm3,he2,hx1]; ring
  let c := fun l => a i - a l
  let d := fun q : κ => (if q = j then (1:ℤ) else 0) + (if q = k then (1:ℤ) else 0)
  have hcs : (∑ l ∈ s, c l) = 1 := by
    unfold c
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,h.2.2.2.1,hP,hm3,he2,hx1]
    ring
  have hds : (∑ q ∈ u, d q) = 2 := by
    unfold d
    rw [Finset.sum_add_distrib]
    simp [hj,hk]
  right
  refine ⟨a i,1,c,d,by norm_num,by omega,isCoprime_one_left,?_,?_,?_,?_,?_⟩
  · intro l hl
    have he := hx l hl
    exact ⟨sub_nonneg.mpr he,h.2.1 l hl,by unfold c; ring⟩
  · intro q hq
    by_cases hqj : q = j
    · subst q
      simp [d,Ne.symm hkj]
      omega
    by_cases hqk : q = k
    · subst q
      simp [d,hkj]
      omega
    have he := hb q (Finset.mem_erase.mpr ⟨hqk,hq⟩)
    rw [Function.update_of_ne hqj] at he
    simp [d,hqj,hqk,he,hy1]
  · rw [hcs,hx1]
  · rw [hds,hm3]
    norm_num
  rw [hcs,hds,hP,he2]
  ring

theorem liftPos [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ} (h : Irr s u a b P)
    (hi : i ∈ s) (hj : j ∈ u) (hx : ∀ l ∈ s, a l ≤ a i) (hz : ∀ k ∈ u, b k ≤ b j)
    (hlt : a i < b j) {E : ℤ} (hP : P = (s.card:ℤ)*u.card + E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ)) (hc : (u.card:ℤ) < a i)
    (hg : ∀ l ∈ s, a l < a i → ∃ T ⊆ u, ∑ k ∈ T, b k = a i - a l)
    (hpos : a i - (u.card:ℤ) < E)
    (hf : Form (s.erase i) u a (Function.update b j (b j - a i)) (P - a i)) :
    Form s u a b P := by
  rcases hf with ⟨y,c,k,hk,hy,hcop,ha,hb,hbk,hbk',hP'⟩ |
    ⟨x,y,c,d,hy,hyx,hcop,ha,hb,hx',hy',hP'⟩
  · have hbb : ∀ q ∈ u.erase k, Function.update b j (b j-a i) q = y := by
      simpa only [Finset.mem_erase] using hb
    by_cases hkj : k = j
    · subst k
      have hmi : (s.erase i).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_erase_add_one hi
        omega
      exact posException h hi hj hx hlt hmi hg hy hcop ha hbb hbk hbk'
    exact posRegular h hi hj hk hkj hx hz hP hem hen hc hpos hy hbb hbk' hP'
  exact posTwo hi hj hx hP hem hc hg hpos hy hyx hcop ha hb hx' hy' hP'

end SharpGrid

namespace SharpResidues

theorem same {κ : Type} {u : Finset κ} {b : κ → ℤ}
    (hn : 2 ≤ (u.card : ℤ)) (htot : (u.card : ℤ) ∣ ∑ j ∈ u, b j)
    (hmin : ∀ Y ⊆ u, (u.card : ℤ) ∣ ∑ j ∈ Y, b j → Y = ∅ ∨ Y = u) :
    ∃ y : ℤ, 0 < y ∧ y < (u.card : ℤ) ∧ IsCoprime (u.card : ℤ) y ∧
      ∀ j ∈ u, (u.card : ℤ) ∣ b j - y := by
  classical
  let _ : NeZero u.card := ⟨by omega⟩
  let v : κ → ZMod u.card := fun i => (b i : ZMod u.card)
  let W (s : Finset κ) := s.powerset.image (fun T => ∑ j ∈ T, v j)
  have minz (T : Finset κ) (hT : T ⊆ u) :
      (∑ j ∈ T, v j) = 0 ↔ T = ∅ ∨ T = u := by
    change (∑ j ∈ T, (b j : ZMod u.card)) = 0 ↔ _
    rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨hmin T hT, ?_⟩
    rintro (rfl | rfl)
    · simp
    · exact htot
  have grow (s : Finset κ) (hs : s ⊆ u) (hne : ¬ u ⊆ s) :
      s.card + 1 ≤ (W s).card := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | @insert a s ha ih =>
      have hsub : s ⊆ insert a s := Finset.subset_insert _ _
      have hind := ih (hsub.trans hs) (fun hu => hne (hu.trans hsub))
      let x := ∑ j ∈ insert a s, v j
      have hx : x ∉ W s := by
        intro hm
        obtain ⟨T,hT,ht⟩ := Finset.mem_image.mp hm
        have hT' := Finset.mem_powerset.mp hT
        have hsum := Finset.sum_sdiff (hT'.trans hsub) (f := v)
        rw [ht] at hsum
        have hdiff : (∑ j ∈ insert a s \ T, v j) = 0 := by
          exact add_right_cancel (hsum.trans (zero_add x).symm)
        have hs' := Finset.sdiff_subset (s := insert a s) (t := T)
        rcases (minz _ (hs'.trans hs)).mp hdiff with he | he
        · exact ha (hT' (Finset.sdiff_eq_empty_iff_subset.mp he (Finset.mem_insert_self _ _)))
        · exact hne (he ▸ hs')
      have hi : insert x (W s) ⊆ W (insert a s) := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | h
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩
        · obtain ⟨T,hT,ht⟩ := Finset.mem_image.mp h
          exact Finset.mem_image.mpr ⟨T,Finset.mem_powerset.mpr
            ((Finset.mem_powerset.mp hT).trans hsub),ht⟩
      have hc := Finset.card_le_card hi
      rw [Finset.card_insert_of_notMem hx] at hc
      rw [Finset.card_insert_of_notMem ha]
      omega
  have avoid (s : Finset κ) (hs : s ⊆ u) (i j : κ) (hi : i ∈ u) (hj : j ∈ u)
      (his : i ∉ s) (hjs : j ∉ s) (hij : i ≠ j) : -v i ∉ W s := by
    intro hm
    obtain ⟨T,hT,ht⟩ := Finset.mem_image.mp hm
    have hT' := Finset.mem_powerset.mp hT
    have hiT : i ∉ T := fun h => his (hT' h)
    have hz : (∑ k ∈ insert i T, v k) = 0 := by rw [Finset.sum_insert hiT, ht, add_neg_cancel]
    rcases (minz _ (Finset.insert_subset hi (hT'.trans hs))).mp hz with he | he
    · exact Finset.insert_ne_empty i T he
    · have hj' : j ∈ insert i T := he.symm ▸ hj
      exact hjs (hT' ((Finset.mem_insert.mp hj').resolve_left hij.symm))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
  have hconst (j : κ) (hj : j ∈ u) : v j = v i := by
    by_cases he : j = i
    · rw [he]
    let s := (u.erase i).erase j
    have hs : s ⊆ u := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have his : i ∉ s := fun h => Finset.notMem_erase i u ((Finset.erase_subset _ _) h)
    have hjs : j ∉ s := Finset.notMem_erase _ _
    have hc := grow s hs (fun h => his (h hi))
    have hsz : s.card = u.card - 1 - 1 := by
      rw [show s = (u.erase i).erase j from rfl, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨he,hj⟩), Finset.card_erase_of_mem hi]
    have hni := avoid s hs i j hi hj his hjs (Ne.symm he)
    have hnj := avoid s hs j i hj hi hjs his he
    by_contra hd
    have hn' : -v j ∉ insert (-v i) (W s) := by simp [hd, hnj]
    have hcard := Finset.card_le_univ (insert (-v j) (insert (-v i) (W s)))
    rw [Finset.card_insert_of_notMem hn', Finset.card_insert_of_notMem hni, ZMod.card] at hcard
    omega
  have hfull : W (u.erase i) = Finset.univ := by
    have hc := grow (u.erase i) (Finset.erase_subset _ _) (fun h => Finset.notMem_erase i u (h hi))
    rw [Finset.card_erase_of_mem hi] at hc
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ZMod.card]
    omega
  have hmem : 1 ∈ W (u.erase i) := by rw [hfull]; exact Finset.mem_univ _
  obtain ⟨T,hT,hsum⟩ := Finset.mem_image.mp hmem
  let y : ℤ := ((v i).val : ℤ)
  have hy : (y : ZMod u.card) = v i := by
    rw [show y = ((v i).val : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcon (j : κ) (hj : j ∈ u) : (u.card : ℤ) ∣ b j - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy, sub_eq_zero]
    exact hconst j hj
  have hone : (u.card : ℤ) ∣ 1 - (T.card : ℤ) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, Int.cast_mul,
        Int.cast_natCast, hy, sub_eq_zero]
    have he : (∑ j ∈ T, v j) = ∑ _j ∈ T, v i := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hconst j (Finset.erase_subset i u (Finset.mem_powerset.mp hT hj))
    rw [he, Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum.symm
  have hy0 : 0 < y := by
    have hn0 : 0 ≤ y := Int.natCast_nonneg _
    by_contra! hz
    rw [show y = 0 by omega, mul_zero, sub_zero] at hone
    have h := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hone
    omega
  refine ⟨y,hy0,?_,?_,hcon⟩
  · unfold y
    exact_mod_cast (ZMod.val_lt (v i))
  · obtain ⟨a,ha⟩ := hone
    exact ⟨a,T.card, by rw [mul_comm a, ← ha, sub_add_cancel]⟩

end SharpResidues

namespace SharpGrid

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

theorem leftPick {w z : ℤ} (hw : 0 < w) (hz : 0 ≤ z)
    (hup : z ≤ (s.card : ℤ) * w) (hd : w ∣ z)
    (ha : ∀ i ∈ s, a i = w) : ∃ X ⊆ s, ∑ i ∈ X, a i = z := by
  obtain ⟨r,rfl⟩ := hd
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right hz hw
  have hr' : r ≤ (s.card : ℤ) := by
    rw [mul_comm] at hup
    exact le_of_mul_le_mul_right hup hw
  obtain ⟨X,hX,hc⟩ := Finset.exists_subset_card_eq (show r.toNat ≤ s.card by omega)
  refine ⟨X,hX,?_⟩
  rw [Finset.sum_congr rfl (fun i hi => ha i (hX hi)), Finset.sum_const, nsmul_eq_mul,
    hc, Int.toNat_of_nonneg hr, mul_comm]

theorem residueFlat (h : Irr s u a b P) (hn : 2 ≤ (u.card : ℤ))
    (hflat : ∀ i ∈ s, a i = (u.card : ℤ)) :
    ∃ y : ℤ, 0 < y ∧ y < (u.card : ℤ) ∧ IsCoprime (u.card : ℤ) y ∧
      ∀ j ∈ u, (u.card : ℤ) ∣ b j - y := by
  classical
  obtain ⟨_,_,hb,ha,hb',hm⟩ := h
  rw [Finset.sum_congr rfl hflat, Finset.sum_const, nsmul_eq_mul] at ha
  apply SharpResidues.same hn
  · rw [hb', ← ha]
    exact dvd_mul_left _ _
  intro Y hY hd
  have hz : 0 ≤ ∑ j ∈ Y, b j := Finset.sum_nonneg fun j hj => (hb j (hY hj)).le
  have hup : (∑ j ∈ Y, b j) ≤ (s.card : ℤ) * u.card := by
    rw [ha, ← hb']
    exact Finset.sum_le_sum_of_subset_of_nonneg hY (fun j hj _ => (hb j hj).le)
  obtain ⟨X,hX,he⟩ := leftPick (by omega) hz hup hd hflat
  exact (hm X hX Y hY he).imp And.right And.right

end SharpGrid

namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

theorem leftNoSum [DecidableEq ι] {i : ι} {j : κ} (h : Irr s u a b P)
    (hi : i ∈ s) (hj : j ∈ u) (hn : 0 < (u.card : ℤ))
    (hflat : ∀ l ∈ s.erase i, a l = (u.card : ℤ))
    (Y : Finset κ) (hY : Y ⊆ u) (hnj : j ∉ Y)
    (hle : a i ≤ ∑ k ∈ Y, b k)
    (hd : (u.card : ℤ) ∣ (∑ k ∈ Y, b k) - a i) : False := by
  obtain ⟨_,_,hb,hs,hu,hir⟩ := h
  have total := Finset.sum_erase_add _ a hi
  rw [Finset.sum_congr rfl hflat, Finset.sum_const, nsmul_eq_mul, hs] at total
  have hbound : (∑ k ∈ Y, b k) ≤ P := by
    rw [← hu]
    exact Finset.sum_le_sum_of_subset_of_nonneg hY (fun k hk _ => (hb k hk).le)
  obtain ⟨X,hX,hx⟩ := leftPick hn (sub_nonneg.mpr hle)
    (show (∑ k ∈ Y, b k) - a i ≤ ((s.erase i).card : ℤ) * u.card by omega) hd hflat
  have hiX : i ∉ X := fun h => Finset.notMem_erase i s (hX h)
  have hsum : (∑ l ∈ insert i X, a l) = ∑ k ∈ Y, b k := by
    rw [Finset.sum_insert hiX, hx]
    omega
  rcases hir (insert i X) (Finset.insert_subset hi (hX.trans (Finset.erase_subset _ _)))
    Y hY hsum with ⟨he,_⟩ | ⟨_,he⟩
  · exact Finset.insert_ne_empty i X he
  · exact hnj (he.symm ▸ hj)

end SharpGrid

namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
theorem liftZeroLeft [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ} (h : Irr s u a b P)
    (hi : i ∈ s) (hj : j ∈ u) (hx : ∀ l ∈ s, a l ≤ a i) (hz : ∀ k ∈ u, b k ≤ b j)
    (hlt : a i < b j) {E : ℤ} (hP : P = (s.card:ℤ)*u.card + E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ)) (hc : (u.card:ℤ) < a i)
    (hg : ∀ l ∈ s, a l < a i → ∃ T ⊆ u, ∑ k ∈ T, b k = a i - a l)
    (he : a i - (u.card:ℤ) = E)
    (hr : Irr (s.erase i) u a (Function.update b j (b j - a i)) (P - a i))
    (hflat : ∀ l ∈ s.erase i, a l = (u.card:ℤ)) :
    Form s u a b P := by
  have hn : 2 ≤ (u.card : ℤ) := by omega
  have hm : 2 ≤ (s.card : ℤ) := by omega
  obtain ⟨y,hy,hy',hcop,hdiv⟩ := residueFlat hr hn hflat
  obtain ⟨l,hl,hli⟩ := Finset.exists_mem_ne (s := s) (by omega) i
  have hal := hflat l (Finset.mem_erase.mpr ⟨hli,hl⟩)
  obtain ⟨T,hT,hval⟩ := hg l hl (lt_of_le_of_ne (hx l hl) (by omega))
  rw [hal,he] at hval
  have hb := h.2.2.1
  have hTle (k : κ) (hk : k ∈ T) : b k ≤ E := by
    rw [← hval]
    exact Finset.single_le_sum (fun r hr => (hb r (hT hr)).le) hk
  have hjT : j ∉ T := fun hj' => by have := hTle j hj'; omega
  have hne : T.Nonempty := by
    by_contra! hn'
    rw [hn', Finset.sum_empty] at hval
    omega
  obtain ⟨r,hrT⟩ := hne
  have hd (k : κ) (hk : k ∈ u) (hkj : k ≠ j) : (u.card : ℤ) ∣ b k - y := by
    simpa only [Function.update_of_ne hkj] using hdiv k hk
  have hdr := hd r (hT hrT) (by intro heq; exact hjT (heq ▸ hrT))
  have hsmall (k : κ) (hk : k ∈ u) (hkj : k ≠ j) : b k < (u.card : ℤ) := by
    by_contra! hlarge
    have hrle := hTle r hrT
    have hkT : k ∉ T := fun h => by have := hTle k h; omega
    have hdif : (u.card : ℤ) ∣ b k - b r := by
      simpa using dvd_sub (hd k hk hkj) hdr
    have hbig := Int.le_of_dvd (show 0 < b k - b r by omega) hdif
    let Y := insert k (T.erase r)
    have hY : Y ⊆ u := Finset.insert_subset hk ((Finset.erase_subset _ _).trans hT)
    have hjY : j ∉ Y := by
      intro hj'
      exact hjT ((Finset.erase_subset _ _) ((Finset.mem_insert.mp hj').resolve_left hkj.symm))
    have hsum : (∑ z ∈ Y, b z) = E + (b k - b r) := by
      have heq := Finset.sum_erase_add T b hrT
      unfold Y
      rw [Finset.sum_insert (show k ∉ T.erase r from fun h => hkT (Finset.erase_subset _ _ h))]
      omega
    refine leftNoSum h hi hj (by omega) hflat Y hY hjY (by omega) ?_
    rw [show (∑ z ∈ Y, b z) - a i = b k - b r - (u.card : ℤ) by omega]
    exact dvd_sub hdif dvd_rfl
  have hvalb (k : κ) (hk : k ∈ u) (hkj : k ≠ j) : b k = y := by
    have hk0 := hb k hk
    have hkn := hsmall k hk hkj
    have hdk := hd k hk hkj
    rcases lt_trichotomy (b k) y with hh | hh | hh
    · have hn' := Int.le_of_dvd (show 0 < y - b k by omega)
        (show (u.card : ℤ) ∣ y - b k by simpa using dvd_neg.mpr hdk)
      omega
    · exact hh
    · have hn' := Int.le_of_dvd (show 0 < b k - y by omega) hdk
      omega
  have hEy : E = (T.card : ℤ) * y := by
    have hall : ∀ k ∈ T, b k = y := fun k hk =>
      hvalb k (hT hk) (fun h => hjT (h ▸ hk))
    rw [← hval, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
  have hjb : b j = P - ((u.card : ℤ) - 1) * y := by
    have hall : ∀ k ∈ u.erase j, b k = y := fun k hk =>
      hvalb k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
    have hs := Finset.sum_erase_add u b hj
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hj, Int.ofNat_sub (by omega), h.2.2.2.2.1] at hs
    push_cast at hs
    linarith
  let c : ι → ℤ := fun k => if k = i then (T.card : ℤ) else 0
  have hrj : r ≠ j := fun heq => hjT (heq ▸ hrT)
  have hbj : y ≤ b j := (hvalb r (hT hrT) hrj).symm.trans_le (hz r (hT hrT))
  refine Or.inl ⟨y,c,j,hj,hy,hcop,?_,?_,hbj,hjb,?_⟩
  · intro w hw
    by_cases hwi : w = i
    · subst w
      simp only [c, ite_eq_left rfl]
      constructor <;> omega
    · have eq := hflat w (Finset.mem_erase.mpr ⟨hwi,hw⟩)
      simp [c,hwi,eq]
  · intro w hw
    let _ : DecidableEq κ := fun x y => Classical.propDecidable (x = y)
    rw [Finset.mem_erase] at hw
    exact hvalb w hw.2 hw.1
  · simpa [c,hi,hEy] using hP

end SharpGrid

namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}
theorem liftZeroRight
  (residueFlat : ∀ {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ},
      Irr s u a b P → 2 ≤ (u.card:ℤ) → (∀ i ∈ s, a i = (u.card:ℤ)) →
      ∃ y : ℤ, 0 < y ∧ y < (u.card:ℤ) ∧ IsCoprime (u.card:ℤ) y ∧ ∀ j ∈ u, (u.card:ℤ) ∣ b j - y)
    [DecidableEq ι] [DecidableEq κ] {i : ι} {j : κ} (h : Irr s u a b P)
    (hi : i ∈ s) (hj : j ∈ u) (hx : ∀ l ∈ s, a l ≤ a i) (hz : ∀ k ∈ u, b k ≤ b j)
    (hlt : a i < b j) {E : ℤ} (hP : P = (s.card:ℤ)*u.card + E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ)) (hc : (u.card:ℤ) < a i)
    (hg : ∀ l ∈ s, a l < a i → ∃ T ⊆ u, ∑ k ∈ T, b k = a i - a l)
    (he : a i - (u.card:ℤ) = E)
    (hr : Irr (s.erase i) u a (Function.update b j (b j - a i)) (P - a i))
    (hflat : ∀ k ∈ u, Function.update b j (b j - a i) k = ((s.erase i).card:ℤ)) :
    Form s u a b P := by
  let M : ℤ := (s.erase i).card
  have hm : M + 1 = (s.card:ℤ) := by unfold M; exact_mod_cast Finset.card_erase_add_one hi
  have hm0 : 0 < M := by omega
  have he0 : 0 < E ∧ E < (u.card:ℤ) := ⟨by omega,hen⟩
  have flat : ∀ k ∈ u, k ≠ j → b k = M := by
    intro k hk hkj
    have ee := hflat k hk
    rw [Function.update_of_ne hkj] at ee
    exact ee
  have bbig : b j = M + a i := by
    have ee := hflat j hj
    rw [Function.update_self] at ee
    unfold M
    omega
  have coeff : ∀ l ∈ s, ∃ z : ℤ, 0 ≤ z ∧ a l = a i - z*M := by
    intro l hl
    rcases (hx l hl).eq_or_lt with heq|hsmall
    · exact ⟨0,le_rfl,by simpa using heq⟩
    obtain ⟨T,hT,hsum⟩ := hg l hl hsmall
    have no : j ∉ T := by
      intro hjT
      have hle : b j ≤ ∑ k ∈ T, b k := by
        simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hjT)
          (f := b) (fun k hk _ => (h.2.2.1 k (hT hk)).le)
      have := h.2.1 l hl
      omega
    have htm : (∑ k ∈ T, b k) = (T.card:ℤ)*M := by
      rw [Finset.sum_congr rfl (g := fun _ => M) (fun k hk => flat k (hT hk)
        (by rintro rfl; exact no hk)), Finset.sum_const,nsmul_eq_mul]
    exact ⟨T.card,by omega,by omega⟩
  choose! c hc0 hca using coeff
  have hcs : (∑ l ∈ s, c l) = E := by
    have hsum : (s.card:ℤ)*a i - (∑ l ∈ s, c l)*M = P := by
      have eq := h.2.2.2.1
      rw [Finset.sum_congr rfl (g := fun l => a i - c l*M) hca,
        Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at eq
      exact eq
    apply mul_right_cancel₀ hm0.ne'
    linear_combination -hsum - hP + (s.card:ℤ)*he - E*hm
  obtain ⟨l,hl,hcl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ l ∈ s, c l) ≠ 0 from hcs.trans_ne he0.1.ne')
  have hcp : 1 ≤ c l := by have := hc0 l hl; omega
  have hle : M ≤ c l*M := by simpa using mul_le_mul_of_nonneg_right hcp hm0.le
  have hal := hca l hl
  have hmx : M < a i := by have := h.2.1 l hl; omega
  have cop : IsCoprime M (a i) := by
    by_cases hM : M = 1
    · rw [hM]
      exact isCoprime_one_left
    have big : 2 ≤ M := by omega
    obtain ⟨y,_,_,hcop,hcon⟩ := residueFlat (flip hr) big hflat
    have hli : l ≠ i := by
      intro hh
      have := congrArg a hh
      omega
    obtain ⟨q,hq⟩ := hcon l (Finset.mem_erase.mpr ⟨hli,hl⟩)
    change a l-y = M*q at hq
    change IsCoprime M y at hcop
    obtain ⟨u,v,hbez⟩ := hcop
    refine ⟨u-v*(q+c l),v,?_⟩
    linear_combination hbez + v*hq - v*hal
  let d := fun q : κ => if q = j then (1:ℤ) else 0
  have hds : (∑ q ∈ u, d q) = 1 := by simp [d,hj]
  right
  refine ⟨a i,M,c,d,hm0,hmx,cop,?_,?_,?_,?_,?_⟩
  · exact fun q hq => ⟨hc0 q hq,h.2.1 q hq,hca q hq⟩
  · intro k hk
    by_cases hkj : k = j
    · subst k
      simp [d,bbig]
    simp [d,hkj,flat k hk hkj]
  · rw [hcs]
    omega
  · rw [hds]
    omega
  rw [hcs,hds,mul_one,hP]

end SharpGrid

namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ}

theorem maxima (h : Irr s u a b P) : ∃ i ∈ s, ∀ l ∈ s, a l ≤ a i := by
  have hs : s.Nonempty := by
    by_contra h0
    have hp := h.1
    have hx := h.2.2.2.1
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hx
    omega
  exact Finset.exists_max_image s a hs

theorem lowerFlat (h : Irr s u a b P) (he : P = (s.card:ℤ) * u.card)
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u) (hl : a i ≤ b j)
    (hx : ∀ l ∈ s, a l ≤ a i) : ∀ l ∈ s, a l = (u.card:ℤ) := by
  have ht : ∀ l ∈ s, a l = a i := by
    rcases hl.eq_or_lt with hh|hh
    · have hc := (unequal h hi hj hh).1
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
      intro l hl'
      have hil : i = w := Finset.mem_singleton.mp (hw ▸ hi)
      have hll : l = w := Finset.mem_singleton.mp (hw ▸ hl')
      rw [hil,hll]
    · exact flat h he hi hj hh hx
  have eq : (s.card:ℤ)*a i = (s.card:ℤ)*u.card := by
    calc
      _ = ∑ _l ∈ s, a i := by simp
      _ = ∑ l ∈ s, a l := (Finset.sum_congr rfl ht).symm
      _ = _ := h.2.2.2.1.trans he
  have hne : (s.card : ℤ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  exact fun l hl' => (ht l hl').trans (mul_left_cancel₀ hne eq)

theorem tight (h : Irr s u a b P) (he : P = (s.card:ℤ)*u.card) :
    (∀ i ∈ s, a i = (u.card:ℤ)) ∨ (∀ j ∈ u, b j = (s.card:ℤ)) := by
  obtain ⟨i,hi,hx⟩ := maxima h
  obtain ⟨j,hj,hz⟩ := maxima (flip h)
  rcases le_total (a i) (b j) with hl|hl
  · exact Or.inl (lowerFlat h he hi hj hl hx)
  · exact Or.inr (lowerFlat (flip h) (he.trans (mul_comm _ _)) hj hi hl hz)

def Good (d : ℕ) : Prop :=
  ∀ {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ},
    E.toNat = d → P = (s.card:ℤ)*u.card+E → 0 < E → E < (s.card:ℤ) → E < (u.card:ℤ) →
    Irr s u a b P → Form s u a b P ∨ Form u s b a P

theorem fromEither (hP : P = (s.card:ℤ)*u.card+E) (he : 0 < E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ)) (hf : Form s u a b P ∨ Form u s b a P) :
    Irr s u a b P ∧
    ((∃ i ∈ s, (s.card:ℤ)+u.card-E < a i) ∨ (∃ j ∈ u, (s.card:ℤ)+u.card-E < b j)) := by
  rcases hf with hf | hf
  · exact SharpReverse.reverse ι κ s u a b P E hP he hem hen hf
  · obtain ⟨h,hab⟩ := SharpReverse.reverse κ ι u s b a P E (by rw [mul_comm]; exact hP) he hen hem hf
    refine ⟨flip h, ?_⟩
    simpa only [add_comm (u.card:ℤ) (s.card:ℤ)] using hab.symm

theorem fromRight (hP : P = (s.card:ℤ)*u.card+E) (he : 0 < E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ))
    (hsmall : ∀ l ∈ s, a l ≤ (s.card:ℤ)+u.card-E)
    (hf : Form s u a b P ∨ Form u s b a P) : Form s u a b P := by
  rcases hf with f|f
  · exact f
  obtain ⟨i,hi,hi'⟩ := (orient (by rw [mul_comm]; exact hP) he hen hem f).2
  rcases (fromEither (a:=a) (b:=b) (s:=s) (u:=u) hP he hem hen (Or.inr f)).2 with
    ⟨l,hl,h1⟩ | ⟨k,hk,h2⟩
  · exact ((not_lt.mpr (hsmall l hl)) h1).elim
  · exact ((not_lt.mpr (hsmall i hi)) (h2.trans (hi' k hk))).elim

end SharpGrid

namespace SharpGrid
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P E : ℤ}

theorem decrease (hP : P = (s.card:ℤ)*u.card+E) (he : 0 < E)
    (hem : E < (s.card:ℤ)) (hen : E < (u.card:ℤ)) (h : Irr s u a b P)
    (ih : ∀ r < E.toNat, Good r) {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ u)
    (hx : ∀ l ∈ s, a l ≤ a i) (hz : ∀ k ∈ u, b k ≤ b j) (hlt : a i < b j) :
    Form s u a b P := by
  classical
  have hc : (u.card:ℤ) < a i := by
    by_contra! hn
    have hle : P ≤ (s.card:ℤ)*u.card := by
      rw [← h.2.2.2.1]
      calc
        _ ≤ ∑ _l ∈ s, (u.card:ℤ) := Finset.sum_le_sum fun l hl => (hx l hl).trans hn
        _ = _ := by simp
    omega
  have hg : ∀ l ∈ s, a l < a i → ∃ T ⊆ u, ∑ k ∈ T, b k = a i - a l :=
    fun l hl hlt' => gap h (by omega) hi hl hlt'
  have hr := drop h hi hj hlt
  have hm : ((s.erase i).card:ℤ) = (s.card:ℤ)-1 := by
    have hp : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
    rw [Finset.card_erase_of_mem hi]
    omega
  let F : ℤ := E - (a i - (u.card:ℤ))
  have hF : P - a i = ((s.erase i).card:ℤ)*u.card + F := by
    rw [hP,hm]
    unfold F
    ring
  have hnn : 0 ≤ F := by have := mass hr; omega
  have hltF : F < E := by unfold F; omega
  rcases hnn.eq_or_lt with hzF|hpF
  · have hzero : a i - (u.card:ℤ) = E := by unfold F at hzF; omega
    rcases tight hr (by omega) with hl | hu
    · exact liftZeroLeft h hi hj hx hz hlt hP hem hen hc hg hzero hr hl
    · exact liftZeroRight residueFlat h hi hj hx hz hlt hP hem hen hc hg hzero hr hu
  · have hem' : F < ((s.erase i).card:ℤ) := by omega
    have hen' := hltF.trans hen
    have hf := ih F.toNat (by omega) rfl hF hpF hem' hen' hr
    have hsmall : ∀ l ∈ s.erase i, a l ≤ ((s.erase i).card:ℤ)+u.card-F := by
      intro l hl
      have := hx l (Finset.mem_erase.mp hl).2
      unfold F
      omega
    exact liftPos h hi hj hx hz hlt hP hem hen hc hg (by unfold F at hpF; omega)
      (fromRight hF hpF hem' hen' hsmall hf)

theorem classify (d : ℕ) : Good d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ι κ s u a b P E heq hP he hem hen h
    subst d
    obtain ⟨i,hi,hx⟩ := maxima h
    obtain ⟨j,hj,hz⟩ := maxima (flip h)
    rcases lt_trichotomy (a i) (b j) with hl|ht|hr
    · exact Or.inl (decrease hP he hem hen h ih hi hj hx hz hl)
    · have := (unequal h hi hj ht).1
      omega
    · exact Or.inr (decrease (by rw [mul_comm]; exact hP) he hen hem (flip h) ih hj hi hz hx hr)

end SharpGrid

theorem Conjectures.Goldbach.SharpSmallExcessForms : (by
  classical
  exact let form := fun (ι κ : Type) (s : Finset ι) (a : ι → ℤ) (u : Finset κ) (b : κ → ℤ) (P : ℤ) =>
      let m := (s.card : ℤ)
      let n := (u.card : ℤ)
      (∃ y : ℤ, ∃ c : ι → ℤ, ∃ k ∈ u,
        0 < y ∧ IsCoprime n y ∧ (∀ i ∈ s, 0 ≤ c i ∧ a i = n+c i*y) ∧
        (∀ j ∈ u.erase k, b j = y) ∧ y ≤ b k ∧ b k = P-(n-1)*y ∧ P = m*n+(∑ i ∈ s, c i)*y) ∨
      (∃ x y : ℤ, ∃ c : ι → ℤ, ∃ d : κ → ℤ, 0 < y ∧ y < x ∧ IsCoprime y x ∧
        (∀ i ∈ s, 0 ≤ c i ∧ 0 < a i ∧ a i = x-c i*y) ∧
        (∀ j ∈ u, 0 ≤ d j ∧ b j = y+d j*x) ∧
        x = n+(∑ i ∈ s, c i) ∧ y = m-(∑ j ∈ u, d j) ∧
        P = m*n+(∑ i ∈ s, c i)*(∑ j ∈ u, d j))
    (∀ (ι κ : Type) (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ),
    let m := (s.card : ℤ)
    let n := (u.card : ℤ)
    let irr := 0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
      (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
      ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
        X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u
    (irr → P = m*n → (∀ i ∈ s, a i = n) ∨ (∀ j ∈ u, b j = m)) ∧
    ∀ E : ℤ, P = m*n+E → 0 < E → E < m → E < n →
    (irr ↔ form ι κ s a u b P ∨ form κ ι u b s a P) ∧
    (irr → (∃ i ∈ s, m+n-E < a i) ∨ (∃ j ∈ u, m+n-E < b j))) ∧
    (∀ t : ℕ, 3 ≤ t → let s := Finset.range t
      let P := (t:ℤ)*t+t
      ∃ a b : ℕ → ℤ, 0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ s, 0 < b j) ∧
        (∑ i ∈ s, a i) = P ∧ (∑ j ∈ s, b j) = P ∧
        (∀ X ⊆ s, ∀ Y ⊆ s, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
          X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = s) ∧ ¬ (form ℕ ℕ s a s b P ∨ form ℕ ℕ s b s a P))) := by
  classical
  intro form
  refine ⟨?_, SharpBoundary.boundary⟩
  intro ι κ s u a b P m n irr
  constructor
  · intro h hp
    exact SharpGrid.tight (s:=s) (u:=u) (a:=a) (b:=b) (P:=P) h hp
  · intro E hp hpos hm hn
    have hforward : irr → SharpGrid.Form s u a b P ∨ SharpGrid.Form u s b a P :=
      fun h => SharpGrid.classify E.toNat rfl hp hpos hm hn h
    have hreturn := SharpGrid.fromEither (s:=s) (u:=u) (a:=a) (b:=b) (P:=P) hp hpos hm hn
    exact ⟨⟨hforward, fun h => (hreturn h).1⟩, fun h => (hreturn (hforward h)).2⟩
