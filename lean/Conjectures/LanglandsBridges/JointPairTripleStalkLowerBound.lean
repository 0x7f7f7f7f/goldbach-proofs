import Mathlib
import Conjectures.LanglandsBridges.IdentitySlotRank
import Conjectures.LanglandsBridges.CyclePathEnumerator

section
noncomputable section
namespace Joint63

abbrev U := Fin 27
abbrev M (m : ℕ) := Fin m
abbrev P (m : ℕ) := Equiv.Perm (M m)
abbrev L (m : ℕ) := M m × Bool
abbrev X (m s : ℕ) := (L m → U) × (M s → U)
abbrev Y (m s : ℕ) := (M m → U) × (M s → U)
abbrev Z (m s : ℕ) := (M s ↪ M m) × (M m → U)

def C (K : Type) [Field K] (i j k : U) : K :=
  let u := min i (min j k)
  let v := max i (max j k)
  let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
  if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
    3937,4771,4851,5446,6095,6255,7604,7657,8412] then 1
  else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
    3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0

open scoped Classical in
def pair (K : Type) [Field K] {m s : ℕ} (p : Z m s) (y : Y m s) : K :=
  if (∀ i, y.1 (p.1 i) = y.2 i) ∧
    (∀ j, (j ∉ Set.range p.1 → y.1 j = p.2 j)) then 1 else 0

def D (K : Type) [Field K] (m s : ℕ) :=
  Module.finrank K ↥(Submodule.span K (Set.range (pair K (m := m) (s := s))))

def tr (K : Type) [Field K] {m s : ℕ} (p : Z m s) (x : X m s) :=
  ∑ y : Y m s, (if x.2 = y.2 then pair K p y else 0) *
    ∏ i : M m, C K (x.1 (i,false)) (x.1 (i,true)) (y.1 i)

open scoped Classical in
def edges {m : ℕ} (σ : P m) :=
  Finset.univ.filter (fun i : M m => ¬ ∀ k : ℕ, σ i ≤ (σ^k) (σ i))

def deg {m : ℕ} (σ : P m) := (edges σ).card
def swap {m s : ℕ} (σ : P m) (i : M m) (x : X m s) : X m s :=
  (x.1 ∘ Equiv.swap (i,true) (σ i,false), x.2)
def g (m : ℕ) : Polynomial ℕ := ∏ i : M m, (1 + Polynomial.C i.val * Polynomial.X)

def cnt {m : ℕ} (x : M m → U) (a : U) (i : ℕ) :=
  (Finset.univ.filter (fun j : M m => j.val < i ∧ x j = a)).card

def Good {n : ℕ} (x : M n → U) (h : ℝ) : Prop :=
  ∀ a : U, ∀ i : ℕ, i ≤ n → |(cnt x a i : ℝ) - (i : ℝ) / 27| ≤ h

end Joint63
end
end

section
noncomputable section
namespace Joint63
variable {m s : ℕ}

def flip (σ : P m) (S : Finset (M m)) (x : X m s) : X m s :=
  (fun p => if p.2 then
    if p.1 ∈ S then x.1 (σ p.1, false) else x.1 p
   else
    if σ⁻¹ p.1 ∈ S then x.1 (σ⁻¹ p.1,true) else x.1 p, x.2)

theorem terminal (σ : P m) (S : Finset (M m)) (h : S.Nonempty) :
    ∃ i ∈ S, i ∉ edges σ ∨ σ i ∉ S := by
  classical
  by_contra! hn
  have hm : S.map σ.toEmbedding = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      exact (hn i hi).2
    · simp
  let t := S.min' h
  have ht : t ∈ S := Finset.min'_mem _ h
  obtain ⟨i,hi,he⟩ := Finset.mem_map.mp (show t ∈ S.map σ.toEmbedding by rwa [hm])
  change σ i = t at he
  have had : ∀ k : ℕ, (σ^k) t ∈ S := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact (hn _ ih).2
  have hne := (Finset.mem_filter.mp (hn i hi).1).2
  rw [he] at hne
  exact hne fun k => Finset.min'_le _ _ (had k)

def LocalPair (K : Type) [Field K] : Prop :=
  ∀ k v w : U, k ≠ v → ∃ i j : U, j ≠ w ∧ C K i j k ≠ 0 ∧
    (∀ k' : U, k' ≠ k → C K i j k' = 0) ∧ (∀ k' : U, C K j v k' = 0)

def Valid (K : Type) [Field K] (σ : P m) (y : M m → U)
    (f : M m → U × U) (i : M m) : Prop :=
  (f i).2 ≠ y (σ⁻¹ i) ∧ C K (f i).1 (f i).2 (y i) ≠ 0 ∧
    (∀ k, k ≠ y i → C K (f i).1 (f i).2 k = 0) ∧
    (i ∈ edges σ → ∀ k, C K (f i).2 (f (σ i)).2 k = 0)

end Joint63
end
end

section
noncomputable section
namespace Joint63
variable {m s : ℕ}

theorem color (K : Type) [Field K] (h : LocalPair K) (σ : P m) (y : M m → U) :
    ∃ f : M m → U × U, ∀ i, Valid K σ y f i := by
  classical
  suffices ∀ (S : Finset (M m)) (f : M m → U × U),
      (∀ i ∉ S, Valid K σ y f i ∧ (i ∈ edges σ → σ i ∉ S)) →
      ∃ f : M m → U × U, ∀ i, Valid K σ y f i from
    this Finset.univ (fun _ => (0,0)) (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro f hf
    rcases S.eq_empty_or_nonempty with hs|hs
    · exact ⟨f,fun i => (hf i (by simp [hs])).1⟩
    obtain ⟨i,hi,ht⟩ := terminal σ S hs
    have hit (he : i ∈ edges σ) : σ i ∉ S := ht.resolve_left (not_not.mpr he)
    obtain ⟨v,hv,hv'⟩ : ∃ v : U, y i ≠ v ∧ (i ∈ edges σ → (f (σ i)).2 = v) := by
      by_cases he : i ∈ edges σ
      · refine ⟨(f (σ i)).2, ?_,fun _ => rfl⟩
        simpa using (hf (σ i) (hit he)).1.1.symm
      obtain ⟨v,hv⟩ := exists_ne (y i)
      exact ⟨v,hv.symm,fun h' => (he h').elim⟩
    obtain ⟨u,t,hw,hk,hu,hz⟩ := h (y i) v (y (σ⁻¹ i)) hv
    refine ih (S.erase i) (Finset.erase_ssubset hi) (Function.update f i (u,t)) ?_
    intro j hj
    by_cases heq : j = i
    · subst j
      refine ⟨?_,fun he hm => hit he (Finset.mem_of_mem_erase hm)⟩
      unfold Valid
      rw [Function.update_self]
      refine ⟨hw,hk,hu,?_⟩
      intro he
      have hne : σ i ≠ i := fun h' => hit he (by rwa [h'])
      rw [Function.update_of_ne hne,hv' he]
      exact hz
    have hjs : j ∉ S := fun hj' => hj (Finset.mem_erase.mpr ⟨heq,hj'⟩)
    obtain ⟨⟨hw',hk',hu',hz'⟩,hjs'⟩ := hf j hjs
    refine ⟨?_,fun he hm => hjs' he (Finset.mem_of_mem_erase hm)⟩
    unfold Valid
    rw [Function.update_of_ne heq]
    refine ⟨hw',hk',hu',?_⟩
    intro he
    have hne : σ j ≠ i := fun h' => hjs' he (by rwa [h'])
    rw [Function.update_of_ne hne]
    exact hz' he

theorem sparse (K : Type) [Field K] (h : LocalPair K) (σ : P m) (y : Y m s) :
    ∃ x : X m s, ∃ c : K, c ≠ 0 ∧
      (∀ p, tr K p x = c * pair K p y) ∧
      (∀ S : Finset (M m), S ⊆ edges σ → S.Nonempty → ∀ p, tr K p (flip σ S x) = 0) := by
  classical
  obtain ⟨f,hf⟩ := color K h σ y.1
  let x : X m s := (fun p => if p.2 then (f p.1).2 else (f p.1).1, y.2)
  let c := ∏ i : M m, C K (f i).1 (f i).2 (y.1 i)
  refine ⟨x,c,Finset.prod_ne_zero_iff.mpr (fun i _ => (hf i).2.1),?_,?_⟩
  · intro p
    unfold tr
    rw [Finset.sum_eq_single y]
    · simp [x,c,mul_comm]
    · intro z _ hne
      by_cases he : x.2 = z.2
      · have hz : z.1 ≠ y.1 := fun h' => hne (Prod.ext h' he.symm)
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
        apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (Finset.mem_univ i) ((hf i).2.2.1 _ hi)
      · rw [ite_eq_right he, zero_mul]
    · simp
  · intro S hS hs p
    obtain ⟨i,hi,ht⟩ := terminal σ S hs
    have hne := ht.resolve_left (not_not.mpr (hS hi))
    apply Finset.sum_eq_zero
    intro z _
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ (σ i))
    simp [flip,x,hi,hne]
    exact (hf i).2.2.2 (hS hi) _
end Joint63
end
end

section
namespace Joint63
namespace LocalAux

def plusCodes : List ℕ := [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,3937,4771,4851,5446,6095,6255,7604,7657,8412]
def minusCodes : List ℕ := [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,3832,3911,4071,4745,5420,5553,6121,6902,6955,9114]

def code (i j k : U) :=
  let u := min i (min j k)
  let v := max i (max j k)
  729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val

/-- A row packs 27 five-bit entries. A supported pair stores its third index,
while the unused slots contain 31. The lemmas below check these entries against C. -/
def row (i : ℕ) : ℕ :=
  [21120920101981486612268884158001669210111,
   14141116189383011538545845255149539295231,
   12736645293461160895151035476581441077247,
   9909953610655199190745334745105577279487,
   9496477990503480100226927650103973904383,
   42459917344510635511888758970430898831359,
   5699729622416734989268265750180318412799,
   5409957916720343237629228429142786932735,
   42329265497030629529446219256299420188671,
   4082308376147966915802210344365813918719,
   2722225184526007888670158364341300100959,
   42321497819245850405729844180665789048831,
   42280049040971219260678551805904305520447,
   43516432247814757850642832541940010705919,
   43516229778938186719955885836548469128991,
   1361128412969981818728898858071904747514,
   42237547698781657592510521356060895215609,
   43514935762164904625750109420125175873528,
   43554859170480853563390000265471639673599,
   43554854099879449644720703045731572766711,
   43556101508634893458374400474134433758902,
   43556142926700680139224502071643836305055,
   43556142926547054422009838742786252688372,
   43556142964614948602128299749877745122899,
   43556142965878924032411232230746532853201,
   43556142965880085846575909186695077309840,
   43556142965880122152165027201259231487311][i]?.getD 0

def third (i j : ℕ) : ℕ := (row i >>> (5*j)) % 32

/-- Decode the sorted triple and check all six orders of its first two indices. -/
abbrev validCode (z : ℕ) : Prop :=
  let a := z/729
  let b := z/27 % 27
  let c := z % 27
  third a b = c ∧ third a c = b ∧ third b a = c ∧
    third b c = a ∧ third c a = b ∧ third c b = a

lemma verify : ∀ z ∈ plusCodes ++ minusCodes, validCode z := by decide +kernel

lemma decode (i j k : U) (h : validCode (729*i.val + 27*j.val + k.val)) :
    third i.val j.val = k.val ∧ third i.val k.val = j.val ∧ third j.val i.val = k.val ∧
    third j.val k.val = i.val ∧ third k.val i.val = j.val ∧ third k.val j.val = i.val := by
  let z := 729*i.val + 27*j.val + k.val
  have ha : z/729 = i.val := by unfold z; omega
  have hb : z/27 % 27 = j.val := by unfold z; omega
  have hc : z % 27 = k.val := by unfold z; omega
  change validCode z at h
  unfold validCode at h
  simpa only [ha,hb,hc] using h

lemma find (i j k : U) (h : code i j k ∈ plusCodes ++ minusCodes) :
    third i.val j.val = k.val := by
  have hh := verify _ h
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · have e : code i j k = 729*i.val + 27*j.val + k.val := by
        simp only [code, min_eq_left jk, max_eq_right jk, min_eq_left ij, max_eq_right (ij.trans jk)]
        omega
      rw [e] at hh; exact (decode i j k hh).1
    rcases le_total i k with ik | ki
    · have e : code i j k = 729*i.val + 27*k.val + j.val := by
        simp only [code, min_eq_right kj, max_eq_left kj, min_eq_left ik, max_eq_right ij]
        omega
      rw [e] at hh; exact (decode i k j hh).2.1
    have e : code i j k = 729*k.val + 27*i.val + j.val := by
      simp only [code, min_eq_right kj, max_eq_left kj, min_eq_right ki, max_eq_right ij]
      omega
    rw [e] at hh; exact (decode k i j hh).2.2.2.1
  · rcases le_total i k with ik | ki
    · have e : code i j k = 729*j.val + 27*i.val + k.val := by
        simp only [code, min_eq_left (ji.trans ik), max_eq_right (ji.trans ik), min_eq_right ji, max_eq_right ik]
        omega
      rw [e] at hh; exact (decode j i k hh).2.2.1
    rcases le_total j k with jk | kj
    · have e : code i j k = 729*j.val + 27*k.val + i.val := by
        simp only [code, min_eq_left jk, max_eq_right jk, min_eq_right ji, max_eq_left ki]
        omega
      rw [e] at hh; exact (decode j k i hh).2.2.2.2.1
    have e : code i j k = 729*k.val + 27*j.val + i.val := by
      simp only [code, min_eq_right kj, max_eq_left kj, min_eq_right (kj.trans ji), max_eq_left ji]
      omega
    rw [e] at hh; exact (decode k j i hh).2.2.2.2.2

def idx (k j : U) : U := ⟨third k.val j.val % 27, Nat.mod_lt _ (by decide)⟩

lemma hit : ∀ k j : U, third k.val j.val < 27 →
    (plusCodes ++ minusCodes).contains (code (idx k j) j k) = true := by decide +kernel

abbrev good (k v j : U) : Prop := third k.val j.val < 27 ∧ 27 ≤ third j.val v.val

set_option maxHeartbeats 1000000 in
lemma pair_exists : ∀ k v : U, k ≠ v →
    ∃ j : U, good k v j ∧ ∃ j' : U, good k v j' ∧ j' ≠ j := by decide +kernel

lemma nz (K : Type) [Field K] (i j k : U) :
    C K i j k ≠ 0 ↔ code i j k ∈ plusCodes ++ minusCodes := by
  change (if code i j k ∈ plusCodes then (1:K)
      else if code i j k ∈ minusCodes then -1 else 0) ≠ 0 ↔ _
  rw [List.mem_append]
  split_ifs with h h' <;> simp_all

end LocalAux

open LocalAux in
theorem local_pair (K : Type) [Field K] (k v w : U) (hv : k ≠ v) :
    ∃ i j : U, j ≠ w ∧ C K i j k ≠ 0 ∧ (∀ k' : U, k' ≠ k → C K i j k' = 0) ∧
      (∀ k' : U, C K j v k' = 0) := by
  obtain ⟨a,ha,b,hb,hne⟩ := pair_exists k v hv
  obtain ⟨j,hj,hjw⟩ : ∃ j, good k v j ∧ j ≠ w := by
    by_cases h : a = w
    · exact ⟨b,hb,h ▸ hne⟩
    exact ⟨a,ha,h⟩
  have hm := List.contains_iff_mem.mp (hit k j hj.1)
  refine ⟨idx k j, j, hjw, (nz K _ _ _).mpr hm, ?_, ?_⟩
  · intro k' h
    by_contra h'
    exact h (Fin.ext ((LocalAux.find _ _ _ ((nz K _ _ _).mp h')).symm.trans
      (LocalAux.find _ _ _ hm)))
  · intro k'
    by_contra h'
    exact k'.isLt.not_ge ((LocalAux.find _ _ _ ((nz K _ _ _).mp h')) ▸ hj.2)
end Joint63
end

section
noncomputable section
namespace Joint63
variable {m s : ℕ}

lemma alt_flip_empty (σ : P m) (x : X m s) : flip σ ∅ x = x := by
  refine Prod.ext ?_ rfl
  funext p
  simp [flip]

lemma alt_flip_insert (σ : P m) (x : X m s) {i : M m} {S : Finset (M m)} (hi : i ∉ S) :
    flip σ (insert i S) x = swap σ i (flip σ S x) := by
  refine Prod.ext ?_ rfl
  funext p
  rcases p with ⟨j, _ | _⟩
  · by_cases h : j = σ i
    · subst j
      simp [flip,swap,hi]
    have h' : σ.symm j ≠ i := by
      intro e
      exact h (by rw [← e]; simp)
    simp [flip,swap,Equiv.swap_apply_def,h,h']
  · by_cases h : j = i
    · subst j
      simp [flip,swap,hi]
    simp [flip,swap,Equiv.swap_apply_def,h]

lemma alt_swap_invol (σ : P m) (i : M m) (x : X m s) : swap σ i (swap σ i x) = x := by
  refine Prod.ext ?_ rfl
  funext p
  simp [swap]

lemma alt_swap_comm (σ : P m) {i j : M m} (h : i ≠ j) (x : X m s) :
    swap σ i (swap σ j x) = swap σ j (swap σ i x) := by
  have h' := congrArg (fun S => flip σ S x) (Finset.insert_comm i j ∅)
  simpa only [alt_flip_insert σ _ (show i ∉ insert j (∅ : Finset (M m)) by simp [h]),
    alt_flip_insert σ _ (show j ∉ insert i (∅ : Finset (M m)) by simp [h.symm]),
    alt_flip_insert σ _ (Finset.notMem_empty i), alt_flip_insert σ _ (Finset.notMem_empty j),
    alt_flip_empty] using h'

theorem alternator {m s : ℕ} (K : Type) [Field K] (σ : P m) (x : X m s) (E : Finset (M m)) :
    ∃ v : X m s → K, (∀ i ∈ E, ∀ z, v (swap σ i z) = - v z) ∧
      ∀ f : X m s → K, (∀ S : Finset (M m), S ⊆ E → S.Nonempty → f (flip σ S x) = 0) →
        (∑ y, v y * f y) = f x := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨fun y => if y = x then 1 else 0, by simp, ?_⟩
    intro f _
    simp
  | @insert i E hi ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨fun y => v y - v (swap σ i y), ?_, ?_⟩
    · intro j hj z
      dsimp only
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [alt_swap_invol, neg_sub]
      have hne : i ≠ j := fun e => hi (e ▸ hj)
      rw [alt_swap_comm σ hne, hv _ hj, hv _ hj, neg_sub, neg_sub_neg]
    intro f hf
    have h1 := he f (fun S hS => hf S (hS.trans (Finset.subset_insert _ _)))
    have h2 := he (fun y => f (swap σ i y)) (by
      intro S hS _
      rw [← alt_flip_insert σ x (fun h => hi (hS h))]
      exact hf _ (Finset.insert_subset_insert i hS) (Finset.insert_nonempty _ _))
    have h3 : f (swap σ i x) = 0 := by
      have h := hf (insert i ∅) (Finset.insert_subset_insert i (Finset.empty_subset E))
        (Finset.insert_nonempty _ _)
      rw [alt_flip_insert σ x (Finset.notMem_empty i), alt_flip_empty] at h
      exact h
    let e : Equiv.Perm (X m s) :=
      ⟨swap σ i, swap σ i, alt_swap_invol σ i, alt_swap_invol σ i⟩
    have hs : (∑ y, v (swap σ i y) * f y) = ∑ y, v y * f (swap σ i y) := by
      rw [← Equiv.sum_comp e (fun y => v (swap σ i y) * f y)]
      exact Finset.sum_congr rfl fun y _ => by
        change v (swap σ i (swap σ i y)) * f (swap σ i y) = _
        rw [alt_swap_invol]
    simp only [sub_mul, Finset.sum_sub_distrib, h1, hs, h2, h3, sub_zero]

end Joint63
end
end

section
noncomputable section
namespace Joint63
variable {m s : ℕ}

theorem cnt_mono (x : M m → U) (a : U) {i j : ℕ} (h : i ≤ j) : cnt x a i ≤ cnt x a j := by
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hl,hi,hx⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨hl,hi.trans_le h,hx⟩

theorem cnt_succ (x : M m → U) (a : U) (i : M m) :
    cnt x a (i.val+1) = cnt x a i.val + if x i = a then 1 else 0 := by
  unfold cnt
  by_cases he : x i = a
  · rw [ite_eq_left he]
    rw [← Finset.card_insert_of_notMem (a := i) (by simp)]
    congr 1
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,h'⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
      · exact Or.inr ⟨h,h'⟩
      · exact Or.inl (Fin.ext h)
    · rintro (rfl|⟨h,h'⟩)
      · exact ⟨Nat.lt_succ_self _,he⟩
      · exact ⟨Nat.lt_succ_of_lt h,h'⟩
  · rw [ite_eq_right he,add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩⟩
    exact lt_of_le_of_ne (Nat.le_of_lt_succ h.1) (fun eq => he ((congrArg x (Fin.ext eq)).symm.trans h.2))

theorem cnt_lt (x : M m → U) (i : M m) {n : ℕ} (hi : i.val < n) :
    cnt x (x i) i.val < cnt x (x i) n := by
  apply lt_of_lt_of_le _ (cnt_mono x _ (Nat.succ_le_of_lt hi))
  simp [cnt_succ]

theorem occurrence (x : M m → U) (a : U) {r n : ℕ} (hn : n ≤ m) (hr : r < cnt x a n) :
    ∃ i : M m, x i = a ∧ cnt x a i.val = r := by
  induction n with
  | zero => simp [cnt] at hr
  | succ n ih =>
    by_cases hl : r < cnt x a n
    · exact ih (by omega) hl
    let i : M m := ⟨n,hn⟩
    change r < cnt x a (i.val+1) at hr
    rw [cnt_succ] at hr
    change ¬r < cnt x a i.val at hl
    split at hr
    next h => exact ⟨i,h,by omega⟩
    next h => omega

theorem groups (x : Y m s) {d : ℕ}
    (ha : ∀ i j, cnt x.1 i m ≥ cnt x.2 j s + 52*d)
    (hx : ∀ a b n, n ≤ m → cnt x.1 a n ≤ cnt x.1 b n + d)
    (hy : ∀ a b n, n ≤ s → cnt x.2 a n ≤ cnt x.2 b n + d) :
    ∃ (q : ℕ) (A : (M q × U) ↪ M m) (B : M s ↪ (M q × U)),
      (∀ r, x.1 (A r) = r.2) ∧ (∀ i, x.2 i = (B i).2) ∧
      (∀ r : M q, StrictMono (fun u : U => A (r,u))) ∧
      (∀ i j, (B i).1 = (B j).1 → x.2 i < x.2 j → i < j) := by
  classical
  let p := Finset.univ.sup (fun a => cnt x.2 a s)
  let q := p + 26*d
  have hmain (a : U) : p + 52*d ≤ cnt x.1 a m := by
    have h1 : 52*d ≤ cnt x.1 a m := by have := ha a 0; omega
    have h2 : p ≤ cnt x.1 a m - 52*d :=
      Finset.sup_le fun b _ => Nat.le_sub_of_add_le (ha a b)
    omega
  have hocc (r : M q × U) : ∃ i : M m, x.1 i = r.2 ∧
      cnt x.1 r.2 i.val = r.1.val + r.2.val*d := by
    apply occurrence x.1 _ le_rfl
    have h1 : r.1.val < p + 26*d := r.1.isLt
    have h2 := Nat.mul_le_mul_right d (show r.2.val ≤ 26 from Nat.le_of_lt_succ r.2.isLt)
    have h3 := hmain r.2
    omega
  choose f hf hcnt using hocc
  have hfinj : Function.Injective f := by
    rintro ⟨r,a⟩ ⟨t,b⟩ h
    have ha : a = b := (hf _).symm.trans ((congrArg x.1 h).trans (hf _))
    subst b
    have h1 := hcnt (r,a)
    rw [h] at h1
    have h1 := (hcnt (t,a)).symm.trans h1
    exact Prod.ext (Fin.ext (Nat.add_right_cancel h1.symm)) rfl
  have hc (i : M s) : cnt x.2 (x.2 i) i.val + (26-(x.2 i).val)*d < q := by
    have h1 := cnt_lt x.2 i i.isLt
    have h2 : cnt x.2 (x.2 i) s ≤ p := Finset.le_sup (f := fun a => cnt x.2 a s) (Finset.mem_univ _)
    have h3 := Nat.mul_le_mul_right d (show 26-(x.2 i).val ≤ 26 by omega)
    unfold q
    omega
  let g := fun i : M s => (⟨_,hc i⟩ : M q)
  have hginj : Function.Injective (fun i => (g i,x.2 i)) := by
    intro i j h
    have he : x.2 i = x.2 j := congrArg Prod.snd h
    have hk : (g i).val = (g j).val := congrArg (fun r : M q × U => r.1.val) h
    unfold g at hk
    dsimp only at hk
    rw [he] at hk
    have hd := Nat.add_right_cancel hk
    rcases lt_trichotomy i j with h|h|h
    · have := cnt_lt x.2 i (n := j.val) h
      rw [he] at this
      omega
    · exact h
    · have := cnt_lt x.2 j (n := i.val) h
      omega
  refine ⟨q,⟨f,hfinj⟩,⟨_,hginj⟩,hf,fun _ => rfl,?_,?_⟩
  · intro r a b hab
    change f (r,a) < f (r,b)
    by_contra! hn
    have ht : f (r,b) < f (r,a) := lt_of_le_of_ne hn
      (fun h => hab.ne (congrArg Prod.snd (hfinj h.symm)))
    have h1 := cnt_lt x.1 (f (r,b)) (n := (f (r,a)).val) ht
    rw [hf] at h1
    have h2 := hx b a (f (r,a)).val (f (r,a)).isLt.le
    have h3 : (a.val+1)*d ≤ b.val*d := Nat.mul_le_mul_right d hab
    rw [Nat.add_mul,one_mul] at h3
    have h4 : cnt x.1 b (f (r,b)).val = r.val+b.val*d := hcnt _
    have h5 : cnt x.1 a (f (r,a)).val = r.val+a.val*d := hcnt _
    dsimp only at h1
    omega
  · intro i j hij hlt
    by_contra! hn
    have ht : j < i := lt_of_le_of_ne hn (fun h => hlt.ne (congrArg x.2 h.symm))
    have h1 := cnt_lt x.2 j (n := i.val) ht
    have h2 := hy (x.2 j) (x.2 i) i.val i.isLt.le
    have h3 := Nat.mul_le_mul_right d (show 26-(x.2 j).val + 1 ≤ 26-(x.2 i).val by
      have : (x.2 j).val ≤ 26 := Nat.le_of_lt_succ (x.2 j).isLt
      change (x.2 i).val < (x.2 j).val at hlt
      omega)
    rw [Nat.add_mul,one_mul] at h3
    have h4 : (g i).val = (g j).val := congrArg Fin.val (show g i = g j from hij)
    unfold g at h4
    dsimp only at h4
    omega

end Joint63
end
end

section
namespace Joint63
open Finset

private lemma lead_pi {n : ℕ} {x y : M n → U}
    (h : ∀ i : M n, (∀ j < i, y j = x j) → x i ≤ y i) : toLex x ≤ toLex y := by
  apply le_of_not_gt
  rintro ⟨i,he,hlt⟩
  exact (h i he).not_gt hlt

open scoped Classical in
theorem lead_rank (K : Type) [Field K] {m s : ℕ} (h : ℝ)
    (hh : ∀ x : Y m s, Good x.1 h → Good x.2 h →
      ∃ f ∈ Submodule.span K (Set.range (pair K (m:=m) (s:=s))), f x ≠ 0 ∧
        ∀ y, f y ≠ 0 →
          (∀ i : M m, (∀ j < i, y.1 j = x.1 j) → x.1 i ≤ y.1 i) ∧
          (∀ i : M s, (∀ j < i, y.2 j = x.2 j) → x.2 i ≤ y.2 i)) :
    Fintype.card {y : Y m s // Good y.1 h ∧ Good y.2 h} ≤ D K m s := by
  let T := {y : Y m s // Good y.1 h ∧ Good y.2 h}
  let V := Submodule.span K (Set.range (pair K (m:=m) (s:=s)))
  let key := fun x : T => toLex (toLex x.1.1, toLex x.1.2)
  have hki : Function.Injective key := by
    intro x y he
    apply Subtype.ext
    simp only [key,toLex_inj,Prod.mk.injEq] at he
    exact Prod.ext he.1 he.2
  choose f hf hne hs using (fun x : T => hh x.1 x.2.1 x.2.2)
  have hkey (x y : T) (hn : f x y.val ≠ 0) : key x ≤ key y := by
    have hxy := hs x y.val hn
    exact Prod.Lex.toLex_le_toLex'.mpr ⟨lead_pi hxy.1,fun _ => lead_pi hxy.2⟩
  have hlin : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hci
    let S := univ.filter fun j : T => c j ≠ 0
    obtain ⟨k,hk,hmin⟩ := S.exists_min_image key ⟨i,mem_filter.mpr ⟨mem_univ _,hci⟩⟩
    have hcn := (mem_filter.mp hk).2
    let e : (Y m s → K) →ₗ[K] K := LinearMap.proj k.val
    have ht := congrArg e hc
    rw [map_sum,map_zero] at ht
    change (∑ j : T, c j * f j k.val) = 0 at ht
    rw [sum_eq_single_of_mem k (mem_univ _)] at ht
    · exact (mul_ne_zero hcn (hne k)) ht
    intro j _ hj
    by_cases h0 : c j = 0
    · rw [h0,zero_mul]
    have hlt := hmin j (mem_filter.mpr ⟨mem_univ _,h0⟩)
    have hz : f j k.val = 0 := by
      by_contra hn
      exact hj (hki (le_antisymm (hkey j k hn) hlt))
    rw [hz,mul_zero]
  have hl : LinearIndependent K (fun x : T => (⟨f x,hf x⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hlin
  exact hl.fintype_card_le_finrank

end Joint63
end

section
namespace Joint63
open scoped Classical
noncomputable section
namespace Alt
variable {m s q : ℕ}

def src (B : M s ↪ M q × U) (y : Y m s) : M q × U → U :=
  Function.extend B y.2 Prod.snd

theorem src_B (B : M s ↪ M q × U) (y : Y m s) (i : M s) :
    src B y (B i) = y.2 i := B.injective.extend_apply _ _ _

theorem src_other (B : M s ↪ M q × U) (y : Y m s) (i : M q × U)
    (hi : i ∉ Set.range B) : src B y i = i.2 :=
  Function.extend_apply' _ _ _ hi

def matching (x : Y m s) (D : M q × U ↪ M m) (B : M s ↪ M q × U) : Z m s :=
  ⟨B.trans D, Function.extend D Prod.snd x.1⟩

theorem pairing (K : Type) [Field K] (x y : Y m s) (D : M q × U ↪ M m)
    (B : M s ↪ M q × U) :
    pair K (matching x D B) y =
      if (∀ j, j ∉ Set.range D → y.1 j = x.1 j) ∧
        (∀ t, y.1 (D t) = src B y t) then 1 else 0 := by
  unfold pair
  change (if (∀ i, y.1 (D (B i)) = y.2 i) ∧
    (∀ j, j ∉ Set.range (fun i => D (B i)) → y.1 j = Function.extend D Prod.snd x.1 j)
    then (1:K) else 0) = _
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1,h2⟩
    constructor
    · intro j hj
      have hn : j ∉ Set.range (fun i => D (B i)) := by
        rintro ⟨i,rfl⟩
        exact hj ⟨_,rfl⟩
      rw [h2 j hn, Function.extend_apply' _ _ _ hj]
    · intro t
      by_cases ht : t ∈ Set.range B
      · obtain ⟨i,rfl⟩ := ht
        rw [src_B, h1]
      have hn : D t ∉ Set.range (fun i => D (B i)) := by
        rintro ⟨i,hi⟩
        exact ht ⟨i,D.injective hi⟩
      rw [h2 _ hn, D.injective.extend_apply, src_other _ _ _ ht]
  · rintro ⟨h1,h2⟩
    constructor
    · intro i
      rw [h2, src_B]
    · intro j hj
      by_cases hj' : j ∈ Set.range D
      · obtain ⟨t,rfl⟩ := hj'
        have ht : t ∉ Set.range B := by
          rintro ⟨i,rfl⟩
          exact hj ⟨i,rfl⟩
        rw [h2, D.injective.extend_apply, src_other _ _ _ ht]
      rw [h1 j hj', Function.extend_apply' _ _ _ hj']

def shift (A : M q × U ↪ M m) (σ : M q → Equiv.Perm U) : M q × U ↪ M m :=
  ((Equiv.refl (M q)).prodShear σ).toEmbedding.trans A

theorem shift_range (A : M q × U ↪ M m) (σ : M q → Equiv.Perm U) :
    Set.range (shift A σ) = Set.range A := by
  let e := (Equiv.refl (M q)).prodShear σ
  change Set.range (A ∘ e) = _
  exact e.surjective.range_comp A

variable (K : Type) [Field K] (x : Y m s) (A : M q × U ↪ M m) (B : M s ↪ M q × U)

def mat (y : Y m s) (r : M q) : Matrix U U K := Matrix.of fun i j =>
  if y.1 (A (r,i)) = src B y (r,j) then 1 else 0

def vec (x : Y m s) (A : M q × U ↪ M m) (B : M s ↪ M q × U) (y : Y m s) : K :=
  (if ∀ j, j ∉ Set.range A → y.1 j = x.1 j then (1:K) else 0) *
    ∏ r : M q, (mat K A B y r).det

private theorem indicator {α β : Type} [Fintype α] [Fintype β] (c : K)
    {P Q W : Prop} {T : α → β → Prop}
    [Decidable P] [Decidable (Q ∧ W)] [∀ r, DecidablePred (T r)]
    (hp : Q ↔ P) (hw : W ↔ ∀ r i, T r i) :
    (if P then (1:K) else 0) * (c * ∏ r, ∏ i, if T r i then 1 else 0) =
      c * (if Q ∧ W then 1 else 0) := by
  simp only [Finset.prod_boole, Finset.mem_univ, forall_const]
  by_cases h : Q ∧ W
  · rw [ite_eq_left h, ite_eq_left (hp.mp h.1), ite_eq_left (hw.mp h.2), one_mul]
  rw [ite_eq_right h]
  by_cases hP : P
  · have hn : ¬ ∀ r i, T r i := fun ht => h ⟨hp.mpr hP, hw.mpr ht⟩
    rw [ite_eq_right hn, mul_zero, mul_zero]
  rw [ite_eq_right hP, zero_mul, mul_zero]

theorem vec_span : vec K x A B ∈ Submodule.span K
    (Set.range (pair K (m:=m) (s:=s))) := by
  let sgn (σ : M q → Equiv.Perm U) : K := ∏ r, ((Equiv.Perm.sign (σ r) : ℤ) : K)
  have he : vec K x A B = ∑ σ : M q → Equiv.Perm U,
      sgn σ • pair K (matching x (shift A σ) B) := by
    funext y
    simp only [vec, Matrix.det_apply', Fintype.prod_sum, Finset.mul_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib, pairing]
    change _ * (sgn σ * (∏ r : M q, ∏ i : U,
      if y.1 (A (r,σ r i)) = src B y (r,i) then (1:K) else 0)) = _
    have hiff : (∀ t, y.1 (shift A σ t) = src B y t) ↔
        ∀ r i, y.1 (A (r,σ r i)) = src B y (r,i) :=
      ⟨fun h r i => h (r,i), fun h t => h t.1 t.2⟩
    apply indicator K (sgn σ) _ hiff
    rw [shift_range]
  rw [he]
  apply Submodule.sum_mem
  intro σ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem vec_self (ha : ∀ r, x.1 (A r) = r.2) (hb : ∀ i, x.2 i = (B i).2) :
    vec K x A B x = 1 := by
  have hsrc (t : M q × U) : src B x t = t.2 := by
    by_cases h : t ∈ Set.range B
    · obtain ⟨i,rfl⟩ := h
      rw [src_B, hb]
    exact src_other _ _ _ h
  have hm (r : M q) : mat K A B x r = 1 := by
    ext i j
    simp [mat, ha, hsrc, Matrix.one_apply]
  simp [vec, hm]

theorem vec_support (hb : ∀ i, x.2 i = (B i).2) (y : Y m s) (hy : vec K x A B y ≠ 0) :
    (∀ j, j ∉ Set.range A → y.1 j = x.1 j) ∧
    (∀ r : M q, Function.Injective (fun u : U => y.1 (A (r,u)))) ∧
    (∀ i, ∃ j, (B i).1 = (B j).1 ∧ y.2 i = x.2 j) ∧
    (∀ i j, (B i).1 = (B j).1 → y.2 i = y.2 j → i = j) := by
  unfold vec at hy
  obtain ⟨hout,hdet⟩ := mul_ne_zero_iff.mp hy
  have hne (r : M q) : (mat K A B y r).det ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hdet r (Finset.mem_univ r)
  have hinj (r : M q) : Function.Injective (fun u : U => src B y (r,u)) := by
    intro i j hij
    change src B y (r,i) = src B y (r,j) at hij
    by_contra h
    apply hne r
    rw [← Matrix.det_transpose]
    apply Matrix.det_zero_of_row_eq h
    funext l
    simp [mat, hij]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    exact hout (ite_eq_right h)
  · intro r i j hij
    change y.1 (A (r,i)) = y.1 (A (r,j)) at hij
    by_contra h
    apply hne r
    apply Matrix.det_zero_of_row_eq h
    funext l
    simp [mat,hij]
  · intro i
    have hm : ((B i).1, y.2 i) ∈ Set.range B := by
      by_contra h
      have e : (B i).2 = y.2 i := by
        apply hinj (B i).1
        change src B y (B i) = src B y ((B i).1, y.2 i)
        rw [src_B, src_other _ _ _ h]
      exact h ⟨i, Prod.ext rfl e⟩
    obtain ⟨j,hj⟩ := hm
    exact ⟨j,(congrArg Prod.fst hj).symm, (congrArg Prod.snd hj).symm.trans (hb j).symm⟩
  · intro i j hr he
    apply B.injective
    apply Prod.ext hr
    apply hinj (B i).1
    change src B y (B i) = src B y ((B i).1,(B j).2)
    rw [src_B, hr]
    exact he.trans (src_B _ _ _).symm

end Alt

theorem minor_vector (K : Type) [Field K] [CharZero K] {m s q : ℕ}
    (x : Y m s) (A : (M q × U) ↪ M m) (B : M s ↪ (M q × U))
    (ha : ∀ r, x.1 (A r) = r.2) (hb : ∀ i, x.2 i = (B i).2) :
    ∃ f ∈ Submodule.span K (Set.range (pair K (m:=m) (s:=s))), f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → (∀ j, j ∉ Set.range A → y.1 j = x.1 j) ∧
      (∀ r : M q, Function.Injective (fun u : U => y.1 (A (r,u)))) ∧
      (∀ i, ∃ j, (B i).1 = (B j).1 ∧ y.2 i = x.2 j) ∧
      (∀ i j, (B i).1 = (B j).1 → y.2 i = y.2 j → i = j) := by
  exact ⟨Alt.vec K x A B, Alt.vec_span K x A B, by rw [Alt.vec_self K x A B ha hb]; exact one_ne_zero,
    Alt.vec_support K x A B hb⟩

end
end Joint63
end

section
noncomputable section
namespace Joint63

open scoped Classical

private def step (a b : U) : ℝ := (if b = a then 1 else 0) - 1/27

private lemma step_mgf (a : U) (w : ℝ) (hw : |w| ≤ 1) :
    ∑ b : U, Real.exp (w * step a b) ≤ 27 * Real.exp (w^2) := by
  have he (b : U) : Real.exp (w * step a b) ≤ (w^2 + 1) + w * step a b := by
    have h₁ : |step a b| ≤ 1 := by
      unfold step
      split <;> rw [abs_le] <;> constructor <;> norm_num
    have h₂ : |w * step a b| ≤ |w| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h₁
    have h₃ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h₂.trans hw))).2
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs, sq_abs] at h₄
    linarith
  have hzero : ∑ b, step a b = 0 := by
    unfold step
    rw [Finset.sum_sub_distrib]
    norm_num [U]
  refine (Finset.sum_le_sum (fun b _ => he b)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)

private lemma cnt_step {n : ℕ} (x : M n → U) (a b : U) (i : ℕ) :
    (cnt (Fin.cons b x) a (i+1) : ℝ) - ((i+1 : ℕ) : ℝ)/27 =
      step a b + ((cnt x a i : ℝ) - (i : ℝ)/27) := by
  unfold cnt step
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.cons_zero, Fin.val_succ,
    Nat.succ_lt_succ_iff, Fin.cons_succ, Nat.cast_add, Nat.cast_one]
  ring

private def exceed {n : ℕ} (x : M n → U) (a : U) (w E : ℝ) :=
  ∃ i : ℕ, i ≤ n ∧ E < w * ((cnt x a i : ℝ) - (i : ℝ)/27)

private def risk {n : ℕ} (x : M n → U) (a : U) (w E : ℝ) : ℝ :=
  if exceed x a w E then 1 else 0

private lemma risk_cons {n : ℕ} (x : M n → U) (a b : U) (w E : ℝ) (hE : 0 ≤ E) :
    risk (Fin.cons b x) a w E ≤ risk x a w (E - w * step a b) := by
  have imp : exceed (Fin.cons b x) a w E → exceed x a w (E - w * step a b) := by
    rintro ⟨i,hi,he⟩
    cases i with
    | zero => simp [cnt] at he; exact (not_lt.mpr hE he).elim
    | succ i =>
      refine ⟨i, Nat.le_of_succ_le_succ hi, ?_⟩
      rw [cnt_step, mul_add] at he
      linarith
  unfold risk
  split
  · rw [ite_eq_left (imp ‹_›)]
  · split <;> norm_num

private lemma risk_sum (a : U) (w : ℝ) (hw : |w| ≤ 1) (n : ℕ) (E : ℝ) :
    (∑ x : M n → U, risk x a w E) ≤ (27:ℝ)^n * Real.exp ((n:ℝ) * w^2 - E) := by
  have trivial_bound (n : ℕ) (E : ℝ) (hE : ¬ 0 ≤ E) :
      (∑ x : M n → U, risk x a w E) ≤ (27:ℝ)^n * Real.exp ((n:ℝ) * w^2 - E) := by
    calc
      _ ≤ ∑ _ : M n → U, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        unfold risk
        split <;> norm_num
      _ = 27^n := by simp [M,U]
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (sub_nonneg.mpr ((not_le.mp hE).le.trans (by positivity))))
  induction n generalizing E with
  | zero =>
    by_cases hE : 0 ≤ E
    · have hz (x : M 0 → U) : risk x a w E = 0 := by
        simp [risk,exceed,cnt,not_lt.mpr hE]
      simp only [hz,Finset.sum_const_zero]
      positivity
    exact trivial_bound _ _ hE
  | succ n ih =>
    by_cases hE : 0 ≤ E
    · let e : U × (M n → U) ≃ (M (n+1) → U) := Fin.consEquiv (fun _ => U)
      rw [← e.sum_comp (fun x => risk x a w E), Fintype.sum_prod_type]
      calc
        _ ≤ ∑ b : U, (27:ℝ)^n * Real.exp ((n:ℝ)*w^2 - (E - w * step a b)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact (Finset.sum_le_sum (fun x _ => risk_cons x a b w E hE)).trans (ih _)
        _ = (27:ℝ)^n * Real.exp ((n:ℝ)*w^2 - E) * ∑ b : U, Real.exp (w * step a b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
        _ ≤ (27:ℝ)^n * Real.exp ((n:ℝ)*w^2 - E) * (27 * Real.exp (w^2)) :=
          mul_le_mul_of_nonneg_left (step_mgf a w hw) (by positivity)
        _ = _ := by
          rw [mul_mul_mul_comm, ← Real.exp_add, pow_succ]
          push_cast
          ring_nf
    exact trivial_bound _ _ hE

private def loss {n : ℕ} (h : ℝ) (x : M n → U) : ℝ :=
  if Good x h then 0 else 1

private lemma loss_le {n : ℕ} (x : M n → U) (h w : ℝ) (hw : 0 < w) :
    loss h x ≤ ∑ a : U, (risk x a w (w*h) + risk x a (-w) (w*h)) := by
  have nonneg (a : U) (v : ℝ) : 0 ≤ risk x a v (w*h) := by
    unfold risk
    split <;> norm_num
  have nn (a : U) (_ : a ∈ Finset.univ) :=
    (add_nonneg (nonneg a w) (nonneg a (-w)))
  unfold loss
  split
  · exact Finset.sum_nonneg nn
  · rename_i hbad
    unfold Good at hbad
    push Not at hbad
    obtain ⟨a,i,hi,he⟩ := hbad
    apply le_trans _ (Finset.single_le_sum nn (Finset.mem_univ a))
    rcases lt_abs.mp he with hpos | hneg
    · have hb : exceed x a w (w*h) := ⟨i,hi,mul_lt_mul_of_pos_left hpos hw⟩
      exact (show 1 ≤ risk x a w (w*h) from by simp [risk,hb]).trans
        (le_add_of_nonneg_right (nonneg a (-w)))
    · have hb : exceed x a (-w) (w*h) := by
        refine ⟨i,hi,?_⟩
        rw [neg_mul, ← mul_neg]
        exact mul_lt_mul_of_pos_left (by linarith) hw
      exact (show 1 ≤ risk x a (-w) (w*h) from by simp [risk,hb]).trans
        (le_add_of_nonneg_left (nonneg a w))

private lemma loss_sum (n : ℕ) (h w E : ℝ) (hw : 0 < w) (hu : w ≤ 1)
    (he : (n:ℝ)*w^2 - w*h ≤ E) :
    (∑ x : M n → U, loss h x) ≤ (27 : ℝ)^n * 54 * Real.exp E := by
  have h₁ : |w| ≤ 1 := by rwa [abs_of_pos hw]
  let z := (27:ℝ)^n * Real.exp E
  have hh (a : U) : (∑ x : M n → U, (risk x a w (w*h) + risk x a (-w) (w*h))) ≤ z+z := by
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · exact (risk_sum a w h₁ n _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
    · apply (risk_sum a (-w) (by rwa [abs_neg]) n _).trans
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
  apply (Finset.sum_le_sum (fun x _ => loss_le x h w hw)).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (fun a _ => hh a)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  unfold z
  push_cast
  exact le_of_eq (by ring)

private lemma both_loss (m s : ℕ) (h E : ℝ)
    (hm : (∑ x : M m → U, loss h x) ≤ (27 : ℝ)^m * 54 * Real.exp E)
    (hs : (∑ x : M s → U, loss h x) ≤ (27 : ℝ)^s * 54 * Real.exp E) :
    (27:ℝ)^(m+s) * (1 - 108 * Real.exp E) ≤
      (Fintype.card {y : Y m s // Good y.1 h ∧ Good y.2 h} : ℝ) := by
  have he : (∑ y : Y m s, (loss h y.1 + loss h y.2)) ≤
      (27:ℝ)^(m+s) * (108 * Real.exp E) := by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, M, U, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    rw [pow_add]
    have h₁ := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 27^s by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 27^m by positivity)
    exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))
  rw [Fintype.card_subtype, Finset.natCast_card_filter]
  have hz : (∑ _ : Y m s, (1:ℝ)) = 27^(m+s) := by
    simp [Y,M,U,pow_add]
  rw [mul_sub, mul_one]
  refine (sub_le_sub_left he _).trans ?_
  rw [← hz, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases h₁ : Good y.1 h <;> by_cases h₂ : Good y.2 h <;> norm_num [loss,h₁,h₂]

theorem conc (m s : ℕ) (hm : 1 ≤ m) (hs : s ≤ m) :
    (27 : ℝ)^(m+s) * (1 - 108 * Real.exp (-(((m-s : ℕ) : ℝ)^2) /
      (8*27^4*53^2*(m : ℝ)))) ≤
    (Fintype.card {y : Y m s // Good y.1 (((m-s : ℕ) : ℝ) / (2*27*53)) ∧
      Good y.2 (((m-s : ℕ) : ℝ) / (2*27*53))} : ℝ) := by
  by_cases hsm : s = m
  · subst s
    refine le_trans ?_ (Nat.cast_nonneg _)
    rw [Nat.sub_self, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), neg_zero,
      zero_div, Real.exp_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
  let d : ℝ := (m-s : ℕ)
  let h := d / (2*27*53)
  let w := h / (2*m)
  have hd : 0 < d := by unfold d; exact_mod_cast (by omega : 0 < m-s)
  have hdm : d ≤ m := by unfold d; exact_mod_cast Nat.sub_le m s
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hw : 0 < w := by unfold w h; positivity
  have hu : w ≤ 1 := by
    unfold w h
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*m)).mpr
    linarith
  have he : (m:ℝ)*w^2 - w*h ≤ -(d^2)/(8*27^4*53^2*m) := by
    unfold w h
    field_simp
    nlinarith [sq_nonneg d]
  apply both_loss
  · exact loss_sum _ _ _ _ hw hu he
  · exact loss_sum _ _ _ _ hw hu ((sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (s:ℝ) ≤ m) (sq_nonneg w)) (w*h)).trans he)

end Joint63
end
end

section
noncomputable section
namespace Joint63
variable {m s : ℕ}

theorem prefix_bound {n h : ℕ} {x : M n → U} (hx : Good x ((h:ℝ) / (2*27*53)))
    (a b : U) (i : ℕ) (hi : i ≤ n) : cnt x a i ≤ cnt x b i + h / 1431 := by
  have ha := (abs_le.mp (hx a i hi)).2
  have hb := (abs_le.mp (hx b i hi)).1
  have e : (1431 : ℝ) * cnt x a i ≤ 1431 * cnt x b i + h := by linarith only [ha,hb]
  have en : 1431 * cnt x a i ≤ 1431 * cnt x b i + h := by exact_mod_cast e
  omega

theorem margin {x : Y m s} (hs : s ≤ m)
    (hx : Good x.1 (((m-s : ℕ) : ℝ) / (2*27*53)))
    (hy : Good x.2 (((m-s : ℕ) : ℝ) / (2*27*53))) (a b : U) :
    cnt x.1 a m ≥ cnt x.2 b s + 52*((m-s)/1431) := by
  have ha := (abs_le.mp (hx a m le_rfl)).1
  have hb := (abs_le.mp (hy b s le_rfl)).2
  rw [Nat.cast_sub hs] at ha hb
  have e : (1431 : ℝ) * cnt x.2 b s + 52 * (m : ℝ) ≤
      1431 * cnt x.1 a m + 52 * s := by linarith only [ha,hb]
  have en : 1431 * cnt x.2 b s + 52 * m ≤ 1431 * cnt x.1 a m + 52 * s := by exact_mod_cast e
  omega

theorem exp_bound (K : Type) [Field K] [CharZero K] (m s : ℕ) (hm : 1 ≤ m) (hs : s ≤ m) :
    (27 : ℝ)^(m+s) * (1 - 108 * Real.exp (-(((m-s : ℕ) : ℝ)^2) /
      (8*27^4*53^2*(m : ℝ)))) ≤ (D K m s : ℝ) := by
  classical
  refine (conc m s hm hs).trans (Nat.cast_le.mpr (lead_rank K _ ?_))
  intro x hx hy
  obtain ⟨q,A,B,hA,hB,ha,hb⟩ := groups x (margin hs hx hy) (prefix_bound hx) (prefix_bound hy)
  obtain ⟨f,hf,hfx,hprop⟩ := minor_vector K x A B hA hB
  refine ⟨f,hf,hfx,?_⟩
  intro y hfy
  obtain ⟨he,hj,hp,hi⟩ := hprop y hfy
  constructor
  · intro i hlt
    by_cases h : i ∈ Set.range A
    · obtain ⟨⟨r,u⟩,rfl⟩ := h
      by_contra! hn
      let v := y.1 (A (r,u))
      have hv : v < u := hn.trans_eq (hA _)
      have h1 := hlt (A (r,v)) (ha r hv)
      have h2 : y.1 (A (r,v)) = y.1 (A (r,u)) := h1.trans (hA _)
      exact hv.ne (hj r h2)
    exact (he i h).symm.le
  · intro i hlt
    obtain ⟨j,hij,hyj⟩ := hp i
    by_contra! hn
    have hji : j < i := hb j i hij.symm (hyj ▸ hn)
    exact hji.ne (hi j i hij.symm ((hlt j hji).trans hyj.symm))

end Joint63
end
end

section
namespace Joint63
open scoped Classical
open Module Finset
noncomputable section

private lemma tri_diag {K H J Y Z : Type} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [Fintype J] [DecidableEq J] [Fintype Y] [Finite Z]
    (M : Matrix Z Y K) (f : H →ₗ[K] (J → Z → K))
    (h : ∀ j : J, ∀ y : Y, Pi.single j (M.col y) ∈ LinearMap.range f) :
    M.rank * Fintype.card J ≤ finrank K (LinearMap.range f) := by
  let V := Submodule.span K (Set.range M.col)
  have hs (j : J) : V ≤ (LinearMap.range f).comap (LinearMap.single K (fun _ : J => Z → K) j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact h j y
  let g : (J → V) →ₗ[K] (J → Z → K) := LinearMap.piMap (fun _ => V.subtype)
  have hr (x : J → V) : g x ∈ LinearMap.range f := by
    rw [← Finset.univ_sum_single (g x)]
    apply Submodule.sum_mem
    intro j _
    exact hs j (x j).2
  have hinj : Function.Injective (g.codRestrict _ hr) := by
    intro x y he
    have hxy : g x = g y := congrArg Subtype.val he
    exact funext fun j => Subtype.ext (congrFun hxy j)
  have hf := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hf
  rw [M.rank_eq_finrank_span_cols, mul_comm]
  simpa only [sum_const,card_univ,smul_eq_mul] using hf

private lemma tri_core {K H ι Y Z : Type} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [Fintype Y] [Finite Z] (M : Matrix Z Y K)
    (d t : ι → ℕ) (read : ∀ i, H →ₗ[K] (Fin (t i) → Z → K))
    (S : Finset ι) (V : Submodule K H)
    (h : ∀ i ∈ S, ∀ j : Fin (t i), ∀ y : Y, ∃ x ∈ V, read i x = Pi.single j (M.col y) ∧
      ∀ k, d k ≤ d i → k ≠ i → read k x = 0) :
    (∑ i ∈ S, M.rank * t i) ≤ finrank K V := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image d hne
    let f := (read i).domRestrict V
    have hdiag : M.rank * t i ≤ finrank K (LinearMap.range f) := by
      refine (show M.rank * t i = M.rank * Fintype.card (Fin (t i)) by simp).le.trans
        (tri_diag M f ?_)
      intro j y
      obtain ⟨x,hx,he,_⟩ := h i hi j y
      exact ⟨⟨x,hx⟩,he⟩
    let W := (LinearMap.ker f).map V.subtype
    have htail : (∑ k ∈ S.erase i, M.rank * t k) ≤ finrank K W := by
      apply ih _ (erase_ssubset hi) W
      intro k hk j y
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      obtain ⟨x,hx,he,hz⟩ := h k hk j y
      exact ⟨x,⟨⟨x,hx⟩,LinearMap.mem_ker.mpr (hz i (hmin k hk) hne.symm),rfl⟩,he,hz⟩
    rw [← add_sum_erase _ _ hi, ← f.finrank_range_add_finrank_ker]
    exact Nat.add_le_add hdiag (htail.trans (Submodule.finrank_map_le _ _))

theorem tri (K : Type) [Field K] [CharZero K] (m s : ℕ)
    (hpro : ∀ (σ : P m) (y : Y m s), ∃ v : X m s → K,
      (∀ i ∈ edges σ, ∀ x, v (swap σ i x) = - v x) ∧
      ∀ p : Z m s, (∑ x, v x * tr K p x) = pair K p y) :
    ∀ (t : ℕ → ℕ) (H : Type) [AddCommGroup H] [Module K H]
      [FiniteDimensional K H] (G A : P m → Type)
      [∀ σ, AddCommGroup (G σ)] [∀ σ, Module K (G σ)]
      [∀ σ, AddCommGroup (A σ)] [∀ σ, Module K (A σ)],
      let V := fun σ : P m => Fin (t (deg σ)) → X m s → K
      let O := fun σ : P m => Fin (t (deg σ)) → Z m s → K
      ∀ (tw : ∀ σ, H →ₗ[K] G σ) (δ : ∀ σ, G σ →ₗ[K] A σ)
        (act : ∀ σ, M m → Module.End K (A σ))
        (eval : ∀ σ, V σ →ₗ[K] G σ)
        (read : ∀ σ, H →ₗ[K] O σ)
        (probe : ∀ σ τ, G τ →ₗ[K] O σ),
        (∀ σ, LinearMap.ker (δ σ) = LinearMap.range (tw σ)) →
        (∀ σ, ∀ y : A σ, ((∀ i ∈ edges σ, act σ i y = -y) → y = 0)) →
        (∀ σ, ∀ i ∈ edges σ, ∀ v : V σ,
          act σ i (δ σ (eval σ v)) = δ σ (eval σ (fun j x => v j (swap σ i x)))) →
        (∀ σ τ x, read σ x = probe σ τ (tw τ x)) →
        (∀ σ τ, (deg σ ≤ deg τ → ∀ v j p,
          probe σ τ (eval τ v) j p =
            if h : σ = τ then ∑ x, v (Fin.cast (congrArg (fun w => t (deg w)) h) j) x *
              tr K p x else 0)) →
        (∑ σ : P m, D K m s * t (deg σ)) ≤ Module.finrank K H := by
  intro t H _ _ _ G A _ _ _ _ V O tw δ act eval read probe hker hzero hact hread hprobe
  let Q : Matrix (Z m s) (Y m s) K := Matrix.of (pair K)
  have hD : D K m s = Q.rank := Q.rank_eq_finrank_span_row.symm
  simp only [hD]
  refine (tri_core Q deg (fun σ => t (deg σ)) read univ ⊤ ?_).trans (Submodule.finrank_le _)
  intro σ _ j y
  obtain ⟨v,hv,hp⟩ := hpro σ y
  let u : V σ := Pi.single j v
  have hev : eval σ u ∈ LinearMap.range (tw σ) := by
    rw [← hker, LinearMap.mem_ker]
    apply hzero
    intro i hi
    have hu : (fun k x => u k (swap σ i x)) = -u := by
      funext k x
      change u k (swap σ i x) = -(u k x)
      by_cases hk : k = j
      · subst k
        simp [u,hv i hi]
      · simp [u,hk]
    rw [hact σ i hi u,hu,map_neg,map_neg]
  obtain ⟨x,hx⟩ := hev
  refine ⟨x,Submodule.mem_top,?_,?_⟩
  · rw [hread σ σ,hx]
    funext k p
    rw [hprobe σ σ le_rfl]
    by_cases hk : k = j
    · subst k
      simpa [u,Q,Matrix.col] using hp p
    · simp [u,hk]
  · intro τ hdeg hne
    rw [hread τ σ,hx]
    funext k p
    rw [hprobe τ σ hdeg, dite_eq_right hne]
    rfl

end
end Joint63
end

section
noncomputable section
namespace Joint63
open scoped Classical

lemma cycle_top (n : ℕ) : n.factorial ≤ (g (n+1)).coeff n := by
  induction n with
  | zero => simp [g,M]
  | succ n ih =>
    have h : g (n+1+1) = g (n+1) * (1 + Polynomial.C (n+1) * Polynomial.X) := by
      unfold g M
      rw [Fin.prod_univ_castSucc]
      simp
    rw [h, mul_add, mul_one, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, Nat.factorial_succ, mul_comm (n+1)]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_add_left _ _)

lemma cycle_coeff {m : ℕ} (hm : 1 ≤ m) (D : ℕ) (t : ℕ → ℕ) :
    (∑ σ : P m, D * t (deg σ)) = (∑ j ∈ Finset.range m, (g m).coeff j * D * t j) := by
  let c := fun σ : P m =>
    (Finset.univ.filter (fun i : M m => ∀ k : ℕ, i ≤ (σ ^ k) i)).card
  have hd (σ : P m) : deg σ = m - c σ := by
    let p := fun i : M m => ∀ k : ℕ, i ≤ (σ ^ k) i
    have h : (edges σ).card = (Finset.univ.filter (fun i => ¬ p i)).card := by
      apply Finset.card_bij (fun i _ => σ i)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · exact fun _ _ _ _ hij => σ.injective hij
      intro i hi
      refine ⟨σ.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,σ.apply_symm_apply i⟩
      change ¬p (σ (σ.symm i))
      rw [σ.apply_symm_apply]
      exact (Finset.mem_filter.mp hi).2
    have h' := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
    rw [Finset.card_univ, Fintype.card_fin] at h'
    unfold deg
    rw [h]
    change _ = m - (Finset.univ.filter p).card
    omega
  have hlt (σ : P m) : deg σ < m := by
    have hp : 0 < c σ := by
      refine Finset.card_pos.mpr ⟨⟨0,hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      intro k
      exact Nat.zero_le _
    rw [hd]
    omega
  have hgen : g m = ∑ σ : P m, (Polynomial.X : Polynomial ℕ) ^ deg σ := by
    have h := Conjectures.LanglandsBridges.CyclePathEnumerator (Polynomial ℕ) m 1 Polynomial.X
    change (∑ σ : P m, (1 : Polynomial ℕ) ^ c σ * Polynomial.X ^ (m - c σ)) = _ at h
    simpa only [hd,one_pow,one_mul, g, ← Polynomial.C_eq_natCast, Nat.cast_id] using h.symm
  simp only [hgen, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (hlt σ))]
  · simp
  intro j _ hj
  simp [hj]

theorem cycle (m s D : ℕ) (hm : 1 ≤ m)
    (hD : 27^(m+s) ≤ Nat.choose (s+728) s * D) (t : ℕ → ℕ) (r : ℕ)
    (hr : (∑ σ : P m, D * t (deg σ)) ≤ r) :
    (∑ σ : P m, D * t (deg σ)) = (∑ j ∈ Finset.range m, (g m).coeff j * D * t j) ∧
    (∑ j ∈ Finset.range m, (g m).coeff j * D * t j) ≤ r ∧
    (s = m → Nat.factorial (m-1) * 27^(2*m) * t (m-1) ≤ Nat.choose (m+728) m * r) := by
  have he := cycle_coeff hm D t
  rw [he] at hr
  refine ⟨he,hr,?_⟩
  intro hsm
  subst s
  have ht := cycle_top (m-1)
  rw [Nat.sub_add_cancel hm] at ht
  have ht' : (g m).coeff (m-1) * D * t (m-1) ≤ r :=
    le_trans (Finset.single_le_sum (f := fun j => (g m).coeff j * D * t j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show m - 1 < m by omega))) hr
  rw [two_mul]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hD)) ?_
  rw [mul_left_comm ((g m).coeff (m-1)) (Nat.choose _ _) D, mul_assoc (Nat.choose _ _)]
  exact Nat.mul_le_mul_left _ ht'
end Joint63
end
end

section
noncomputable section
namespace Joint63
variable {m s : ℕ}

theorem witness (K : Type) [Field K] (σ : P m) (y : Y m s) :
    ∃ v : X m s → K, (∀ i ∈ edges σ, ∀ x, v (swap σ i x) = -v x) ∧
      ∀ p : Z m s, (∑ x, v x * tr K p x) = pair K p y := by
  obtain ⟨x,c,hc,hx,hz⟩ := sparse K (local_pair K) σ y
  obtain ⟨v,hv,hf⟩ := alternator K σ x (edges σ)
  refine ⟨fun z => c⁻¹ * v z,?_,?_⟩
  · intro i hi z
    dsimp only
    rw [hv i hi,mul_neg]
  intro p
  have he := hf (tr K p) (fun S hs hn => hz S hs hn p)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [he,hx,inv_mul_cancel_left₀ hc]

theorem id_bound (K : Type) [Field K] [CharZero K] (m s : ℕ) (hs : s ≤ m) :
    27^(m+s) ≤ Nat.choose (s+728) s * D K m s := by
  have h : 27^(m+s) ≤ Nat.choose (s+27^2-1) s * D K m s :=
    Conjectures.LanglandsBridges.IdentitySlotRank K 27 m s (by decide) hs
  rwa [show s+27^2-1 = s+728 by omega] at h

theorem id_empty (K : Type) [Field K] [CharZero K] (m s : ℕ) (hs : s = 0) :
    D K m s = 27^m := by
  subst s
  apply le_antisymm
  · unfold D
    apply le_trans (Submodule.finrank_le _)
    simp [Y,M,U]
  · simpa using id_bound K m 0 (Nat.zero_le _)

end Joint63
end
end

theorem Conjectures.LanglandsBridges.JointPairTripleStalkLowerBound : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (m s : ℕ), 1 ≤ m → s ≤ m →
      let U := Fin 27
      let M := Fin m
      let S := Fin s
      let P := Equiv.Perm M
      let L := M × Bool
      let X := (L → U) × (S → U)
      let Y := (M → U) × (S → U)
      let Z := (S ↪ M) × (M → U)
      let C := fun i j k : U =>
        let u := min i (min j k)
        let v := max i (max j k)
        let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
        if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
          3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : K)
        else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
          3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0
      let pair := fun (p : Z) (y : Y) =>
        if (∀ i, y.1 (p.1 i) = y.2 i) ∧
          (∀ j, (j ∉ Set.range p.1 → y.1 j = p.2 j)) then (1 : K) else 0
      let D := Module.finrank K ↥(Submodule.span K (Set.range pair))
      let tr := fun (p : Z) (x : X) => ∑ y : Y,
        (if x.2 = y.2 then pair p y else 0) *
        ∏ i : M, C (x.1 (i,false)) (x.1 (i,true)) (y.1 i)
      let edges := fun σ : P => Finset.univ.filter (fun i : M =>
        ¬ ∀ k : ℕ, σ i ≤ (σ^k) (σ i))
      let deg := fun σ : P => (edges σ).card
      let swap := fun (σ : P) (i : M) (x : X) =>
        (x.1 ∘ Equiv.swap (i,true) (σ i,false), x.2)
      let g : Polynomial ℕ := ∏ i : M,
        (1 + Polynomial.C i.val * Polynomial.X)
      (27 : ℕ)^(m+s) ≤ Nat.choose (s+728) s * D ∧
      (27 : ℝ)^(m+s) *
        (1 - 108 * Real.exp (-(((m-s : ℕ) : ℝ)^2) / (8*27^4*53^2*(m : ℝ)))) ≤ (D : ℝ) ∧
      (s = 0 → D = 27^m) ∧
      ∀ (t : ℕ → ℕ) (H : Type) [AddCommGroup H] [Module K H]
        [FiniteDimensional K H] (G A : P → Type)
        [∀ σ, AddCommGroup (G σ)] [∀ σ, Module K (G σ)]
        [∀ σ, AddCommGroup (A σ)] [∀ σ, Module K (A σ)],
        let V := fun σ : P => Fin (t (deg σ)) → X → K
        let O := fun σ : P => Fin (t (deg σ)) → Z → K
        ∀ (tw : ∀ σ, H →ₗ[K] G σ) (δ : ∀ σ, G σ →ₗ[K] A σ)
          (act : ∀ σ, M → Module.End K (A σ))
          (eval : ∀ σ, V σ →ₗ[K] G σ)
          (read : ∀ σ, H →ₗ[K] O σ)
          (probe : ∀ σ τ, G τ →ₗ[K] O σ),
          (∀ σ, LinearMap.ker (δ σ) = LinearMap.range (tw σ)) →
          (∀ σ, ∀ y : A σ, ((∀ i ∈ edges σ, act σ i y = -y) → y = 0)) →
          (∀ σ, ∀ i ∈ edges σ, ∀ v : V σ,
            act σ i (δ σ (eval σ v)) = δ σ (eval σ (fun j x => v j (swap σ i x)))) →
          (∀ σ τ x, read σ x = probe σ τ (tw τ x)) →
          (∀ σ τ, (deg σ ≤ deg τ → ∀ v j p,
            probe σ τ (eval τ v) j p =
              if h : σ = τ then ∑ x, v (Fin.cast (congrArg (fun w => t (deg w)) h) j) x * tr p x else 0)) →
          (∑ σ : P, D * t (deg σ)) = (∑ j ∈ Finset.range m, g.coeff j * D * t j) ∧
          (∑ j ∈ Finset.range m, g.coeff j * D * t j) ≤ Module.finrank K H ∧
          (s = m → Nat.factorial (m-1) * 27^(2*m) * t (m-1) ≤
            Nat.choose (m+728) m * Module.finrank K H)) := by
  classical
  intro K _ _ _ m s hm hs U M S P L X Y Z C pair D tr edges deg swap g
  have hD := Joint63.id_bound K m s hs
  refine ⟨hD, Joint63.exp_bound K m s hm hs, Joint63.id_empty K m s, ?_⟩
  intro t H _ _ _ G A _ _ _ _ V O tw δ act eval read probe hker hzero hact hread hprobe
  exact Joint63.cycle m s D hm hD t (Module.finrank K H)
    (Joint63.tri K m s (Joint63.witness K) t H G A tw δ act eval read probe
      hker hzero hact hread hprobe)
