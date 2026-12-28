import Conjectures.Erdos.P1020.Layer2

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.ChordFirstIdentity
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def FirstIdentity (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  let c := label k r G H
  let U := slack k r G H
  let x := 1/(k:ℝ)
  moment r H c U x =
    (1-x) * moment r H c U r +
    (1-x*(1/(r:ℝ))) * mean (r-1) H * variance r c +
    x * mixed k r G H H c
theorem spare_count (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    ((n-(r-1)-r:ℕ):ℝ) = ((k:ℝ)-1)*r := by
  have cap : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  rw [Nat.succ_mul] at pop
  rw [show n-(r-1)-r = k*r-r by omega,Nat.cast_sub cap,Nat.cast_mul]
  ring
theorem inverse_rate (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    1/(k:ℝ) / rate n r = 1 - 1/(k:ℝ)*(1/(r:ℝ)) := by
  have cap : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by positivity
  have rp : (0:ℝ) < r := by positivity
  rw [rate,(off_size hk hr pop).1,Nat.cast_sub (show 1 ≤ k*r by omega),Nat.cast_mul,Nat.cast_one]
  field_simp
theorem label_zero (k r : ℕ) (G : Family n) (H : Row n → ℝ) :
    ∑ i, label k r G H i = 0 := price_sum _ _ _ _ _ _
theorem deleted_first (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) :
    let c := label k r G H
    let U := slack k r G H
    ((k:ℝ)-1)*r * deleted r H c U =
      deleted r H c U - moment r H c U 0 +
      mean (r-1) H * (variance r c / rate n r) + mixed k r G H H c := by
  let c := label k r G H
  have hz : ∑ i, c i = 0 := label_zero k r G H
  have id := contraction (k := k) (G := G) (H := H) hr (off_size hk hr pop).2.2 c H
  rw [spare_count hk hr pop,neg_lower r H c _ hz,show lin c univ = 0 from hz,
    mul_zero,zero_sub,mul_neg,sub_neg_eq_add] at id
  simp only [variance,sq]
  exact id
theorem first_identity (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    FirstIdentity k r G H := by
  have h := deleted_first hk hr pop G H
  have kp : (0:ℝ) < k := by positivity
  unfold FirstIdentity
  dsimp only at h ⊢
  rw [moment_affine _ _ _ _ (1/(k:ℝ)),moment_affine _ _ _ _ (r:ℝ),← inverse_rate hk hr pop]
  field_simp [show rate n r ≠ 0 from (rate_pos hr (off_size hk hr pop).2.1).ne'] at h ⊢
  linarith only [h]
theorem Pair.first_lower (p : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let c := label k r G H
    let U := slack k r G H
    let x := 1/(k:ℝ)
    (1-x*(1/(r:ℝ))) * mean (r-1) H * variance r c +
      x * mixed k r G H H c ≤ moment r H c U x := by
  have eq := first_identity (G := G) (H := H) hk hr pop
  have pos := p.ordered hr (off_size hk hr pop).2.1 (up_nonneg hk hr)
    (low_pos hk hr).le (low_pos (by omega : 2 ≤ k+1) hr).le
  have nn := p.moment_nonneg (U := slack k r G H) (by omega : 1 ≤ r) pos
    (fun X hx => (p.localizes hk hr pop ls X hx).1)
  have cap : 0 ≤ 1 - 1/(k:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (by exact_mod_cast (show 1 ≤ k by omega)) |>.trans (by norm_num))
  dsimp only [FirstIdentity] at eq
  dsimp only
  rw [eq,add_assoc]
  exact le_add_of_nonneg_left (mul_nonneg cap nn)
end Erdos1020.Slice
end
end

-- Erdos1020General.ShiftOrientation
section
namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n t : ℕ} {F : Family n} {a X W : Finset (Fin n)} {i j : Fin n}
lemma unchanged (ha : a ∈ F) (off : j ∉ a) : a ∈ 𝓒 {i} {j} F := by
  apply UV.mem_compression.mpr
  exact .inl ⟨ha,by rwa [UV.compress,ite_eq_right (fun h => off (singleton_subset_iff.mp h.2))]⟩
lemma retained (ha : a ∈ 𝓒 {i} {j} F) (off : i ∉ a) : a ∈ F := by
  by_contra no
  exact off (singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem ha no))
lemma was_moved (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F) :
    a ∉ 𝓒 {i} {j} F ∧ insert i (a.erase j) ∈ 𝓒 {i} {j} F := by
  rw [← slide hj hi] at out ⊢
  refine ⟨?_,UV.compress_mem_compression ha⟩
  intro h
  rcases UV.mem_compression.mp h with h | h
  · exact out h.2
  exact h.1 ha
lemma previous (ix : i ∉ X) (m : insert i X ∈ 𝓒 {i} {j} F) (out : insert i X ∉ F) :
    insert j X ∈ F := by
  obtain ⟨Y,hy,e⟩ := (UV.mem_compression.mp m).resolve_left (fun h => out h.1) |>.2
  have move : Disjoint ({i} : Finset (Fin n)) Y ∧ ({j} : Finset (Fin n)) ≤ Y := by
    by_contra no
    rw [UV.compress,ite_eq_right no] at e
    exact out (e ▸ hy)
  have no := disjoint_singleton_left.mp move.1
  have yes := singleton_subset_iff.mp move.2
  rw [slide yes no] at e
  have h := congrArg (fun S : Finset (Fin n) => S.erase i) e
  rw [erase_insert (fun e => no (mem_of_mem_erase e)),erase_insert ix] at h
  rwa [← h,insert_erase yes]
theorem orientation (hw : 2*t < W.card) (iw : i ∉ W)
    (all : ∀ X ⊆ W, X.card = t → insert i X ∈ 𝓒 {i} {j} F)
    (conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = t → Y.card = t →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False)
    (sa : a ⊆ W) (ca : a.card = t) (ha : insert i a ∉ F)
    (sx : X ⊆ W) (cx : X.card = t) : insert i X ∉ F := by
  intro hx
  apply ha
  refine kneser hw (P := fun Y => insert i Y ∈ F) ?_ sx sa cx ca hx
  intro U V su sv cu cv d hu
  by_contra out
  exact conflict U V su sv cu cv d hu (previous (fun m => iw (sv m)) (all V sv cv) out)
theorem disjoint_pair (ne : i ≠ j) (iw : i ∉ W) (jw : j ∉ W)
    {Y : Finset (Fin n)} (sx : X ⊆ W) (sy : Y ⊆ W) (d : Disjoint X Y) :
    Disjoint (insert i X) (insert j Y) :=
  disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim ne (fun e => iw (sy e)),
    disjoint_insert_right.mpr ⟨fun e => jw (sx e),d⟩⟩
end Erdos1020.Rigidity
end

-- Erdos1020General.ReverseStar
section
namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r : ℕ} {F : Family n} {a : Finset (Fin n)} {i j : Fin n}
theorem reverse_star (hk : 2 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) (room : 2*(r-1) < n-k)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching k)
    (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F)
    (g : IsStar k r (𝓒 {i} {j} F)) : IsStar k r F := by
  refine Covered.full ?_ u (g.card.ge.trans (UV.card_compression _ _ _).le)
  obtain ⟨C,c,all⟩ := g
  obtain ⟨gone,now⟩ := was_moved ha hj hi out
  have off : Disjoint a C := by_contra fun h => gone ((all _).mpr ⟨u _ ha,h⟩)
  have ic : i ∈ C := by
    by_contra no
    exact ((all _).mp now).2
      (disjoint_insert_left.mpr ⟨no,off.mono_left (erase_subset _ _)⟩)
  have jc := disjoint_left.mp off hj
  let S := C.erase i
  have cs : S.card = k-2 := by unfold S; rw [card_erase_of_mem ic,c]; omega
  have js : j ∉ S := fun h => jc (mem_of_mem_erase h)
  let W := (insert j C)ᶜ
  have cw : 2*(r-1) < W.card := by
    unfold W
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem jc,c]
    omega
  have iw : i ∉ W := fun m => mem_compl.mp m (mem_insert_of_mem ic)
  have jw : j ∉ W := fun m => mem_compl.mp m (mem_insert_self _ _)
  have sa : a.erase j ⊆ W := subset_compl_iff_disjoint_left.mpr
    (disjoint_insert_left.mpr ⟨notMem_erase _ _,off.symm.mono_right (erase_subset _ _)⟩)
  have each (X : Finset (Fin n)) (sx : X ⊆ W) (cx : X.card = r-1) :
      insert i X ∈ 𝓒 {i} {j} F := by
    apply (all _).mpr
    exact ⟨by rw [card_insert_of_notMem (fun m => iw (sx m)),cx]; omega,
      fun h => disjoint_left.mp h (mem_insert_self _ _) ic⟩
  have conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = r-1 → Y.card = r-1 →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False := by
    intro X Y sx sy _ _ d mx my
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    have dis := disjoint_pair ne iw jw sx sy d
    let U := (insert i X ∪ insert j Y)ᶜ
    have dx := (disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sx)).2
    have dy := (disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sy)).2
    have su : S ⊆ U := subset_compl_iff_disjoint_left.mpr (disjoint_union_left.mpr
      ⟨disjoint_insert_left.mpr ⟨notMem_erase _ _,dx.symm.mono_right (erase_subset _ _)⟩,
       disjoint_insert_left.mpr ⟨js,dy.symm.mono_right (erase_subset _ _)⟩⟩)
    have cap : S.card*r ≤ U.card := by
      unfold U
      rw [cs,Nat.sub_mul,card_compl,Fintype.card_fin,card_union_of_disjoint dis,u _ mx,u _ my]
      omega
    apply free
    rw [show k = S.card+1+1 by omega]
    apply matching_insert mx ⟨i,mem_insert_self _ _⟩
    apply matching_insert (mem_filter.mpr ⟨my,dis.symm⟩) ⟨j,mem_insert_self _ _⟩
    apply pack hr su cap
    intro z sz cz hit
    obtain ⟨p,q⟩ := disjoint_union_left.mp (subset_compl_iff_disjoint_left.mp sz)
    have m := (all z).mpr ⟨cz,fun h => hit (h.mono_right (erase_subset _ _))⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨retained m (disjoint_left.mp p (mem_insert_self _ _)),
      p.symm⟩,q.symm⟩
  refine ⟨insert j S,by rw [card_insert_of_notMem js,cs]; omega,?_⟩
  intro b hb miss
  obtain ⟨jb,ds⟩ := disjoint_insert_right.mp miss
  have ib : i ∈ b := by
    by_contra no
    have hit := ((all b).mp (unchanged (i := i) hb jb)).2
    exact hit (by simpa [S,insert_erase ic] using
      (disjoint_insert_right.mpr ⟨no,ds⟩ : Disjoint b (insert i S)))
  have sb : b.erase i ⊆ W := by
    apply subset_compl_iff_disjoint_left.mpr
    refine disjoint_insert_left.mpr ⟨fun h => jb (mem_of_mem_erase h),?_⟩
    apply disjoint_left.mpr
    intro x hx he
    exact disjoint_left.mp ds (mem_of_mem_erase he) (mem_erase.mpr ⟨(mem_erase.mp he).1,hx⟩)
  exact orientation cw iw each conflict sa (by rw [card_erase_of_mem hj,u _ ha]) out
    sb (by rw [card_erase_of_mem ib,u _ hb]) (by rwa [insert_erase ib])
end Erdos1020.Rigidity
end

-- Erdos1020General.ReverseClique
section
namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r q : ℕ} {F : Family n} {a : Finset (Fin n)} {i j : Fin n}
theorem Clique.card (h : Clique q r F) : F.card = q.choose r := by
  obtain ⟨S,sz,g⟩ := h
  have eq : F = S.powersetCard r := by ext a; rw [g,mem_powersetCard]
  rw [eq,card_powersetCard,sz]
theorem reverse_clique (hk : 3 ≤ k) (hr : 1 ≤ r)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching k)
    (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F)
    (g : Clique (k*r-1) r (𝓒 {i} {j} F)) : Clique (k*r-1) r F := by
  have total : F.card = (k*r-1).choose r := by rw [← UV.card_compression {i} {j} F,g.card]
  obtain ⟨C,c,all⟩ := g
  obtain ⟨gone,now⟩ := was_moved ha hj hi out
  obtain ⟨ic,ac⟩ := insert_subset_iff.mp ((all _).mp now).1
  have jc : j ∉ C := fun h => gone ((all _).mpr ⟨by
    simpa [insert_erase hj] using insert_subset h ac,u _ ha⟩)
  let W := C.erase i
  have iw : i ∉ W := notMem_erase _ _
  have jw : j ∉ W := fun m => jc (mem_of_mem_erase m)
  have cw : W.card = k*r-2 := by unfold W; rw [card_erase_of_mem ic,c]; omega
  have bound : 3*r ≤ k*r := Nat.mul_le_mul_right _ hk
  have room : 2*(r-1) < W.card := by omega
  have sa : a.erase j ⊆ W :=
    fun _ m => mem_erase.mpr ⟨fun h => hi (h ▸ mem_of_mem_erase m),ac m⟩
  have each (X : Finset (Fin n)) (sx : X ⊆ W) (cx : X.card = r-1) :
      insert i X ∈ 𝓒 {i} {j} F :=
    (all _).mpr ⟨insert_subset ic (sx.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun m => iw (sx m)),cx]; omega⟩
  have conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = r-1 → Y.card = r-1 →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False := by
    intro X Y sx sy cx cy d mx my
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    have dis := disjoint_pair ne iw jw sx sy d
    let U := W \ (X ∪ Y)
    have cap : U.card = (k-2)*r := by
      unfold U
      rw [card_sdiff_of_subset (union_subset sx sy),card_union_of_disjoint d,cx,cy,cw,Nat.sub_mul]
      omega
    obtain ⟨S,su,cs⟩ := exists_subset_card_eq
      (show k-2 ≤ U.card by rw [cap]; simpa using Nat.mul_le_mul_left (k-2) hr)
    apply free
    rw [show k = S.card+1+1 by omega]
    apply matching_insert mx ⟨i,mem_insert_self _ _⟩
    apply matching_insert (mem_filter.mpr ⟨my,dis.symm⟩) ⟨j,mem_insert_self _ _⟩
    apply pack hr su (by rw [cs,cap])
    intro z sz cz _
    obtain ⟨zw,off⟩ := subset_sdiff.mp sz
    obtain ⟨dx,dy⟩ := disjoint_union_right.mp off
    have iz : i ∉ z := fun h => iw (zw h)
    have jz : j ∉ z := fun h => jw (zw h)
    have m := (all z).mpr ⟨zw.trans (erase_subset _ _),cz⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨retained m iz,disjoint_insert_right.mpr ⟨iz,dx⟩⟩,
      disjoint_insert_right.mpr ⟨jz,dy⟩⟩
  have count : (insert j W).card = k*r-1 := by rw [card_insert_of_notMem jw,cw]; omega
  have sub : F ⊆ (insert j W).powersetCard r := by
    intro b hb
    refine mem_powersetCard.mpr ⟨?_,u _ hb⟩
    by_cases h : j ∈ b
    · by_cases ib : i ∈ b
      · have m : b ∈ 𝓒 {i} {j} F := UV.mem_compression.mpr (.inl
          ⟨hb,by rwa [UV.compress,ite_eq_right (fun p => disjoint_singleton_left.mp p.1 ib)]⟩)
        exact (jc (((all b).mp m).1 h)).elim
      have m := UV.compress_mem_compression (u := {i}) (v := {j}) hb
      rw [slide h ib] at m
      have tail := (insert_subset_iff.mp ((all _).mp m).1).2
      have sub : b.erase j ⊆ W :=
        fun _ v => mem_erase.mpr ⟨fun e => ib (e ▸ mem_of_mem_erase v),tail v⟩
      simpa [insert_erase h] using insert_subset_insert j sub
    have bc := ((all b).mp (unchanged hb h)).1
    have ib : i ∉ b := by
      intro m
      have sb : b.erase i ⊆ W := fun _ v => mem_erase.mpr
        ⟨(mem_erase.mp v).1,bc (mem_of_mem_erase v)⟩
      exact orientation room iw each conflict sa (by rw [card_erase_of_mem hj,u _ ha]) out
        sb (by rw [card_erase_of_mem m,u _ hb]) (by rwa [insert_erase m])
    exact fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ib (e ▸ hx),bc hx⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [card_powersetCard,count,total])
  exact ⟨insert j W,count,fun X => by rw [eq,mem_powersetCard]⟩
end Erdos1020.Rigidity
end

-- Erdos1020General.ShiftRigidity
section
namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r : ℕ} {F : Family n} {i j : Fin n}
lemma unchanged_family (h : ¬ ∃ a ∈ F, j ∈ a ∧ i ∉ a ∧ insert i (a.erase j) ∉ F) :
    F = 𝓒 {i} {j} F := by
  apply eq_of_subset_of_card_le _ (UV.card_compression _ _ _).le
  intro X hx
  refine UV.mem_compression.mpr (.inl ⟨hx,?_⟩)
  by_cases test : Disjoint ({i} : Finset (Fin n)) X ∧ ({j} : Finset (Fin n)) ≤ X
  · have xi := disjoint_singleton_left.mp test.1
    have xj := singleton_subset_iff.mp test.2
    rw [slide xj xi]
    exact by_contra (fun no => h ⟨X,hx,xj,xi,no⟩)
  rwa [UV.compress,ite_eq_right test]
theorem reverse (hk : 3 ≤ k) (hr : 2 ≤ r) (pop : k*r ≤ n) : Reverse n k r := by
  intro F u free i j _ g
  by_cases eff : ∃ a ∈ F, j ∈ a ∧ i ∉ a ∧ insert i (a.erase j) ∉ F
  · obtain ⟨a,ha,hj,hi,out⟩ := eff
    rcases g with clique | full
    · exact .inl (reverse_clique hk (by omega) u free ha hj hi out clique)
    have room : 2*(r-1) < n-k := by
      have h := Nat.mul_le_mul_right (r-1) hk
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at h
      omega
    exact .inr (reverse_star (by omega) (by omega) pop room u free ha hj hi out full)
  rwa [unchanged_family eff]
theorem from_shifted (back : Reverse n k r)
    (test : ∀ F : Family n, IsLeftShifted F → (∀ X ∈ F, X.card = r) →
      ¬ F.HasHypergraphMatching k → F.card = emcBound n r k → Model k r F) :
    Statement n k r := by
  intro F u free eq
  by_contra bad
  let P (G : Family n) := (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching k ∧ ¬ Model k r G
  have stable : ∀ W, P W → ∀ i j : Fin n, i < j → ∀ a ∈ W, j ∈ a → i ∉ a →
      insert i (a.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    rintro W ⟨v,safe,fail⟩ i j lt _ _ _ _ _
    have sized : (W : Set (Finset (Fin n))).Sized r := fun _ h => v _ h
    exact ⟨fun _ h => sized.uvCompression (by simp) h,compress_free i j safe,
      fun g => fail (back W v safe i j lt g)⟩
  obtain ⟨G,sz,v,safe,sh,_,_,fail⟩ := shift_free_with P stable F u free ⟨u,free,bad⟩
  exact fail (test G sh v safe (sz.trans eq))
end Erdos1020.Rigidity
end

-- Erdos1020General.EqualitySections
section
namespace Erdos1020.Rigidity
open Finset Twin
variable {n q k r d c p : ℕ} {F : Family (n+1)}
lemma equal_layers (kn : k-1 ≤ n)
    (a : (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n (k-1) (d+2))
    (b : (c+p) * (part F true).card ≤ p * star n (k-1) (d+1))
    (eq : (c+p)*F.card = c*q.choose (d+2) + p*star (n+1) (k-1) (d+2)) :
    (c+p)*(part F false).card = c*q.choose (d+2) + p*star n (k-1) (d+2) ∧
    (c+p)*(part F true).card = p*star n (k-1) (d+1) := by
  rw [split_card F,Nat.mul_add,pascal kn,Nat.mul_add p,← Nat.add_assoc,show d+1+1 = d+2 by rfl] at eq
  omega
lemma to_sections (X : Finset (Fin (n+1))) : ∃ t Y, liftEdge t Y = X := by
  let Y := (univ : Finset (Fin n)).filter fun i => i.castSucc ∈ X
  refine ⟨decide (Fin.last n ∈ X),Y,?_⟩
  ext i
  induction i using Fin.lastCases with
  | last => by_cases h : Fin.last n ∈ X <;> simp [liftEdge,h]
  | cast i => rw [old]; simp [Y]
theorem extend_clique (u : ∀ X ∈ F, X.card = r)
    (del : Clique q r (part F false)) (empty : (part F true).card = 0) : Clique q r F := by
  have num : F.card = q.choose r := by rw [split_card,empty,del.card,add_zero]
  obtain ⟨S,sz,all⟩ := del
  let B := S.map Fin.castSuccEmb
  have cb : B.card = q := by unfold B; rw [card_map,sz]
  have sub : F ⊆ B.powersetCard r := by
    intro X hx
    refine mem_powersetCard.mpr ⟨?_,u _ hx⟩
    obtain ⟨(_|_),Y,rfl⟩ := to_sections X
    · exact map_subset_map.mpr ((all _).mp (mem_part.mpr hx)).1
    have m := mem_part.mpr hx
    rw [card_eq_zero.mp empty] at m
    exact (notMem_empty Y m).elim
  have e := eq_of_subset_of_card_le sub (by rw [card_powersetCard,cb,num])
  exact ⟨B,cb,fun X => by rw [e,mem_powersetCard]⟩
theorem deletion_cover (room : r+1 ≤ n-(k-1)) (sh : IsLeftShifted F)
    (u : ∀ X ∈ F, X.card = r+1) (del : IsStar k (r+1) (part F false)) :
    Covered k F := by
  obtain ⟨C,c,all⟩ := del
  refine ⟨C.map Fin.castSuccEmb,by rw [card_map,c],?_⟩
  intro X hx off
  obtain ⟨t,Y,rfl⟩ := to_sections X
  have dis : Disjoint Y C := by
    apply disjoint_left.mpr
    intro i hi ic
    exact disjoint_left.mp off (old.mpr hi) (mem_map.mpr ⟨i,ic,rfl⟩)
  cases t with
  | false => exact ((all _).mp (mem_part.mpr hx)).2 dis
  | true =>
    have hy := mem_part.mpr hx
    have lt : (Y ∪ C).card < (univ : Finset (Fin n)).card := by
      rw [card_union_of_disjoint dis,c,link_uniform u _ hy,card_univ,Fintype.card_fin]
      omega
    obtain ⟨z,_,no⟩ := exists_mem_notMem_of_card_lt_card lt
    rw [mem_union,not_or] at no
    exact ((all _).mp (completes sh _ hy z no.1)).2 (disjoint_insert_left.mpr ⟨no.2,dis⟩)
theorem at_clique (pos : 0 < c+p) (u : ∀ X ∈ F, X.card = r+1)
    (zero : p = 0) (del : Clique q (r+1) (part F false))
    (link : (c+p)*(part F true).card = p*star n (k-1) r) :
    p = 0 ∧ Clique q (r+1) F := by
  refine ⟨zero,extend_clique u del ?_⟩
  rw [show p*star n (k-1) r = 0 by rw [zero,zero_mul]] at link
  exact (Nat.mul_eq_zero.mp link).resolve_left pos.ne'
theorem at_star (room : r+1 ≤ n-(k-1)) (pos : 0 < c+p) (sh : IsLeftShifted F)
    (u : ∀ X ∈ F, X.card = r+1) (zero : c = 0) (del : IsStar k (r+1) (part F false))
    (eq : (c+p)*F.card = c*q.choose (r+1) + p*star (n+1) (k-1) (r+1)) :
    c = 0 ∧ IsStar k (r+1) F := by
  refine ⟨zero,(deletion_cover room sh u del).full u ?_⟩
  subst c
  simp only [zero_add,zero_mul] at eq pos
  exact Nat.le_of_mul_le_mul_left eq.ge pos
end Erdos1020.Rigidity
end

-- Erdos1020General.EqualityTower
section
namespace Erdos1020.Rigidity
open Finset Twin
variable {n k d q c p : ℕ} {F : Family (n+1)}
private lemma first_exact (pos : 0 < c+p)
    (a : (c+p)*(part F false).card = c*n.choose (d+2) + p*star n (k-1) (d+2))
    (b : (c+p)*(part F true).card = p*star n (k-1) (d+1)) :
    (part F false).card * star n (k-1) (d+1) +
      (part F true).card * (n-(k-1)).choose (d+2) =
      n.choose (d+2) * star n (k-1) (d+1) := by
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (c+p) (part F true).card,a,b]
  linarith only [congrArg (fun x => p*star n (k-1) (d+1)*x) (star_split n (k-1) (d+2))]
private lemma endpoint {G : Family n}
    (size : d+2 ≤ n-(k-1))
    (a : (c+p)*G.card = c*n.choose (d+2) + p*star n (k-1) (d+2))
    (models : G = layer n (d+2) ∨ IsStar k (d+2) G) :
    (p = 0 ∧ Clique n (d+2) G) ∨ (c = 0 ∧ IsStar k (d+2) G) := by
  have pos := Nat.choose_pos size
  have split := star_split n (k-1) (d+2)
  rcases models with rfl | h
  · rw [layer_size] at a
    have eq : p*(n-(k-1)).choose (d+2) = 0 := by
      linarith only [a,congrArg (fun z => p*z) split]
    refine .inl ⟨(Nat.mul_eq_zero.mp eq).resolve_right pos.ne',univ,by simp,?_⟩
    simp
  rw [h.card,starSize] at a
  have eq : c*(n-(k-1)).choose (d+2) = 0 := by
    linarith only [a,congrArg (fun z => c*z) split]
  exact .inr ⟨(Nat.mul_eq_zero.mp eq).resolve_right pos.ne',h⟩
private lemma extend (size : d+2 ≤ n-(k-1)) (pos : 0 < c+p)
    (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (link : (c+p)*(part F true).card = p*star n (k-1) (d+1))
    (eq : (c+p)*F.card = c*q.choose (d+2) + p*star (n+1) (k-1) (d+2))
    (prev : (p = 0 ∧ Clique q (d+2) (part F false)) ∨
      (c = 0 ∧ IsStar k (d+2) (part F false))) :
    (p = 0 ∧ Clique q (d+2) F) ∨ (c = 0 ∧ IsStar k (d+2) F) := by
  rcases prev with ⟨zero,h⟩ | ⟨zero,h⟩
  · exact .inl (at_clique pos u zero h link)
  exact .inr (at_star size pos sh u zero h eq)
theorem tower_exact (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (size : d+2 ≤ q-(k-1))
    (ls : LSStatement k (d+2)) (tight : TightChord k (d+2) q) (hn : q ≤ n)
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) : Tower n k d q F := by
  induction n, hn using Nat.le_induction with
  | base =>
    have inc := first_link (by omega) sh u free
    have line : (part F false).card * star q (k-1) (d+1) +
        (part F true).card * (q-(k-1)).choose (d+2) ≤
        q.choose (d+2) * star q (k-1) (d+1) := by
      subst q
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inc)) _)
        (ls _ (part_shifted sh false) (delete_uniform u))
    obtain ⟨c,p,pos,a,b⟩ := start size (by omega) (delete_uniform u) (link_uniform u)
      (completes sh) line
    refine ⟨c,p,pos,a,b,?_⟩
    intro same
    obtain ⟨ta,tb⟩ := equal_layers (by omega) a b same
    have models := tight _ _ (part_shifted sh false) (delete_uniform u) (part_shifted sh true)
      inc (first_exact pos ta tb)
    exact extend size pos sh u tb same (endpoint size ta models)
  | succ n hn ih =>
    obtain ⟨c,p,pos,a,b,prev⟩ := ih _ (part_shifted sh false) (delete_uniform u) (delete_free free)
    have sub := (Nat.mul_le_mul_left (c+p) (card_le_card (next_link sh))).trans b
    have more := link_chord (show d+1 ≤ n-(k-1) by omega) (by omega) pos
      (delete_uniform (link_uniform u)) (link_uniform (link_uniform u))
      (completes (part_shifted sh true)) sub
    have upper := combine (by omega) a b
    have lower : (c+p)*(part F true).card ≤ p*star (n+1) (k-1) (d+1) := by
      rw [split_card (part F true),Nat.mul_add,pascal (by omega),Nat.mul_add p]
      exact Nat.add_le_add sub more
    refine ⟨c,p,pos,upper,lower,?_⟩
    intro same
    obtain ⟨ta,tb⟩ := equal_layers (by omega) upper lower same
    exact extend (by omega) pos sh u tb same (prev ta)
end Erdos1020.Rigidity
end

-- Erdos1020General.ChordStep
section
namespace Erdos1020
open Finset Twin
def ThreeExclusion : Prop :=
  ∀ r : ℕ, 3 ≤ r → IsEmpty (ChordCut 3 r (3*r-1))
namespace ChordExclusion
theorem inputs (step : ChordExclusion) (base : ThreeExclusion) : ChordInputs := by
  have three (d : ℕ) (hd : 2 ≤ d) : LSStatement 3 d := by
    rcases hd.eq_or_lt with rfl | lt
    · exact ls_graph 3 (by decide)
    exact ChordCut.iff_empty.mpr (base d lt)
  have four (d : ℕ) (hd : 2 ≤ d) : LSStatement 4 d := by
    induction d, hd using Nat.le_induction with
    | base => exact ls_graph 4 (by decide)
    | succ r h ih =>
      apply ChordCut.iff_empty.mpr
      exact step 4 (r+1) le_rfl (by omega) (three _ (by omega)) ih (three _ h)
  refine ⟨fun d h => three d (by omega), fun d h => four d (by omega), ?_⟩
  intro k r hk hr a b c
  exact ChordCut.iff_empty.mpr (step k r (by omega) hr a b c)
theorem chord (step : ChordExclusion) (base : ThreeExclusion) (k r : ℕ)
    (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r :=
  (step.inputs base).chord k r hk hr
theorem matching (step : ChordExclusion) (base : ThreeExclusion) (r k : ℕ)
    (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  (step.inputs base).matching r k hr hk
theorem sizes (step : ChordExclusion) (base : ThreeExclusion) (n r k : ℕ)
    (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (step.inputs base).all_sizes n r k hr hk
end ChordExclusion
theorem chord_equivalence : ThreeExclusion ∧ ChordExclusion ↔
    ∀ k r : ℕ, 2 ≤ k → 2 ≤ r → LSStatement k r := by
  constructor
  · exact fun h => h.2.chord h.1
  intro h
  constructor
  · exact fun r hr => ChordCut.iff_empty.mp (h 3 r (by decide) (by omega))
  intro k r hk hr _ _ _
  exact ChordCut.iff_empty.mp (h k r (by omega) (by omega))
end Erdos1020
end

-- Erdos1020General.EqualityTransfer
section
namespace Erdos1020.Rigidity
open Finset Twin
variable {n k r d : ℕ}
theorem shifted (hk : 2 ≤ k) (hn : k*(d+2) ≤ n+1)
    (ls : LSStatement k (d+2)) (tight : TightChord k (d+2) (k*(d+2)-1))
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) (same : F.card = emcBound (n+1) (d+2) k) :
    Model k (d+2) F := by
  let q := k*(d+2)-1
  have room : d+2 ≤ q-(k-1) := ChordCut.room hk (by omega) rfl
  have hq : q ≤ n := by unfold q; omega
  obtain ⟨c,p,_,a,b,e⟩ := tower_exact hk rfl room ls tight hq F sh u free
  have lo : q.choose (d+2) ≤ F.card ∧ star (n+1) (k-1) (d+2) ≤ F.card := by
    rw [same,emcBound,Nat.mul_comm (d+2) k,show n+1-k+1 = n+1-(k-1) by omega]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have eq := le_antisymm (combine (by omega) a b)
    (by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left c lo.1) (Nat.mul_le_mul_left p lo.2))
  exact (e eq).imp And.right And.right
theorem transfer (hk : 3 ≤ k) (hr : 2 ≤ r) (pop : k*r ≤ n)
    (ls : LSStatement k r) (tight : TightChord k r (k*r-1)) : Statement n k r := by
  apply from_shifted (reverse hk hr pop)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2] at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 from (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) pop).ne')
  exact shifted (by omega) pop ls tight
theorem singletons (F : Family n) (u : ∀ X ∈ F, X.card = 1) (eq : F.card = k-1) :
    Clique (k-1) 1 F := by
  let S := F.biUnion id
  have e (i : Fin n) : i ∈ S ↔ ({i} : Finset (Fin n)) ∈ F := by
    constructor
    · intro h
      obtain ⟨X,hx,xi⟩ := mem_biUnion.mp h
      obtain ⟨j,rfl⟩ := card_eq_one.mp (u X hx)
      have := mem_singleton.mp xi
      exact this.symm ▸ hx
    exact fun h => mem_biUnion.mpr ⟨_,h,mem_singleton_self _⟩
  have name : F = S.powersetCard 1 := by
    ext X
    rw [mem_powersetCard]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := card_eq_one.mp (u X h)
      exact ⟨singleton_subset_iff.mpr ((e i).mpr h),card_singleton _⟩
    rintro ⟨sub,sz⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    exact (e i).mp (singleton_subset_iff.mp sub)
  rw [name,card_powersetCard,Nat.choose_one_right] at eq
  exact ⟨S,eq,fun X => by rw [name,mem_powersetCard]⟩
theorem rank_one (hk : 1 ≤ k) (hn : k ≤ n) : Statement n k 1 := by
  intro F u _ eq
  rw [emcBound,Nat.one_mul,Nat.choose_one_right,Nat.choose_one_right,
    Nat.choose_one_right,show n-(n-k+1) = k-1 by omega,max_self] at eq
  exact .inl (by simpa using singletons F u eq)
theorem conditional (step : ChordExclusion) (base : ThreeExclusion)
    (local_eq : ∀ k r : ℕ, 3 ≤ k → 2 ≤ r → TightChord k r (k*r-1))
    (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  intro F u free eq
  rw [step.matching base r k hr (by omega) n (by rw [Nat.mul_comm]; omega)] at eq
  rcases hr.eq_or_lt with rfl | lt
  · exact rank_one (by omega) (by omega) _ u free eq
  exact transfer hk lt pop (step.chord base k r (by omega) lt) (local_eq k r hk lt) _ u free eq
end Erdos1020.Rigidity
end

-- Erdos1020General.GraphRigidity
section
namespace Erdos1020.Rigidity
open Finset Twin GraphChord
variable {k n : ℕ}
private lemma force_last {i j : ℕ} (nk : n = 2*k-1)
    (hi : 1 ≤ i) (ik : i < k) (hj : j = n-i)
    (eq : ((n-i).choose 2 - (j-i).choose 2)*2 ≤ k*i) : i = k-1 := by
  let z := j-i-1
  have p : n-i = z+1+i := by unfold z; omega
  have q : j-i = z+1 := by unfold z; omega
  rw [Nat.sub_mul,twice,twice,p,q,show z+1+i-1 = z+i by omega,Nat.add_sub_cancel] at eq
  have le : (z+1+i)*(z+i) ≤ k*i+(z+1)*z := Nat.sub_le_iff_le_add.mp eq
  apply le_antisymm (by omega)
  by_contra! h
  have gt := Nat.mul_lt_mul_of_pos_right (show k < 2*(z+1)+i-1 by omega) hi
  have e : 2*(z+1)+i-1 = 2*z+1+i := by omega
  rw [e] at gt
  nlinarith only [le,gt]
theorem graph_tight (hk : 2 ≤ k) (pop : n = k*2-1) : TightChord k 2 n := by
  classical
  intro G H sh ug _ sub line
  have nk : n = 2*k-1 := by omega
  have cap : n-(k-1) = k := by omega
  have star_eq : star n (k-1) (2-1) = k-1 := by
    change n.choose 1 - (n-(k-1)).choose 1 = k-1
    rw [cap,Nat.choose_one_right,Nat.choose_one_right]
    omega
  rw [cap,star_eq] at line
  by_cases emp : H = ∅
  · rw [emp,card_empty,zero_mul,add_zero] at line
    apply Or.inl
    apply eq_of_subset_of_card_le (fun _ m => in_layer.mpr (ug _ m))
    rw [layer_size]
    exact Nat.le_of_mul_le_mul_right line.ge (by omega)
  have uh : ∀ X ∈ H, X.card = 1 := fun _ h => in_layer.mp (mem_filter.mp (sub h)).1
  have ins : Completes G H := fun _ h => (mem_filter.mp (sub h)).2.1
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨w,rfl⟩ := card_eq_one.mp (uh _ ha)
  obtain ⟨i,j,hi,ik,hj,miss⟩ := pivot nk sh w (mem_filter.mp (sub ha)).2.2
  have ij : i < j := by omega
  have limit := first sh ins uh ij miss
  have rect := rectangle sh ug ij miss
  have exact_two : G.card*2+k*H.card = n.choose 2*2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k-1 by omega)
    linarith only [congrArg (· * 2) line,congrArg (H.card * ·) (twice k)]
  have fit : ((n-i.val).choose 2-(j.val-i.val).choose 2)*2 ≤ k*i.val := by
    have := Nat.mul_le_mul_left k limit
    omega
  have edge := force_last nk hi ik hj fit
  apply Or.inr
  apply Covered.full _ ug
  · change star n (k-1) 2 ≤ G.card
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-1 by omega)
    have split := star_split n (k-1) 2
    rw [cap] at split
    rw [edge] at limit
    linarith only [line,Nat.mul_le_mul_right (k.choose 2) limit,
      congrArg (· * (k-1)) split]
  refine ⟨Iio i,by rw [Fin.card_Iio,edge],?_⟩
  intro X hx dis
  obtain ⟨a,b,ab,rfl⟩ := sorted (ug _ hx)
  have ia : i ≤ a := le_of_not_gt (fun e => disjoint_left.mp dis (by simp) (mem_Iio.mpr e))
  exact miss (lower sh ij ab ia (by omega) hx)
theorem graph (hk : 3 ≤ k) (pop : k*2 ≤ n) : Statement n k 2 :=
  transfer hk le_rfl pop (ls_graph k (by omega)) (graph_tight (by omega) rfl)
theorem all_ranks (step : ChordExclusion) (base : ThreeExclusion)
    (sharp : ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → TightChord k r (k*r-1))
    {r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  refine conditional step base ?_ hk hr pop
  intro s j hs hj
  rcases hj.eq_or_lt with rfl | lt
  · exact graph_tight (by omega) rfl
  exact sharp s j hs lt
end Erdos1020.Rigidity
end

-- Erdos1020General.ChordLine
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G L : Family n} {H : Row n → ℝ}
structure OnLine (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends Pair k r G H where
  saturated : ∀ Y, 0 < H Y → ∀ i j, i < j → j ∈ Y → i ∉ Y → H (insert i (Y.erase j)) = 1
  balance : Score k r (mean r (ind G)) (mean (r-1) H) = upWeight k r
def Classifies (k r : ℕ) : Prop :=
  ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), OnLine k r G H →
    G = Twin.layer (k*r-1) r ∨ IsStar k r G
theorem on_line_iff (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (u v : ℝ) :
    Score k r (u / n.choose r) (v / n.choose (r-1)) = upWeight k r ↔
    u * Twin.star n (k-1) (r-1) + v * (n-(k-1)).choose r =
      (n.choose r : ℝ) * Twin.star n (k-1) (r-1) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  have size := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have a : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos size
  have b : (0:ℝ) < n.choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  rw [Score,up_eq hk hr,lowWeight,← mul_right_inj' pos.ne',
    mul_add,← mul_assoc,← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  unfold target failure
  rw [← pop]
  field_simp
theorem mean_sum (s : ℕ) (q : Row n → ℝ) :
    mean s q = (∑ Y ∈ Twin.layer n s, q Y) / (n.choose s : ℝ) := by
  simp only [mean,avg,space,layer,Twin.layer,card_powersetCard,card_univ,Fintype.card_fin]
theorem count_sum (u : ∀ X ∈ G, X.card = r) :
    ∑ X ∈ Twin.layer n r, ind G X = (G.card : ℝ) := by
  have sub : G ⊆ Twin.layer n r := fun _ h => Twin.in_layer.mpr (u _ h)
  rw [← sum_subset sub (fun X _ hx => by simp [ind,hx])]
  rw [sum_congr rfl (fun X hx => show ind G X = 1 by simp [ind,hx])]
  simp
theorem balance_iff (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (ug : ∀ X ∈ G, X.card = r) (H : Row n → ℝ) :
    Score k r (mean r (ind G)) (mean (r-1) H) = upWeight k r ↔
      (G.card:ℝ) * Twin.star n (k-1) (r-1) +
        (∑ Y ∈ Twin.layer n (r-1), H Y) * (n-(k-1)).choose r =
        (n.choose r : ℝ) * Twin.star n (k-1) (r-1) := by
  rw [mean_sum, count_sum ug, mean_sum, on_line_iff hk hr pop]
theorem OnLine.actual (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G)
    (eq : G.card * Twin.star n (k-1) (r-1) + L.card * (n-(k-1)).choose r =
      n.choose r * Twin.star n (k-1) (r-1)) : OnLine k r G (ind L) := by
  classical
  refine ⟨Pair.actual sh ug sl sub,?_,?_⟩
  · intro Y hy i j lt hj hi
    have m : Y ∈ L := by by_contra e; simp [ind,e] at hy
    simp [ind,sl _ _ lt Y m hj hi]
  have ul : ∀ X ∈ L, X.card = r-1 := fun _ h => Twin.in_layer.mp (mem_filter.mp (sub h)).1
  rw [balance_iff hk hr pop ug, count_sum ul]
  exact_mod_cast eq
theorem OnLine.cut (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) (c : ChordCut k r n) :
    OnLine k r c.G (fun Y => (c.weight Y : ℝ)) := by
  refine ⟨Pair.cut c,?_,?_⟩
  · intro Y hy i j lt hj hi
    have a := c.strict_predecessor (by exact_mod_cast hy) lt hj hi
    exact_mod_cast a
  rw [balance_iff hk hr pop c.uniform]
  have eq := c.balanced
  rw [← c.mass] at eq
  exact_mod_cast eq
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordInterior
section
namespace Erdos1020
open Finset Twin
variable {k r n : ℕ}
theorem matching_on (U : Finset (Fin n)) (hr : 1 ≤ r) (room : k*r ≤ U.card) :
    (U.powersetCard r).HasHypergraphMatching k := by
  induction k generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨a,ma,sa⟩ := exists_subset_card_eq (by omega : r ≤ U.card)
    obtain ⟨M,sub,num,pair⟩ := ih (U \ a) (by rw [card_sdiff_of_subset ma,sa]; omega)
    have info {X} (m : X ∈ M) : X ⊆ U ∧ Disjoint X a :=
      subset_sdiff.mp (mem_powersetCard.mp (sub m)).1
    have out : a ∉ M := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < a.card)
      exact disjoint_left.mp (info h).2 hx hx
    refine ⟨insert a M, ?_, by rw [card_insert_of_notMem out,num], ?_⟩
    · refine insert_subset (mem_powersetCard.mpr ⟨ma,sa⟩) ?_
      exact fun X m => mem_powersetCard.mpr ⟨(info m).1,(mem_powersetCard.mp (sub m)).2⟩
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl | m <;> rcases mem_insert.mp hy with rfl | l
    · exact (ne rfl).elim
    · exact (info l).2.symm
    · exact (info m).2
    exact pair m l ne
namespace ChordCut
lemma strict_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    avoidance n k (r-1) < 1 := by
  have room := room hk hr pop
  have nr : r-1 ≤ n := by omega
  apply (div_lt_one (show (0 : ℚ) < n.choose (r-1) by exact_mod_cast Nat.choose_pos nr)).mpr
  have grow : (n-(k-1)).choose (r-1) < n.choose (r-1) := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _ (show n-(k-1)+1 ≤ n by omega))
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ r =>
        rw [Nat.succ_sub_one,Nat.choose_succ_succ]
        exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  exact_mod_cast grow
lemma ratios (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    (r : ℚ) * avoidance n k r = (r-1 : ℚ)*avoidance n k (r-1) := by
  have nr : r ≤ n := (room hk hr pop).trans (Nat.sub_le _ _)
  have size : r-1+1 = r := by omega
  have cap : n-(r-1) = (k-1)*r := by rw [Nat.sub_mul,one_mul]; omega
  have spare : n-(k-1)-(r-1) = (k-1)*(r-1) := by rw [Nat.mul_sub,← cap,Nat.mul_one]; omega
  have tall := Nat.choose_succ_right_eq n (r-1)
  have short := Nat.choose_succ_right_eq (n-(k-1)) (r-1)
  rw [size,cap,← Nat.mul_assoc] at tall
  rw [size,spare,← Nat.mul_assoc] at short
  have main := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) tall
  have a : (0 : ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos nr
  have b : (0 : ℚ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  have cross : r * (n-(k-1)).choose r * n.choose (r-1) =
      n.choose r * (r-1) * (n-(k-1)).choose (r-1) := by
    rw [Nat.mul_comm r,short,main]
    ac_rfl
  unfold avoidance
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ r)]
  field_simp
  exact_mod_cast cross
variable (c : ChordCut k r n)
theorem nonfull (hr : 2 ≤ r) (pop : n = k*r-1) :
    c.G.card < n.choose r := by
  classical
  have sub : c.G ⊆ layer n r := fun _ h => in_layer.mpr (c.uniform _ h)
  by_contra! h
  have full := eq_of_subset_of_card_le sub (by rwa [layer_size])
  obtain ⟨hy,_,free⟩ := mem_filter.mp (c.sub c.mem)
  have sz := in_layer.mp hy
  have room : (k-1)*r ≤ c.Yᶜ.card := by
    rw [card_compl,Fintype.card_fin,Nat.sub_mul,one_mul]
    omega
  obtain ⟨M,small,num,dis⟩ := matching_on c.Yᶜ (by omega : 1 ≤ r) room
  apply free
  refine ⟨M,?_,num,dis⟩
  intro X hx
  obtain ⟨inc,card⟩ := mem_powersetCard.mp (small hx)
  exact mem_filter.mpr ⟨by rw [full]; exact in_layer.mpr card,
    (subset_compl_iff_disjoint_left.mp inc).symm⟩
theorem interior (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    1-avoidance n k r < c.g ∧ c.g < 1 ∧ 0 < c.h ∧ c.h < 1-avoidance n k (r-1) ∧
    avoidance n k (r-1) / r < c.g-c.h := by
  have nr : r ≤ n := (room hk hr pop).trans (Nat.sub_le _ _)
  have a : (0 : ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos nr
  have b : (0 : ℚ) < (n-(k-1)).choose r := by exact_mod_cast Nat.choose_pos (room hk hr pop)
  have d : 0 < avoidance n k r := div_pos b a
  have e := sub_pos.mpr (strict_lower hk hr pop)
  have gt : 1-avoidance n k r < c.g := by
    have m := c.upper_excess hk hr pop
    unfold Twin.star at m
    unfold g avoidance
    rw [one_sub_div a.ne']
    exact (div_lt_div_iff_of_pos_right a).mpr (by
      rw [← Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))]
      exact_mod_cast m)
  have lt : c.g < 1 := (div_lt_one a).mpr (by exact_mod_cast c.nonfull hr pop)
  have eq := c.affine hk hr pop
  have pos : 0 < c.h := by
    apply pos_of_mul_pos_right _ d.le
    linarith only [eq,mul_pos e (sub_pos.mpr lt)]
  have strict : c.h < 1-avoidance n k (r-1) := by
    apply lt_of_mul_lt_mul_left _ d.le
    linarith only [eq,mul_lt_mul_of_pos_left gt e]
  refine ⟨gt,lt,pos,strict,?_⟩
  have rpos : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  apply (div_lt_iff₀ rpos).mpr
  linarith only [ratios hk hr pop,mul_lt_mul_of_pos_left gt rpos,
                  mul_lt_mul_of_pos_left strict rpos]
end ChordCut
end Erdos1020
end

-- Erdos1020General.ChordLocal
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem Pair.pos_shifted (h : Pair k r G H) : IsLeftShifted (Positives H) := by
  intro i j lt Y hy hj hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hy).2 (h.dec Y _ _ lt hj hi)⟩
theorem Pair.total_dom (h : Pair k r G H) :
    ∑ Y ∈ Twin.layer n (r-1), H Y ≤ ((Positives H).card:ℝ) := by
  rw [← count_sum h.pos_uniform]
  exact sum_le_sum fun Y _ => h.dom Y
theorem OnLine.at_star (h : OnLine k r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    Twin.star n (k-1) r ≤ G.card := by
  by_contra! less
  have cap := ChordCut.to_star hk hr pop h.uniform h.pos_sub less.le
  have a : ∑ Y ∈ Twin.layer n (r-1), H Y ≤ (Twin.star n (k-1) (r-1) : ℝ) :=
    h.total_dom.trans (by exact_mod_cast cap)
  have size := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : 0 < Twin.star n (k-1) (r-1) := by
    have e := ChordCut.strict_lower hk hr pop
    unfold ChordCut.avoidance at e
    have b : (0:ℚ) < n.choose (r-1) := by
      exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
    exact Nat.sub_pos_of_lt (by exact_mod_cast (div_lt_one b).mp e)
  have b : (G.card:ℝ) < Twin.star n (k-1) r := by exact_mod_cast less
  have split := Twin.star_split n (k-1) r
  have eq := (balance_iff hk hr pop h.uniform H).mp h.balance
  have id : (Twin.star n (k-1) r:ℝ) + (n-(k-1)).choose r = n.choose r := by exact_mod_cast split
  rw [← id] at eq
  have ps : 0 < (Twin.star n (k-1) (r-1):ℝ) := by exact_mod_cast pos
  linarith only [eq,mul_lt_mul_of_pos_right b ps,
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg ((n-(k-1)).choose r) : (0:ℝ) ≤ _)]
theorem Classifies.chord (c : Classifies k r) (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r := by
  apply ChordCut.iff_empty.mpr
  constructor
  intro w
  rcases c _ _ (OnLine.cut hk hr rfl w) with eq | st
  · have h := w.nonfull hr rfl
    rw [eq,Twin.layer_size] at h
    exact h.false
  exact (w.upper_excess hk hr rfl).ne' st.card
theorem Classifies.sharp (c : Classifies k r) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Rigidity.TightChord k r (k*r-1) := by
  intro G H sh u sl sub eq
  exact c _ _ (OnLine.actual hk hr rfl sh u sl sub eq)
theorem local_equivalence (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Classifies k r ↔ LSStatement k r ∧ Rigidity.TightChord k r (k*r-1) := by
  constructor
  · exact fun c => ⟨c.chord hk hr,c.sharp hk hr⟩
  rintro ⟨ls,tight⟩ G H p
  apply tight G (Positives H) p.shifted p.uniform p.pos_shifted p.pos_sub
  apply le_antisymm
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card p.pos_sub)) _)
      (ls G p.shifted p.uniform)
  have eq := (balance_iff hk hr rfl p.uniform H).mp p.balance
  have le := mul_le_mul_of_nonneg_right p.total_dom
    (Nat.cast_nonneg ((k*r-1-(k-1)).choose r) : (0:ℝ) ≤ _)
  have b := eq.ge.trans (add_le_add_right le _)
  exact_mod_cast b
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordObstruction
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def Exterior (k : ℕ) (G : Family n) : Prop :=
  ∃ X ∈ G, ∀ i ∈ X, k-1 ≤ i.val
structure Obstruction (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends OnLine k r G H where
  miss : mean r (ind G) < 1
  exterior : Exterior k G
def Excludes (k r : ℕ) : Prop :=
  ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), ¬ Obstruction k r G H
theorem exterior_of_uncovered (room : k-1 < n) (h : ¬ Covered k G) : Exterior k G := by
  let i : Fin n := ⟨k-1,room⟩
  have e : ¬ ∀ X ∈ G, ¬ Disjoint X (Iio i) :=
    fun a => h ⟨Iio i,Fin.card_Iio i,a⟩
  push Not at e
  obtain ⟨X,hx,d⟩ := e
  exact ⟨X,hx,fun j hj => le_of_not_gt fun lt =>
    disjoint_left.mp d hj (mem_Iio.mpr (show j < i from lt))⟩
theorem shifted_star (room : r ≤ n-(k-1)) (hr : 1 ≤ r)
    (sh : IsLeftShifted G) (st : IsStar k r G) : ¬ Exterior k G := by
  rintro ⟨X,hx,away⟩
  obtain ⟨T,sz,e⟩ := st
  obtain ⟨i,hi,it⟩ := not_disjoint_iff.mp ((e X).mp hx).2
  have big := away i hi
  have cap : k-1 < n := big.trans_lt i.isLt
  let j : Fin n := ⟨k-1,cap⟩
  have miss : ¬ Iio j ⊆ T := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (by rw [sz,Fin.card_Iio])
    have lt := mem_Iio.mp (eq.symm ▸ it : i ∈ Iio j)
    exact (not_lt_of_ge big) lt
  obtain ⟨a,ha,off⟩ := not_subset.mp miss
  have ai : a < i := lt_of_lt_of_le (mem_Iio.mp ha) big
  obtain ⟨Y,sub,cy⟩ := exists_subset_card_eq
    (show r-1 ≤ (insert a T)ᶜ.card by
      rw [card_compl,Fintype.card_fin,card_insert_of_notMem off,sz]; omega)
  obtain ⟨ay,dis⟩ := disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sub)
  have iy := disjoint_left.mp dis it
  have gy := (e (insert i Y)).mpr ⟨by rw [card_insert_of_notMem iy,cy]; omega,
    fun d => disjoint_left.mp d (mem_insert_self _ _) it⟩
  have ga := sh a i ai _ gy (mem_insert_self _ _) (by simp [ai.ne,ay])
  rw [erase_insert iy] at ga
  exact ((e _).mp ga).2 (disjoint_insert_left.mpr ⟨off,dis.symm⟩)
theorem missing_iff (u : ∀ X ∈ G, X.card = r) (room : r ≤ n) :
    mean r (ind G) < 1 ↔ G ≠ Twin.layer n r := by
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos room
  have sub : G ⊆ Twin.layer n r := fun _ h => Twin.in_layer.mpr (u _ h)
  rw [mean,← density_mean u,density,div_lt_one pos]
  constructor
  · intro h eq
    rw [eq,Twin.layer_size] at h
    exact h.false
  intro h
  have e : G.card < (Twin.layer n r).card :=
    lt_of_not_ge (fun le => h (eq_of_subset_of_card_le sub le))
  rw [Twin.layer_size] at e
  exact_mod_cast e
theorem excludes_iff (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Excludes k r ↔ Classifies k r := by
  have room := ChordCut.room hk hr rfl
  have rn := room.trans (Nat.sub_le _ _)
  constructor
  · intro ex G H h
    by_cases full : G = Twin.layer (k*r-1) r
    · exact .inl full
    right
    have cov : Covered k G := by
      by_contra uncovered
      exact ex _ H ⟨h,(missing_iff h.uniform rn).mpr full,
        exterior_of_uncovered (by omega) uncovered⟩
    exact cov.full h.uniform (h.at_star hk hr rfl)
  intro c G H h
  rcases c G H h.toOnLine with full | star
  · exact (missing_iff h.uniform rn).mp h.miss full
  exact shifted_star room (by omega) h.shifted star h.exterior
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordEquations
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def excess (r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  mean r (ind G) - mean (r-1) H
def eMin (k r : ℕ) := (1/(r:ℝ)) * (1-target k r)
theorem target_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    target k r = 1 - (ChordCut.avoidance n k (r-1) : ℝ) := by
  have room := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : (0 : ℝ) < n.choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  rw [target,← pop,Twin.star,Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _)),
    sub_div,div_self pos.ne']
  simp [ChordCut.avoidance]
theorem target_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < target k r := by
  rw [target_eq hk hr rfl]
  exact sub_pos.mpr (by exact_mod_cast ChordCut.strict_lower hk hr rfl)
theorem up_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < upWeight k r := by
  rw [up_eq hk hr]
  exact div_pos (target_pos hk hr) (add_pos (target_pos hk hr) (failure_pos hk hr))
theorem weight_sum (k r : ℕ) : upWeight k r + lowWeight k r = 1 := sub_add_cancel _ _
theorem failure_ratio (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 - target k r - failure k r = eMin k r := by
  have ratio := ChordCut.ratios hk hr rfl
  have eq : (r:ℝ) * failure k r = ((r:ℝ)-1) * (ChordCut.avoidance (k*r-1) k (r-1) : ℝ) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) ratio
    simpa [failure,ChordCut.avoidance] using h
  have pos : (0:ℝ) < r := by positivity
  rw [eMin,target_eq hk hr rfl,sub_sub_cancel]
  field_simp
  linarith only [eq]
theorem star_line (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 - failure k r = upWeight k r + lowWeight k r * eMin k r := by
  have pos := add_pos (target_pos hk hr) (failure_pos hk hr)
  rw [← failure_ratio hk hr,upWeight,lowWeight]
  field_simp
  ring
theorem OnLine.densities (p : OnLine k r G H) :
    mean r (ind G) = upWeight k r + lowWeight k r * excess r G H ∧
    mean (r-1) H = upWeight k r * (1-excess r G H) := by
  have eq := p.balance
  unfold Score upWeight at eq
  unfold excess upWeight
  constructor
  · linear_combination eq
  linear_combination eq
theorem OnLine.edge (p : OnLine k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) : eMin k r ≤ excess r G H := by
  have room := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos room
  have h : 1 - failure k r ≤ mean r (ind G) := by
    rw [failure,← pop,one_sub_div pos.ne',mean,← density_mean p.uniform,density,
      ← Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast p.at_star hk hr pop) pos.le
  rw [star_line hk hr,p.densities.1] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (low_pos hk hr)
theorem Obstruction.nontrivial (p : Obstruction k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    excess r G H < 1 ∧ 0 < mean (r-1) H := by
  have h := p.miss
  rw [p.densities.1,upWeight] at h
  have e : excess r G H < 1 := lt_of_mul_lt_mul_left
    (by linarith only [h] : lowWeight k r * excess r G H < lowWeight k r * 1) (low_pos hk hr).le
  rw [p.densities.2]
  exact ⟨e,mul_pos (up_pos hk hr) (sub_pos.mpr e)⟩
end Erdos1020.Slice
end
end

-- Erdos1020General.WeightProduct
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {n m k r : ℕ}
theorem inv_b (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 / lowWeight k r = 1 / failure k r - 1 / ((r:ℝ)-1) := by
  have a := failure_pos hk hr
  have e := failure_ratio hk hr
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have pos : (0:ℝ) < r := by positivity
  rw [eMin] at e
  field_simp at e
  rw [lowWeight,div_div_eq_mul_div,one_mul]
  field_simp
  linarith only [e]
theorem exchange (room : m+r ≤ n) :
    (n.choose r : ℝ) / (n-m).choose r = (n.choose m : ℝ) / (n-r).choose m := by
  have a : (0:ℝ) < (n-m).choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n-m by omega)
  have b : (0:ℝ) < (n-r).choose m := by exact_mod_cast Nat.choose_pos (show m ≤ n-r by omega)
  rw [div_eq_div_iff a.ne' b.ne']
  have h := Nat.choose_mul (n := n) (k := m+r) (s := m) (by omega)
  rw [Nat.add_sub_cancel_left,Nat.choose_symm_add,
    Nat.choose_mul (show r ≤ m+r by omega),Nat.add_sub_cancel] at h
  exact_mod_cast h
theorem asc (u v j : ℕ) :
    (((u+j-1).choose j : ℕ) : ℝ) / (v+j-1).choose j =
      ∏ i ∈ range j, ((u:ℝ)+i)/(v+i) := by
  have pos : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [prod_div_distrib,← mul_div_mul_left _ _ pos.ne']
  simp only [← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose',
    Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_add]
theorem desc (u v j : ℕ) :
    (u.choose j : ℝ) / v.choose j =
      ∏ i ∈ range j, ((u-i : ℕ):ℝ)/(v-i : ℕ) := by
  have pos : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [prod_div_distrib,← mul_div_mul_left _ _ pos.ne']
  simp only [← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range,Nat.cast_prod]
def ratio (m r i : ℕ) : ℝ := ((m:ℝ)*r+i)/((m:ℝ)*(r-1)+i)
theorem by_rank (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r = ∏ i ∈ range r, ratio m r i := by
  have e := asc (m*r) (m*(r-1)) r
  have a : (m+1)*r-1 = m*r+r-1 := by rw [Nat.succ_mul]
  have b : (m+1)*r-1-(m+1-1) = m*(r-1)+r-1 := by
    have le : m ≤ m*r := by simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ r)
    rw [a,Nat.mul_sub,Nat.mul_one]
    omega
  rw [failure,div_div_eq_mul_div,one_mul,b,a,e]
  simp only [ratio,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
def ratioM (m r i : ℕ) : ℝ := (((m:ℝ)+1)*r-(i+1))/((m:ℝ)*r-(i+1))
theorem by_marks (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r = ∏ i ∈ range m, ratioM m r i := by
  have size : m+r ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [failure,div_div_eq_mul_div,one_mul,Nat.add_sub_cancel,exchange size,desc]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ (m+1)*r-1 by omega),
    Nat.cast_sub (show i ≤ (m+1)*r-1-r by omega),Nat.cast_sub (show r ≤ (m+1)*r-1 by omega),
    Nat.cast_sub (show 1 ≤ (m+1)*r by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,ratioM]
  ring
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightThird
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}
def term (r : ℕ) (z : ℝ) (i : ℕ) := z^i * (r.choose i : ℝ)
theorem term_sum (r : ℕ) (z : ℝ) :
    (1+z)^r = ∑ i ∈ range (r+1), term r z i := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,term]
theorem term_step (r : ℕ) (z : ℝ) (hi : i ≤ r) :
    ((i:ℝ)+1) * term r z (i+1) = ((r:ℝ)-i) * z * term r z i := by
  have recur := congrArg (fun q : ℕ => (q:ℝ)) (Nat.choose_succ_right_eq r i)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] at recur
  unfold term
  rw [pow_succ]
  linear_combination z^(i+1) * recur
theorem term_pos {z : ℝ} (hz : 0 ≤ z) (r i : ℕ) : 0 ≤ term r z i := by
  unfold term
  positivity
theorem telescope (hr : 2 ≤ r) {j : ℕ} (hj : 2 ≤ j) (ub : j ≤ r+1) :
    let z := 1/((r:ℝ)-1)
    r * (∑ i ∈ range j, term r z i) + 2*((r:ℝ)-1) * term r z j ≤ r*(3+z) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < (r:ℝ)-1 := by linarith
  let z := 1/((r:ℝ)-1)
  have hz : 0 ≤ z := (one_div_pos.mpr p).le
  induction j, hj using Nat.le_induction with
  | base =>
    have e := term_step r z (by omega : 1 ≤ r)
    norm_num [term] at e
    norm_num [sum_range_succ,term]
    unfold z at e
    field_simp at e ⊢
    linarith only [e]
  | succ j hj ih =>
    have a := term_step r z (by omega : j ≤ r)
    have lower : (2:ℝ) ≤ j := by exact_mod_cast hj
    have le : 2 * term r z (j+1) ≤ ((r:ℝ)-2)*z*term r z j :=
      calc
        _ ≤ ((j:ℝ)+1) * term r z (j+1) :=
          mul_le_mul_of_nonneg_right (by linarith) (term_pos hz _ _)
        _ = _ := a
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hz) (term_pos hz _ _)
    have step := mul_le_mul_of_nonneg_left le p.le
    rw [← mul_assoc _ (_ * z),← mul_assoc _ _ z, mul_right_comm _ _ z,
      show ((r:ℝ)-1)*z=1 from mul_one_div_cancel p.ne'] at step
    change (r:ℝ) * (∑ i ∈ range (j+1), term r z i) +
      2*((r:ℝ)-1) * term r z (j+1) ≤ r*(3+z)
    rw [sum_range_succ]
    linarith only [step,ih (by omega)]
theorem binomial_upper (hr : 2 ≤ r) :
    (1+1/((r:ℝ)-1))^r ≤ 3+1/((r:ℝ)-1) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := telescope hr (show 2 ≤ r+1 by omega) le_rfl
  rw [term_sum]
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right
    (mul_nonneg (by positivity) (term_pos (one_div_pos.mpr p).le r (r+1)))).trans a) (by positivity)
theorem inv_D_upper (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r ≤ 3+1/((r:ℝ)-1) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [by_rank hm hr]
  refine le_trans ?_ (binomial_upper hr)
  rw [← card_range r]
  rw [← prod_const]
  simp only [card_range]
  refine prod_le_prod₀ (fun i _ => by unfold ratio; positivity) (fun i _ => ?_)
  have den : 0 < (m:ℝ)*((r:ℝ)-1)+i := by positivity
  rw [ratio,div_le_iff₀ den]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) i]
theorem third (hk : 2 ≤ m) (hr : 2 ≤ r) : 1/3 ≤ lowWeight m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h := inv_D_upper (by omega : 1 ≤ k) hr
  have a : 1/lowWeight (k+1) r ≤ 3 := by rw [inv_b hk hr]; linarith
  rw [div_le_iff₀ (low_pos hk hr)] at a
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightSum
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}
theorem prod_sum (n : ℕ) (g : ℕ → ℝ) (p : ∀ i < n, 0 ≤ g i) :
    1 + ∑ i ∈ range n, g i ≤ ∏ i ∈ range n, (1+g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => p i (by omega))
    have h := p n (by omega)
    rw [prod_range_succ,sum_range_succ]
    have hn : 0 ≤ ∑ i ∈ range n, g i :=
      sum_nonneg fun i hi => p i (Nat.lt_succ_of_lt (mem_range.mp hi))
    linarith only [mul_le_mul_of_nonneg_right prev (add_nonneg zero_le_one h),mul_nonneg hn h]
theorem sum_index (m : ℕ) :
    ∑ i ∈ range m, (i:ℝ) = (m:ℝ)*(m-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
def adjust (m r i : ℕ) := ((i:ℝ)+1) / (((m:ℝ)+1)*(m*r-(i+1)))
def power (m : ℕ) := (1+1/(m:ℝ))^m
theorem denom (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    0 < (m:ℝ)*r-(i+1) := by
  have a : 2*m ≤ m*r := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m hr
  exact sub_pos.mpr (by exact_mod_cast (show i+1 < m*r by omega))
theorem factor (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    ratioM m r i = (1+1/(m:ℝ)) * (1+adjust m r i) := by
  have a := denom hm hr hi
  rw [ratioM,adjust]
  field_simp
  ring
theorem tangent (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    (4*(r:ℝ)*((i:ℝ)+1)-m) / ((m:ℝ)*(m+1)*(2*r-1)^2) ≤ adjust m r i := by
  have a := denom hm hr hi
  have b : 0 < 2*(r:ℝ)-1 := by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  rw [adjust]
  have z : 0 ≤ (r:ℝ) * ((m:ℝ)-2*((i:ℝ)+1))^2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (mul_pos (by positivity) a)]
  linarith only [mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) z]
theorem sum_adjust (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/(2*(r:ℝ)-1) ≤ ∑ i ∈ range m, adjust m r i := by
  have b : 0 < 2*(r:ℝ)-1 := by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  refine le_trans ?_ (sum_le_sum fun i hi => tangent hm hr (mem_range.mp hi))
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_index]
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) m]
theorem lower_inv (hm : 1 ≤ m) (hr : 2 ≤ r) :
    power m * (1+1/(2*(r:ℝ)-1)) ≤ 1/failure (m+1) r := by
  have h := prod_sum m (adjust m r) (fun i hi =>
    div_nonneg (by positivity) (mul_pos (by positivity) (denom hm hr hi)).le)
  have f : (∏ i ∈ range m, ratioM m r i) =
      power m * ∏ i ∈ range m, (1+adjust m r i) := calc
    _ = ∏ i ∈ range m, ((1+1/(m:ℝ)) * (1+adjust m r i)) :=
      prod_congr rfl fun i hi => factor hm hr (mem_range.mp hi)
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range,power]
  rw [by_marks hm hr,f]
  exact mul_le_mul_of_nonneg_left ((add_le_add_right (sum_adjust hm hr) _).trans h)
    (by unfold power; positivity)
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightPower
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m i : ℕ}
theorem power_pos (m : ℕ) : 0 < power m := by unfold power; positivity
theorem power_succ (hm : 1 ≤ m) : power m ≤ power (m+1) := by
  let z := -1/((m:ℝ)+1)^2
  have lower : -2 ≤ z := by
    unfold z
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have h : 1+1/((m:ℝ)+1) = (1+1/(m:ℝ)) * (1+z) := by
    unfold z
    field_simp
    ring
  have b : 1 ≤ (1+m*z) * (1+1/((m:ℝ)+1)) := by
    unfold z
    field_simp
    linarith
  have c := b.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow lower m) (by positivity))
  rw [power,power,Nat.cast_succ,pow_succ]
  conv_rhs => lhs; rw [h,mul_pow]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) c
theorem power_mono {l : ℕ} (hl : 1 ≤ l) (h : l ≤ m) : power l ≤ power m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (power_succ (by omega))
theorem term_ratio (hm : 1 ≤ m) (hi : i ≤ m) :
    ((i:ℝ)+1) * term m (1/m) (i+1) ≤ term m (1/m) i := by
  rw [term_step _ _ hi]
  apply mul_le_of_le_one_left (term_pos (by positivity) _ _)
  rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) i]
theorem power_budget (hm : 3 ≤ m) {j : ℕ} (hj : 4 ≤ j) (ub : j ≤ m+1) :
    4 * (∑ i ∈ range j, term m (1/m) i) + 5 * term m (1/m) j ≤ 87/8 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h := fun i (hi : i ≤ m) => term_ratio (by omega : 1 ≤ m) hi
    have e : term m (1/m) 0 = 1 := by simp [term]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    have c := h 2 (by omega)
    have d := h 3 hm
    norm_num at a b c d e ⊢
    linarith only [e,a,b,c,d]
  | succ j hj ih =>
    have h : (4:ℝ) ≤ j := by exact_mod_cast hj
    have e := term_ratio (by omega : 1 ≤ m) (by omega : j ≤ m)
    have t : 5 * term m (1/m) (j+1) ≤ term m (1/m) j :=
      (mul_le_mul_of_nonneg_right (by linarith : (5:ℝ) ≤ (j:ℝ)+1)
        (term_pos (by positivity) _ _)).trans e
    rw [sum_range_succ]
    linarith only [ih (by omega),t]
theorem power_upper (hm : 1 ≤ m) : power m ≤ 87/32 := by
  by_cases small : m ≤ 2
  · interval_cases m <;> norm_num [power]
  have e := power_budget (by omega : 3 ≤ m) (by omega : 4 ≤ m+1) le_rfl
  rw [power,term_sum]
  linarith only [e,term_pos (show (0:ℝ) ≤ 1/m by positivity) m (m+1)]
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightLimit
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}
theorem inv_two (hm : 1 ≤ m) :
    1 / lowWeight (m+1) 2 = 3 - 2/((m:ℝ)+1) := by
  rw [inv_b (by omega) (by decide),by_rank hm (by decide)]
  norm_num [ratio,prod_range_succ]
  field_simp
  ring
theorem two (hm : 3 ≤ m) : power m ≤ 1 / lowWeight (m+1) 2 := by
  rw [inv_two (by omega)]
  by_cases small : m ≤ 6
  · interval_cases m <;> norm_num [power]
  have a : (8:ℝ) ≤ m+1 := by exact_mod_cast (show 8 ≤ m+1 by omega)
  have b : 2 / ((m:ℝ)+1) ≤ 1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [b,power_upper (by omega : 1 ≤ m)]
theorem enough (hm : 1 ≤ m) (hr : 2 ≤ r)
    (test : (2*(r:ℝ)-1) ≤ power m * ((r:ℝ)-1)) :
    power m ≤ 1/lowWeight (m+1) r := by
  have b : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < 2*(r:ℝ)-1 := by linarith
  have t : 0 < (r:ℝ)-1 := by linarith
  have le : 1/((r:ℝ)-1) ≤ power m * (1/(2*(r:ℝ)-1)) := by
    rw [← div_eq_mul_one_div,div_le_div_iff₀ t p,one_mul]
    exact test
  rw [inv_b (by omega) hr]
  linarith only [le,lower_inv hm hr]
theorem three (hm : 3 ≤ m) : power m ≤ 1/lowWeight (m+1) 3 := by
  by_cases small : m ≤ 5
  · rw [inv_b (by omega) (by decide),by_rank (by omega) (by decide)]
    interval_cases m <;> norm_num [power,prod_range_succ,ratio]
  have a := power_mono (by decide) (by omega : 6 ≤ m)
  have h : (5:ℝ)/2 ≤ power 6 := by norm_num [power]
  apply enough (by omega) (by decide)
  push_cast
  linarith only [a,h]
theorem three_marks (hm : 3 ≤ m) : (64:ℝ)/27 ≤ power m := by
  refine le_trans ?_ (power_mono (by decide) hm)
  norm_num [power]
theorem inv_limit (hm : 3 ≤ m) (hr : 2 ≤ r) : power m ≤ 1 / lowWeight (m+1) r := by
  obtain rfl | hr := hr.eq_or_lt
  · exact two hm
  rcases (show 3 ≤ r by omega).eq_or_lt with rfl | h
  · exact three hm
  have a : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  apply enough (by omega) (by omega)
  linarith only [a,mul_le_mul_of_nonneg_right (three_marks hm)
    (by linarith : 0 ≤ (r:ℝ)-1)]
theorem upper_limit (hm : 3 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ 1/power m := by
  rw [le_div_iff₀ (power_pos _),mul_comm]
  exact (le_div_iff₀ (low_pos (by omega) hr)).mp (inv_limit hm hr)
theorem upper (hk : 4 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ 27/64 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine (upper_limit (by omega) hr).trans ?_
  rw [div_le_iff₀ (power_pos _)]
  linarith only [three_marks (by omega : 3 ≤ m)]
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightApprox
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}
def early (x : ℝ) :=
  1957/720 - 65*x/48 + 173*x^2/144 - 47*x^3/48 + 209*x^4/360 - x^5/6
def linear (x : ℝ) := 46/125*(1+x/2)
theorem term_next (hm : 1 ≤ m) (hi : i ≤ m) :
    term m (1/m) (i+1) = ((1 - (i:ℝ)*(1/m)) / (i+1)) * term m (1/m) i := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  rw [term_step _ _ hi]
  field_simp
theorem seven (hm : 6 ≤ m) : early (1/m) ≤ power m := by
  have p {i : ℕ} (h : i ≤ m) := term_next (show 1 ≤ m by omega) h
  have f : (∑ i ∈ range 7, term m (1/m) i) = early (1/m) := by
    simp only [sum_range_succ,sum_range_zero]
    rw [p (by omega : 5 ≤ m),p (by omega : 4 ≤ m),p (by omega : 3 ≤ m),
      p (by omega : 2 ≤ m),p (by omega : 1 ≤ m),p (by omega : 0 ≤ m)]
    rw [show term m (1/m) 0 = 1 by simp [term]]
    unfold early
    push_cast
    ring
  rw [← f,power,term_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
    term_pos (by positivity) _ _
theorem linear_sign (hm : 6 ≤ m) : 1 ≤ early (1/m) * linear (1/m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.cast_add,early,linear]
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity
theorem power_linear (hm : 3 ≤ m) : 1 ≤ power m * linear (1/m) := by
  by_cases small : m ≤ 5
  · interval_cases m <;> norm_num [power,linear]
  have h : 6 ≤ m := by omega
  exact (linear_sign h).trans (mul_le_mul_of_nonneg_right (seven h) (by unfold linear; positivity))
theorem affine (hm : 3 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ linear (1/m) := by
  refine (upper_limit hm hr).trans ?_
  rw [div_le_iff₀ (power_pos m),mul_comm]
  exact power_linear hm
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightRatio
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}
def shift (m r i : ℕ) :=
  (i:ℝ) / (((m:ℝ)*(r-1)+i)*(((m:ℝ)-1)*r+i))
theorem shift_pos (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) : 0 ≤ shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold shift
  positivity
theorem shift_ratio (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    ratio m r i / ratio (m-1) r i = 1+shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [ratio,ratio,shift,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have c : 0 < ((m:ℝ)-1)*(r-1)+i := by positivity
  have d : 0 < ((m:ℝ)-1)*r+i := by positivity
  have e : 0 < (m:ℝ)*(r-1)+i := by positivity
  field_simp
  ring
theorem shifted (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r / failure (m+1) r = ∏ i ∈ range r, (1+shift m r i) := by
  have a := by_rank (show 1 ≤ m-1 by omega) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at a
  have b : failure m r / failure (m+1) r =
      (1 / failure (m+1) r) / (1 / failure m r) := by rw [div_div_div_comm 1,div_one,one_div_div]
  rw [b,by_rank (by omega) hr,a,← prod_div_distrib]
  exact prod_congr rfl fun i _ => shift_ratio hm hr i
theorem shift_lower (hm : 2 ≤ m) (hr : 2 ≤ r) (hi : i < r) :
    (i:ℝ) / ((m:ℝ)*(m+1)*r*(r-1)) ≤ shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have c : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  rw [shift,show (m:ℝ)*(m+1)*r*(r-1) = ((m:ℝ)+1)*(r-1)*(m*r) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
theorem shift_upper (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    shift m r i ≤ (i:ℝ) / ((m:ℝ)*(m-1)*r*(r-1)) := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [shift,show (m:ℝ)*(m-1)*r*(r-1) = (m:ℝ)*(r-1)*((m-1)*r) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity))
theorem shift_sum (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1/(2*(m:ℝ)*(m+1)) ≤ ∑ i ∈ range r, shift m r i ∧
    ∑ i ∈ range r, shift m r i ≤ 1/(2*(m:ℝ)*(m-1)) := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  constructor
  · refine le_trans ?_ (sum_le_sum fun i hi => shift_lower hm hr (mem_range.mp hi))
    rw [← sum_div,sum_index]
    field_simp
    exact le_rfl
  refine le_trans (sum_le_sum fun i _ => shift_upper hm hr i) ?_
  rw [← sum_div,sum_index]
  field_simp
  exact le_rfl
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightGap
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}
theorem prod_sum_upper (n : ℕ) (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i) :
    (1-∑ i ∈ range n, g i) * (∏ i ∈ range n, (1+g i)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ ∑ i ∈ range n, g i := sum_nonneg fun i _ => p i
    have hp : 0 ≤ ∏ i ∈ range n, (1+g i) := prod_nonneg fun i _ => add_nonneg zero_le_one (p i)
    rw [prod_range_succ,sum_range_succ]
    linarith only [ih,mul_nonneg (mul_nonneg (p n) (add_nonneg hn (p n))) hp]
theorem ratio_low (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1/(2*(m:ℝ)*(m+1)) ≤ failure m r / failure (m+1) r - 1 := by
  rw [shifted hm hr,le_sub_iff_add_le,add_comm]
  exact (add_le_add_right (shift_sum hm hr).1 _).trans
    (prod_sum r (shift m r) (fun i _ => shift_pos hm hr i))
theorem ratio_high (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r / failure (m+1) r - 1 ≤ 1/(2*(m:ℝ)*(m-1)-1) := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have b : 0 < (m:ℝ)-1 := by linarith
  have c : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith
  have d := prod_sum_upper r _ (shift_pos hm hr)
  rw [← shifted hm hr] at d
  have p := div_pos (failure_pos hm hr) (failure_pos (by omega : 2 ≤ m+1) hr)
  have e := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (shift_sum hm hr).2 1) p.le).trans d
  generalize failure m r / failure (m+1) r = z at e ⊢
  rw [le_div_iff₀ c]
  field_simp at e
  linarith only [e]
theorem normalized (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r / failure m r = 1 + lowWeight m r / ((r:ℝ)-1) := by
  have u := inv_b hm hr
  have p := low_pos hm hr
  have h := congrArg (lowWeight m r * ·) u
  rw [mul_one_div_cancel p.ne',mul_sub,← div_eq_mul_one_div,← div_eq_mul_one_div] at h
  linarith only [h]
theorem gap_identity (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r - lowWeight (m+1) r =
      lowWeight (m+1) r * (1+lowWeight m r/((r:ℝ)-1)) *
        (failure m r / failure (m+1) r - 1) := by
  have pos := failure_pos hm hr
  have z : lowWeight (m+1) r * (1+lowWeight m r/((r:ℝ)-1)) *
      (failure m r / failure (m+1) r) = lowWeight m r * (1+lowWeight (m+1) r/((r:ℝ)-1)) := by
    rw [← normalized hm hr,← normalized (by omega) hr]
    field_simp
  rw [mul_sub,z]
  ring
theorem delta (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1 / (6*(m:ℝ)*(m+1)) ≤ lowWeight m r - lowWeight (m+1) r := by
  have p := low_pos hm hr
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := (third (by omega : 2 ≤ m+1) hr).trans
    (le_mul_of_one_le_right (low_pos (by omega) hr).le
      (le_add_of_nonneg_right (div_nonneg p.le t.le)))
  rw [gap_identity hm hr]
  refine le_trans ?_ (mul_le_mul a (ratio_low hm hr) (by positivity) (by positivity))
  field_simp
  norm_num
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightSharp
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}
theorem delta_cap (hm : 4 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r - lowWeight (m+1) r ≤ lowWeight (m+1) r * (1/(m:ℝ))^2 := by
  have pm : (4:ℝ) ≤ m := by exact_mod_cast hm
  have pr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have pos := low_pos (by omega : 2 ≤ m+1) hr
  have t : 0 < (r:ℝ)-1 := by linarith
  have d : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith
  have c : 1+lowWeight m r/((r:ℝ)-1) ≤ 91/64 := by
    have le : lowWeight m r / ((r:ℝ)-1) ≤ 27/64 := (div_le_iff₀ t).mpr
      (by linarith only [upper hm hr,pr])
    linarith only [le]
  have z : 91/64 * (1/(2*(m:ℝ)*(m-1)-1)) ≤ (1/(m:ℝ))^2 := by
    rw [← div_eq_mul_one_div,div_pow,div_le_div_iff₀ d (by positivity)]
    nlinarith only [pm,sq_nonneg ((m:ℝ)-4)]
  rw [gap_identity (by omega) hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul c (ratio_high (by omega) hr)
      (le_trans (by positivity) (ratio_low (by omega) hr)) (by norm_num)).trans z) pos.le
theorem prod_adjust (hm : 1 ≤ m) (hr : 2 ≤ r) (j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ range j, (1+adjust m r i)) ≤ (m:ℝ)*r / ((m:ℝ)*r-j) := by
  have p : 0 < (m:ℝ)*r := by positivity
  induction j with
  | zero => simp [p.ne']
  | succ j ih =>
    have a := denom hm hr (show j < m by omega)
    have b : 0 < (m:ℝ)*r-j := by linarith
    have c : 1+adjust m r j ≤ ((m:ℝ)*r-j)/((m:ℝ)*r-(j+1)) := by
      rw [adjust,← le_sub_iff_add_le',div_sub_one a.ne',
        div_le_div_iff₀ (mul_pos (by positivity) a) a]
      have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
      linarith only [mul_le_mul_of_nonneg_right h a.le,a]
    rw [prod_range_succ,Nat.cast_succ]
    have h : 0 ≤ adjust m r j := div_nonneg (by positivity) (mul_pos (by positivity) a).le
    exact (mul_le_mul (ih (by omega)) c (add_nonneg zero_le_one h) (by positivity)).trans_eq
      (by field_simp)
theorem inv_tail (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r ≤ power m * ((r:ℝ)/(r-1)) := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : (m:ℝ)*r/(m*r-m) = (r:ℝ)/(r-1) := by
    rw [show (m:ℝ)*r-m=m*(r-1) by ring,mul_div_mul_left _ _ (by positivity)]
  rw [by_marks hm hr]
  calc
    _ = ∏ i ∈ range m, ((1+1/(m:ℝ)) * (1+adjust m r i)) :=
      prod_congr rfl fun i hi => factor hm hr (mem_range.mp hi)
    _ = power m * ∏ i ∈ range m, (1+adjust m r i) := by rw [prod_mul_distrib,prod_const,card_range,power]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((prod_adjust hm hr m le_rfl).trans_eq b) (power_pos m).le
theorem tail (hk : 2 ≤ m) (hr : 2 ≤ r) :
    (1-1/(r:ℝ)) * (32/87) ≤ lowWeight m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have w : 1 ≤ k := by omega
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have s : 1/lowWeight (k+1) r ≤ 87/32 * ((r:ℝ)/(r-1)) := by
    rw [inv_b hk hr]
    exact ((sub_le_self _ (by positivity)).trans (inv_tail w hr)).trans
      (mul_le_mul_of_nonneg_right (power_upper w) (by positivity))
  have p := low_pos hk hr
  field_simp at s ⊢
  linarith only [s]
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.WeightFour
section
open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {r : ℕ}
theorem three_eq (j : ℕ) :
    lowWeight 3 (3+j) = (4*(j:ℝ)+10)/(9*j+23) := by
  apply inv_injective
  rw [← one_div,inv_b (by decide) (by omega),by_marks (m := 2) (by decide) (by omega)]
  norm_num [ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring
theorem four_eq (j : ℕ) :
    lowWeight 4 (3+j) =
      (27*(j:ℝ)^2+135*j+168)/(64*(j:ℝ)^2+325*j+411) := by
  apply inv_injective
  rw [← one_div,inv_b (by decide) (by omega),by_marks (m := 3) (by decide) (by omega)]
  norm_num [ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring
theorem four_bounds (hr : 3 ≤ r) :
    3/7 ≤ lowWeight 3 r ∧ lowWeight 3 r ≤ 4/9 ∧
    39/100 ≤ lowWeight 4 r ∧ 21/1000 ≤ lowWeight 3 r - lowWeight 4 r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [three_eq,four_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.CertStrip
section
namespace Erdos1020.Domains
structure Fraction where
  num : ℕ
  den : ℕ
  deriving Repr
def Fraction.below (a : Fraction) (n : ℕ) := a.num * n ≤ a.den
def Fraction.above (a : Fraction) (n : ℕ) := a.den ≤ a.num * n
theorem Fraction.up {a : Fraction} {m n : ℕ} (h : a.above m) (le : m ≤ n) : a.above n :=
  Nat.le_trans h (Nat.mul_le_mul_left _ le)
theorem Fraction.down {a : Fraction} {m n : ℕ} (h : a.below n) (le : m ≤ n) : a.below m :=
  Nat.le_trans (Nat.mul_le_mul_left _ le) h
structure Segment where
  lo : Fraction
  hi : Fraction
  last : ℕ
  deriving Repr
def Segment.holds (s : Segment) (n : ℕ) := s.lo.below n ∧ s.hi.above n
def valid : ℕ → List Segment → Bool
  | _, [] => false
  | n, s :: rest =>
    decide (0 < s.lo.den ∧ 0 < s.hi.den ∧ s.hi.den ≤ s.hi.num * n) &&
    if s.last == 0 then s.lo.num == 0 && rest.isEmpty
    else decide (n ≤ s.last ∧ s.lo.num * s.last ≤ s.lo.den) && valid (s.last+1) rest
theorem reaches {s : List Segment} {start n : ℕ} (checked : valid start s = true)
    (le : start ≤ n) : ∃ t ∈ s, t.holds n := by
  induction s generalizing start with
  | nil => simp [valid] at checked
  | cons t s ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
    have right := Fraction.up (a := t.hi) checked.1.2.2 le
    have v := checked.2
    split at v
    · simp only [Bool.and_eq_true,beq_iff_eq] at v
      exact ⟨t,List.mem_cons_self,⟨by simp [Fraction.below,v.1],right⟩⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases h : n ≤ t.last
    · exact ⟨t,List.mem_cons_self,⟨Fraction.down (a := t.lo) v.1.2 h,right⟩⟩
    obtain ⟨u,mem,hu⟩ := ih v.2 (by omega)
    exact ⟨u,List.mem_cons_of_mem _ mem,hu⟩
def strips : ℕ → ℕ → List (List Segment) → Bool
  | _, 0, [] => true
  | cut, n+1, l :: ls => valid cut l && strips cut n ls
  | _, _, _ => false
def EachLine (P : ℕ → ℕ → Prop) (start : ℕ) (rows : List (List Segment)) : Prop :=
  ∀ i s, rows[i]? = some s → ∀ t ∈ s, ∀ n : ℕ, t.holds n → P (start+i) n
theorem all_strips {rows : List (List Segment)} {cut start count i n : ℕ}
    (checked : strips cut count rows = true) {P : ℕ → ℕ → Prop}
    (h : EachLine P start rows) (hi : start ≤ i) (limit : i < start+count) (hn : cut ≤ n) :
    P i n := by
  have pick : ∀ j, j < count → ∃ s, rows[j]? = some s ∧ valid cut s = true := by
    clear hi limit h
    induction rows generalizing count with
    | nil =>
      cases count <;> simp [strips] at checked ⊢
    | cons l ls ih =>
      cases count with
      | zero => simp
      | succ count =>
        rw [strips,Bool.and_eq_true] at checked
        rintro (_|j) hj
        · exact ⟨l,rfl,checked.1⟩
        exact ih checked.2 j (by omega)
  obtain ⟨s,e,v⟩ := pick (i-start) (by omega)
  obtain ⟨t,mem,he⟩ := reaches v hn
  simpa only [Nat.add_sub_of_le hi] using h _ _ e t mem n he
end Erdos1020.Domains
end

-- Erdos1020General.CertMesh
section
namespace Erdos1020.Domains
structure Box where
  x0 : Fraction
  x1 : Fraction
  y0 : Fraction
  y1 : Fraction
def Box.holds (b : Box) (m r : ℕ) :=
  b.x0.below m ∧ b.x1.above m ∧ b.y0.below r ∧ b.y1.above r
def corner : Box := ⟨⟨0,1⟩,⟨1,24⟩,⟨0,1⟩,⟨1,24⟩⟩
theorem in_corner {k r : ℕ} (hk : 25 ≤ k) (hr : 24 ≤ r) : corner.holds (k-1) r := by
  simp only [Box.holds,corner,Fraction.below,Fraction.above,Nat.zero_mul,Nat.one_mul]
  omega
inductive Mesh where
  | leaf
  | x (cut : Fraction) (lo hi : Mesh)
  | y (cut : Fraction) (lo hi : Mesh)
namespace Mesh
def size : Mesh → ℕ
  | leaf => 1
  | x _ l h | y _ l h => size l + size h
def valid : Mesh → Bool
  | leaf => true
  | x a l h | y a l h => decide (0 < a.den) && valid l && valid h
def each (P : ℕ → ℕ → Prop) : Mesh → Box → Prop
  | leaf, b => ∀ k r, 25 ≤ k → 24 ≤ r → b.holds (k-1) r → P k r
  | x a l h, b => each P l {b with x1 := a} ∧ each P h {b with x0 := a}
  | y a l h, b => each P l {b with y1 := a} ∧ each P h {b with y0 := a}
theorem cover {P : ℕ → ℕ → Prop} {d : Mesh} {b : Box} {k r : ℕ}
    (hd : each P d b) (hk : 25 ≤ k) (hr : 24 ≤ r) (hb : b.holds (k-1) r) : P k r := by
  induction d generalizing b with
  | leaf => exact hd k r hk hr hb
  | x a l h il ih =>
    obtain ⟨left,right⟩ := hd
    obtain ⟨x0,x1,y0,y1⟩ := hb
    rcases Nat.le_total a.den (a.num*(k-1)) with le | le
    · exact il left ⟨x0,le,y0,y1⟩
    exact ih right ⟨le,x1,y0,y1⟩
  | y a l h il ih =>
    obtain ⟨left,right⟩ := hd
    obtain ⟨x0,x1,y0,y1⟩ := hb
    rcases Nat.le_total a.den (a.num*r) with le | le
    · exact il left ⟨x0,x1,y0,le⟩
    exact ih right ⟨x0,x1,le,y1⟩
end Mesh
structure Plan where
  four : List Segment
  varyingRows : List (List Segment)
  varyingRank : List (List Segment)
  mesh : Mesh
def Plan.valid (p : Plan) : Bool :=
  Domains.valid 24 p.four && strips 24 21 p.varyingRows &&
    strips 24 20 p.varyingRank && p.mesh.valid
def Plan.size (p : Plan) : ℕ :=
  21*21 + p.four.length + (p.varyingRows.map List.length).sum +
    (p.varyingRank.map List.length).sum + p.mesh.size
def Claims (P : ℕ → ℕ → Prop) (p : Plan) :=
  (∀ k r, 4 ≤ k → k ≤ 24 → 3 ≤ r → r ≤ 23 → P k r) ∧
  (∀ t ∈ p.four, ∀ n : ℕ, t.holds n → P 4 n) ∧
  EachLine (fun r m => P (m+1) r) 3 p.varyingRows ∧
  EachLine P 5 p.varyingRank ∧
  Mesh.each P p.mesh corner
theorem Plan.covers {p : Plan} {P : ℕ → ℕ → Prop} (hp : p.valid = true)
    (test : Claims P p) (k r : ℕ) (hk : 4 ≤ k) (hr : 3 ≤ r) : P k r := by
  simp only [Plan.valid,Bool.and_eq_true] at hp
  obtain ⟨g,f,x,y,c⟩ := test
  by_cases a : k ≤ 24
  · by_cases b : r ≤ 23
    · exact g k r hk a hr b
    have big : 24 ≤ r := by omega
    by_cases he : k = 4
    · subst k
      obtain ⟨t,mem,hit⟩ := reaches hp.1.1.1 big
      exact f t mem r hit
    exact all_strips hp.1.2 y (by omega) (by omega) big
  have large : 25 ≤ k := by omega
  by_cases b : r ≤ 23
  · have e := all_strips hp.1.1.2 x hr (by omega) (by omega : 24 ≤ k-1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using e
  have big : 24 ≤ r := by omega
  exact Mesh.cover c large big (in_corner large big)
end Erdos1020.Domains
end

-- Erdos1020General.CertLow
section
namespace Erdos1020.Domains
def lowBox0 : Mesh := (.y ⟨1,96⟩ (.x ⟨1,3072⟩ (.y ⟨1,192⟩ .leaf .leaf) (.y ⟨1,192⟩ .leaf .leaf)) (.y ⟨1,64⟩ (.x ⟨1,3072⟩ .leaf .leaf) (.y ⟨7,384⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def lowBox1 : Mesh := (.x ⟨1,1536⟩ lowBox0 (.y ⟨1,64⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨7,384⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def lowBox2 : Mesh := (.y ⟨1,32⟩ (.y ⟨11,384⟩ (.y ⟨5,192⟩ .leaf .leaf) (.y ⟨23,768⟩ .leaf .leaf)) (.y ⟨7,192⟩ (.x ⟨1,3072⟩ .leaf .leaf) (.y ⟨5,128⟩ .leaf .leaf)))
def lowBox3 : Mesh := (.y ⟨1,32⟩ (.y ⟨11,384⟩ (.y ⟨5,192⟩ .leaf .leaf) (.y ⟨23,768⟩ .leaf .leaf)) (.y ⟨7,192⟩ (.y ⟨13,384⟩ .leaf .leaf) (.y ⟨5,128⟩ .leaf .leaf)))
def lowBox4 : Mesh := (.y ⟨7,192⟩ (.y ⟨1,32⟩ .leaf (.y ⟨13,384⟩ .leaf .leaf)) (.y ⟨5,128⟩ (.y ⟨29,768⟩ .leaf .leaf) (.y ⟨31,768⟩ .leaf .leaf)))
def lowBox5 : Mesh := (.y ⟨11,384⟩ (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,64⟩ .leaf .leaf)) (.y ⟨3,128⟩ .leaf (.y ⟨5,192⟩ .leaf .leaf))) lowBox4)
def lowBox6 : Mesh := (.y ⟨5,192⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.x ⟨1,256⟩ (.y ⟨1,32⟩ .leaf .leaf) (.y ⟨1,32⟩ .leaf .leaf)))
def lowBox7 : Mesh := (.y ⟨29,768⟩ (.x ⟨1,256⟩ (.y ⟨7,192⟩ .leaf .leaf) (.y ⟨7,192⟩ .leaf .leaf)) (.y ⟨5,128⟩ (.x ⟨1,256⟩ .leaf .leaf) .leaf))
def lowBox8 : Mesh := (.x ⟨1,768⟩ (.y ⟨3,128⟩ lowBox1 (.x ⟨1,1536⟩ lowBox2 lowBox3)) (.x ⟨1,384⟩ lowBox5 (.y ⟨13,384⟩ lowBox6 lowBox7)))
def lowBox9 : Mesh := (.x ⟨1,96⟩ (.x ⟨1,128⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))) (.x ⟨5,384⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def lowBox10 : Mesh := (.x ⟨1,96⟩ (.y ⟨5,128⟩ (.y ⟨7,192⟩ .leaf .leaf) (.y ⟨31,768⟩ .leaf .leaf)) (.x ⟨5,384⟩ .leaf (.x ⟨11,768⟩ .leaf .leaf)))
def lowBox11 : Mesh := (.x ⟨7,768⟩ (.y ⟨7,192⟩ (.x ⟨1,128⟩ (.y ⟨13,384⟩ .leaf .leaf) .leaf) (.x ⟨1,128⟩ (.y ⟨5,128⟩ .leaf .leaf) .leaf)) lowBox10)
def lowBox12 : Mesh := (.x ⟨5,192⟩ (.x ⟨1,48⟩ (.y ⟨1,96⟩ (.x ⟨7,384⟩ .leaf .leaf) .leaf) (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,96⟩ (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf)) (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf))))
def lowBox13 : Mesh := (.x ⟨5,192⟩ (.x ⟨1,48⟩ (.y ⟨1,32⟩ .leaf (.y ⟨7,192⟩ .leaf .leaf)) (.y ⟨1,32⟩ .leaf .leaf)) (.y ⟨1,32⟩ (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf)) (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf))))
def lowPlan : Plan where
  four := [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨1,27⟩,⟨1,27⟩,27⟩,
      ⟨⟨1,28⟩,⟨1,28⟩,28⟩, ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨1,30⟩,⟨1,30⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨1,35⟩,⟨1,35⟩,35⟩,
      ⟨⟨1,36⟩,⟨1,36⟩,36⟩, ⟨⟨1,37⟩,⟨1,37⟩,37⟩, ⟨⟨1,38⟩,⟨1,38⟩,38⟩, ⟨⟨1,39⟩,⟨1,39⟩,39⟩,
      ⟨⟨1,40⟩,⟨1,40⟩,40⟩, ⟨⟨1,41⟩,⟨1,41⟩,41⟩, ⟨⟨1,42⟩,⟨1,42⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩,
      ⟨⟨1,44⟩,⟨1,44⟩,44⟩, ⟨⟨1,45⟩,⟨1,45⟩,45⟩, ⟨⟨1,46⟩,⟨1,46⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,49⟩,⟨1,49⟩,49⟩, ⟨⟨395,19992⟩,⟨135,6664⟩,50⟩, ⟨⟨1,51⟩,⟨1,51⟩,51⟩,
      ⟨⟨1,52⟩,⟨1,52⟩,52⟩, ⟨⟨841,45760⟩,⟨67,3520⟩,54⟩, ⟨⟨1,55⟩,⟨1,55⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,79⟩,⟨1,79⟩,79⟩, ⟨⟨1283,123872⟩,⟨1549,123872⟩,96⟩, ⟨⟨1,97⟩,⟨1,97⟩,97⟩, ⟨⟨1,98⟩,⟨1,98⟩,98⟩,
      ⟨⟨1,101⟩,⟨1,99⟩,101⟩, ⟨⟨1,102⟩,⟨1,102⟩,102⟩, ⟨⟨109,11424⟩,⟨559,57120⟩,104⟩, ⟨⟨1,105⟩,⟨1,105⟩,105⟩,
      ⟨⟨1,106⟩,⟨1,106⟩,106⟩, ⟨⟨1703,191648⟩,⟨1801,191648⟩,112⟩, ⟨⟨1,113⟩,⟨1,113⟩,113⟩, ⟨⟨1,114⟩,⟨1,114⟩,114⟩,
      ⟨⟨307,40128⟩,⟨349,40128⟩,130⟩, ⟨⟨1,131⟩,⟨1,131⟩,131⟩, ⟨⟨1,132⟩,⟨1,132⟩,132⟩, ⟨⟨1,133⟩,⟨1,133⟩,133⟩,
      ⟨⟨2143,293664⟩,⟨731,97888⟩,137⟩, ⟨⟨1,138⟩,⟨1,138⟩,138⟩, ⟨⟨1,139⟩,⟨1,139⟩,139⟩, ⟨⟨2239,320256⟩,⟨763,106752⟩,143⟩,
      ⟨⟨1,144⟩,⟨1,144⟩,144⟩, ⟨⟨1,145⟩,⟨1,145⟩,145⟩, ⟨⟨1163,171680⟩,⟨1181,171680⟩,147⟩, ⟨⟨1,148⟩,⟨1,148⟩,148⟩,
      ⟨⟨99,15370⟩,⟨311,46110⟩,155⟩, ⟨⟨1,156⟩,⟨1,156⟩,156⟩, ⟨⟨835,132288⟩,⟨65,10176⟩,158⟩, ⟨⟨1,159⟩,⟨1,159⟩,159⟩,
      ⟨⟨1,160⟩,⟨1,160⟩,160⟩, ⟨⟨1,161⟩,⟨1,161⟩,161⟩, ⟨⟨433,84480⟩,⟨313,50688⟩,195⟩, ⟨⟨1,198⟩,⟨1,196⟩,198⟩,
      ⟨⟨1,202⟩,⟨1,199⟩,202⟩, ⟨⟨809,168752⟩,⟨835,168752⟩,208⟩, ⟨⟨1,212⟩,⟨1,209⟩,212⟩, ⟨⟨1,227⟩,⟨1,213⟩,227⟩,
      ⟨⟨1,228⟩,⟨1,228⟩,228⟩, ⟨⟨1219,280896⟩,⟨1229,280896⟩,230⟩, ⟨⟨1,231⟩,⟨1,231⟩,231⟩, ⟨⟨1233,297920⟩,⟨3869,893760⟩,241⟩,
      ⟨⟨1,245⟩,⟨1,242⟩,245⟩, ⟨⟨1,265⟩,⟨1,246⟩,265⟩, ⟨⟨1,266⟩,⟨1,266⟩,266⟩, ⟨⟨533,143640⟩,⟨77,20520⟩,269⟩,
      ⟨⟨1,270⟩,⟨1,270⟩,270⟩, ⟨⟨1081,301112⟩,⟨1115,301112⟩,278⟩, ⟨⟨1,283⟩,⟨1,279⟩,283⟩, ⟨⟨1163,423472⟩,⟨1493,423472⟩,364⟩,
      ⟨⟨1,398⟩,⟨1,365⟩,398⟩, ⟨⟨0,1⟩,⟨1,399⟩,0⟩]
  varyingRows := [
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨13,384⟩,⟨5,128⟩,29⟩, ⟨⟨1,32⟩,⟨1,30⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,98⟩,⟨1,66⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩,
      ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨0,1⟩,⟨1,529⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨13,384⟩,⟨5,128⟩,29⟩, ⟨⟨1,32⟩,⟨1,30⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,51⟩,⟨1,49⟩,51⟩, ⟨⟨4,245⟩,⟨62,3185⟩,61⟩, ⟨⟨1,65⟩,⟨1,62⟩,65⟩,
      ⟨⟨1,98⟩,⟨1,66⟩,98⟩, ⟨⟨1,131⟩,⟨1,99⟩,131⟩, ⟨⟨1,396⟩,⟨1,132⟩,396⟩, ⟨⟨1,423⟩,⟨1,397⟩,423⟩,
      ⟨⟨1,6352⟩,⟨15,6352⟩,6352⟩, ⟨⟨0,1⟩,⟨1,6353⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨17,512⟩,⟨61,1536⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨17,512⟩,⟨61,1536⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩, ⟨⟨1,98⟩,⟨1,79⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩,
      ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩,
      ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩,
      ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩,
      ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩,
      ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩,
      ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩,
      ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩,
      ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩]]
  varyingRank := [
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨1,131⟩,⟨1,99⟩,131⟩, ⟨⟨1,396⟩,⟨1,132⟩,396⟩,
      ⟨⟨0,1⟩,⟨1,397⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩]]
  mesh := (.x ⟨1,192⟩ lowBox8 (.x ⟨1,64⟩ (.y ⟨1,32⟩ lowBox9 lowBox11) (.y ⟨1,48⟩ lowBox12 lowBox13)))
set_option maxHeartbeats 800000 in
theorem low_valid : lowPlan.valid = true := by decide +kernel
set_option maxHeartbeats 800000 in
theorem low_size : lowPlan.size = 982 := by decide +kernel
theorem low_covers {P : ℕ → ℕ → Prop} (h : Claims P lowPlan) :
    ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → P k r := Plan.covers low_valid h
end Erdos1020.Domains
end

