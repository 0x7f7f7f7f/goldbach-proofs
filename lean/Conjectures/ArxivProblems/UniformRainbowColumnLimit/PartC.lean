import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Hall.Basic
import Conjectures.ArxivProblems.UniformRainbowColumnLimit.PartB

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {J : Type} [Fintype I] [Fintype J] [Fintype V]

lemma pick_quarter [Nonempty V] (w : J → V → ℝ) (hw : ∀ e v, 0 ≤ w e v)
    (bound : ∀ v, ∑ e, w e v ≤ 1) :
    ∃ L : Finset J, ∃ p : J → V, Set.InjOn p ↑L ∧
      0.25 * Fintype.card J - ∑ e, gap (w e) ≤ ∑ e ∈ L, (w e (p e)-0.5) := by
  classical
  choose p _ hp using fun e => univ.exists_max_image (w e) univ_nonempty
  let L := univ.filter (fun e => 1/2 < w e (p e))
  have ge (e) (he : e ∈ L) : 1/2 < w e (p e) := (mem_filter.mp he).2
  refine ⟨L,p,?_,?_⟩
  · intro e he d hd eq
    by_contra ne
    have hle : (∑ j ∈ ({e,d} : Finset J), w j (p d)) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw _ _)).trans (bound _)
    rw [sum_pair ne] at hle
    have h1 := ge e he
    rw [eq] at h1
    linarith [ge d hd]
  · have one (e) : 0.25 - gap (w e) ≤ if 1/2 < w e (p e) then w e (p e) - 0.5 else 0 := by
      split
      · next h => nlinarith [gap_large_coeff (w e) h.le, sq_nonneg (w e (p e)-0.5)]
      · next h =>
        have s (v) : w e v ≤ 1/2 := (hp e v (mem_univ _)).trans (not_lt.mp h)
        linarith [quarter_small (w e) (hw e) s]
    have he := sum_le_sum (s := univ) fun e _ => one e
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card J : ℝ)] at he
    unfold L
    rwa [sum_filter]

variable [Nonempty I] [Nonempty V]

lemma quarter_fits (R : Rows H r I) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (hu : ∀ i v e d, v ∈ W e i → v ∈ W d i → e = d) :
    ∃ P : Finset V, ∃ Y : I → Finset V,
      P.card ≤ Fintype.card J ∧ (∀ i, Y i ⊆ P) ∧ (∀ i, Fits (R.co i) (Y i)) ∧
      0.5*(P.card:ℝ) + 0.25*Fintype.card J - (∑ e, gap (freq (W e))) ≤ av (fun i => ((Y i).card : ℝ)) := by
  classical
  have sub (i : I) e : W e i ⊆ Support (R.co i) := by
    rcases ha e i with he|he
    · simp [he]
    · exact support_mem he
  have tot (v) := (freq_sum W _ hu sub v).trans (freq_le _ _)
  obtain ⟨L,p,hp,hb⟩ := pick_quarter (fun e => freq (W e)) (fun _ _ => freq_ge _ _) tot
  let X (i) := L.filter fun e => p e ∈ W e i
  refine ⟨L.image p,fun i => (X i).image p,card_image_le.trans (card_le_univ _),
    fun i => image_mono p (filter_subset _ _),pick_fits R W ha hu p L,?_⟩
  have c (i) : (((X i).image p).card : ℝ) = ∑ e ∈ L, inc (W e i) (p e) := by
    rw [card_image_of_injOn (hp.mono (show (↑(X i) : Set J) ⊆ ↑L from filter_subset _ _))]
    simp [X,inc]
  simp only [c,av_sum]
  rw [card_image_of_injOn hp]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hb
  change _ ≤ ∑ e ∈ L, freq (W e) (p e)
  linarith

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real Layers
variable {V : Type} [DecidableEq V] [Fintype V] {n b : ℕ}

lemma edge_count (D : Layers V n b) (v : V) :
    av (flag D.mid) ≤ av (fun S =>
      (flag D.top S + flag D.next S) * spin v S) := by
  apply sum_along v
  intro S hs
  have h := D.edge (turn_more hs)
  simp only [spin,turn_mem,hs,↓reduceIte,not_false_eq_true]
  unfold height at h
  linarith

def bal (S : Finset V) := ∑ v, spin v S

lemma sum_boundary (D : Layers V n b) :
    (Fintype.card V : ℝ) * ((n:ℝ)/2^Fintype.card V) ≤
    av (fun S => flag D.top S * bal S) + av (fun S => flag D.next S * bal S) := by
  have h := sum_le_sum (s := (univ : Finset V)) fun v _ => edge_count D v
  rw [sum_const,card_univ,nsmul_eq_mul,← av_sum] at h
  have e : av (flag D.mid) = (n:ℝ)/2^Fintype.card V := by
    unfold flag
    rw [av_indicator,D.card_mid,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  rw [e] at h
  simp only [← mul_sum] at h
  simp only [add_mul,av_add] at h
  exact h

lemma bal_mgf (c : ℝ) :
    av (fun S : Finset V => exp (c*bal S)) ≤ exp (Fintype.card V*c^2/2) := by
  have he (S : Finset V) : c * bal S = form (fun _ => c) S := (mul_sum _ _ _)
  simp only [he]
  have h := bounded_mgf (form_diff (V := V) (fun _ => c))
  simpa only [form_av,zero_add,sq_abs,sum_const,card_univ,nsmul_eq_mul] using h

lemma exp_pay {t : ℕ} : (4:ℝ)^t * exp (-(3/2:ℝ)*t) ≤ 1 := by
  have hx : (4:ℝ) ≤ exp (3/2) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3/2 by norm_num) 5)
    norm_num [sum_range_succ,Nat.factorial]
  rw [neg_mul,Real.exp_neg,mul_inv_le_iff₀ (exp_pos _),one_mul,mul_comm (3/2:ℝ),
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) hx _

lemma small_event (s : Finset (Finset V)) {t r : ℕ} (ht : t ≤ r)
    (h : 4^t * s.card ≤ 2^Fintype.card V)
    {c : ℝ} (hc : (Fintype.card V : ℝ)*c^2 = r+1) :
    (4:ℝ)^t*c * av (fun S => flag s S * bal S) ≤ 2*(r+1:ℝ) := by
  let B : ℝ := 2*(r+1:ℝ)
  have tang (S : Finset V) :
      c * (flag s S * bal S) ≤ (B-1) * flag s S + exp (-B)*exp (c*bal S) := by
    rw [← Real.exp_add]
    by_cases hs : S ∈ s
    · rw [flag,ite_eq_left hs]
      linarith [add_one_le_exp (-B + c*bal S)]
    · simp only [flag,ite_eq_right hs,mul_zero,zero_mul,zero_add]
      exact (exp_pos _).le
  have he := av_mono tang
  rw [av_mul,av_add,av_mul,av_mul] at he
  have hp : (4:ℝ)^t*av (flag s) ≤ 1 := by
    unfold flag
    rw [av_indicator,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
      div_le_one (by positivity)]
    exact_mod_cast h
  have k := bal_mgf (V := V) c
  rw [hc] at k
  have cost : (4:ℝ)^t*(exp (-B)*av (fun S : Finset V => exp (c*bal S))) ≤ 1 := by
    apply le_trans _ (exp_pay (t := t))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left k (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    unfold B
    have e : (t:ℝ) ≤ r := by exact_mod_cast ht
    linarith
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_add,show (4:ℝ)^t*((B-1)*av (flag s)) = (B-1)*(4^t*av (flag s)) by ring]
  have base : 0 ≤ B-1 := by unfold B; linarith
  change _ ≤ B
  linarith [mul_le_mul_of_nonneg_left hp base]

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real Layers
variable {V : Type} [DecidableEq V] [Fintype V] {n b t r : ℕ}

lemma sparse_aux (D : Layers V n b) (ht : t ≤ r) (h : 4^t*b ≤ 2^Fintype.card V)
    {c : ℝ} (hc : (Fintype.card V : ℝ)*c^2 = r+1) (hp : 0 ≤ c) :
    (4:ℝ)^t * ((Fintype.card V : ℝ)*c) * ((n:ℝ)/2^Fintype.card V) ≤ 4*(r+1:ℝ) := by
  have hs (s : Finset (Finset V)) (hsub : s ⊆ D.top) :
      (4:ℝ)^t*c * av (fun S => flag s S * bal S) ≤ 2*(r+1:ℝ) :=
    small_event s ht ((Nat.mul_le_mul_left _ ((card_le_card hsub).trans D.bound)).trans h) hc
  calc
    _ = (4:ℝ)^t*c *((Fintype.card V : ℝ)*((n:ℝ)/2^Fintype.card V)) := by ring
    _ ≤ _ := by
      have work := mul_le_mul_of_nonneg_left (sum_boundary D)
        (show (0:ℝ) ≤ 4^t*c by positivity)
      rw [mul_add] at work
      linarith [hs D.top Subset.rfl,hs D.next D.sub]

lemma sparse_width (D : Layers V n b) (ht : t ≤ r)
    (h : 4^t*b ≤ 2^Fintype.card V) :
    (4:ℝ)^t * √(Fintype.card V : ℝ) * n ≤ 4*√(r+1:ℝ)*2^Fintype.card V := by
  rcases eq_or_ne (Fintype.card V) 0 with hm|hm
  · rw [hm,Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_mul]
    positivity
  have hm' : (0 : ℝ) < Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hp : (0 : ℝ) < r+1 := by positivity
  let c := √(r+1:ℝ) / √(Fintype.card V : ℝ)
  have hc : (Fintype.card V : ℝ)*c^2 = r+1 := by
    unfold c
    rw [div_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hm'.le]
    field_simp
  have eq : (Fintype.card V : ℝ)*c = √(Fintype.card V : ℝ)*√(r+1:ℝ) := by
    unfold c
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    nlinarith [congrArg (fun x => x * √(r+1:ℝ)) (Real.sq_sqrt hm'.le)]
  have le := sparse_aux D ht h hc (by unfold c; positivity)
  rw [eq,← mul_div_assoc,div_le_iff₀ (by positivity)] at le
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < √(r+1:ℝ) by positivity)
  calc
    _ = _ := show (4:ℝ)^t * √(Fintype.card V : ℝ) * n * √(r+1:ℝ) =
      4^t * (√(Fintype.card V : ℝ) * √(r+1:ℝ)) * n by ring
    _ ≤ _ := le
    _ = _ := by
      rw [show (4:ℝ) * √(r+1:ℝ) * 2^Fintype.card V * √(r+1:ℝ) =
        4 * (√(r+1:ℝ))^2 * 2^Fintype.card V by ring,Real.sq_sqrt hp.le]

variable {I : Type} [Fintype I] {H : Finset (Finset V)} {T : Finset V}

theorem Rows.pins (R : Rows H r I) (ht : T.card ≤ r)
    (h : ∀ i, Fits (R.co i) T) :
    (4:ℝ)^T.card * √(Fintype.card V : ℝ) *
      (Fintype.card I * ((r-T.card).choose ((r-T.card)/2) : ℝ)) ≤
      4*√(r+1:ℝ)*2^Fintype.card V := by
  obtain ⟨c,hc,⟨D⟩⟩ := R.layers ht h
  simpa only [Nat.cast_mul] using sparse_width D ht hc

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {C : I → Finset (Finset V)} {H : Finset (Finset V)} {f : Finset V → I}

structure Assigned (C : I → Finset (Finset V)) (H : Finset (Finset V)) (f : Finset V → I) : Prop where
  distinct : Set.InjOn f H
  valid : ∀ E ∈ H, E ∈ C (f E)

def Rainbow (C : I → Finset (Finset V)) (n : ℕ) : Prop :=
  ∃ H : Finset (Finset V), H.card = n ∧ Packing H ∧ ∃ f, Assigned C H f

omit [DecidableEq V] [DecidableEq I] in
lemma Assigned.restrict (a : Assigned C H f) {s : Finset (Finset V)} (hs : s ⊆ H) :
    Assigned C s f := ⟨a.distinct.mono (coe_subset.mpr hs),fun E he => a.valid E (hs he)⟩

omit [DecidableEq V] [DecidableEq I] in
lemma Assigned.change {G : I → Finset (Finset V)} (a : Assigned C H f) (h : ∀ i, C i ⊆ G i) :
    Assigned G H f := ⟨a.distinct,fun E he => h _ (a.valid E he)⟩

lemma Assigned.includeBlock {i : I} {X : Finset V} (a : Assigned C H f) (h : X ∈ C i)
    (he : X ∉ H) (hi : i ∉ H.image f) :
    Assigned C (insert X H) (Function.update f X i) ∧
      (insert X H).image (Function.update f X i) = insert i (H.image f) := by
  have ne (Y) (hy : Y ∈ H) : Y ≠ X := by rintro rfl; contradiction
  have out (Y) (hy : Y ∈ H) : f Y ≠ i := fun e => hi (mem_image.mpr ⟨Y,hy,e⟩)
  constructor
  · constructor
    · intro Y hy Z hz eq
      rcases mem_insert.mp hy with hxy|hy <;> rcases mem_insert.mp hz with hxz|hz
      · exact hxy.trans hxz.symm
      · subst Y
        rw [Function.update_self,Function.update_of_ne (ne _ hz)] at eq
        exact False.elim (out _ hz eq.symm)
      · subst Z
        rw [Function.update_of_ne (ne _ hy),Function.update_self] at eq
        exact False.elim (out _ hy eq)
      · rw [Function.update_of_ne (ne _ hy),Function.update_of_ne (ne _ hz)] at eq
        exact a.distinct hy hz eq
    · intro Y hy
      rcases mem_insert.mp hy with rfl|hy
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne _ hy)]
        exact a.valid _ hy
  · rw [image_insert,Function.update_self]
    congr 1
    exact image_congr fun Y hy => Function.update_of_ne (ne _ hy) _ _

theorem representatives [Nonempty I] (s : Finset I) (C : I → Finset (Finset V)) :
    ∃ H : Finset (Finset V), ∃ f : Finset V → I,
      Assigned C H f ∧ H.image f ⊆ s ∧ IsAntichain (· ⊆ ·) (↑H : Set (Finset V)) ∧
      ∀ i ∈ s, i ∉ H.image f → ∀ X ∈ C i, ∃ E ∈ H, E ⊆ X := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    by_cases hn : (s.biUnion C).Nonempty
    · obtain ⟨X,hx,small⟩ := exists_min_image _ Finset.card hn
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hx
      let G (j : I) := (C j).filter (fun E => ¬X ⊆ E)
      obtain ⟨H,f,a,hf,ant,cov⟩ := ih (s.erase i) (erase_ssubset hi) G
      have sub (j : I) : G j ⊆ C j := filter_subset _ _
      have off : i ∉ H.image f := fun h => (mem_erase.mp (hf h)).1 rfl
      have no (Y) (hy : Y ∈ H) : ¬X ⊆ Y := (mem_filter.mp (a.valid Y hy)).2
      have ne : X ∉ H := fun h => no X h (Subset.refl _)
      obtain ⟨rep,hrep⟩ := (a.change sub).includeBlock hc ne off
      refine ⟨_,_,rep,?_,?_,?_⟩
      · rw [hrep,insert_subset_iff]
        exact ⟨hi,hf.trans (erase_subset _ _)⟩
      · intro Y hy Z hz hne hle
        rcases mem_insert.mp hy with hxy|hy <;> rcases mem_insert.mp hz with hxz|hz
        · exact hne (hxy.trans hxz.symm)
        · subst Y
          exact no _ hz hle
        · subst Z
          have hY := mem_biUnion.mpr ⟨f Y,(mem_erase.mp (hf (mem_image_of_mem f hy))).2,
            sub _ (a.valid Y hy)⟩
          exact hne (eq_of_subset_of_card_le hle (small Y hY))
        · exact ant hy hz hne hle
      · intro j hj he Y hy
        rw [hrep,mem_insert,not_or] at he
        by_cases hs : X ⊆ Y
        · exact ⟨X,mem_insert_self _ _,hs⟩
        obtain ⟨E,hE,hsub⟩ := cov j (mem_erase.mpr ⟨he.1,hj⟩) he.2 Y (mem_filter.mpr ⟨hy,hs⟩)
        exact ⟨E,mem_insert_of_mem hE,hsub⟩
    · refine ⟨∅,fun _ => Classical.arbitrary I,⟨by simp,by simp⟩,by simp,by simp,?_⟩
      intro i hi _ X hx
      exact False.elim (hn ⟨X,mem_biUnion.mpr ⟨i,hi,hx⟩⟩)

variable {r g : ℕ}

omit [DecidableEq I] in
lemma Assigned.zero (a : Assigned C H f) (hn : ¬Rainbow C (r+2)) :
    ¬Can H (r+2) ∅ := by
  rintro ⟨s,hs,he,hp,_⟩
  exact hn ⟨s,he,hp,f,a.restrict hs⟩

lemma Assigned.one (a : Assigned C H f) (hn : ¬Rainbow C (r+2))
    {i : I} (hi : i ∉ H.image f) {X : Finset V} (hx : X ∈ C i) (hx' : X.Nonempty) :
    ¬Can H (r+1) X := by
  rintro ⟨s,hs,he,hp,hd⟩
  have ex : X ∉ s := by
    obtain ⟨v,hv⟩ := hx'
    intro he
    exact disjoint_left.mp hd (support_mem he hv) hv
  have no : i ∉ s.image f := fun h => hi (image_mono f hs h)
  exact hn ⟨insert X s,by rw [card_insert_of_notMem ex,he],
    (insert_packing ex).mpr ⟨hp,hd.symm⟩,_,((a.restrict hs).includeBlock hx ex no).1⟩

lemma Assigned.two (a : Assigned C H f) (hn : ¬Rainbow C (r+2))
    {i j : I} (hi : i ∉ H.image f) (hj : j ∉ H.image f) (he : i ≠ j)
    {X Y : Finset V} (hx : X ∈ C i) (hy : Y ∈ C j)
    (hx' : X.Nonempty) (hy' : Y.Nonempty) (d : Disjoint X Y) :
    ¬Can H r (X ∪ Y) := by
  rintro ⟨s,hs,hc,hp,hd⟩
  obtain ⟨dx,dy⟩ := disjoint_union_right.mp hd
  have ex : X ∉ s := by
    obtain ⟨v,hv⟩ := hx'
    intro h
    exact disjoint_left.mp dx (support_mem h hv) hv
  have d' : Disjoint Y (Support (insert X s)) := by
    have e : Support (insert X s) = X ∪ Support s := by simp [Support]
    rw [e,disjoint_union_right]
    exact ⟨d.symm,dy.symm⟩
  have ey : Y ∉ insert X s := by
    obtain ⟨v,hv⟩ := hy'
    intro h
    exact disjoint_left.mp d' hv (support_mem h hv)
  have no : i ∉ s.image f := fun h => hi (image_mono f hs h)
  obtain ⟨b,eb⟩ := (a.restrict hs).includeBlock hx ex no
  have nj : j ∉ (insert X s).image (Function.update f X i) := by
    rw [eb,mem_insert,not_or]
    exact ⟨he.symm,fun h => hj (image_mono f hs h)⟩
  exact hn ⟨insert Y (insert X s),by rw [card_insert_of_notMem ey,card_insert_of_notMem ex,hc],
    (insert_packing ey).mpr ⟨(insert_packing ex).mpr ⟨hp,dx.symm⟩,d'⟩,_,(b.includeBlock hy ey nj).1⟩

omit [DecidableEq V] in
lemma small_width [Fintype V] (h : IsAntichain (· ⊆ ·) (↑H : Set (Finset V)))
    (hg : g ≤ Fintype.card V / 2) (hh : ∀ E ∈ H, E.card ≤ g) :
    H.card ≤ (Fintype.card V).choose g := by
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ Fintype.card V / 2) :
      (Fintype.card V).choose i ≤ (Fintype.card V).choose j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j he ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have pos : 0 < ((Fintype.card V).choose g : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum : (∑ _E ∈ H, ((Fintype.card V).choose g : ℚ)⁻¹) ≤ 1 := by
    apply le_trans _ (lubell_yamamoto_meshalkin_inequality_sum_inv_choose h)
    exact sum_le_sum fun E he => inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ E)))
      (Nat.mono_cast (mono _ g (hh E he) hg))
  rw [sum_const,nsmul_eq_mul,mul_inv_le_iff₀' pos,mul_one] at hsum
  exact_mod_cast hsum

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {S H U : Finset (Finset V)} {g r t : ℕ}

def small (g : ℕ) (S : Finset (Finset V)) := S.filter (fun X => X.card ≤ g)

omit [DecidableEq V] in
lemma Large.live (h : Large H) {E : Finset V} (he : E ∈ H) : E.Nonempty :=
  one_le_card.mp ((show 1 ≤ 2 by decide).trans (h E he))

lemma Large.shrink (h : Large H) (hp : Packing U) (cov : ∀ X ∈ U, ∃ E ∈ H, E ⊆ X) :
    ∃ T ⊆ H, T.card = U.card ∧ Packing T ∧ Support T ⊆ Support U ∧ pairs U ⊆ pairs T := by
  classical
  have get (X : Finset V) : ∃ E, X ∈ U → E ∈ H ∧ E ⊆ X := by
    by_cases hx : X ∈ U
    · obtain ⟨E,he⟩ := cov X hx
      exact ⟨E,fun _ => he⟩
    · exact ⟨X,by simp [hx]⟩
  choose f hf using get
  have inj : Set.InjOn f U := by
    intro X hx Y hy he
    by_contra hn
    obtain ⟨x,hx'⟩ := h.live (hf X hx).1
    exact disjoint_left.mp (hp hx hy hn) ((hf X hx).2 hx') ((hf Y hy).2 (he ▸ hx'))
  refine ⟨U.image f,image_subset_iff.mpr (fun X hx => (hf X hx).1),
    card_image_of_injOn inj,?_,?_,?_⟩
  · intro X hx Y hy ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    exact (hp ha hb (fun e => ne (congrArg f e))).mono (hf A ha).2 (hf B hb).2
  · apply biUnion_subset_iff_forall_subset.mpr
    intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact (hf A ha).2.trans (support_mem ha)
  · intro X hx
    obtain ⟨hX,hc⟩ := mem_filter.mp hx
    have eq := eq_of_subset_of_card_le (hf X hX).2 (hc.le.trans (h _ (hf X hX).1))
    exact mem_filter.mpr ⟨mem_image.mpr ⟨X,hX,eq⟩,hc⟩

lemma many_small [Fintype V] (h : Large S) (hp : Packing S) (he : S.card = r+2)
    (hg : 2 ≤ g) (bound : Fintype.card V + 2 < 2*r + 3*g + 3) :
    r ≤ (small g S).card := by
  have total : (∑ E ∈ S, E.card) ≤ Fintype.card V := by
    have hm := card_le_univ (Support S)
    rw [Support,card_biUnion hp] at hm
    exact hm
  have cost : ∑ E ∈ S, (2 + (g-1) * if E.card ≤ g then 0 else 1) ≤ Fintype.card V := by
    apply le_trans _ total
    apply sum_le_sum
    intro E hE
    have := h E hE
    split <;> simp <;> omega
  let p (X : Finset V) := X.card ≤ g
  have ff : ∑ E ∈ S, (if E.card ≤ g then 0 else 1 : ℕ) =
      (S.filter fun E => ¬p E).card := by
    simpa only [p,ite_not,Nat.cast_id] using sum_boole (R := ℕ) (fun E => ¬p E) S
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,ff] at cost
  have eq : (small g S).card + (S.filter fun E => ¬p E).card = S.card :=
    card_filter_add_card_filter_not p
  by_contra hn
  have three : 3 ≤ (S.filter fun E => ¬p E).card := by omega
  have := Nat.mul_le_mul_left (g-1) three
  omega

lemma few_small (h : Large H) (hp : Packing S) (he : S.card = r+2)
    (cov : ∀ X ∈ small g S, ∃ E ∈ H, E ⊆ X) (one : ∀ X ∈ S, ¬Can H (r+1) X) :
    (small g S).card ≤ r := by
  by_contra hn
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show r+1 ≤ (small g S).card by omega)
  have sub : U ⊆ S := hu.trans (filter_subset _ _)
  have diff : ¬ S ⊆ U := fun h => by have := card_le_card h; omega
  obtain ⟨X,hx,off⟩ := not_subset.mp diff
  obtain ⟨T,ht,ct,pt,dt,_⟩ := h.shrink (hp.restrict sub) (fun E hE => cov E (hu hE))
  have d : Disjoint (Support U) X := by
    rw [Support,disjoint_biUnion_left]
    exact fun Y hy => hp (sub hy) hx (by rintro rfl; contradiction)
  exact one X hx ⟨T,ht,ct.trans hc,pt,d.mono_left dt⟩

lemma get_sides (h : Large H) (hp : Packing S) (he : S.card = r+2)
    (hg : 2 ≤ g) (ht : t ≤ (pairs S).card)
    (cov : ∀ X ∈ small g S, ∃ E ∈ H, E ⊆ X) (hm : (small g S).card = r) :
    ∃ A : Bool → Finset V, (∀ b, A b ∈ S) ∧
      Disjoint (A false) (A true) ∧ Rich H r t (A false ∪ A true) := by
  let U := small g S
  have sub : U ⊆ S := filter_subset _ _
  have ct : (S \ U).card = 2 := by rw [card_sdiff_of_subset sub,he,hm]; omega
  obtain ⟨X,Y,ne,e⟩ := card_eq_two.mp ct
  have hx : X ∈ S \ U := by simp [e]
  have hy : Y ∈ S \ U := by simp [e]
  obtain ⟨hsx,offx⟩ := mem_sdiff.mp hx
  obtain ⟨hsy,offy⟩ := mem_sdiff.mp hy
  obtain ⟨T,hs,hc,hp',hd,hpairs⟩ := h.shrink (hp.restrict sub) cov
  have same : pairs S ⊆ pairs U := by
    intro Z hz
    obtain ⟨hh,ee⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,ee.le.trans hg⟩,ee⟩
  let A (b : Bool) := if b then Y else X
  refine ⟨A,fun b => by cases b; exact hsx; exact hsy,hp hsx hsy ne,T,hs,hc.trans hm,hp',?_,
    ht.trans (card_le_card (same.trans hpairs))⟩
  apply Disjoint.mono_left hd
  change Disjoint (Support U) (X ∪ Y)
  rw [Support,disjoint_biUnion_left]
  intro Z hz
  exact disjoint_union_right.mpr ⟨hp (sub hz) hsx (by rintro rfl; contradiction),
    hp (sub hz) hsy (by rintro rfl; contradiction)⟩

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r t d q g : ℕ}

def center (n : ℕ) := n.choose (n/2)

def firstCap (m r q : ℕ) :=
  (2*q + if q ≤ r then 1 else 0) * center (m-2*q) / 2

def secondCap (m r t q : ℕ) :=
  bands q t * center (m-2*q) / (2 * center (r-t))

def spareCap (m r t : ℕ) :=
  (Icc t (r+1)).sup (fun q => min (firstCap m r q) (secondCap m r t q))

def cap (d r t : ℕ) :=
  (d+r+2).choose ((d-r+4)/3) + spareCap (d+r+2) r t

lemma center_pos (n : ℕ) : 0 < center n := Nat.choose_pos (Nat.div_le_self _ _)

lemma maximum_pairs (hz : ¬Can H (r+2) ∅) :
    ∃ q ≤ r+1, IsGreatest {n | Can (pairs H) n ∅} q := by
  classical
  let G := (Iic (r+1)).filter fun j => Can (pairs H) j ∅
  have non : G.Nonempty := by
    exact ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (by omega),∅,by simp [Packing,Support]⟩⟩
  obtain ⟨q,hq,maxq⟩ := G.exists_max_image id non
  refine ⟨q,mem_Iic.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2,?_⟩
  intro j hj
  apply maxq j
  refine mem_filter.mpr ⟨mem_Iic.mpr ?_,hj⟩
  by_contra hn
  obtain ⟨s,hs,he,hp,_⟩ := hj
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (show r+2 ≤ s.card by omega)
  exact hz ⟨u,hu.trans (hs.trans (filter_subset _ _)),hc,hp.restrict hu,by simp⟩

variable [Fintype V] [Fintype I]

theorem spare_cap (h : Large H) (hz : ¬Can H (r+2) ∅)
    (ht : t ≤ r) (A : I → Bool → Finset V) (hne : ∀ i b, (A i b).Nonempty)
    (ha : ∀ i b, ¬Can H (r+1) (A i b))
    (good : ∀ i, Disjoint (A i false) (A i true) ∧ Rich H r t (A i false ∪ A i true))
    (bad : ∀ i j, i ≠ j → ∀ b c, Disjoint (A i b) (A j c) → ¬Can H r (A i b ∪ A j c)) :
    Fintype.card I ≤ spareCap (Fintype.card V) r t := by
  by_cases hi : 0 < Fintype.card I
  · obtain ⟨q,hq,hm⟩ := maximum_pairs hz
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
    obtain ⟨_,_,_,_,_,s,hs,he,hp,_⟩ := (good i).2.extract
    have hmin : t ≤ q := hm.2 ⟨s,hs,he,hp,by simp⟩
    apply le_sup_of_le (mem_Icc.mpr ⟨hmin,hq⟩)
    apply le_min
    · rw [firstCap,Nat.le_div_iff_mul_le (by decide),mul_comm]
      exact two_sides h hm hz A hne ha (fun j => ⟨(good j).1,(good j).2.can⟩) bad
    · rw [secondCap,Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (center_pos _)),
        ← mul_assoc,mul_comm (Fintype.card I)]
      exact mixed_sides h hm ht A hne good bad
  · omega

variable [DecidableEq I] {C : I → Finset (Finset V)} {f : Finset V → I}

lemma rest_cost (a : Assigned C H f) (h : Large H) (hn : ¬Rainbow C (r+2))
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hg : 2 ≤ g) (bound : Fintype.card V + 2 < 2*r + 3*g + 3)
    (ht : t ≤ r) (pairs_in : ∀ i, t ≤ (pairs (C i)).card)
    (cov : ∀ i, i ∉ H.image f → ∀ X ∈ small g (C i), ∃ E ∈ H, E ⊆ X) :
    (univ \ H.image f).card ≤ spareCap (Fintype.card V) r t := by
  let J := ↥(univ \ H.image f)
  have off (i : J) : i.val ∉ H.image f := (mem_sdiff.mp i.property).2
  have one (i : J) (X : Finset V) (hx : X ∈ C i.val) : ¬Can H (r+1) X :=
    a.one hn (off i) hx ((hl _).live hx)
  have size (i : J) : (small g (C i.val)).card = r :=
    le_antisymm (few_small h (hp _) (hc _) (cov _ (off i)) (one i))
      (many_small (hl _) (hp _) (hc _) hg bound)
  choose A ha hd hr using fun i : J =>
    get_sides h (hp i.val) (hc _) hg (pairs_in _) (cov _ (off i)) (size i)
  rw [← Fintype.card_coe]
  exact spare_cap h (a.zero hn) ht A (fun i b => (hl _).live (ha i b))
    (fun i b => one i _ (ha i b)) (fun i => ⟨hd i,hr i⟩)
    (fun i j he b c => a.two hn (off i) (off j) (mt Subtype.ext he)
      (ha i b) (ha j c) ((hl _).live (ha i b)) ((hl _).live (ha j c)))

theorem column_bound (hm : Fintype.card V = d+r+2) (hr : r+2 ≤ d)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (ht : t ≤ r) (pairs_in : ∀ i, t ≤ (pairs (C i)).card)
    (hn : ¬Rainbow C (r+2)) : Fintype.card I ≤ cap d r t := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    let g := (d-r+4)/3
    let S := fun i => small g (C i)
    obtain ⟨H,f,a,sub,anti,cov⟩ := representatives univ S
    have valid : Assigned C H f := a.change (fun _ => filter_subset _ _)
    have h : Large H := fun E he => hl _ E (valid.valid E he)
    have hg : 2 ≤ g := by unfold g; omega
    have bound : Fintype.card V + 2 < 2*r + 3*g + 3 := by unfold g; omega
    have used := small_width anti (show g ≤ Fintype.card V/2 by unfold g; omega)
      (fun E he => (mem_filter.mp (a.valid E he)).2)
    have rest := rest_cost valid h hn hc hp hl hg bound ht pairs_in (fun i => cov i (mem_univ _))
    have total := card_sdiff_add_card_eq_card sub
    rw [card_image_of_injOn a.distinct,card_univ] at total
    rw [hm] at used rest
    change Fintype.card I ≤ (d+r+2).choose g + spareCap (d+r+2) r t
    omega
  · omega

theorem rainbow_of_cap (hm : Fintype.card V = d+r+2) (hr : r+2 ≤ d)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (ht : t ≤ r) (pairs_in : ∀ i, t ≤ (pairs (C i)).card)
    (big : cap d r t < Fintype.card I) : Rainbow C (r+2) := by
  by_contra hn
  exact big.not_ge (column_bound hm hr hc hp hl ht pairs_in hn)

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

variable {d n k : ℕ}

def target (d : ℕ) := (d+1).choose (d/2)

lemma target_pos (d : ℕ) : 0 < target d := Nat.choose_pos (by omega)

lemma center_even (k : ℕ) : center (2*k) = (2*k).choose k := by
  rw [center,show 2*k/2 = k by omega]

lemma center_odd (k : ℕ) : center (2*k+1) = (2*k+1).choose k := by
  rw [center,show (2*k+1)/2 = k by omega]

lemma center_up (k : ℕ) : center (2*k+2) = 2 * center (2*k+1) := by
  rw [center,show (2*k+2)/2 = k+1 by omega,center_odd,Nat.choose_succ_succ']
  have e := Nat.choose_symm (n := 2*k+1) (k := k) (by omega)
  rw [show 2*k+1-k = k+1 by omega] at e
  omega

lemma center_ratio (k : ℕ) : (k+1) * center (2*k+2) = (4*k+2) * center (2*k) := by
  rw [center_up,center_even,center_odd]
  have e := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at e
  nlinarith

lemma center_budget (k : ℕ) :
    2 ^ k ≤ (k+1) * center k := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (k+1), center k := sum_le_sum fun i _ => Nat.choose_le_middle i k
    _ = _ := by simp

lemma center_double (n : ℕ) : 2 * center n ≤ center (n+2) := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd n
  · rw [show n = 2*k by omega]
    apply le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [center_ratio]
    nlinarith
  · rw [hk]
    have h := center_ratio (k+1)
    rw [show 2*(k+1) = 2*k+2 by omega,center_up k,
      show 2*k+2+2 = 2*(k+1)+2 by omega,center_up (k+1)] at h
    rw [show 2*k+1+2 = 2*(k+1)+1 by omega]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(k+1+1) by omega)
    nlinarith

lemma center_step (n : ℕ) : center (n+1) ≤ 2 * center n := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd n
  · rw [show n = 2*k by omega,center_odd,center_even]
    have h := Nat.choose_mul_succ_eq (2*k) k
    rw [show 2*k+1-k = k+1 by omega] at h
    apply le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    nlinarith
  · rw [hk,center_up]

lemma center_quad (n : ℕ) : center (n+2) ≤ 4 * center n := by
  have h : center (n+2) ≤ 2 * center (n+1) := center_step (n+1)
  have := center_step n
  omega

lemma even_compare (k : ℕ) (hn : 0 < n) (hle : n ≤ 2*k) :
    2*n*2^(2*k-n) * center n ≤ (2*k+n) * center (2*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega]
    by_cases small : n ≤ 2*k
    · have base := ih small
      apply le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
      rw [show 2*k+2-n = (2*k-n)+2 by omega,pow_add]
      calc
        _ = 2*n*2^(2*k-n)*center n * (4*(k+1)) := by ring
        _ ≤ (2*k+n)*center (2*k) * (4*(k+1)) := Nat.mul_le_mul_right _ base
        _ = (2*k+n)*(4*(k+1))*center (2*k) := by ring
        _ ≤ (2*k+2+n)*(4*k+2)*center (2*k) :=
          Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by rw [mul_assoc (2*k+2+n),← center_ratio]; ring
    · rcases (show n = 2*k+1 ∨ n = 2*k+2 by omega) with hn|hn
      · rw [hn,show 2*k+2-(2*k+1) = 1 by omega,pow_one,center_up]
        nlinarith
      · rw [hn,Nat.sub_self,pow_zero]
        exact le_of_eq (by ring)

lemma even_target (k : ℕ) : center (2*k+2) = 2 * target (2*k) := by
  rw [center_up,center_odd,target,show 2*k/2 = k by omega]

lemma odd_target (k : ℕ) : (2*k+2) * center (2*k+2) = (2*k+4) * target (2*k+1) := by
  rw [center,show (2*k+2)/2 = k+1 by omega,target,show (2*k+1)/2 = k by omega]
  have h := Nat.choose_succ_right_eq (2*k+2) k
  rw [show 2*k+2-k = k+2 by omega] at h
  nlinarith

theorem target_compare (hn : 0 < n) (hle : n ≤ d+1) :
    2*n*(d+1)*2^(d+1-n) * center n ≤ (d+3)*(d+1+n) * target d := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd d
  · rw [show d = 2*k by omega]
    have e := even_compare (k+1) hn (by omega)
    rw [show 2*(k+1) = 2*k+2 by omega,even_target,
      show 2*k+2-n = (2*k+1-n)+1 by omega,pow_succ] at e
    have e' : 2*n*2^(2*k+1-n)*center n ≤ (2*k+2+n)*target (2*k) := by linarith
    calc
      _ = 2*n*2^(2*k+1-n)*center n * (2*k+1) := by ring
      _ ≤ (2*k+2+n)*target (2*k)*(2*k+1) := Nat.mul_le_mul_right _ e'
      _ = (2*k+1)*(2*k+2+n)*target (2*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  · rw [hk]
    have e := even_compare (k+1) hn (by omega)
    rw [show 2*(k+1) = 2*k+2 by omega] at e
    calc
      _ = 2*n*2^(2*k+2-n)*center n*(2*k+2) := by ring
      _ ≤ (2*k+2+n)*center (2*k+2)*(2*k+2) := Nat.mul_le_mul_right _ e
      _ = (2*k+2+n)*((2*k+2)*center (2*k+2)) := by ring
      _ = _ := by rw [odd_target]; ring

lemma target_growth (hd : 66 ≤ d) : 68 * target d ≤ 35 * target (d+1) := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd d
  · rw [show d = 2*k by omega,target,target,show (2*k+1)/2 = k by omega,show 2*k/2 = k by omega]
    have e := Nat.choose_mul_succ_eq (2*k+1) k
    rw [show 2*k+1+1-k = k+2 by omega] at e
    apply le_of_mul_le_mul_right _ (show 0 < k+2 by omega)
    calc
      _ = (2*k+1).choose k*(68*(k+2)) := by ring
      _ ≤ (2*k+1).choose k*((2*k+1+1)*35) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← mul_assoc,e]; ring
  · rw [hk,target,target,show (2*k+1)/2 = k by omega,show (2*k+1+1)/2 = k+1 by omega]
    rw [Nat.choose_succ_succ']
    have h : (2*k+1+1).choose k ≤ (2*k+1+1).choose (k+1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    omega

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

lemma even_floor (k : ℕ) :
    4^(2*k) ≤ (4*k+1) * center (2*k)^2 := by
  induction k with
  | zero => simp [center]
  | succ k ih =>
    have bound : 16*(4*k+1)*(k+1)^2 ≤ (4*(k+1)+1)*(4*k+2)^2 := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < (k+1)^2 by positivity)
    rw [Nat.mul_succ,pow_add]
    calc
      _ ≤ (4*k+1)*center (2*k)^2*4^2*(k+1)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = 16*(4*k+1)*(k+1)^2*center (2*k)^2 := by ring
      _ ≤ (4*(k+1)+1)*(4*k+2)^2*center (2*k)^2 := Nat.mul_le_mul_right _ bound
      _ = (4*(k+1)+1)*((4*k+2)*center (2*k))^2 := by ring
      _ = _ := by rw [← center_ratio]; ring

lemma center_floor (a : ℕ) : 4^a ≤ 4*(a+1) * center a^2 := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd a
  · rw [show a = 2*k by omega]
    exact (even_floor k).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [hk]
    have e := even_floor (k+1)
    rw [Nat.mul_succ,center_up,pow_succ 4 (2*k+1)] at e
    nlinarith

lemma center_root {a r : ℕ} (h : a ≤ r) :
    (2:ℝ)^a ≤ 2 * √(r+1:ℝ) * center a := by
  have h0 : 4^a ≤ 4*(r+1)*center a^2 := (center_floor a).trans
    (Nat.mul_le_mul_right _ (by omega))
  have h1 : (4:ℝ)^a ≤ 4*(r+1:ℝ)*(center a:ℝ)^2 := by exact_mod_cast h0
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm a, pow_mul]
  norm_num
  exact h1

variable {t r m N B : ℕ}

lemma pin_ratio (hN : (0:ℝ) < N) (hm : (0:ℝ) < m) (ht : t ≤ r)
    (many : 8*(r+1:ℝ)*2^m ≤ exp ((r:ℝ)/900+1) * (N * (2:ℝ)^r * √(m:ℝ)))
    (bound : (4:ℝ)^t * √(m:ℝ) * (B * (center (r-t):ℝ)) ≤ 4*√(r+1:ℝ)*2^m) :
    (B:ℝ)/N ≤ exp ((r:ℝ)/900+1) / 2^t := by
  apply (div_le_div_iff₀ hN (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^r * √(m:ℝ) by positivity)
  have h : (2:ℝ)^r = 2^(r-t) * 2^t := by rw [← pow_add,Nat.sub_add_cancel ht]
  calc
    _ = 2^(r-t) * ((4:ℝ)^t * √(m:ℝ) * B) := by
      rw [h,show (4:ℝ)^t = (2^t:ℝ)*(2^t) by rw [← mul_pow]; norm_num]
      ring
    _ ≤ (2 * √(r+1:ℝ) * center (r-t)) * ((4:ℝ)^t * √(m:ℝ) * B) :=
      mul_le_mul_of_nonneg_right (center_root (Nat.sub_le r t)) (by positivity)
    _ = (2 * √(r+1:ℝ)) * ((4:ℝ)^t * √(m:ℝ) * (B * (center (r-t):ℝ))) := by ring
    _ ≤ (2 * √(r+1:ℝ)) * (4*√(r+1:ℝ)*2^m) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = 8*(r+1:ℝ)*2^m := by
      rw [show (2 * √(r+1:ℝ)) * (4*√(r+1:ℝ)*2^m) =
        8*(√(r+1:ℝ))^2*2^m by ring,Real.sq_sqrt (by positivity)]
    _ ≤ _ := many
    _ = _ := by ring

variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]

lemma fixed_hits (R : Rows H r I) (many : Many V I r) (Y : I → Finset V)
    (fit : ∀ i, Fits (R.co i) (Y i)) (T : Finset V) (ht : T.card ≤ r) :
    av (fun i => if T ⊆ Y i then (1:ℝ) else 0) ≤ exp ((r:ℝ)/900+1) / 2^T.card := by
  classical
  let A := univ.filter (fun i => T ⊆ Y i)
  let R' : Rows H r ↥A :=
    { a := fun i => R.a i.val
      b := fun i => R.b i.val
      co := fun i => R.co i.val
      large := R.large
      apart := fun i => R.apart i.val
      sub := fun i => R.sub i.val
      count := fun i => R.count i.val
      pack := fun i => R.pack i.val
      free := fun i => R.free i.val
      cross := fun i j h => R.cross i j (mt Subtype.ext h) }
  have b := R'.pins ht (fun i => (fit i.val).mono (mem_filter.mp i.property).2)
  rw [Fintype.card_coe] at b
  have eq : av (fun i => if T ⊆ Y i then (1:ℝ) else 0) = (A.card:ℝ)/Fintype.card I := by
    rw [← av_indicator]
    apply av_congr
    intro i
    simp [A]
  rw [eq]
  refine pin_ratio (by positivity) (by positivity) ht ?_ b
  have a : (8:ℝ)/3 ≤ exp 1 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ,Nat.factorial]
  unfold Many at many
  rw [Real.exp_add]
  have bnd := mul_le_mul many a (by norm_num) (by positivity)
  linarith

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}
  [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]

theorem lower_hits (R : Rows H r I) (maxi : ¬Can H (r+2) ∅)
    (many : Many V I r) (hr : 4000 ≤ r) :
    ∃ P : Finset V, ∃ Y : I → Finset V,
      P.card ≤ r ∧ (∀ i, Y i ⊆ P) ∧ (∀ i, Fits (R.co i) (Y i)) ∧
      0.55*(P.card:ℝ) + 0.004*r ≤ av (fun i => ((Y i).card : ℝ)) := by
  have near (i) := near_of R.large (R.sub i) (R.pack i) (R.count i) maxi
  obtain ⟨M,m,hb⟩ := choose_reference R.co near
  let W (e : ↥M) (i : I) := offer (R.co i) e
  have ha (e i) : W e i = ∅ ∨ W e i ∈ R.co i := offer_in _ _
  have hu (i v) (e d : ↥M) : v ∈ W e i → v ∈ W d i → e = d :=
    offer_single m.pack (R.pack i)
  have sub (i e) : W e i ⊆ Support (R.co i) := by
    rcases ha e i with he|he
    · simp [he]
    · exact support_mem he
  have g := R.probe_small many W ha (freq_sum W _ hu sub)
  have u := R.overlap many
  have h : (4000:ℝ) ≤ r := by exact_mod_cast hr
  have num : (Fintype.card ↥M : ℝ) = r := by rw [Fintype.card_coe,m.card]
  rw [num] at g
  change 61*(r:ℝ) ≤ _ + 20*∑ e, energy (freq (W e)) at hb
  have g' : ∑ e, gap (freq (W e)) ≤ 0.196*r := by linarith
  obtain ⟨P,Y,c,hp,hy,e⟩ := many_fits R W ha hu
  rw [Fintype.card_coe,m.card] at c
  rw [num] at e
  exact ⟨P,Y,c,hp,hy,by linarith⟩

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real

variable {V I : Type} [DecidableEq V] {P Y : Finset V}

lemma subset_moment (s : ℝ) (sub : Y ⊆ P) :
    exp (s*Y.card) = ∑ T ∈ P.powerset,
      (exp s-1)^T.card * (if T ⊆ Y then (1:ℝ) else 0) := by
  have f : P.powerset.filter (fun T => T ⊆ Y) = Y.powerset := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans sub,h⟩⟩
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,f]
  calc
    _ = ∏ _v ∈ Y, (1 + (exp s-1)) := by
      rw [prod_const,show 1 + (exp s-1) = exp s by ring,← Real.exp_nat_mul,mul_comm]
    _ = _ := by rw [prod_one_add]; simp

lemma unit_moment (s : ℝ) : 1 + (exp s-1)/2 ≤ exp (s/2+s^2/8) := by
  calc
    _ = exp (s/2) * cosh (s/2) := by
      rw [Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add,add_neg_cancel,
        Real.exp_zero,show s/2+s/2=s by ring]
      ring
    _ ≤ exp (s/2) * exp ((s/2)^2/2) :=
      mul_le_mul_of_nonneg_left (cosh_estimate _) (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {H : Finset (Finset V)} {r : ℕ} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]

lemma hit_moment (R : Rows H r I) (many : Many V I r) (Y : I → Finset V)
    (hp : P.card ≤ r) (sub : ∀ i, Y i ⊆ P) (fit : ∀ i, Fits (R.co i) (Y i))
    {s : ℝ} (hs : 0 ≤ s) :
    s * av (fun i => ((Y i).card:ℝ)) ≤ r/900 + 1 + (P.card:ℝ)*(s/2+s^2/8) := by
  have pos : 0 ≤ exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  apply Real.exp_le_exp.mp
  rw [← av_mul]
  apply le_trans (av_exp _)
  simp only [fun i => subset_moment s (sub i),av_sum,av_mul]
  calc
    _ ≤ ∑ T ∈ P.powerset, (exp s-1)^T.card * (exp ((r:ℝ)/900+1) / 2^T.card) := by
      apply sum_le_sum
      intro T ht
      exact mul_le_mul_of_nonneg_left
        (fixed_hits R many Y fit T ((card_le_card (mem_powerset.mp ht)).trans hp)) (by positivity)
    _ = exp ((r:ℝ)/900+1) * ∏ _v ∈ P, (1 + (exp s-1)/2) := by
      rw [prod_one_add,mul_sum]
      apply sum_congr rfl
      intro T _
      rw [prod_const,div_pow]
      ring
    _ ≤ exp ((r:ℝ)/900+1) * (exp (s/2+s^2/8))^P.card := by
      rw [prod_const]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have b : 1 ≤ 1+(exp s-1)/2 := by linarith
      exact pow_le_pow_left₀ (by linarith) (unit_moment s) P.card
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]

lemma upper_hits (R : Rows H r I) (many : Many V I r) (Y : I → Finset V)
    (hp : P.card ≤ r) (sub : ∀ i, Y i ⊆ P) (fit : ∀ i, Fits (R.co i) (Y i)) :
    av (fun i => ((Y i).card:ℝ)) ≤ 0.55*(P.card:ℝ) + (r:ℝ)/360 + 2.5 := by
  linarith [hit_moment R many Y hp sub fit (show (0:ℝ) ≤ 2/5 by norm_num),
    (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

theorem row_limit (R : Rows H r I) (maxi : ¬Can H (r+2) ∅) (hr : 4000 ≤ r) :
    ¬Many V I r := by
  intro many
  obtain ⟨P,Y,hp,sub,fit,lower⟩ := lower_hits R maxi many hr
  have upper := upper_hits R many Y hp sub fit
  have h : (4000:ℝ) ≤ r := by exact_mod_cast hr
  linarith

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {t r m N B : ℕ} {L : ℝ}

lemma pin_ratio (hN : (0:ℝ) < N) (hm : (0:ℝ) < m) (ht : t ≤ r)
    (many : 8*(r+1:ℝ)*2^m ≤ exp L * (N * (2:ℝ)^r * √(m:ℝ)))
    (bound : (4:ℝ)^t * √(m:ℝ) * (B * (center (r-t):ℝ)) ≤ 4*√(r+1:ℝ)*2^m) :
    (B:ℝ)/N ≤ exp L / 2^t := by
  apply (div_le_div_iff₀ hN (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^r * √(m:ℝ) by positivity)
  have h : (2:ℝ)^r = 2^(r-t) * 2^t := by rw [← pow_add,Nat.sub_add_cancel ht]
  calc
    _ = 2^(r-t) * ((4:ℝ)^t * √(m:ℝ) * B) := by
      rw [h,show (4:ℝ)^t = (2^t:ℝ)*(2^t) by rw [← mul_pow]; norm_num]
      ring
    _ ≤ (2 * √(r+1:ℝ) * center (r-t)) * ((4:ℝ)^t * √(m:ℝ) * B) :=
      mul_le_mul_of_nonneg_right (center_root (Nat.sub_le r t)) (by positivity)
    _ = (2 * √(r+1:ℝ)) * ((4:ℝ)^t * √(m:ℝ) * (B * (center (r-t):ℝ))) := by ring
    _ ≤ (2 * √(r+1:ℝ)) * (4*√(r+1:ℝ)*2^m) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = 8*(r+1:ℝ)*2^m := by
      rw [show (2 * √(r+1:ℝ)) * (4*√(r+1:ℝ)*2^m) =
        8*(√(r+1:ℝ))^2*2^m by ring,Real.sq_sqrt (by positivity)]
    _ ≤ _ := many
    _ = _ := by ring

def EnoughHits (V I : Type) [Fintype V] [Fintype I] (r : ℕ) (L : ℝ) : Prop :=
  8*(r+1:ℝ)*2^Fintype.card V ≤ exp L *
    (Fintype.card I * (2:ℝ)^r * √(Fintype.card V:ℝ))

variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]

lemma fixed_hits (R : Rows H r I) (many : EnoughHits V I r L) (Y : I → Finset V)
    (fit : ∀ i, Fits (R.co i) (Y i)) (T : Finset V) (ht : T.card ≤ r) :
    av (fun i => if T ⊆ Y i then (1:ℝ) else 0) ≤ exp L / 2^T.card := by
  classical
  let A := univ.filter (fun i => T ⊆ Y i)
  let R' : Rows H r ↥A :=
    { a := fun i => R.a i.val
      b := fun i => R.b i.val
      co := fun i => R.co i.val
      large := R.large
      apart := fun i => R.apart i.val
      sub := fun i => R.sub i.val
      count := fun i => R.count i.val
      pack := fun i => R.pack i.val
      free := fun i => R.free i.val
      cross := fun i j h => R.cross i j (mt Subtype.ext h) }
  have b := R'.pins ht (fun i => (fit i.val).mono (mem_filter.mp i.property).2)
  rw [Fintype.card_coe] at b
  have eq : av (fun i => if T ⊆ Y i then (1:ℝ) else 0) = (A.card:ℝ)/Fintype.card I := by
    rw [← av_indicator]
    apply av_congr
    intro i
    simp [A]
  rw [eq]
  exact pin_ratio (by positivity) (by positivity) ht many b

variable {P : Finset V}

lemma hit_moment (R : Rows H r I) (many : EnoughHits V I r L) (Y : I → Finset V)
    (hp : P.card ≤ r) (sub : ∀ i, Y i ⊆ P) (fit : ∀ i, Fits (R.co i) (Y i))
    {s : ℝ} (hs : 0 ≤ s) :
    s * av (fun i => ((Y i).card:ℝ)) ≤ L + (P.card:ℝ)*(s/2+s^2/8) := by
  have pos : 0 ≤ exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  apply Real.exp_le_exp.mp
  rw [← av_mul]
  apply le_trans (av_exp _)
  simp only [fun i => subset_moment s (sub i),av_sum,av_mul]
  calc
    _ ≤ ∑ T ∈ P.powerset, (exp s-1)^T.card * (exp L / 2^T.card) := by
      apply sum_le_sum
      intro T ht
      exact mul_le_mul_of_nonneg_left
        (fixed_hits R many Y fit T ((card_le_card (mem_powerset.mp ht)).trans hp)) (by positivity)
    _ = exp L * ∏ _v ∈ P, (1 + (exp s-1)/2) := by
      rw [prod_one_add,mul_sum]
      apply sum_congr rfl
      intro T _
      rw [prod_const,div_pow]
      ring
    _ ≤ exp L * (exp (s/2+s^2/8))^P.card := by
      rw [prod_const]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have b : 1 ≤ 1+(exp s-1)/2 := by linarith
      exact pow_le_pow_left₀ (by linarith) (unit_moment s) P.card
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty V] [Nonempty I]
    {H : Finset (Finset V)} {r u : ℕ} {a c t s L K A M : ℝ}

lemma require_gap (R : Rows H r I)
    (pin : EnoughHits V I r K) (hs : 0 < s)
    {J : Type} [Fintype J] (hc : Fintype.card J = r) (W : J → I → Finset V)
    (ha : ∀ e i, W e i = ∅ ∨ W e i ∈ R.co i)
    (hu : ∀ i v e d, v ∈ W e i → v ∈ W d i → e = d) :
    0.25*(r:ℝ) ≤ (∑ e, gap (freq (W e))) + s*r/8 + K/s := by
  obtain ⟨P,Y,hp,sub,fit,e⟩ := quarter_fits R W ha hu
  rw [hc] at e hp
  have h := hit_moment R pin Y hp sub fit hs.le
  have b : (P.card:ℝ) ≤ r := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ hs
  conv_rhs => rw [mul_add,mul_div_cancel₀ _ hs.ne']
  linarith only [h,mul_le_mul_of_nonneg_left e hs.le,
    mul_le_mul_of_nonneg_left b (sq_nonneg s)]

theorem obstruction (R : Rows H r I) (maxi : ¬Can H (r+2) ∅) (hr : 1 < r)
    (hP : energy (freq (fun i => Support (R.co i))) ≤ A*r)
    (hu : u ≤ r) (many : Enough V I r u c L) (ht : 0 < t) (hc : 0 ≤ c)
    (hz : exp (2*t) ≤ 2*c-1) (pin : EnoughHits V I r K) (hs : 0 < s)
    (ha : 0 < a) (miss : (2*a+1)*(A-1)*r + (4*a+waste a) ≤ a*M*r) :
    0.25*(r:ℝ) ≤ M*r + 2*((A-1+M)*r)/(r-1:ℝ) + t*A*r + 2*L/t + s*r/8 + K/s := by
  have near (i) := near_of R.large (R.sub i) (R.pack i) (R.count i) maxi
  obtain ⟨B,m,hb⟩ := cost_reference ha.le R.co near
  let W (e : ↥B) (i : I) := offer (R.co i) e
  have hw (e i) : W e i = ∅ ∨ W e i ∈ R.co i := offer_in _ _
  have inj (i v) (e d : ↥B) : v ∈ W e i → v ∈ W d i → e = d :=
    offer_single m.pack (R.pack i)
  have sub (i e) : W e i ⊆ Support (R.co i) := by
    rcases hw e i with he|he
    · simp [he]
    · exact support_mem he
  let P := energy (freq (fun i => Support (R.co i)))
  let Q := ∑ e, energy (freq (W e))
  change P ≤ A*r at hP
  change (3*a+1)*(r:ℝ) ≤ (2*a+1)*P + (4*a+waste a) + a*Q at hb
  have hQ : (r:ℝ)-Q ≤ M*r := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [miss,hb,mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*a+1 by positivity)]
  have hd : 2*(P-Q)/(r-1:ℝ) ≤ 2*((A-1+M)*r)/(r-1:ℝ) := by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast hr.le))
    linarith only [hP,hQ]
  have num : Fintype.card ↥B = r := by rw [Fintype.card_coe,m.card]
  have g := gap_price R hu hr many ht hc hz W hw (freq_sum W _ inj sub)
  change (∑ e, gap (freq (W e))) ≤ Fintype.card ↥B - Q + 2*(P-Q)/(r-1:ℝ) + t*P + 2*L/t at g
  rw [num] at g
  have l := require_gap R pin hs num W hw inj
  linarith only [g,l,hQ,hd,mul_le_mul_of_nonneg_left hP ht.le]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real

def slope (x : ℝ) := x*(log (x+1)-log x)

lemma slope_rise : MonotoneOn slope (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt slope (log (x+1)-log x - 1/(x+1)) x := by
    have e := (hasDerivAt_id' x).mul
      ((((hasDerivAt_id' x).add_const 1).log (by dsimp; positivity)).sub
        ((hasDerivAt_id' x).log hx.ne'))
    convert e using 1
    · rfl
    simp only [Pi.sub_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
  intro x hx
  have hx : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
  have e := one_sub_inv_le_log_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hx.ne',inv_div] at e
  have f : 1 - x/(x+1) = 1/(x+1) := by field_simp; ring
  rw [f] at e
  exact sub_nonneg.mpr e

def peak (r u : ℕ) :=
  log (r.choose u:ℝ) + u*log (u:ℝ) + (r-u:ℝ)*log (r-u:ℝ)

variable {r u : ℕ}

lemma peak_step (hl : r/2 ≤ u) (hu : u+1 < r) :
    peak r u ≤ peak r (u+1) := by
  have p : 0 < u := by omega
  have hu' : 0 < (u:ℝ) := by positivity
  have hm : 0 < (r:ℝ)-u-1 := by
    exact sub_pos.mpr (by linarith [show (u:ℝ)+1 < r by exact_mod_cast hu])
  have hs : (r:ℝ)-u-1 ≤ u := by
    linarith [show (r:ℝ) ≤ 2*u+1 by exact_mod_cast (show r ≤ 2*u+1 by omega)]
  have comp := slope_rise (Set.mem_Ioi.mpr hm) (Set.mem_Ioi.mpr hu') hs
  have eq : (r.choose (u+1):ℝ)*((u:ℝ)+1) = (r.choose u:ℝ)*(r-u:ℝ) := by
    rw [← Nat.cast_sub (show u ≤ r by omega)]
    exact_mod_cast Nat.choose_succ_right_eq r u
  have l := congrArg log eq
  have c := Nat.choose_pos (show u+1 ≤ r by omega)
  have d := Nat.choose_pos (show u ≤ r by omega)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by linarith)] at l
  unfold slope at comp
  rw [sub_add_cancel] at comp
  unfold peak
  rw [Nat.cast_succ,← sub_sub]
  linarith only [l,comp]

lemma peak_mid (hl : r/2 ≤ u) (hu : u < r) :
    peak r (r/2) ≤ peak r u := by
  induction u, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (peak_step hn hu)

lemma mul_log_lower {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x*log a + x-a ≤ x*log x := by
  have h := one_sub_inv_le_log_of_pos (show 0 < x/a by positivity)
  rw [log_div hx.ne' ha.ne',inv_div] at h
  have he := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at he
  linarith

lemma peak_center (hr : 2 ≤ r) :
    log (center r:ℝ) + r*log ((r:ℝ)/2) ≤ peak r (r/2) := by
  have h : 0 < (↑(r/2) : ℝ) := by exact_mod_cast (show 0 < r/2 by omega)
  have h' : 0 < (r:ℝ)-↑(r/2) := sub_pos.mpr (by exact_mod_cast (show r/2 < r by omega))
  have h₀ : 0 < (r:ℝ)/2 := by positivity
  unfold peak center
  linarith only [mul_log_lower h h₀,mul_log_lower h' h₀]

def bias (x : ℝ) := ((1+x)*log (1+x)+(1-x)*log (1-x))/2

theorem peak_exp (hr : 2 ≤ r) (hl : r/2 ≤ u) (hu : u < r)
    {x : ℝ} (he : x*r = 2*u-(r:ℝ)) :
    (center r:ℝ) ≤ exp (bias x*r)*(r.choose u:ℝ) := by
  have hm : 0 < (r:ℝ)-u := sub_pos.mpr (by exact_mod_cast hu)
  have hp : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have ht : 0 < (r:ℝ)/2 := by positivity
  have a : 1+x = u / ((r:ℝ)/2) := (eq_div_iff ht.ne').mpr (by linarith)
  have b : 1-x = ((r:ℝ)-u) / ((r:ℝ)/2) := (eq_div_iff ht.ne').mpr (by linarith)
  have id : bias x*r =
      u*log (u:ℝ) + (r-u:ℝ)*log (r-u:ℝ) - r*log ((r:ℝ)/2) := by
    have p : (r:ℝ)*(1+x) = 2*u := by linarith
    have q : (r:ℝ)*(1-x) = 2*((r:ℝ)-u) := by linarith
    unfold bias
    rw [mul_comm,← mul_div_assoc,mul_add,← mul_assoc,← mul_assoc,p,q,a,b,
      log_div hp.ne' ht.ne',log_div hm.ne' ht.ne']
    ring
  have eq := (peak_center hr).trans (peak_mid hl hu)
  have c := center_pos r
  have d := Nat.choose_pos hu.le
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne' (by positivity),log_exp,id]
  unfold peak at eq
  linarith only [eq]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real

def rem (x : ℝ) := x^2/2+0.0891*x^4-bias x

def tangent (x : ℝ) := x+0.3564*x^3-(log (1+x)-log (1-x))/2

variable {x : ℝ}

lemma tangent_deriv (hx : x ∈ Set.Icc (0:ℝ) 0.254) :
    HasDerivAt tangent (1+1.0692*x^2-1/(1-x^2)) x := by
  obtain ⟨p,q⟩ := hx
  have h := hasDerivAt_id' x
  have hx₁ : 0 < 1+x := by linarith
  have hx₂ : 0 < 1-x := by linarith
  have d := (h.add ((h.pow 3).const_mul 0.3564)).sub
    ((((h.const_add 1).log hx₁.ne').sub ((h.const_sub 1).log hx₂.ne')).div_const 2)
  convert d using 1
  · rfl
  norm_num [Pi.sub_apply,Pi.add_apply]
  rw [show 1-x^2 = (1+x)*(1-x) by ring]
  field_simp
  ring

lemma rem_deriv (hx : x ∈ Set.Icc (0:ℝ) 0.254) :
    HasDerivAt rem (tangent x) x := by
  obtain ⟨p,q⟩ := hx
  have h := hasDerivAt_id' x
  have hx₁ : 0 < 1+x := by linarith
  have hx₂ : 0 < 1-x := by linarith
  have dp := (h.const_add 1).mul ((h.const_add 1).log hx₁.ne')
  have dm := (h.const_sub 1).mul ((h.const_sub 1).log hx₂.ne')
  have d := (((h.pow 2).div_const 2).add ((h.pow 4).const_mul 0.0891)).sub
    ((dp.add dm).div_const 2)
  convert d using 1
  · rfl
  unfold tangent
  norm_num [Pi.sub_apply,Pi.add_apply]
  field_simp
  ring

lemma tangent_pos (hx : x ∈ Set.Icc (0:ℝ) 0.254) : 0 ≤ tangent x := by
  have h : MonotoneOn tangent (Set.Icc 0 0.254) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 0.254)
      (fun _ hy => (tangent_deriv hy).continuousAt.continuousWithinAt)
      (fun _ hy => (tangent_deriv (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    obtain ⟨p,q⟩ := Set.mem_Icc.mp (interior_subset hy)
    have s : y^2 ≤ 0.254^2 := by nlinarith
    rw [sub_nonneg,div_le_iff₀ (by linarith)]
    linarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1.0692*(1-y^2)-1 by linarith)]
  have h₀ := h (show 0 ∈ Set.Icc (0:ℝ) 0.254 from ⟨le_rfl,by norm_num⟩) hx hx.1
  rwa [show tangent 0 = 0 by simp [tangent]] at h₀

theorem bias_bound (hx : x ∈ Set.Icc (0:ℝ) 0.254) :
    bias x ≤ 0.50575*x^2 := by
  have h : MonotoneOn rem (Set.Icc 0 0.254) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 0.254)
      (fun _ hy => (rem_deriv hy).continuousAt.continuousWithinAt)
      (fun _ hy => (rem_deriv (interior_subset hy)).hasDerivWithinAt)
    exact fun _ hy => tangent_pos (interior_subset hy)
  have h₀ := h (show 0 ∈ Set.Icc (0:ℝ) 0.254 from ⟨le_rfl,by norm_num⟩) hx hx.1
  rw [show rem 0 = 0 by simp [rem,bias],rem] at h₀
  have s : 0.0891*x^2 ≤ 0.00575 := by nlinarith [hx.1,hx.2]
  linarith [mul_le_mul_of_nonneg_right s (sq_nonneg x)]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {r u : ℕ} {b c a L : ℝ}

def Dense (V I : Type) [Fintype V] [Fintype I] (r : ℕ) (b : ℝ) : Prop :=
  b * 2^Fintype.card V ≤ (Fintype.card I:ℝ) * 2^r * √(Fintype.card V:ℝ)

def Price (r : ℕ) (b c L : ℝ) : Prop :=
  c * 2^r ≤ exp L * b * center r

variable {V I : Type} [Fintype V] [Fintype I]

lemma Dense.layer (h : Dense V I r b) (hL : Price r b c L) :
    Enough V I r (r/2) c L := by
  unfold Price at hL
  unfold Enough
  unfold Dense at h
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^r by positivity)
  have p := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (2:ℝ)^Fintype.card V)
  have q := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ exp L * (center r:ℝ))
  unfold center at p q
  linarith only [p,q]

lemma Dense.hits (h : Dense V I r b) (hL : 8*(r+1:ℝ) ≤ exp L * b) :
    EnoughHits V I r L := by
  unfold Dense at h
  unfold EnoughHits
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos L).le,
    mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (2:ℝ)^Fintype.card V)]

lemma Enough.shift (h : Enough V I r (r/2) c L)
    (h' : (center r:ℝ) ≤ exp a * r.choose u) :
    Enough V I r u c (L+a) := by
  unfold Enough at *
  apply le_trans h
  rw [Real.exp_add]
  unfold center at h'
  have hp : 0 ≤ exp L * (Fintype.card I:ℝ) * √(Fintype.card V:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h' hp]

lemma exp_bias {x : ℝ} (hx : x ≤ 0.254) : exp (2*x) ≤ 2*(4/3)-1 := by
  apply (exp_le_exp.mpr (show 2*x ≤ 0.508 by linarith)).trans
  apply (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)).trans
  norm_num [sum_range_succ,Nat.factorial]

variable [DecidableEq V] [Nonempty V] [Nonempty I] {H : Finset (Finset V)}

theorem energy_price (R : Rows H r I) (hr : 550 ≤ r) {l : ℝ} (hl : 0 ≤ l)
    (many : Enough V I r (r/2) (4/3) (l*r)) :
    energy (freq (fun i => Support (R.co i))) ≤ (1.0115+32*l)*r := by
  let u := (5*r+7)/8
  have hm : r/2 ≤ u := by unfold u; omega
  have hu : u < r := by unfold u; omega
  let x : ℝ := (2*u-(r:ℝ))/r
  have rp : 0 < (r:ℝ) := by positivity
  have h₁ : 0.25 ≤ x := by
    apply (le_div_iff₀ rp).mpr
    linarith [show 5*(r:ℝ) ≤ 8*u by exact_mod_cast (show 5*r ≤ 8*u by unfold u; omega)]
  have h₂ : x ≤ 0.254 := by
    apply (div_le_iff₀ rp).mpr
    linarith [show 8*(u:ℝ) ≤ 5*r+7 by exact_mod_cast (show 8*u ≤ 5*r+7 by unfold u; omega),
      show (550:ℝ) ≤ r by exact_mod_cast hr]
  have hx : 0 < x := by linarith
  have he : x*r = 2*u-(r:ℝ) := div_mul_cancel₀ _ rp.ne'
  have p := many.shift (peak_exp (by omega) hm hu he)
  have h := biased_price R hu.le (by omega) p hx.le (by norm_num) (exp_bias h₂) he
  apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
  have t := bias_bound ⟨hx.le,h₂⟩
  have w : 1 ≤ 16*x^2 := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_right t rp.le,
    mul_le_mul_of_nonneg_right w (show 0 ≤ l*(r:ℝ) by positivity)]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square

open Finset
noncomputable section

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def interval (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => interval p a k && p (a+k)

lemma interval_sound {p : ℕ → Bool} {a k n : ℕ} (h : interval p a k = true)
    (ha : a ≤ n) (hk : n < a+k) : p n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [interval,Bool.and_eq_true] at h
    by_cases e : n = a+k
    · exact e ▸ h.2
    · exact ih h.1 (by omega)

def seed (j : ℕ) : Bool :=
  interval (fun g => decide
    (100 * bin (135+j-3*g) g * 29^3 * 21^j ≤ 15 * bin 67 33 * 21^3 * 29^j))
    0 ((135+j)/3+1)

set_option maxRecDepth 8192 in
theorem seeds : interval seed 0 4 = true := by
  decide +kernel

lemma seed_sound {j m g : ℕ} (hj : j < 4) (he : m + 3*g = 135+j) :
    100 * m.choose g * 29^3 * 21^j ≤ 15 * target 66 * 21^3 * 29^j := by
  have h := interval_sound (n := j) seeds (by omega) (by omega)
  unfold seed at h
  have test := interval_sound (n := g) h (by omega) (by omega)
  simp only [decide_eq_true_eq,bin_eq,show 135+j-3*g = m by omega] at test
  exact test

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {n k r : ℕ} {c b L : ℝ}

lemma even_center (hk : 16 ≤ k) :
    5*4^(2*k) ≤ 16*k * center (2*k)^2 := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [center,← bin_eq]
    decide +kernel
  | succ k hk ih =>
    have bound : 16*(16*k)*(k+1)^2 ≤ (16*(k+1))*(4*k+2)^2 := by
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < (k+1)^2 by positivity)
    rw [Nat.mul_succ,pow_add,← mul_assoc]
    calc
      _ ≤ 16*k * center (2*k)^2*4^2*(k+1)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = 16*(16*k)*(k+1)^2*center (2*k)^2 := by ring
      _ ≤ (16*(k+1))*(4*k+2)^2*center (2*k)^2 := Nat.mul_le_mul_right _ bound
      _ = (16*(k+1))*((4*k+2)*center (2*k))^2 := by ring
      _ = _ := by rw [← center_ratio]; ring

lemma close_center (hn : 31 ≤ n) : 5*4^n ≤ 8*(n+1)*center n^2 := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd n
  · rw [show n = 2*k by omega]
    exact (even_center (show 16 ≤ k by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [hk]
    have e := even_center (show 16 ≤ k+1 by omega)
    rw [Nat.mul_succ,center_up,pow_succ 4 (2*k+1)] at e
    linarith

lemma close_real (hn : 31 ≤ n) :
    ((2:ℝ)^n)^2 ≤ 1.6*(n+1:ℝ)*(center n:ℝ)^2 := by
  have e : 5*(4:ℝ)^n ≤ 8*(n+1:ℝ)*(center n:ℝ)^2 := by exact_mod_cast close_center hn
  rw [← pow_mul,mul_comm n,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  linarith

lemma price_of_square (hr : 31 ≤ r) (hb : 0 ≤ b)
    (h : 1.6*c^2*(r+1:ℝ) ≤ exp (2*L) * b^2) : Price r b c L := by
  unfold Price
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (close_real hr) (sq_nonneg c),
    mul_le_mul_of_nonneg_right h (sq_nonneg (center r:ℝ))]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {a b L x y : ℝ}

lemma exp_floor : (2.718:ℝ) ≤ exp 1 := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 7)
  norm_num [sum_range_succ,Nat.factorial]

lemma exp_parts (n : ℕ) (hx : 0 ≤ x) :
    2.718^n * (1+x+x^2/2+x^3/6) ≤ exp (n+x) := by
  rw [Real.exp_add,show exp (n:ℝ) = exp 1^n by rw [← Real.exp_nat_mul,mul_one]]
  apply mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_floor _) _ (by positivity)
    (by positivity)
  apply le_trans _ (sum_le_exp_of_nonneg hx 4)
  norm_num [sum_range_succ,Nat.factorial]

lemma exp_line (hx : 0 ≤ x) (hb : 0 ≤ b) (hL : L ∈ Set.Icc (0:ℝ) 1)
    (h : a ≤ L * 2.718 * (1-L) * b) :
    a*(x+1) ≤ exp (L*x)*b := by
  have h₁ : 2.718*(1-L) ≤ exp (1-L) := by
    rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul exp_floor (by linarith [add_one_le_exp (-L)]) (by linarith [hL.2]) (by positivity)
  have h₂ : L*(x+1) ≤ exp (L*x-(1-L)) := by linarith [add_one_le_exp (L*x-(1-L))]
  have p := mul_le_mul h₁ h₂ (mul_nonneg hL.1 (by positivity)) (exp_pos _).le
  rw [← Real.exp_add,add_sub_cancel] at p
  linarith only [mul_le_mul_of_nonneg_right p hb,
    mul_le_mul_of_nonneg_right h (show 0 ≤ x+1 by positivity)]

lemma exp_tail (hy : 0 ≤ y) (hyx : y ≤ x) (hb : 0 ≤ b)
    (hL : 1 ≤ L*(y+1)) (h : a*(y+1) ≤ exp (L*y)*b) :
    a*(x+1) ≤ exp (L*x)*b := by
  have ht : x+1 ≤ exp (L*x-L*y)*(y+1) := by
    linarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hyx),
      mul_le_mul_of_nonneg_right (add_one_le_exp (L*x-L*y)) (show 0 ≤ y+1 by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < y+1 by positivity)
  have e := mul_le_mul_of_nonneg_left ht (show 0 ≤ exp (L*y)*b by positivity)
  calc
    _ = a*(y+1)*(x+1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (show 0 ≤ x+1 by linarith)).trans e
    _ = exp (L*y)*exp (L*x-L*y)*b*(y+1) := by ring
    _ = _ := by rw [← Real.exp_add,add_sub_cancel]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {r : ℕ}

lemma regular_prices (h : 550 ≤ r) :
    Price r 23.4 (4/3) (0.00096*r) ∧ Price r 23.4 (29/28) (0.00058*r) ∧
    8*(r+1:ℝ) ≤ exp (0.0096*r)*23.4 := by
  refine ⟨price_of_square (by omega) (by norm_num) ?_,
    price_of_square (by omega) (by norm_num) ?_,?_⟩
  · rw [← mul_assoc 2]
    apply exp_line (by positivity) (by positivity) (by constructor <;> norm_num)
    norm_num
  · rw [← mul_assoc 2]
    apply exp_line (by positivity) (by positivity) (by constructor <;> norm_num)
    norm_num
  · apply exp_tail (y := 550) (by norm_num) (by exact_mod_cast h) (by norm_num) (by norm_num)
    rw [show (0.0096:ℝ)*550 = ↑(5:ℕ)+0.28 by norm_num]
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_parts 5 (by norm_num)) (by norm_num))
    norm_num

lemma far_prices (h : 4000 ≤ r) :
    Price r 0.7 (4/3) (0.00126*r) ∧ Price r 0.7 (19/18) (0.0012*r) ∧
    8*(r+1:ℝ) ≤ exp (0.0027*r)*0.7 := by
  refine ⟨price_of_square (by omega) (by norm_num) ?_,
    price_of_square (by omega) (by norm_num) ?_,?_⟩
  · rw [← mul_assoc 2]
    apply exp_tail (y := 4000) (by norm_num) (by exact_mod_cast h) (by norm_num) (by norm_num)
    rw [show 2*(0.00126:ℝ)*4000 = ↑(10:ℕ)+0.08 by norm_num]
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_parts 10 (by norm_num)) (by norm_num))
    norm_num
  · rw [← mul_assoc 2]
    apply exp_tail (y := 4000) (by norm_num) (by exact_mod_cast h) (by norm_num) (by norm_num)
    rw [show 2*(0.0012:ℝ)*4000 = ↑(9:ℕ)+0.6 by norm_num]
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_parts 9 (by norm_num)) (by norm_num))
    norm_num
  · apply exp_tail (y := 4000) (by norm_num) (by exact_mod_cast h) (by norm_num) (by norm_num)
    rw [show (0.0027:ℝ)*4000 = ↑(10:ℕ)+0.8 by norm_num]
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_parts 10 (by norm_num)) (by norm_num))
    norm_num

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty V] [Nonempty I]
    {H : Finset (Finset V)} {r : ℕ}

theorem regular_limit (R : Rows H r I) (maxi : ¬Can H (r+2) ∅)
    (hr : 550 ≤ r) : ¬ Dense V I r 23.4 := by
  intro h
  obtain ⟨h₁,h₂,h₃⟩ := regular_prices hr
  have r₀ : (550:ℝ) ≤ r := by exact_mod_cast hr
  have enr : energy (freq (fun i => Support (R.co i))) ≤ 1.04222*r := by
    have e := energy_price R (by omega) (by norm_num : (0:ℝ) ≤ 0.00096) (h.layer h₁)
    linarith only [e]
  have tilt : exp (2*(1/30)) ≤ 2*(29/28)-1 := by
    apply (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have miss : (2*7+1)*(1.04222-1)*(r:ℝ)+(4*7+waste 7) ≤ 7*0.108*r := by
    unfold waste
    linarith only [r₀]
  have l := obstruction R maxi (by omega) enr (Nat.div_le_self r 2)
    (h.layer h₂) (by norm_num : (0:ℝ) < 1/30) (by norm_num) tilt (h.hits h₃)
    (by norm_num : (0:ℝ) < 0.28) (by norm_num : (0:ℝ) < 7) miss
  have e : 2*((1.04222-1+0.108)*(r:ℝ))/(r-1:ℝ) ≤ 0.00056*r := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right r₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r),
      (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  norm_num [div_eq_mul_inv] at l e
  linarith only [r₀,l,e]

theorem far_limit (R : Rows H r I) (maxi : ¬Can H (r+2) ∅)
    (hr : 4000 ≤ r) : ¬ Dense V I r 0.7 := by
  intro h
  obtain ⟨h₁,h₂,h₃⟩ := far_prices hr
  have r₀ : (4000:ℝ) ≤ r := by exact_mod_cast hr
  have enr : energy (freq (fun i => Support (R.co i))) ≤ 1.05182*r := by
    have e := energy_price R (by omega) (by norm_num : (0:ℝ) ≤ 0.00126) (h.layer h₁)
    linarith only [e]
  have tilt : exp (2*(0.05)) ≤ 2*(19/18)-1 := by
    apply (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have miss : (2*20+1)*(1.05182-1)*(r:ℝ)+(4*20+waste 20) ≤ 20*0.111*r := by
    unfold waste
    linarith only [r₀]
  have l := obstruction R maxi (by omega) enr (Nat.div_le_self r 2)
    (h.layer h₂) (by norm_num : (0:ℝ) < 0.05) (by norm_num) tilt (h.hits h₃)
    (by norm_num : (0:ℝ) < 0.15) (by norm_num : (0:ℝ) < 20) miss
  have e : 2*((1.05182-1+0.111)*(r:ℝ))/(r-1:ℝ) ≤ 0.00009*r := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right r₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r),
      (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  norm_num [div_eq_mul_inv] at l e
  linarith only [r₀,l,e]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {d r m : ℕ}

lemma center_sharp (a : ℕ) : 4^a ≤ (2*a+3)*center a^2 := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd a
  · rw [show a = 2*k by omega]
    exact (even_floor k).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [hk]
    have e := even_floor (k+1)
    rw [Nat.mul_succ,center_up,pow_succ 4 (2*k+1)] at e
    nlinarith

lemma center_ratio_target (d : ℕ) :
    (d+1)*center (d+1) ≤ (d+3)*target d := by
  have h := target_compare (by omega : 0 < d+1) (le_refl (d+1))
  rw [Nat.sub_self,pow_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*(d+1) by omega)
  convert h using 1 <;> ring

lemma target_root (hd : 67 ≤ d) (hm : d+3 ≤ m) :
    2 * (2:ℝ)^(d+1) ≤ 3 * √(m:ℝ) * target d := by
  have h : 34*center (d+1) ≤ 35*target d := by
    apply le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
    have e := Nat.mul_le_mul_right (target d) (show 34*(d+3) ≤ 35*(d+1) by omega)
    linarith [center_ratio_target d]
  have bound : 4 * 4^(d+1) ≤ 9*m*target d^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 34^2 by decide)
    calc
      _ ≤ 34^2*(4*((2*(d+1)+3)*center (d+1)^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (center_sharp _))
      _ = 4*(2*(d+1)+3)*(34*center (d+1))^2 := by ring
      _ ≤ 4*(2*(d+1)+3)*(35*target d)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 4*(2*(d+1)+3)*35^2*target d^2 := by ring
      _ ≤ 34^2*(9*m)*target d^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have b : (4:ℝ)*4^(d+1) ≤ 9*m*(target d:ℝ)^2 := by exact_mod_cast bound
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm (d+1),pow_mul]
  norm_num
  exact b

lemma exp_threshold (hr : 9900 ≤ r) : 5*(r+1:ℝ) ≤ exp ((r:ℝ)/900) := by
  induction r,hr using Nat.le_induction with
  | base =>
    have a : (2.718:ℝ) ≤ exp 1 := by
      apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
      norm_num [sum_range_succ,Nat.factorial]
    rw [show ((9900:ℕ):ℝ)/900 = (11:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) a 11)
    norm_num
  | succ r hr ih =>
    have h : (9900:ℝ) ≤ r := by exact_mod_cast hr
    rw [Nat.cast_succ,add_div,Real.exp_add]
    apply le_trans _ (mul_le_mul ih (add_one_le_exp (1/900)) (by norm_num) (exp_pos _).le)
    linarith

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
open Real
variable {d r m : ℕ}

lemma close_target (hd : 550 ≤ d) (hm : d+2 ≤ m) :
    (2:ℝ)^(d+1) ≤ 1.27 * √(m:ℝ) * target d := by
  have h : 275*center (d+1) ≤ 276*target d := by
    apply le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
    have e := Nat.mul_le_mul_right (target d) (show 275*(d+3) ≤ 276*(d+1) by omega)
    linarith [center_ratio_target d]
  have z : 275*(center (d+1):ℝ) ≤ 276*(target d:ℝ) := by exact_mod_cast h
  have e := pow_le_pow_left₀ (by positivity) z 2
  have f := mul_le_mul_of_nonneg_left e (show 0 ≤ (d:ℝ)+2 by positivity)
  have g := mul_le_mul_of_nonneg_right (show (d:ℝ)+2 ≤ m by exact_mod_cast hm)
    (sq_nonneg (target d:ℝ))
  have a := close_real (show 31 ≤ d+1 by omega)
  rw [Nat.cast_succ] at a
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  linarith only [a,f,g,show 0 ≤ (m:ℝ)*(target d:ℝ)^2 by positivity]

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {H : Finset (Finset V)}

lemma scale_rows (R : Rows H r (I × Bool)) (hd : 550 ≤ d) (hm : Fintype.card V = d+r+2)
    {b : ℝ} (hb : 0 ≤ b)
    (limit : [Nonempty V] → [Nonempty (I × Bool)] →
      Rows H r (I × Bool) → ¬ Dense V (I × Bool) r b) :
    (Fintype.card I:ℝ) ≤ (b*1.27)*target d := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have lim := limit R
    rw [Dense,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,not_le] at lim
    have root := close_target hd (by omega : d+2 ≤ Fintype.card V)
    have f : (2:ℝ)^Fintype.card V = (2*2^(d+1)) * 2^r := by
      rw [show Fintype.card V = (d+1+1)+r by omega,pow_add,pow_succ]
      ring
    apply le_of_mul_le_mul_right _
      (show 0 < 2 * (2:ℝ)^r * √(Fintype.card V:ℝ) by positivity)
    calc
      _ = Fintype.card I * 2 * (2:ℝ)^r * √(Fintype.card V:ℝ) := by ring
      _ ≤ _ := lim.le
      _ = (b*2*2^r) * 2^(d+1) := by rw [f]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left root (by positivity)
      _ = _ := by ring
  · rw [show Fintype.card I = 0 by omega,Nat.cast_zero]
    positivity

lemma row_2972 (R : Rows H r (I × Bool)) (maxi : ¬Can H (r+2) ∅)
    (hr : 550 ≤ r) (hd : 550 ≤ d) (hm : Fintype.card V = d+r+2) :
    100 * Fintype.card I ≤ 2972 * target d := by
  have h := scale_rows R hd hm (show (0:ℝ) ≤ 23.4 by norm_num)
    (fun R' => regular_limit R' maxi hr)
  have z : 100*(Fintype.card I:ℝ) ≤ 2972*(target d:ℝ) := by
    linarith [(Nat.cast_nonneg (target d) : (0:ℝ) ≤ target d)]
  exact_mod_cast z

lemma row_89 (R : Rows H r (I × Bool)) (maxi : ¬Can H (r+2) ∅)
    (hr : 4000 ≤ r) (hd : 550 ≤ d) (hm : Fintype.card V = d+r+2) :
    100 * Fintype.card I ≤ 89 * target d := by
  have h := scale_rows R hd hm (show (0:ℝ) ≤ 0.7 by norm_num)
    (fun R' => far_limit R' maxi hr)
  have z : 100*(Fintype.card I:ℝ) ≤ 89*(target d:ℝ) := by
    linarith [(Nat.cast_nonneg (target d) : (0:ℝ) ≤ target d)]
  exact_mod_cast z

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r d : ℕ}
    [Fintype V] [Fintype I]

theorem row_rate (R : Rows H r (I × Bool)) (maxi : ¬Can H (r+2) ∅)
    (hr : 4000 ≤ r) (hd : 67 ≤ d) (hm : Fintype.card V = d+r+2) :
    exp ((r:ℝ)/900) * Fintype.card I ≤ 4.5*(r+1:ℝ)*target d := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have lim := row_limit R maxi hr
    rw [Many,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,not_le] at lim
    have root := target_root hd (by omega : d+3 ≤ Fintype.card V)
    have f : (2:ℝ)^Fintype.card V = (2*2^(d+1)) * 2^r := by
      rw [show Fintype.card V = (d+1+1)+r by omega,pow_add,pow_succ]
      ring
    apply le_of_mul_le_mul_right _
      (show 0 < 2 * (2:ℝ)^r * √(Fintype.card V:ℝ) by positivity)
    calc
      _ = exp ((r:ℝ)/900) *
        (Fintype.card I * 2 * (2:ℝ)^r * √(Fintype.card V:ℝ)) := by ring
      _ ≤ _ := lim.le
      _ = 3*(r+1:ℝ)*2^r * (2*2^(d+1)) := by rw [f]; ring
      _ ≤ 3*(r+1:ℝ)*2^r * (3 * √(Fintype.card V:ℝ) * target d) :=
        mul_le_mul_of_nonneg_left root (by positivity)
      _ = _ := by ring
  · rw [show Fintype.card I = 0 by omega,Nat.cast_zero,mul_zero]
    positivity

theorem row_target (R : Rows H r (I × Bool)) (maxi : ¬Can H (r+2) ∅)
    (hr : 9900 ≤ r) (hd : 67 ≤ d) (hm : Fintype.card V = d+r+2) :
    10 * Fintype.card I ≤ 9 * target d := by
  have h := (mul_le_mul_of_nonneg_right (exp_threshold hr)
    (by positivity : (0:ℝ) ≤ Fintype.card I)).trans (row_rate R maxi (by omega) hd hm)
  have hh : 10*(Fintype.card I:ℝ) ≤ 9*(target d:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r+1:ℝ) by positivity)
    linarith
  exact_mod_cast hh

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square

noncomputable section

variable {m n d r j g : ℕ}

lemma seed_step (x y z j : ℕ)
    (hx : 100 * x * 29^3 * 21^(j+3) ≤ 15 * z * 21^3 * 29^(j+3))
    (hy : 100 * y * 29^3 * 21^j ≤ 15 * z * 21^3 * 29^j) :
    100 * (x+y) * 29^3 * 21^(j+4) ≤ 15 * z * 21^3 * 29^(j+4) := by
  rw [pow_add,pow_add] at hx ⊢
  calc
    _ = 100*x*29^3*(21^j*21^3)*21 + 100*y*29^3*21^j*21^4 := by ring_nf
    _ ≤ 15*z*21^3*(29^j*29^3)*21 + 15*z*21^3*29^j*21^4 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)
    _ = 15*z*21^3*29^j*(29^3*21+21^4) := by ring_nf
    _ ≤ 15*z*21^3*29^j*29^4 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring_nf

lemma representative_weight (he : m+3*g = 135+j) :
    100*m.choose g*29^3*21^j ≤ 15*target 66*21^3*29^j := by
  induction j using Nat.strong_induction_on generalizing m g with
  | ind j ih =>
    by_cases hj : j < 4
    · exact seed_sound hj he
    by_cases hn : m < g
    · simp [Nat.choose_eq_zero_of_lt hn]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [add_comm] at hk
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hx := @ih (k+3) (by omega) a g (by omega)
    rw [hk,ha]
    cases g with
    | zero =>
      have e := seed_step (a.choose 0) 0 _ k hx (by simp)
      simpa using e
    | succ b =>
      rw [Nat.choose_succ_succ,add_comm ((a).choose b)]
      exact seed_step _ _ _ _ hx (@ih k (by omega) a b (by omega))

lemma ratio_move {x y a b i k : ℕ} (h : x*a^i ≤ y*b^i) (hab : a ≤ b) (hij : i ≤ k) :
    x*a^k ≤ y*b^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hab _)

lemma rep_first (hd : 66 ≤ d) (hr : r+2 ≤ d) :
    100*(d+r+2).choose ((d-r+4)/3)*21^(2*(d-66)) ≤
      15*target 66*29^(2*(d-66)) := by
  let g := (d-r+4)/3
  let j := d+r+2+3*g-135
  have h := representative_weight (m := d+r+2) (g := g) (j := j) (by unfold j g; omega)
  have h' := ratio_move h (by decide) (k := 3+2*(d-66)) (by unfold j g; omega)
  rw [pow_add,pow_add 29] at h'
  apply le_of_mul_le_mul_right _ (show 0 < 29^3*21^3 by decide)
  change 100*(d+r+2).choose g*21^(2*(d-66))*(29^3*21^3) ≤ _
  calc
    _ = 100*(d+r+2).choose g*29^3*(21^3*21^(2*(d-66))) := by ring_nf
    _ ≤ 15*target 66*21^3*(29^3*29^(2*(d-66))) := h'
    _ = _ := by ring_nf

lemma rep_decay (k : ℕ) :
    target 66 * 29^(2*k) * 60^k ≤ target (66+k) * 21^(2*k) * 59^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := target_growth (d := 66+k) (by omega)
    have e : target (66+k) * (29^2*60) ≤ target (66+k+1)*(21^2*59) := by omega
    rw [show 2*(k+1) = 2*k+2 by omega,pow_add,pow_add 21,pow_succ 60,pow_succ 59]
    calc
      _ = target 66 * 29^(2*k) * 60^k * (29^2*60) := by ring_nf
      _ ≤ target (66+k) * 21^(2*k) * 59^k * (29^2*60) := Nat.mul_le_mul_right _ ih
      _ = target (66+k) * (29^2*60) * (21^(2*k)*59^k) := by ring_nf
      _ ≤ _ := (Nat.mul_le_mul_right _ e).trans (le_of_eq (by ring_nf))

theorem exceptional_cap {a b : ℕ} (hd : 66 ≤ d) (hr : r+2 ≤ d)
    (ha : a ≤ d-66) (hb : 15*59^a ≤ b*60^a) :
    100*(d+r+2).choose ((d-r+4)/3) ≤ b * target d := by
  let k := d-66
  let E := (d+r+2).choose ((d-r+4)/3)
  have e : 100*E*21^(2*k) ≤ 15*target 66*29^(2*k) := rep_first hd hr
  have ratio := rep_decay k
  rw [show 66+k = d by unfold k; omega] at ratio
  have coeff := ratio_move hb (by decide) (k := k) ha
  apply le_of_mul_le_mul_right _ (show 0 < 21^(2*k)*60^k by positivity)
  change 100*E*(21^(2*k)*60^k) ≤ _
  calc
    _ = 100*E*21^(2*k)*60^k := by ring_nf
    _ ≤ 15*target 66*29^(2*k)*60^k := Nat.mul_le_mul_right _ e
    _ = 15*(target 66*29^(2*k)*60^k) := by ring_nf
    _ ≤ 15*(target d*21^(2*k)*59^k) := Nat.mul_le_mul_left _ ratio
    _ = 15*59^k*(target d*21^(2*k)) := by ring_nf
    _ ≤ _ := (Nat.mul_le_mul_right _ coeff).trans (le_of_eq (by ring_nf))

end
end PartitionCuts.Square
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r d g : ℕ}

lemma orient (h : Large H) (A : I → Bool → Finset V) (hne : ∀ i b, (A i b).Nonempty)
    (good : ∀ i, Disjoint (A i false) (A i true) ∧ Can H r (A i false ∪ A i true))
    (bad : ∀ i j, i ≠ j → ∀ b c, Disjoint (A i b) (A j c) → ¬Can H r (A i b ∪ A j c)) :
    Nonempty (Rows H r (I × Bool)) := by
  have e (p : I × Bool) :
      Disjoint (A p.1 p.2) (A p.1 (!p.2)) ∧ Can H r (A p.1 p.2 ∪ A p.1 (!p.2)) := by
    rcases p with ⟨i,b⟩
    cases b
    · exact good i
    · exact ⟨(good i).1.symm,by rw [union_comm]; exact (good i).2⟩
  choose M hs hc hp hd using fun p => (e p).2
  refine ⟨⟨fun p => A p.1 p.2,fun p => A p.1 (!p.2),M,h,fun p => (e p).1,hs,hc,hp,hd,?_⟩⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ ne dis
  by_cases eq : i = j
  · subst j
    have ec : b = !c := by
      cases b <;> cases c <;> first | rfl | exact False.elim (ne rfl)
    change Disjoint (A i b) (A i (!c)) at dis
    rw [← ec] at dis
    obtain ⟨v,hv⟩ := hne i b
    exact False.elim (disjoint_left.mp dis hv hv)
  · exact bad i j eq b (!c) dis

variable [Fintype V] [Fintype I] [DecidableEq I]
    {C : I → Finset (Finset V)} {f : Finset V → I}

lemma extract_rows (a : Assigned C H f) (h : Large H) (hn : ¬Rainbow C (r+2))
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hg : 2 ≤ g) (bound : Fintype.card V + 2 < 2*r + 3*g + 3)
    (cov : ∀ i, i ∉ H.image f → ∀ X ∈ small g (C i), ∃ E ∈ H, E ⊆ X) :
    Nonempty (Rows H r (↥(univ \ H.image f) × Bool)) := by
  let J := ↥(univ \ H.image f)
  have off (i : J) : i.val ∉ H.image f := (mem_sdiff.mp i.property).2
  have one (i : J) (X : Finset V) (hx : X ∈ C i.val) : ¬Can H (r+1) X :=
    a.one hn (off i) hx ((hl _).live hx)
  have size (i : J) : (small g (C i.val)).card = r :=
    le_antisymm (few_small h (hp _) (hc _) (cov _ (off i)) (one i))
      (many_small (hl _) (hp _) (hc _) hg bound)
  choose A ha hd hr using fun i : J =>
    get_sides h (hp i.val) (hc _) hg (Nat.zero_le _) (cov _ (off i)) (size i)
  exact orient h A (fun i b => (hl _).live (ha i b)) (fun i => ⟨hd i,(hr i).can⟩)
    (fun i j he b c => a.two hn (off i) (off j) (mt Subtype.ext he)
      (ha i b) (ha j c) ((hl _).live (ha i b)) ((hl _).live (ha j c)))

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    {C : I → Finset (Finset V)} {r d : ℕ}

theorem column_rows [Nonempty I] (hd : r+2 ≤ d) (hm : Fintype.card V = d+r+2)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hn : ¬Rainbow C (r+2)) :
    ∃ (H : Finset (Finset V)) (S : Finset I), ¬Can H (r+2) ∅ ∧
      Nonempty (Rows H r (↥S × Bool)) ∧
      Fintype.card I ≤ (d+r+2).choose ((d-r+4)/3) + S.card := by
  let g := (d-r+4)/3
  let S := fun i => small g (C i)
  obtain ⟨H,f,a,sub,anti,cov⟩ := representatives univ S
  have valid : Assigned C H f := a.change (fun _ => filter_subset _ _)
  have h : Large H := fun E he => hl _ E (valid.valid E he)
  have hg : 2 ≤ g := by unfold g; omega
  have bound : Fintype.card V + 2 < 2*r + 3*g + 3 := by unfold g; omega
  have used := small_width anti (show g ≤ Fintype.card V/2 by unfold g; omega)
    (fun E he => (mem_filter.mp (a.valid E he)).2)
  have rows := extract_rows valid h hn hc hp hl hg bound (fun i => cov i (mem_univ _))
  have total := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn a.distinct,card_univ] at total
  refine ⟨H,_,valid.zero hn,rows,?_⟩
  rw [hm] at used
  unfold g at used
  omega

theorem large_bound (hr : 9900 ≤ r) (hd : r+2 ≤ d) (hm : Fintype.card V = d+r+2)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hn : ¬Rainbow C (r+2)) :
    100 * Fintype.card I ≤ 97 * target d := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    obtain ⟨H,S,maxi,⟨R⟩,total⟩ := column_rows hd hm hc hp hl hn
    have rest := row_target R maxi hr (by omega) hm
    rw [Fintype.card_coe] at rest
    have rare := exceptional_cap (a := 50) (b := 7) (by omega : 66 ≤ d) hd
      (by omega) (by decide +kernel)
    omega
  · omega

theorem large_columns {k : ℕ} (hk : 9902 ≤ k) (hd : k ≤ d) (hm : Fintype.card V = d+k)
    (hc : ∀ i, (C i).card = k) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (big : (d+1).choose (d/2) < Fintype.card I) : Rainbow C k := by
  by_contra hn
  change target d < Fintype.card I at big
  obtain ⟨r,rfl⟩ : ∃ r, k = r+2 := ⟨k-2,by omega⟩
  have e := large_bound (r := r) (d := d) (by omega) hd (by omega) hc hp hl hn
  omega

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r d n : ℕ}
  [Fintype V] [Fintype I]

lemma layer (R : Rows H r I) (u : ℕ) :
    Fintype.card I * r.choose u ≤ center (Fintype.card V) := by
  classical
  let J := (i : I) × ↥((R.co i).powersetCard u)
  let g (p : J) := R.left p.1 p.2.val
  have eq (p q : J) (he : g p ⊆ g q) : p = q := by
    obtain ⟨i,s⟩ := p
    obtain ⟨j,t⟩ := q
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp s.property
    obtain ⟨ht,ct⟩ := mem_powersetCard.mp t.property
    obtain ⟨e,es⟩ := R.compare hs ht (cs.trans ct.symm) he
    subst j
    rw [show s = t from Subtype.ext es]
  have anti : IsAntichain (· ⊆ ·) (↑(univ.image g) : Set (Finset V)) := by
    intro S hs T ht ne sub
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    obtain ⟨q,_,rfl⟩ := mem_image.mp ht
    exact ne (congrArg _ (eq p q sub))
  have hi : Function.Injective g := fun p q h => eq p q h.subset
  have a := anti.sperner
  rw [card_image_of_injective _ hi,card_univ] at a
  have he : Fintype.card J = Fintype.card I * r.choose u := by
    unfold J
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,card_powersetCard,R.count,sum_const,card_univ,smul_eq_mul]
  rw [he] at a
  exact a

lemma layer_both (R : Rows H r (I × Bool)) :
    2 * center r * Fintype.card I ≤ center (Fintype.card V) := by
  have h := layer R (r/2)
  rw [Fintype.card_prod,Fintype.card_bool] at h
  unfold center at h ⊢
  linarith

lemma lift_center (a k : ℕ) : center (a+k) ≤ 2^k * center a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc,pow_succ]
    linarith [center_step (a+k)]

lemma coefficient100 (hr : r < 4950) : 2^r ≤ 100*center r := by
  have h : 4^r ≤ 100^2*center r^2 :=
    (center_sharp r).trans (Nat.mul_le_mul_right _ (by omega))
  by_contra ne
  have e := Nat.pow_lt_pow_left (not_le.mp ne) (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,mul_comm r,pow_mul] at e
  exact h.not_gt e

lemma layer_103 (R : Rows H r (I × Bool)) (hr : r < 4950)
    (hd : 66 ≤ d) (hm : Fintype.card V = d+r+2) : Fintype.card I ≤ 103 * target d := by
  have c : 100*center (d+1) ≤ 103*target d := by
    apply le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
    have e := Nat.mul_le_mul_right (target d) (show 100*(d+3) ≤ 103*(d+1) by omega)
    linarith [center_ratio_target d]
  apply le_of_mul_le_mul_left _ (show 0 < 2*center r by have := center_pos r; positivity)
  calc
    _ ≤ _ := layer_both R
    _ = center (d+1+(r+1)) := by rw [hm]; congr 1; omega
    _ ≤ 2^(r+1)*center (d+1) := lift_center _ _
    _ = 2^r*(2*center (d+1)) := by rw [pow_succ]; ring
    _ ≤ 100*center r*(2*center (d+1)) := Nat.mul_le_mul_right _ (coefficient100 hr)
    _ = 2*center r*(100*center (d+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ c

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {r d n a b : ℕ}

lemma small_coeff (hr : r < n) (hn : 40 ≤ n) (h : 8*n*100^2 ≤ 5*a^2) :
    100*2^r ≤ a*center r := by
  have g : 5*4^r ≤ 8*n*center r^2 := by
    by_cases e : 31 ≤ r
    · exact (close_center e).trans (Nat.mul_le_mul_right _ (by omega))
    · apply le_trans (Nat.mul_le_mul_left 5 (center_sharp r))
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  have l : 100^2*4^r ≤ a^2*center r^2 := by
    linarith only [Nat.mul_le_mul_left (100^2) g,Nat.mul_le_mul_right (center r^2) h]
  by_contra ne
  have e := Nat.pow_lt_pow_left (not_le.mp ne) (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,← pow_mul,mul_comm r,pow_mul] at e
  exact l.not_gt e

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {H : Finset (Finset V)}

lemma layer_scale (R : Rows H r (I × Bool)) (hr : 100*2^r ≤ a*center r)
    (h : a*(d+3) ≤ b*(d+1)) (hm : Fintype.card V = d+r+2) :
    100*Fintype.card I ≤ b * target d := by
  have c : a*center (d+1) ≤ b*target d := by
    apply le_of_mul_le_mul_left _ (show 0 < d+1 by omega)
    linarith only [Nat.mul_le_mul_right (target d) h,Nat.mul_le_mul_left a (center_ratio_target d)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*center r by have := center_pos r; positivity)
  calc
    _ = 100*(2*center r * Fintype.card I) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (layer_both R)
    _ = 100*center (d+1+(r+1)) := by rw [hm]; congr 2; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (lift_center _ _)
    _ = 100*2^r*(2*center (d+1)) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hr
    _ = 2*center r*(a*center (d+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ c

lemma layer_mid (R : Rows H r (I × Bool)) (hr : r+2 ≤ d)
    (hd : 66 ≤ d) (he : d < 400) (hm : Fintype.card V = d+r+2) :
    100*Fintype.card I ≤ 2610*target d := by
  exact layer_scale R (small_coeff (a := 2530) (by omega : r < 400) (by decide) (by decide))
    (by omega) hm

lemma layer_far (R : Rows H r (I × Bool)) (maxi : ¬Can H (r+2) ∅)
    (hr : r+2 ≤ d) (hd : 400 ≤ d) (hm : Fintype.card V = d+r+2) :
    100*Fintype.card I ≤ 2982*target d := by
  by_cases e : r < 550
  · exact layer_scale R (small_coeff (a := 2967) e (by decide) (by decide)) (by omega) hm
  · linarith [row_2972 R maxi (by omega) (by omega : 550 ≤ d) hm,show 0 ≤ target d by omega]

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
variable {d r k : ℕ}

def allowance (d : ℕ) := min (104 * target d) (target (d+7))

def table_limit (d : ℕ) := min (104 * bin (d+1) (d/2)) (bin (d+7+1) ((d+7)/2))

lemma table_limit_eq (d : ℕ) : table_limit d = allowance d := by
  simp only [table_limit,allowance,target,bin_eq]

def row_test (d r : ℕ) : Bool :=
  decide (2 * bin r (r/2) * (bin (d+r+2) ((d-r+4)/3) + 20*d*d) +
    bin (d+r+2) ((d+r+2)/2) ≤ 2 * bin r (r/2) * table_limit d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem low_table :
    interval (fun d => decide (20*d*d ≤ table_limit d) &&
      interval (row_test d) 0 (d-1)) 0 66 = true := by decide +kernel

lemma low_bound (hd : d < 66) (hr : r+2 ≤ d) :
    2 * center r * ((d+r+2).choose ((d-r+4)/3) + 20*d*d) +
      center (d+r+2) ≤ 2 * center r * allowance d := by
  have h := interval_sound (n := d) low_table (by omega) (by omega)
  rw [Bool.and_eq_true] at h
  have test := interval_sound (n := r) h.2 (by omega) (by omega)
  simpa only [row_test,decide_eq_true_eq,table_limit_eq,bin_eq,center] using test

lemma poly (hd : 66 ≤ d) : 40*d*d ≤ target d := by
  induction d,hd using Nat.le_induction with
  | base =>
    rw [target,← bin_eq]
    decide +kernel
  | succ d hd ih =>
    have h : 35 * (40*(d+1)*(d+1)) ≤ 68 * (40*d*d) := by nlinarith
    linarith [target_growth hd]

lemma growth (hd : 66 ≤ d) (k : ℕ) : 68^k * target d ≤ 35^k * target (d+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.mul_le_mul_left (35^k) (target_growth (d := d+k) (by omega))
    rw [pow_succ,pow_succ,← add_assoc]
    linarith

lemma allowance_eq (hd : 66 ≤ d) : allowance d = 104 * target d := by
  unfold allowance
  apply min_eq_left
  apply le_of_mul_le_mul_left _ (show 0 < 35^7 by positivity)
  linarith [growth hd 7,show 0 ≤ target d by omega]

lemma holdback (d : ℕ) : 20*d*d ≤ allowance d := by
  by_cases h : 66 ≤ d
  · rw [allowance_eq h]
    linarith [poly h]
  · have t := interval_sound (n := d) low_table (by omega) (by omega)
    rw [Bool.and_eq_true] at t
    simpa only [decide_eq_true_eq,table_limit_eq] using t.1

lemma high_degree (d : ℕ) : 10*d ≤ allowance d := by
  apply le_trans _ (holdback d)
  cases d <;> nlinarith

end
end PartitionCuts.Square.Hits
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {d r k : ℕ}

def allowance (d : ℕ) := min (30 * target d) (target (d+5))

def table_limit (d : ℕ) := min (30 * bin (d+1) (d/2)) (bin (d+5+1) ((d+5)/2))

lemma table_limit_eq (d : ℕ) : table_limit d = allowance d := by
  simp only [table_limit,allowance,target,bin_eq]

def row_test (d r : ℕ) : Bool :=
  decide (2 * bin r (r/2) * (bin (d+r+2) ((d-r+4)/3) + 10*d*d) +
    bin (d+r+2) ((d+r+2)/2) ≤ 2 * bin r (r/2) * table_limit d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem low_table :
    interval (fun d => decide (10*d*d ≤ table_limit d) &&
      interval (row_test d) 0 (d-1)) 0 66 = true := by decide +kernel

lemma low_bound (hd : d < 66) (hr : r+2 ≤ d) :
    2 * center r * ((d+r+2).choose ((d-r+4)/3) + 10*d*d) +
      center (d+r+2) ≤ 2 * center r * allowance d := by
  have h := interval_sound (n := d) low_table (by omega) (by omega)
  rw [Bool.and_eq_true] at h
  have test := interval_sound (n := r) h.2 (by omega) (by omega)
  simpa only [row_test,decide_eq_true_eq,table_limit_eq,bin_eq,center] using test

lemma poly (hd : 66 ≤ d) : 1000*d*d ≤ target d := by
  induction d,hd using Nat.le_induction with
  | base =>
    rw [target,← bin_eq]
    decide +kernel
  | succ d hd ih =>
    have h : 35 * (1000*(d+1)*(d+1)) ≤ 68 * (1000*d*d) := by nlinarith
    linarith [target_growth hd]

lemma target_growth (hd : 400 ≤ d) : 199 * target d ≤ 100 * target (d+1) := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd d
  · rw [show d = 2*k by omega,target,target,show (2*k+1)/2 = k by omega,show 2*k/2 = k by omega]
    have e := Nat.choose_mul_succ_eq (2*k+1) k
    rw [show 2*k+1+1-k = k+2 by omega] at e
    apply le_of_mul_le_mul_right _ (show 0 < k+2 by omega)
    calc
      _ = (2*k+1).choose k*(199*(k+2)) := by ring
      _ ≤ (2*k+1).choose k*((2*k+1+1)*100) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← mul_assoc,e]; ring
  · rw [hk,target,target,show (2*k+1)/2 = k by omega,show (2*k+1+1)/2 = k+1 by omega]
    rw [Nat.choose_succ_succ']
    have h : (2*k+1+1).choose k ≤ (2*k+1+1).choose (k+1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    omega

lemma growth (hd : 400 ≤ d) (k : ℕ) : 199^k * target d ≤ 100^k * target (d+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.mul_le_mul_left (100^k) (target_growth (d := d+k) (by omega))
    rw [pow_succ,pow_succ,← add_assoc]
    linarith

lemma allowance_eq (hd : 400 ≤ d) : allowance d = 30 * target d := by
  unfold allowance
  apply min_eq_left
  apply le_of_mul_le_mul_left _ (show 0 < 100^5 by positivity)
  linarith [growth hd 5,show 0 ≤ target d by omega]

lemma allowance_mid (hd : 66 ≤ d) : 27*target d ≤ allowance d := by
  unfold allowance
  apply le_min (Nat.mul_le_mul_right _ (by decide))
  apply le_of_mul_le_mul_left _ (show 0 < 35^5 by positivity)
  linarith [Hits.growth hd 5,show 0 ≤ target d by omega]

lemma holdback (d : ℕ) : 10*d*d ≤ allowance d := by
  by_cases h : 66 ≤ d
  · linarith [poly h,allowance_mid h]
  · have t := interval_sound (n := d) low_table (by omega) (by omega)
    rw [Bool.and_eq_true] at t
    simpa only [decide_eq_true_eq,table_limit_eq] using t.1

lemma high_degree (d : ℕ) : 20*d ≤ allowance d := by
  by_cases hd : 2 ≤ d
  · apply le_trans _ (holdback d)
    nlinarith
  · interval_cases d <;> decide +kernel

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits.Slices

open Finset
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    {C : I → Finset (Finset V)} {r d : ℕ}

theorem large_bound (hr : 4000 ≤ r) (hd : r+2 ≤ d) (hm : Fintype.card V = d+r+2)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hn : ¬Rainbow C (r+2)) :
    100 * Fintype.card I ≤ 90 * target d := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    obtain ⟨H,S,maxi,⟨R⟩,total⟩ := column_rows hd hm hc hp hl hn
    have rest := row_89 R maxi hr (by omega) hm
    rw [Fintype.card_coe] at rest
    have rare := exceptional_cap (a := 166) (b := 1) (by omega : 66 ≤ d) hd
      (by omega) (by decide +kernel)
    omega
  · omega

theorem large_columns {k : ℕ} (hk : 4002 ≤ k) (hd : k ≤ d) (hm : Fintype.card V = d+k)
    (hc : ∀ i, (C i).card = k) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (big : (d+1).choose (d/2) < Fintype.card I) : Rainbow C k := by
  by_contra hn
  change target d < Fintype.card I at big
  obtain ⟨r,rfl⟩ : ∃ r, k = r+2 := ⟨k-2,by omega⟩
  have e := large_bound (r := r) (d := d) (by omega) hd (by omega) hc hp hl hn
  omega

theorem core_bound (hd : r+2 ≤ d) (hm : Fintype.card V = d+r+2)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hn : ¬Rainbow C (r+2)) :
    Fintype.card I + 10*d*d ≤ allowance d := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    obtain ⟨H,S,maxi,⟨R⟩,total⟩ := column_rows hd hm hc hp hl hn
    by_cases e : 66 ≤ d
    · have rare := exceptional_cap (a := 0) (b := 15) e hd (by omega) (by decide)
      by_cases h : 400 ≤ d
      · have rest := layer_far R maxi hd h hm
        rw [Fintype.card_coe] at rest
        rw [allowance_eq h]
        linarith [poly e]
      · have rest := layer_mid R hd e (by omega) hm
        rw [Fintype.card_coe] at rest
        linarith [poly e,allowance_mid e]
    · have rest := layer_both R
      rw [Fintype.card_coe,hm] at rest
      apply le_of_mul_le_mul_left _ (show 0 < 2*center r by have := center_pos r; positivity)
      have mul := Nat.mul_le_mul_left (2*center r) total
      linarith [low_bound (by omega) hd]
  · rw [show Fintype.card I = 0 by omega,zero_add]
    exact holdback d

end
end PartitionCuts.Square.Hits.Slices
end

section
namespace PartitionCuts.Square.Hits

open Finset
noncomputable section
open Real
variable {V I : Type} [DecidableEq V] {H : Finset (Finset V)} {r d : ℕ}
  [Fintype V] [Fintype I]

lemma exp_middle (hr : 4950 ≤ r) : (r+1:ℝ)/22 ≤ exp ((r:ℝ)/900) := by
  induction r,hr using Nat.le_induction with
  | base =>
    have a : (2.718:ℝ) ≤ exp 1 := by
      apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
      norm_num [sum_range_succ,Nat.factorial]
    have b : (1.64:ℝ) ≤ exp (1/2) := by
      apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [sum_range_succ,Nat.factorial]
    rw [show ((4950:ℕ):ℝ)/900 = (5:ℕ) * (1:ℝ) + 1/2 by norm_num,
      Real.exp_add,Real.exp_nat_mul]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) a 5) b
      (by norm_num) (by positivity))
    norm_num
  | succ r hr ih =>
    have h : (4950:ℝ) ≤ r := by exact_mod_cast hr
    rw [Nat.cast_succ,add_div (r:ℝ) 1 900,Real.exp_add]
    apply le_trans _ (mul_le_mul ih (add_one_le_exp (1/900)) (by norm_num) (exp_pos _).le)
    linarith

lemma row_universal (R : Rows H r (I × Bool)) (maxi : ¬Can H (r+2) ∅)
    (hr : r+2 ≤ d) (hd : 66 ≤ d) (hm : Fintype.card V = d+r+2) :
    Fintype.card I ≤ 103 * target d := by
  by_cases h : r < 4950
  · exact layer_103 R h hd hm
  have e := (mul_le_mul_of_nonneg_right (exp_middle (not_lt.mp h))
    (by positivity : (0:ℝ) ≤ Fintype.card I)).trans
    (row_rate R maxi (by omega) (by omega) hm)
  have hh : (Fintype.card I:ℝ) ≤ 99*(target d:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r+1:ℝ) by positivity)
    linarith
  exact (show Fintype.card I ≤ 99 * target d by exact_mod_cast hh).trans
    (Nat.mul_le_mul_right _ (by decide))

variable [DecidableEq I] {C : I → Finset (Finset V)}

theorem core_bound (hd : r+2 ≤ d) (hm : Fintype.card V = d+r+2)
    (hc : ∀ i, (C i).card = r+2) (hp : ∀ i, Packing (C i)) (hl : ∀ i, Large (C i))
    (hn : ¬Rainbow C (r+2)) :
    Fintype.card I + 20*d*d ≤ allowance d := by
  by_cases hi : 0 < Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp hi
    obtain ⟨H,S,maxi,⟨R⟩,total⟩ := column_rows hd hm hc hp hl hn
    by_cases e : 66 ≤ d
    · have rest := row_universal R maxi hd e hm
      rw [Fintype.card_coe] at rest
      have rare := exceptional_cap (a := 0) (b := 15) e hd (by omega) (by decide)
      rw [allowance_eq e]
      linarith [poly e]
    · have rest := layer_both R
      rw [Fintype.card_coe,hm] at rest
      apply le_of_mul_le_mul_left _ (show 0 < 2*center r by have := center_pos r; positivity)
      have mul := Nat.mul_le_mul_left (2*center r) total
      linarith [low_bound (by omega) hd]
  · rw [show Fintype.card I = 0 by omega,zero_add]
    exact holdback d

end
end PartitionCuts.Square.Hits
end
