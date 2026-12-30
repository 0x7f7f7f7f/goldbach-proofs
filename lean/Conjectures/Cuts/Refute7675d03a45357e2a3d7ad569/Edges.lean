import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Rail

namespace GS03.Rail
noncomputable section
open Finset TH TH.SeedAux GS03Support GS03Support.PacketAux
open scoped Classical

variable {m N q W b : ℕ} {Z : ℝ} (R : Rail m N q W Z)

def edge (u : ℕ) := (Ioc u (u+W)).filter fun i => R.p ∣ i+2

def sides (u v : ℕ) := R.edge u ∪ R.edge v

def ends (a : Key) :=
  let B := R.wave.p a
  R.sides (B.c-B.w) B.c ∪ R.sides B.c (B.c+B.w)

def changes := (keys m).biUnion R.ends ∪ {6,6+W}

def exception := R.changes ∪ R.changes.image (fun z => N+1+W-z)

lemma edge_card (u : ℕ) : (R.edge u).card ≤ spread m :=
  mark_card R.pos _ _ (by omega) (by rw [← R.plen])

lemma sides_card (u v : ℕ) : (R.sides u v).card ≤ 2*spread m := by
  refine (card_union_le _ _).trans ?_
  have := R.edge_card u; have := R.edge_card v; omega

lemma ends_card (a : Key) : (R.ends a).card ≤ 4*spread m := by
  let B := R.wave.p a
  refine (card_union_le (R.sides (B.c-B.w) B.c) (R.sides B.c (B.c+B.w))).trans ?_
  have := R.sides_card (B.c-B.w) B.c
  have := R.sides_card B.c (B.c+B.w)
  omega

lemma exception_card : 2*R.exception.card ≤ budget m := by
  have hu : ((keys m).biUnion R.ends).card ≤ 2*m*(4*spread m) := by
    refine card_biUnion_le.trans ((sum_le_sum (s := keys m) (fun a _ => R.ends_card a)).trans_eq ?_)
    simp only [keys,sum_const,smul_eq_mul,card_product,card_range,card_univ,Fintype.card_bool]; ring
  have h₁ : R.changes.card ≤ 2*m*(4*spread m)+2 :=
    (card_union_le _ _).trans (Nat.add_le_add hu card_le_two)
  have h₂ : R.exception.card ≤ R.changes.card + R.changes.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hp : 1 ≤ spread m := by unfold spread; exact one_le_pow₀ (by decide)
  unfold budget
  nlinarith only [h₁,h₂,hp,Nat.zero_le (m*spread m)]

private lemma band_change {r u v i : ℕ} (hp : R.p ∣ r) (hw : r ∣ W)
    (h : bandSeq r u v i ≠ bandSeq r u v (i-W)) : i ∈ R.sides u v := by
  have same (hi : W ≤ i) : r ∣ i+2 ↔ r ∣ i-W+2 := by
    rw [← Nat.dvd_add_left (b := i-W+2) hw,show i-W+2+W=i+2 by omega]
  have hmark : r ∣ i+2 := by
    by_contra hn
    apply h
    by_cases hi : W ≤ i
    · simp [bandSeq,mark,hn,mt (same hi).mpr hn]
    · simp [bandSeq,mark,hn,show i-W=0 by omega]
  have hdiff : (u < i ∧ i ≤ u+W) ∨ (v < i ∧ i ≤ v+W) := by
    by_contra hn
    apply h
    by_cases hi : W ≤ i
    · have hh : (u < i ∧ i ≤ v) ↔ (u < i-W ∧ i-W ≤ v) := by omega
      simp only [bandSeq,mark,same hi,hh]
    · simp [bandSeq,show i-W=0 by omega,show ¬ (u < i ∧ i ≤ v) by omega]
  rcases hdiff with hx|hx
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr hx,hp.trans hmark⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr hx,hp.trans hmark⟩)

lemma no_change {i : ℕ} (hi : i ∉ R.changes) (b : ℕ) :
    R.coded b i = R.coded b (i-W) := by
  have h₁ : i ≠ 6 := fun h => hi (mem_union_right _ (by simp [h]))
  have h₂ : i-W ≠ 6 := fun h =>
    hi (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr (by omega))))
  simp only [coded,Pi.add_apply,ite_eq_right h₁,ite_eq_right h₂,raw,add_zero]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hp,hw,_⟩ := R.mult a.1 (mem_range.mp (mem_product.mp ha).1)
  have he : i ∉ R.ends a := fun h => hi (mem_union_left _ (mem_biUnion.mpr ⟨a,ha,h⟩))
  rw [record,Pi.sub_apply,Pi.sub_apply]
  apply congrArg₂ (· - ·)
  · by_contra h
    exact he (mem_union_left _ (R.band_change hp hw h))
  · by_contra h
    exact he (mem_union_right _ (R.band_change hp hw h))

lemma boundaries (hn : 6 ≤ N) (b : ℕ) : Boundary N W (R.coded b) R.exception := by
  intro z hz h
  by_contra hnz
  have hi : z ∉ R.changes := fun h => hnz (mem_union_left _ h)
  have hj : N+1+W-z ∉ R.changes := fun h =>
    hnz (mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩))
  have he := R.no_change hj b
  rw [show N+1+W-z-W=N+1-z by omega] at he
  have h₁ : R.coded b (N+1-(z-W)) = R.coded b (N+1+W-z) := by
    by_cases hw : W ≤ z
    · rw [show N+1-(z-W)=N+1+W-z by omega]
    · rw [R.outside hn (Or.inr (by omega)),R.outside hn (Or.inr (by omega))]
  apply h
  simp only [antisym,Pi.sub_apply,rev,h₁,he,R.no_change hi b]

lemma long (hn : 6 ≤ N) (hb : b ≤ 1) :
    Long N q W b (budget m) R.G (R.coded b) R.exception := by
  refine ⟨fun i _ => (R.coded_dig hb).1, fun i _ => (R.coded_dig hb).2, R.coded_sp _,
    ?_, R.coded_close hb,?_,R.boundaries hn _,R.exception_card⟩
  · rw [R.coded_mass,R.raw_bal,ite_eq_left hn,zero_add]
  · rw [antisym,Pi.sub_apply,rev,Nat.sub_zero,R.outside hn (Or.inr (by omega)),
      R.outside hn (Or.inl rfl),sub_self]

end
end GS03.Rail
