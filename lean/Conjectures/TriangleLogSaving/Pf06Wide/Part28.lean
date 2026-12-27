import Conjectures.TriangleLogSaving.Pf06Wide.Part27

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

def view (k : ℕ) (R : Masks) :=
  R.powerset.image fun S => project k S

theorem view_card (h : R ∈ parts H 2) : (view k R).card ≤ 4 := by
  apply card_image_le.trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (part_iff.mp h).2

theorem lift_pair (a : H ⊆ (range k).powerset) (b : U ∈ trim H)
    (c : V ∈ trim H) (d : U ≠ V) :
    ∃ R ∈ parts H 2, U ∈ view k R ∧ U ∆ V = project k R := by
  obtain ⟨R,i,rfl⟩ := mem_image.mp (trim_sub a b)
  obtain ⟨S,j,rfl⟩ := mem_image.mp (trim_sub a c)
  obtain ⟨u,v⟩ := part_iff.mp i
  obtain ⟨y,w⟩ := part_iff.mp j
  have r : Disjoint R S := by
    apply disjoint_left.mpr
    intro x l m
    have t : R = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr l)
      (by rw [card_singleton];exact v) |>.symm
    have z : S = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by rw [card_singleton];exact w) |>.symm
    exact d (congrArg _ (t.trans z.symm))
  refine ⟨R ∆ S,part_iff.mpr ⟨symmDiff_subset_union.trans (union_subset u y),
    by have := parity R S;omega⟩,?_,(project_add _ _ _).symm⟩
  exact mem_image.mpr ⟨R,mem_powerset.mpr (by rw [Finset.symmDiff_eq_union r];exact subset_union_left),rfl⟩

theorem view_load (k : ℕ) (h : R ∈ parts H 2) :
    ((trim H).offDiag.filter fun z => z.1 ∈ view k R ∧ Signal.delta z = project k R).card ≤ 4 := by
  let f (U : Finset ℕ) := (U,U ∆ project k R)
  have t : ((trim H).offDiag.filter fun z => z.1 ∈ view k R ∧ Signal.delta z = project k R) ⊆
      (view k R).image f := by
    rintro ⟨U,V⟩ e
    obtain ⟨_,b,c⟩ := mem_filter.mp e
    change U ∆ V = project k R at c
    exact mem_image.mpr ⟨U,b,by simp only [f,← c,symmDiff_symmDiff_cancel_left]⟩
  exact (card_le_card t).trans (card_image_le.trans (view_card h))

theorem lift_defect (a : H ⊆ (range k).powerset) (Q : Finset ℕ) :
    Correction.defect Q (family (trim H)) ≤
      4*∑ R ∈ parts H 2, tally Q (project k R)^2 := by
  let f (z : Finset ℕ × Finset ℕ) (R : Masks) : ℝ :=
    if z.1 ∈ view k R ∧ Signal.delta z = project k R then tally Q (project k R)^2 else 0
  rw [defect_sum]
  apply le_trans (b := ∑ z ∈ (trim H).offDiag, ∑ R ∈ parts H 2, f z R)
  · refine sum_le_sum fun z e => ?_
    obtain ⟨u,v,c⟩ := mem_offDiag.mp e
    obtain ⟨R,m,b,t⟩ := lift_pair a u v c
    refine le_trans ?_ (single_le_sum (f := f z) (fun _ _ => by unfold f;split <;> positivity) m)
    have o : Signal.delta z = project k R := t
    unfold f
    rw [ite_eq_left (And.intro b o),o]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun R h => ?_
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast view_load k h) (sq_nonneg _)

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

theorem lift_energy (a : H ⊆ (range k).powerset) (Q : Finset ℕ) :
    (∑ j, tally Q (family (trim H) j)^2) ≤ ∑ R ∈ parts H 2, tally Q (project k R)^2 := by
  have i : trim H ⊆ (parts H 2).image (project k) :=
    (trim_sub a).trans (Finset.image_mono (f := project k) (part_mono (by decide : 1 ≤ 2)))
  unfold tally
  rw [read_family]
  exact (sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => sq_nonneg _)).trans
    (sum_image_le_of_nonneg fun _ _ => sq_nonneg _)

theorem parts_four (H : Masks) : (parts H 4).card ≤ 5*(H.card+1)^4 := by
  have s : parts H 4 ⊆ (range 5).biUnion fun j => H.powersetCard j := by
    intro R e
    obtain ⟨a,b⟩ := part_iff.mp e
    exact mem_biUnion.mpr ⟨R.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨a,rfl⟩⟩
  refine ((card_le_card s).trans card_biUnion_le).trans ?_
  have t (j : ℕ) (e : j ∈ range 5) : (H.powersetCard j).card ≤ (H.card+1)^4 := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow H.card j).trans
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_lt_succ (mem_range.mp e))))
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum t

theorem size_limit (p : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ H : Masks, (H.card:ℝ) ≤ C*L X →
    (trim H).card ≤ H.card+1 ∧ ((trim H).card:ℝ) ≤ (C+1)*L X ∧
      ((parts H 4).card:ℝ)*tiny (1/8) X ≤ 1 := by
  have z : 0 < 5*(C+1)^4 := by positivity
  filter_upwards [size_economy,tiny_power (D := (4:ℕ)) (γ := 1/8) (by norm_num) z]
    with X q e
  intro H m
  have i : (trim H).card ≤ H.card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have j : (H.card:ℝ)+1 ≤ (C+1)*L X := by linarith only [q.1,m]
  refine ⟨i,(show ((trim H).card:ℝ) ≤ H.card+1 by exact_mod_cast i).trans j,?_⟩
  rw [Real.rpow_natCast] at e
  apply le_trans _ e
  refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ tiny (1/8) X from (exp_pos _).le)
  rw [mul_assoc,← mul_pow]
  exact le_trans (by exact_mod_cast parts_four H :
    ((parts H 4).card:ℝ) ≤ 5*((H.card:ℝ)+1)^4) (by gcongr)

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ} {α γ : ℝ}

open Matrix

theorem weighted_square (p : ∀ x ∈ A, 0 ≤ w x) (z : 0 < Z) (m : ∑ x ∈ A, w x ≤ Z)
    (g : BoundedGram H A w Z) :
    ∑ V ∈ H, read w A V ^ 2 ≤ Z^2 := by
  let c : ↥H → ℝ := fun i => read w A i.val
  let f := synthesis (family H) c
  have r : ∑ x ∈ A, w x * f x = c ⬝ᵥ c := by
    rw [show f = synthesis (family H) c from rfl,← read_dual]
    rfl
  have t : (∑ x ∈ A, w x * f x^2) ≤ Z*(c ⬝ᵥ c) := by rw [← gram_eq];exact g c
  have a := sum_le_sum (s := A) fun x h => (show
    2*Z*(w x*f x) ≤ w x*f x^2+ Z^2*w x by
      linarith only [mul_nonneg (p x h) (sq_nonneg (f x-Z))])
  rw [← mul_sum,r,sum_add_distrib,← mul_sum] at a
  rw [← read_family]
  have u : (∑ j, read w A (family H j)^2) = c ⬝ᵥ c := by simp only [dotProduct,sq,c,family]
  rw [u]
  apply le_of_mul_le_mul_left _ z
  linarith only [a,t,mul_le_mul_of_nonneg_left m (sq_nonneg Z)]

theorem close_long (hα : 2/3 ≤ α) (a : U ⊆ T) (b : V ⊆ T) (h : T.card ≤ k)
    (p : α*k < U.card) (q : α*k < V.card) :
    ((U ∆ V).card:ℝ) ≤ α*k := by
  have d : U ∆ V ⊆ (T \ U) ∪ (T \ V) := by
    intro x i
    rcases mem_symmDiff.mp i with e|e
    · exact mem_union_right _ (mem_sdiff.mpr ⟨a e.1,e.2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨b e.1,e.2⟩)
  have i := (card_le_card d).trans (card_union_le _ _)
  rw [card_sdiff_of_subset a,card_sdiff_of_subset b] at i
  have j := card_le_card a
  have l := card_le_card b
  have r : ((U ∆ V).card:ℝ) + U.card + V.card ≤ 2*k :=
    by exact_mod_cast (by omega : (U ∆ V).card+U.card+V.card ≤ 2*k)
  linarith only [r,p,q,mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α:=ℝ) k)]

theorem long_gram (hα : 2/3 ≤ α) (c : Control X k α γ C w)
    (q : 0 < L X) (r' : r ≤ 2*X)
    (t : ∀ U ∈ H, U ⊆ testPrimes k 8 ∧ α*k < U.card)
    (m : ∑ x ∈ Ico l r, w x + base X ≤ Z) (e : H.card*tiny γ X ≤ 1) :
    BoundedGram H (Ico l r) w Z := by
  have p := fun x (_ : x ∈ Ico l r) => c.pos x
  have z : 0 ≤ base X := div_nonneg (Nat.cast_nonneg _) q.le
  let J := gram w (Ico l r) (family H)
  have a (i : ↥H) : |J i i| ≤ ∑ x ∈ Ico l r, w x := by
    simp only [J,gram,Matrix.of_apply,symmDiff_self,bot_eq_empty,read_empty,
      abs_of_nonneg (sum_nonneg p),le_refl]
  have d (i j : ↥H) (ne : i ≠ j) : |J i j| ≤ base X*tiny γ X := by
    obtain ⟨u,y⟩ := t _ i.property
    obtain ⟨v,b⟩ := t _ j.property
    exact c.small _ (symmDiff_subset_union.trans (union_subset u v))
      (nonempty_iff_ne_empty.mpr fun h => ne (Subtype.ext (symmDiff_eq_empty.mp h)))
      (close_long hα u v (test_size _ _) y b) _ _ r'
  have b : (∑ x ∈ Ico l r, w x) + (Fintype.card ↥H:ℝ)*(base X*tiny γ X) ≤ Z := by
    rw [Fintype.card_coe,mul_left_comm]
    exact (add_le_add le_rfl (mul_le_of_le_one_right z e)).trans m
  intro f
  apply (small_entries (mul_nonneg z (exp_pos _).le) a d f).trans
  exact mul_le_mul_of_nonneg_right b (by
    simp only [dotProduct,← sq]
    exact sum_nonneg fun _ _ => sq_nonneg _)

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ} {α γ : ℝ}

open Matrix

theorem weight_total (hα : 2/3 ≤ α) (c : Control X k α γ C w)
    (q : 0 < L X) (r' : r ≤ 2*X) (z : 0 < Z)
    (t : ∀ U ∈ H, U ⊆ testPrimes k 8)
    (m : ∑ x ∈ Ico l r, w x + base X ≤ Z) (e : H.card*tiny γ X ≤ 1) :
    ∑ V ∈ H, read w (Ico l r) V ^ 2 ≤ 3*Z^2 := by
  let blockIndex := Ico l r
  let G := H.erase ∅
  let D := G.filter fun V => α*k < V.card
  let E := G.filter fun V => ¬α*k < V.card
  let f (V : Finset ℕ) := read w blockIndex V ^ 2
  have p := fun x (_ : x ∈ blockIndex) => c.pos x
  have a : 0 ≤ base X := div_nonneg (Nat.cast_nonneg _) q.le
  have b : base X ≤ Z := (le_add_of_nonneg_left (sum_nonneg p)).trans m
  have u : ∑ x ∈ blockIndex, w x ≤ Z := (le_add_of_nonneg_right a).trans m
  have j (R : Masks) (y : R ⊆ G) : R.card*tiny γ X ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (y.trans (erase_subset _ _))))
      (show 0 ≤ tiny γ X from (exp_pos _).le)).trans e
  have d : ∑ V ∈ D, f V ≤ Z^2 := by
    apply weighted_square p z u
    apply long_gram hα c q r' _ m (j _ (filter_subset _ _))
    intro V i
    obtain ⟨g,h⟩ := mem_filter.mp i
    exact ⟨t V (mem_erase.mp g).2,h⟩
  have bound (V : Finset ℕ) : |read w blockIndex V| ≤ Z := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ u
    exact sum_le_sum fun x h => by rw [abs_mul,sign_norm,mul_one,abs_of_nonneg (p x h)]
  have small (V : Finset ℕ) (h : V ∈ E) : f V ≤ Z^2*tiny γ X := by
    obtain ⟨y,i⟩ := mem_filter.mp h
    obtain ⟨n,y'⟩ := mem_erase.mp y
    have g : |read w blockIndex V| ≤ base X*tiny γ X :=
      c.small _ (t V y') (nonempty_iff_ne_empty.mpr n) (le_of_not_gt i) _ _ r'
    unfold f
    rw [← sq_abs,sq,sq,mul_assoc]
    exact mul_le_mul (bound _) (g.trans (mul_le_mul_of_nonneg_right b
      (show 0 ≤ tiny γ X from (exp_pos _).le))) (abs_nonneg _) z.le
  have t' : ∑ V ∈ E, f V ≤ Z^2 := by
    apply (sum_le_sum small).trans
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) (j _ (filter_subset _ _))
  have y : ∑ V ∈ H, f V ≤ f ∅ + ∑ V ∈ G, f V := by
    have s : H ⊆ insert ∅ G := by
      intro V h
      by_cases o : V = ∅
      · exact mem_insert.mpr (Or.inl o)
      exact mem_insert_of_mem (mem_erase.mpr ⟨o,h⟩)
    exact (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => sq_nonneg _)).trans_eq
      (sum_insert (notMem_erase _ _))
  have h : f ∅ ≤ Z^2 := by
    unfold f
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound _) _
  have g : ∑ V ∈ D, f V + ∑ V ∈ E, f V = ∑ V ∈ G, f V :=
    sum_filter_add_sum_filter_not _ _ _
  change ∑ V ∈ H, f V ≤ _
  linarith only [y,d,t',h,g]

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

open Matrix

abbrev Split := Masks × Masks

def box (H : Masks) := parts H 2 ×ˢ parts H 2

def detach (z : Split) : Split := (z.1 \ z.2,z.2 \ z.1)
def bands (H : Masks) := (box H).image detach
def level (H : Masks) (p : Split) := (box H).filter fun z => detach z = p

theorem detach_eq (z : Split) : (detach z).1 ∪ (detach z).2 = z.1 ∆ z.2 :=
  (Finset.symmDiff_def _ _).symm

theorem level_eq {p z : Split} (u : z ∈ level H p) :
    z.1 ∆ z.2 = p.1 ∪ p.2 := (detach_eq z).symm.trans (by rw [(mem_filter.mp u).2])

theorem left_inj (H : Masks) (p : Split) :
    Set.InjOn Prod.fst (↑(level H p) : Set Split) := by
  intro a r b t e
  have z := (level_eq r).trans (level_eq t).symm
  change a.1 = b.1 at e
  rw [e] at z
  exact Prod.ext e (by simpa only [symmDiff_symmDiff_cancel_left] using congrArg (b.1 ∆ ·) z)

theorem right_inj (H : Masks) (p : Split) :
    Set.InjOn Prod.snd (↑(level H p) : Set Split) := by
  intro a r b t e
  have z := (level_eq r).trans (level_eq t).symm
  change a.2 = b.2 at e
  rw [e,symmDiff_comm a.1,symmDiff_comm b.1] at z
  exact Prod.ext (by simpa only [symmDiff_symmDiff_cancel_left] using congrArg (b.2 ∆ ·) z) e

theorem band_data {p : Split} (a : p ∈ bands H) :
    p ∈ box H ∧ p.1 ∪ p.2 ∈ parts H 4 ∧ p.2 = (p.1 ∪ p.2) \ p.1 := by
  obtain ⟨⟨R,S⟩,h,rfl⟩ := mem_image.mp a
  obtain ⟨r,t⟩ := mem_product.mp h
  obtain ⟨u,b⟩ := part_iff.mp r
  obtain ⟨v,c⟩ := part_iff.mp t
  change R.card ≤ 2 at b
  change S.card ≤ 2 at c
  have i : R \ S ∈ parts H 2 :=
    part_iff.mpr ⟨sdiff_subset.trans u,(card_le_card sdiff_subset).trans b⟩
  have j : S \ R ∈ parts H 2 :=
    part_iff.mpr ⟨sdiff_subset.trans v,(card_le_card sdiff_subset).trans c⟩
  refine ⟨mem_product.mpr ⟨i,j⟩,?_,?_⟩
  · rw [detach_eq]
    exact part_iff.mpr ⟨symmDiff_subset_union.trans (union_subset u v),by
      change (R ∆ S).card ≤ 4
      have := parity R S
      omega⟩
  · change S \ R = ((R \ S) ∪ (S \ R)) \ (R \ S)
    ext x
    rw [Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_sdiff]
    tauto

theorem band_count (u : R ∈ parts H 4) :
    ((bands H).filter fun p => p.1 ∪ p.2 = R).card ≤ 16 := by
  apply le_trans (b := R.powerset.card)
  · apply card_le_card_of_injOn Prod.fst
    · intro p h
      rw [mem_coe,mem_powerset,← (mem_filter.mp h).2]
      exact subset_union_left
    · intro a e b g m
      obtain ⟨h,i⟩ := mem_filter.mp e
      obtain ⟨r,t⟩ := mem_filter.mp g
      have l := (band_data h).2.2
      have y := (band_data r).2.2
      change a.1 = b.1 at m
      rw [i,m] at l
      rw [t] at y
      exact Prod.ext m (l.trans y.symm)
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (part_iff.mp u).2

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

open Matrix

variable {c : Masks → ℝ} {p : Split}

def pile (H : Masks) (c : Masks → ℝ) (R : Masks) :=
  ∑ U ∈ parts H 2 with R ⊆ U, c U ^ 2

def blend (H : Masks) (c : Masks → ℝ) (p : Split) :=
  ∑ z ∈ level H p, c z.1*c z.2

theorem pile_pos (H : Masks) (c : Masks → ℝ) (R : Masks) :
    0 ≤ pile H c R := sum_nonneg fun _ _ => sq_nonneg _

theorem pile_sum (H : Masks) (c : Masks → ℝ) :
    ∑ R ∈ parts H 2, pile H c R ≤ 4*∑ U ∈ parts H 2, c U ^ 2 := by
  unfold pile
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun U h => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have a : ((parts H 2).filter fun R => R ⊆ U) ⊆ U.powerset :=
    fun _ e => mem_powerset.mpr (mem_filter.mp e).2
  have b : U.powerset.card ≤ 4 := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (part_iff.mp h).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card a).trans b) (sq_nonneg _)

theorem blend_bound (H : Masks) (c : Masks → ℝ) (p : Split) :
    blend H c p ^ 2 ≤ pile H c p.1 * pile H c p.2 := by
  have a : (level H p).image Prod.fst ⊆ (parts H 2).filter (fun u => p.1 ⊆ u) := by
    intro R h
    obtain ⟨z,g,rfl⟩ := mem_image.mp h
    obtain ⟨y,e⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨(mem_product.mp y).1,by rw [← e];exact sdiff_subset⟩
  have b : (level H p).image Prod.snd ⊆ (parts H 2).filter (fun u => p.2 ⊆ u) := by
    intro R h
    obtain ⟨z,g,rfl⟩ := mem_image.mp h
    obtain ⟨y,e⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨(mem_product.mp y).2,by rw [← e];exact sdiff_subset⟩
  apply (sum_mul_sq_le_sq_mul_sq (level H p) (fun z => c z.1) (fun z => c z.2)).trans
  exact mul_le_mul (sum_le_sum_of_injOn Prod.fst (left_inj H p) a
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _))
    (sum_le_sum_of_injOn Prod.snd (right_inj H p) b
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (pile_pos _ _ _)

theorem blend_total (H : Masks) (c : Masks → ℝ) :
    ∑ p ∈ bands H, (blend H c p)^2 ≤ (4*∑ U ∈ parts H 2, c U ^ 2)^2 := by
  have e : bands H ⊆ box H := fun _ b => (band_data b).1
  apply (sum_le_sum (fun p _ => blend_bound H c p)).trans
  apply (sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => mul_nonneg
    (pile_pos _ _ _) (pile_pos _ _ _))).trans
  rw [box,sum_product,← sum_mul_sum,← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pile_pos _ _ _) (pile_sum H c) _

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

open Matrix

variable {c : Masks → ℝ} {p : Split}

def mix (k : ℕ) (f : Coeff) (p : Split) := f (project k (p.1 ∪ p.2))

theorem mix_sum (u : Few k H s) (f : Coeff) :
    ∑ p ∈ bands H, mix k f p ^ 2 ≤
      16*((s:ℝ) * ∑ V ∈ (parts H 4).image (project k), f V ^ 2) := by
  let g (z : Split) := z.1 ∪ z.2
  have a (p : Split) (e : p ∈ bands H) : g p ∈ parts H 4 := (band_data e).2.1
  apply le_trans _ (mul_le_mul_of_nonneg_left (u.cost f) (by norm_num : (0:ℝ) ≤ 16))
  unfold mix
  rw [← sum_fiberwise_of_maps_to' a (fun R => (f (project k R))^2),mul_sum]
  refine sum_le_sum fun R h => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast band_count h) (sq_nonneg _)

theorem unfold_form (k : ℕ) (H : Masks) (f : Coeff) (c : Masks → ℝ) :
    (∑ U ∈ parts H 2, ∑ V ∈ parts H 2, c U * (f (project k U ∆ project k V)*c V)) =
      ∑ p ∈ bands H, mix k f p * blend H c p := by
  have e (z : Split) (h : z ∈ box H) : detach z ∈ bands H := mem_image_of_mem _ h
  let a (z : Split) := c z.1 * (f (project k z.1 ∆ project k z.2)*c z.2)
  trans ∑ z ∈ box H, a z
  · rw [box,sum_product]
  rw [← sum_fiberwise_of_maps_to e a]
  refine sum_congr rfl fun p _ => ?_
  rw [blend,mul_sum]
  refine sum_congr rfl fun z h => ?_
  have y := level_eq (H := H) (p := p) (z := z) h
  unfold a mix
  rw [← project_add,y]
  ring

theorem form_bound (u : Few k H s) (f : Coeff) (c : Masks → ℝ)
    (a : ∑ V ∈ (parts H 4).image (project k), f V ^ 2 ≤ 3*Z^2) (z : 0 ≤ Z) :
    (∑ U ∈ parts H 2, ∑ V ∈ parts H 2, c U * (f (project k U ∆ project k V)*c V)) ≤
      32*((s:ℝ)+1)*Z*(∑ U ∈ parts H 2, c U ^ 2) := by
  rw [unfold_form]
  have b := (mix_sum u f).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
      (by norm_num : (0:ℝ) ≤ 16))
  have y : 16*((s:ℝ)*(3*Z^2)) ≤ (8*((s:ℝ)+1)*Z)^2 := by
    rw [mul_pow]
    apply le_of_eq_of_le (show 16*((s:ℝ)*(3*Z^2)) = 48*s*Z^2 by ring)
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (s:ℝ),Nat.cast_nonneg (α:=ℝ) s]) (sq_nonneg _)
  have l := (sum_mul_sq_le_sq_mul_sq (bands H) (mix k f) (blend H c)).trans
    (mul_le_mul (b.trans y) (blend_total H c) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have m : 0 ≤ ∑ U ∈ parts H 2, c U ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← mul_pow] at l
  have n := le_of_sq_le_sq l (by positivity)
  exact n.trans_eq (by ring)

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

open Matrix

variable {c : Masks → ℝ} {p : Split}

def series (k : ℕ) (H : Masks) (c : Masks → ℝ) (x : ℕ) :=
  ∑ U ∈ parts H 2, c U * signAt (project k U) x

theorem series_form (k : ℕ) (H : Masks) (c : Masks → ℝ) (A : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ A, w x * (series k H c x)^2) =
    ∑ U ∈ parts H 2, ∑ V ∈ parts H 2,
      c U * (read w A (project k U ∆ project k V)*c V) := by
  simp only [series,sq,read,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun V _ => sum_congr rfl fun x _ => ?_
  rw [← sign_diff]
  ring

theorem series_inner (k : ℕ) (H : Masks) (c : Masks → ℝ) (A : Finset ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ A, f x * series k H c x) = ∑ U ∈ parts H 2, c U * read f A (project k U) := by
  simp only [series,read,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dual (u : Few k H s) (p : ∀ x ∈ A, 0 ≤ w x)
    (q : Q ⊆ A) (e : ∀ x ∈ Q, 1 ≤ w x)
    (a : ∑ V ∈ (parts H 4).image (project k), read w A V ^ 2 ≤ 3*Z^2)
    (z : 0 ≤ Z) (f : ℕ → ℝ) :
    (∑ U ∈ parts H 2, read f Q (project k U)^2) ≤
      32*((s:ℝ)+1)*Z*∑ x ∈ Q, f x^2 := by
  let t := parts H 2
  let c (U : Masks) := read f Q (project k U)
  let g := series k H c
  let E := ∑ U ∈ t, c U^2
  have i : (∑ x ∈ Q, f x * g x) = E := by
    unfold g
    rw [series_inner]
    simp only [E,t,c,sq]
  have b : (∑ x ∈ Q, g x^2) ≤ 32*((s:ℝ)+1)*Z*E := by
    refine le_trans (b := ∑ x ∈ A, w x * g x^2) ?_ ?_
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg q fun x y _ =>
        mul_nonneg (p x y) (sq_nonneg _))
      exact sum_le_sum fun x h => le_mul_of_one_le_left (sq_nonneg _) (e x h)
    unfold g
    rw [series_form]
    exact form_bound u (read w A) c a z
  have l : 0 ≤ ∑ x ∈ Q, f x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have r := (sum_mul_sq_le_sq_mul_sq Q f g).trans (mul_le_mul_of_nonneg_left b l)
  rw [i] at r
  rcases le_or_gt E 0 with h|h
  · exact h.trans (by positivity)
  apply le_of_mul_le_mul_right _ h
  change E * E ≤ _
  linarith only [r]

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

variable {N : ℕ} {C' : ℝ} {w' : ℕ → ℝ}

variable {α γ : ℝ}

structure Screen (X k : ℕ) (α γ C : ℝ) (w : ℕ → ℝ) : Prop where
  data : Control X k α γ C w
  pos : 0 < C
  start : 2 ≤ X
  first : 1 ≤ L X
  count : (X:ℝ) ≤ 8*size X*L X
  size_pos : 0 < size X

def Ready (X k s : ℕ) (H : Masks) :=
  H ⊆ (range k).powerset ∧ Few k H s ∧ ((parts H 4).card:ℝ)*tiny (1/8) X ≤ 1

theorem sieve (a : 0 < α) (b : 0 < γ) (c : α+γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ w, Screen X (cols X 2) α γ C w := by
  obtain ⟨C,p,e⟩ := prime_majorant a b c
  refine ⟨C,p,?_⟩
  filter_upwards [e,eventually_size,size_economy] with X k t o
  obtain ⟨w,h⟩ := k 2 (by norm_num) le_rfl
  exact ⟨w,h,p,by have := t.1; omega,o.1,t.2.2.1,by
    exact_mod_cast (show (0:ℝ) < size X by linarith only [t.2.2.2,t.2.1])⟩

theorem Screen.bound (v : Screen X k α γ C w) (p : 0 < J) (h : (J:ℝ) ≤ L X) (i : ℕ) :
    (∑ x ∈ piece X J i, w x) + base X ≤ massFactor C * (size X / (J:ℝ)) := by
  have j : J ≤ X := by
    have m : 0 < (X:ℝ) := Nat.cast_pos.mpr (by have := v.start;omega)
    apply Nat.cast_le (α := ℝ) |>.mp
    exact h.trans ((log_le_sub_one_of_pos m).trans (by linarith))
  have b : base X ≤ (size X:ℝ)/J := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h
  apply (add_le_add (v.data.slab_sum v.pos p j h v.count (2*i)) b).trans
  unfold massFactor
  exact le_of_eq (by ring)

theorem Screen.row_square (v : Screen X k (3/4) (1/8) C w) (p : 0 < J) (h : (J:ℝ) ≤ L X)
    (q : Q ⊆ primes X) (a : Q ⊆ piece X J i) (e : Ready X k s H) :
    (∑ U ∈ parts H 2, tally Q (project k U)^2) ≤
      32*((s:ℝ)+1)*(massFactor C*(size X / (J:ℝ)))^2 := by
  let Z := massFactor C*(size X / (J:ℝ))
  have z : 0 < Z := by have := v.pos;have := v.size_pos;unfold Z massFactor;positivity
  have l := zero_lt_one.trans_le v.first
  have b := v.bound p h i
  have m : (Q.card:ℝ) ≤ Z := by
    have y := fun x g => v.data.cover x (q g)
    have t := (sum_le_sum (s := Q) y).trans
      (sum_le_sum_of_subset_of_nonneg a (fun x _ _ => v.data.pos x))
    have g : 0 ≤ base X := div_nonneg (Nat.cast_nonneg _) l.le
    exact le_trans (by simpa using t) ((le_add_of_nonneg_right g).trans b)
  have r : ∑ V ∈ (parts H 4).image (project k), read w (piece X J i) V ^ 2 ≤ 3*Z^2 := by
    unfold piece at b ⊢
    refine weight_total (by norm_num : (2:ℝ)/3 ≤ 3/4) v.data l (min_le_right _ _) z ?_ b ?_
    · intro V g
      obtain ⟨U,_,rfl⟩ := mem_image.mp g
      exact project_sub k U
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
      (show 0 ≤ tiny (1/8) X from (exp_pos _).le)).trans e.2.2
  have t := dual e.2.1 (fun x _ => v.data.pos x) a (fun x d => v.data.cover x (q d)) r z.le
    (fun _ => 1)
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one] at t
  rw [sq (massFactor C*_ ),← mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left m (by positivity))

theorem Screen.defect (v : Screen X k (3/4) (1/8) C w) (q : Q ⊆ primes X) (e : Ready X k s H) :
    Correction.defect Q (family (trim H)) ≤ 128*((s:ℝ)+1)*(massFactor C*size X)^2 := by
  have h : Q ⊆ piece X 1 0 := by rw [piece_one];exact inside v.start q
  have t := v.row_square Nat.one_pos (by simpa using v.first : ((1:ℕ):ℝ) ≤ L X) q h e
  rw [Nat.cast_one,div_one] at t
  linarith only [lift_defect e.1 Q,t]

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

variable {N : ℕ} {C' : ℝ} {w' : ℕ → ℝ}

structure Margin (C C' : ℝ) (s r : ℕ) : Prop where
  pos : 0 < r
  low : unitCost C ≤ r
  high : 32*((s:ℝ)+1)*(unitCost C')^2 ≤ (r:ℝ)^2
  spread : 256*(128*((s:ℝ)+1))*(massFactor C')^2 < r

theorem margin (C C' : ℝ) (s : ℕ) : ∃ r, Margin C C' s r := by
  obtain ⟨r,b⟩ := exists_nat_gt (max (max 1 (unitCost C))
    (max (32*((s:ℝ)+1)*(unitCost C')^2) (256*(128*((s:ℝ)+1))*(massFactor C')^2)))
  obtain ⟨l,p⟩ := max_lt_iff.mp b
  obtain ⟨y,c⟩ := max_lt_iff.mp l
  obtain ⟨u,z⟩ := max_lt_iff.mp p
  have h : 0 < (r:ℝ) := by linarith only [y]
  exact ⟨r,by exact_mod_cast h,c.le,u.le.trans (le_self_pow₀ y.le (by decide : 2 ≠ 0)),z⟩

theorem supply (v : Major X k C w) (y : Screen X k (3/4) (1/8) C' w') (a : Horizon M r X)
    (q : P ⊆ primes X) (u : (size X:ℝ) ≤ 4*P.card)
    (e : Ready X k s H) (f : Margin C C' s r)
    (j : Windows (lanes M) (letters X) r ↪ ↥(rich P X)) :
    Supply X r P (fun i => Signal.piece X (bins X) (j i)) (family (trim H)) := by
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · intro i l ne
    exact piece_disjoint X (bins X) (show (j i).val ≠ (j l).val from
      fun p => ne (j.injective (Subtype.ext p)))
  · intro i
    exact (mem_filter.mp (j i).property).2
  · intro i
    exact (v.piece a q _).trans (mul_le_mul_of_nonneg_right f.low a.base_pos.le)
  · intro Q t i
    have p : 0 < bins X := by exact_mod_cast a.bins_pos
    have d := y.row_square p a.bin_le
      ((show Q ∩ Signal.piece X (bins X) (j i) ⊆ Q from inter_subset_left).trans (t.trans q))
      inter_subset_right e
    apply ((lift_energy e.1 _).trans d).trans
    rw [unitCost_eq,mul_pow,← mul_assoc,mul_pow (r:ℝ)]
    exact mul_le_mul_of_nonneg_right f.high (sq_nonneg _)
  · intro Q t
    have l := y.defect (t.trans q) e
    have g := a.prime
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 256))
    rw [mul_pow,← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right f.spread (by positivity)

theorem signed (s : ℕ) (p : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ P ⊆ primes X, (size X:ℝ) ≤ 4*P.card →
      ∀ H ⊆ (range (cols X 2)).powerset, Few (cols X 2) H s → (H.card:ℝ) ≤ B*L X →
        ∃ (i : ℕ) (f : Vec), Gain P (family (trim H)) (piece X (bins X) i) K f ∧
          (quota X:ℝ)/2 ≤ Signal.cost P f ∧ Signal.cost P f ≤ quota X := by
  obtain ⟨C,_,v⟩ := major_eventually
  obtain ⟨C',_,y⟩ := sieve (α:=3/4) (γ:=1/8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r,g⟩ := margin C C' s
  obtain ⟨M,l,m⟩ := choose_pace r (B+1)
  refine ⟨8*Signal.width (lanes M) (Signal.rate r),by unfold Signal.width Signal.rate;positivity,?_⟩
  filter_upwards [v,y,horizon M r,size_limit p,windows_eventually C M r] with X w b a h z
  intro P q u H t d e
  obtain ⟨_,o⟩ := w
  obtain ⟨_,o'⟩ := b
  obtain ⟨_,c,i⟩ := h H e
  obtain ⟨j⟩ := o.windows_fit a q u z
  have hc : (Fintype.card ↥(trim H):ℝ) ≤ (M:ℝ)/2048*L X := by
    rw [Fintype.card_coe]
    exact c.trans (mul_le_mul_of_nonneg_right m a.positive.le)
  have r' : Ready X (cols X 2) s H := ⟨t,d,i⟩
  obtain ⟨i',f,k⟩ := exact_supply l a g.pos hc (supply o o' a q u r' g j)
  exact ⟨j i',f,k⟩

end Free

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Free
open Signal

variable {X k d s i j l r M J : ℕ} {P Q T U V A : Finset ℕ}
variable {H G D E R S : Masks} {B C K Z : ℝ} {w : ℕ → ℝ}

variable {N : ℕ} {C' : ℝ} {w' : ℕ → ℝ}

def Attains (X : ℕ) (H : Masks) (c : ℝ) :=
  ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
    (∀ U ∈ H, rawRead R U = rawRead S U) ∧
    ∃ z ∈ cuts X, c*quota X ≤ |count R z - count S z|

theorem few_gap (s : ℕ) (p' : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H ⊆ (range (cols X 2)).powerset, Few (cols X 2) H s →
        (H.card:ℝ) ≤ B*L X → Attains X H c := by
  obtain ⟨K,p,v⟩ := signed s p'
  refine ⟨1/(4*K),by positivity,?_⟩
  filter_upwards [v,eventually_quota,good_logs,eventually_valid] with X a m x t
  intro H h b mem
  obtain ⟨P,u,q,e⟩ := fix_phase X
  obtain ⟨i,f,y,l,r⟩ := a P u q _ h b mem
  have z : Signal.value P ∅ f = 0 := y.vanish ⟨∅,mem_insert_self _ _⟩
  obtain ⟨R,g,S,j,n⟩ := y.simple.represent u m.2 r z
  refine ⟨R,g,S,j,?_,?_⟩
  · intro U w
    have d : Signal.value P (oddPart U) f = 0 :=
      y.vanish ⟨oddPart U,mem_insert_of_mem (mem_image_of_mem _ w)⟩
    exact n.raw (phase_read x.1 (t 2 le_rfl) u e (mem_powerset.mp (h w)) d)
  · have d : (1/(4*K))*(quota X:ℝ) ≤ area (piece X (bins X) i) f / 2 := by
      have k := l.trans y.lower
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [k]
    have m' : (0:ℝ) < quota X := by exact_mod_cast (show 0 < quota X from m.1)
    have o : 0 < area (piece X (bins X) i) f := by
      linarith only [(by positivity : (0:ℝ) < 1/(4*K)*(quota X:ℝ)),d]
    rw [piece_ico] at d o
    obtain ⟨z,hz,w⟩ := n.cut y.simple u o
    exact ⟨z,hz,d.trans w⟩

theorem distinct_gap (p : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H ⊆ (range (cols X 2)).powerset, Distinct (cols X 2) H →
        (H.card:ℝ) ≤ B*L X → Attains X H c := by
  obtain ⟨c,t,y⟩ := few_gap 2 p
  refine ⟨c,t,?_⟩
  filter_upwards [y] with X w
  exact fun H h e => w H h e.few

theorem Independent.longer (u : Independent k H) (l : k ≤ d) : Independent d H := by
  intro G e z
  apply u G e
  apply eq_empty_of_forall_notMem
  intro i b
  obtain ⟨a,c⟩ := mem_filter.mp b
  have r : i ∈ combine d G := mem_filter.mpr ⟨range_mono l a,c⟩
  rw [z] at r
  exact notMem_empty _ r

theorem independent_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
      ∀ k ≤ cols X 2, ∀ H ⊆ (range k).powerset, Independent k H → Attains X H c := by
  obtain ⟨c,t,y⟩ := distinct_gap (by norm_num : (0:ℝ)<6)
  refine ⟨c,t,?_⟩
  filter_upwards [y,column_cap,eventually_quota] with X w a m
  refine ⟨m.1,?_⟩
  intro k l H h e
  exact w H (h.trans (powerset_mono.mpr (range_mono l)))
    (e.longer l).distinct ((Nat.cast_le.mpr (e.length.trans l)).trans (a 2 le_rfl))

end Free

end
end GoldbachResearchWide.PF06.Balance
