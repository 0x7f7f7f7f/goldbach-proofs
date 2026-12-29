import Conjectures.TriangleLogSaving.Hd04.Budgets
import Conjectures.TriangleLogSaving.Hd04.DC

open Finset Filter Real
noncomputable section
namespace HD04
open Cell

structure Batch (Y Z d R : ℕ) (ε A : ℝ) where
  z : ℕ
  D : Finset ℕ
  S : Finset (Cell Y Z z D)
  G : Finset (Rect (Cell Y Z z D))
  thin : Thin Y d D
  dlow : 2*Y^125 ≤ d
  inj : Set.InjOn Cell.pt (↑S : Set (Cell Y Z z D))
  clean : ∀ x ∈ S, ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.u ∧ ¬p ∣ x.v
  pattern : ∀ q ∈ G, q.In S ∧ Cell.Ready ε d q
  sep : Rect.Sep G
  size : A * (Y:ℝ)^4000 ≤ (G.card:ℝ)*(log Y)^2

private theorem lift_subset {Y Z z : ℕ} {D : Finset ℕ}
    {S : Finset (Cell Y Z z D)} (hs : Set.InjOn Cell.pt (↑S : Set (Cell Y Z z D)))
    {T : Finset (ℕ × ℕ)} (ht : T ⊆ S.image Cell.pt) :
    ∃ U : Finset (Cell Y Z z D), U ⊆ S ∧ U.card = T.card ∧ ∀ x ∈ U, x.pt ∈ T := by
  classical
  let U := S.filter fun x => x.pt ∈ T
  have hsub : U ⊆ S := filter_subset _ _
  have he : U.image Cell.pt = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht hy)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  refine ⟨U,hsub,?_,fun x hx => (mem_filter.mp hx).2⟩
  exact (card_image_iff.mpr (show Set.InjOn Cell.pt (↑U : Set (Cell Y Z z D)) from
    fun _ h _ h' e => hs (hsub h) (hsub h') e)).symm.trans (congrArg Finset.card he)

set_option maxHeartbeats 900000 in
theorem harvest :
    ∃ (Z : ℕ) (ε A : ℝ), 4 ≤ Z ∧ 0 < ε ∧ 0 < A ∧
    ∀ᶠ R : ℕ in atTop, ∀ K : ℕ, Z ≤ K → ∀ᶠ Y : ℕ in atTop,
      Nonempty (Batch Y Z (K*Y^125) R ε A) := by
  classical
  obtain ⟨Z,hZ,he⟩ := enough
  let A := threshold / Z
  have hA : 0 < A := div_pos threshold_pos (by exact_mod_cast (show 0 < Z by omega))
  obtain ⟨H,hH,hclean⟩ := DC.clean A hA
  obtain ⟨Q,hQ,hcap⟩ := Cell.budget Z H hZ hH
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  let a := A / (64*Q)
  have ha : 0 < a := by unfold a; positivity
  have hcost : 16*a*Q ≤ A/4 := by
    apply le_of_eq
    unfold a
    field_simp
    norm_num
  obtain ⟨ε,hε,hcnt⟩ := DC.local_count a ha
  refine ⟨Z,ε,A/16,hZ,hε,by positivity,?_⟩
  filter_upwards [hclean] with R hR
  intro K hK
  filter_upwards [hR,hcnt,he K hK] with Y hy hcntY heY
  obtain ⟨P,hp,hY⟩ := heY
  have : Fact P.Prime := ⟨hp⟩
  obtain ⟨z,D,s⟩ := hY
  obtain ⟨S,hinj,hlo⟩ := Cell.cells s
  have hs : A*(Y:ℝ)^4000 ≤ ((S.image Cell.pt).card:ℝ)*(log Y)^2 := by
    rw [card_image_iff.mpr hinj]
    exact hlo
  obtain ⟨T,ht,hl,hg⟩ := hy _ D (S.image Cell.pt) s.scale.dlow s.divs (by
    rintro y h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.raw) hs
  obtain ⟨U,hu,heq,himg⟩ := lift_subset hinj ht
  have hr : Regular H R U :=
    ⟨fun _ h _ h' e => hinj (hu h) (hu h') e,fun x hx => hg _ (himg x hx)⟩
  have hmass : A/2*(Y:ℝ)^4000 ≤ (U.card:ℝ)*(log Y)^2 := by rwa [heq]
  obtain ⟨hsz,hc⟩ := hcntY _ D s.scale.dlow s.divs
  obtain ⟨G,hG,sep,sz⟩ := Cell.many hcap s.scale s.divs s.low s.high hsz hc
    ha hcost U hr hmass
  exact ⟨⟨z,D,U,G,s.divs,s.scale.dlow,hr.1,fun x hx => (hr.2 x hx).2,hG,sep,sz⟩⟩

end HD04
