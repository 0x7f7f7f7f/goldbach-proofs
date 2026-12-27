import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Site

noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

open Arr
variable {K : Type} [Field K] [Fintype K] {Q H h : K[X]}

abbrev GroupAt (x : Site K) := ↥(autos K x.ht 0)

def spin (x : Site K) (R : GroupAt x) : Site K where
  ht := x.ht
  D := face x.ht x.ht 1 R.val * x.D
  U := x.U * R.val.adj
  one := by simp [x.one, (mem_autos.mp R.property).1]
  inv := by rw [det_mul,face_det (link_auto R.property),leadingCoeff_one,one_mul]; exact x.inv

lemma spin_fits {x : Site K} (hx : FitsAt h x.key) (R : GroupAt x) :
    FitsAt h (spin x R).key := by
  refine ⟨hx.1,?_⟩
  change (face _ _ _ _ * x.D).det = _
  rw [det_mul,face_det (link_auto R.property),leadingCoeff_one,one_mul]
  exact hx.2

lemma spin_card (x : Site K) :
    (siteWeight x.key : ℂ) * (Fintype.card (GroupAt x) : ℂ) = 1 := by
  rw [siteWeight,Site.key,volume,invAut]
  simp only [GroupAt,Fintype.card_coe,Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel₀ (by exact_mod_cast (show (autos K x.ht 0).card ≠ 0 from by
    exact_mod_cast (card_autos_pos K x.ht 0).ne'))

private lemma change_hits {x y x' y' : Site K} {R S : Arr K[X]} {M : Arr K[X]}
    (hr : R ∈ autos K x.ht 0) (hs : S ∈ autos K y.ht 0)
    (hx : x'.ht = x.ht) (hy : y'.ht = y.ht)
    (hD : x'.D = face x.ht x.ht 1 R * x.D) (hE : y'.D = face y.ht y.ht 1 S * y.D)
    (hU : x'.U = x.U * R.adj) (hV : y'.U = y.U * S.adj)
    (hm : M ∈ hits Q H x y) : R*M*S.adj ∈ hits Q H x' y' := by
  unfold hits blockSet at hm ⊢
  rw [mem_filter,mem_filter] at hm ⊢
  simp only [Site.key] at hm ⊢
  obtain ⟨⟨hl,he⟩,hd⟩ := hm
  rw [hx,hy,hD,hE,hU,hV]
  have he₁ := (link_mul (link_auto hr) hl).2
  rw [one_mul] at he₁
  have he₂ := (link_mul (link_left hr hl) (link_auto (adj_auto hs))).2
  rw [mul_one] at he₂
  have hs' := (mem_autos.mp hs).1
  have hr' := (mem_autos.mp hr).1
  refine ⟨⟨link_right (adj_auto hs) (link_left hr hl),?_⟩,?_⟩
  · rw [he₂,he₁,face_adj (link_auto hs),mul_assoc,← mul_assoc (face _ _ _ S).adj,
      adj_mul,face_det (link_auto hs),leadingCoeff_one,scalar_one,one_mul,mul_assoc,he]
  rw [Cover.adj_prod,adj_adj,← mul_assoc (x.U*R.adj),← mul_assoc (x.U*R.adj), mul_assoc x.U R.adj R,
    adj_mul,hr',scalar_one,mul_one,← mul_assoc (x.U*M*S.adj),mul_assoc (x.U*M),adj_mul,hs',scalar_one,mul_one]
  exact hd

lemma spin_hits (Q H : K[X]) (x y : Site K) (R : GroupAt x) (S : GroupAt y) :
    (hits Q H (spin x R) (spin y S)).card = (hits Q H x y).card := by
  have hr := (mem_autos.mp R.property).1
  have hs := (mem_autos.mp S.property).1
  symm
  apply card_bij' (fun M _ => R.val * M * S.val.adj)
    (fun M _ => R.val.adj * M * S.val)
  · exact fun _ => change_hits R.property S.property rfl rfl rfl rfl rfl rfl
  · intro M hm
    have hg : R.val.adj * M * S.val.adj.adj ∈ hits Q H x y := by
      refine change_hits (x:=spin x R) (y:=spin y S) (x':=x) (y':=y) (R:=R.val.adj) (S:=S.val.adj) (M:=M)
        (adj_auto R.property) (adj_auto S.property) rfl rfl ?_ ?_ ?_ ?_ hm
      · change x.D = face x.ht x.ht 1 R.val.adj * (face _ _ _ R.val * x.D)
        rw [face_adj (link_auto R.property),← mul_assoc,adj_mul,face_det (link_auto R.property),
          leadingCoeff_one,scalar_one,one_mul]
      · change y.D = face y.ht y.ht 1 S.val.adj * (face _ _ _ S.val * y.D)
        rw [face_adj (link_auto S.property),← mul_assoc,adj_mul,face_det (link_auto S.property),
          leadingCoeff_one,scalar_one,one_mul]
      · simp [spin,mul_assoc,hr]
      · simp [spin,mul_assoc,hs]
    simpa only [adj_adj] using hg
  · intro M _
    simp only [← mul_assoc, adj_mul,hr,scalar_one,one_mul]
    rw [mul_assoc,adj_mul,hs,scalar_one,mul_one]
  · intro M _
    simp only [← mul_assoc, mul_adj,hr,scalar_one,one_mul]
    rw [mul_assoc,mul_adj,hs,scalar_one,mul_one]

end Herm
end
