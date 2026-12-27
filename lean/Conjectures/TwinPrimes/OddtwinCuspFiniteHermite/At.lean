import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Geo
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Site

/- Uses quietsmile's DSWBlock row reduction and links, and the congruence
condition of wuyichao71's CGU via Herm.geo. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical
namespace Herm

variable {K : Type} [Field K] [Fintype K] {A B : Arr K[X]} {x y : Site K}

omit [Fintype K] in
theorem at_exists (ha : A.det ≠ 0) : ∃ x : Site K, At A x := by
  obtain ⟨u,v,hv,C,_,hc,U,hu,h⟩ := DSWBlock.reduce ha 0 0
  refine ⟨⟨u-v, edge u v 0 0 C, U, hu, hc.full⟩,v,C,?_⟩
  change Tight (u-v+v) v 0 0 C ∧ edge (u-v+v) v 0 0 C = _ ∧ U*C = A
  rw [Nat.sub_add_cancel hv]
  exact ⟨hc,rfl,h⟩

omit [Fintype K] in
theorem at_fits (hx : At A x) : FitsAt A.det x.key := by
  obtain ⟨v,C,hc,he,rfl⟩ := hx
  change x.ht % 2 = (x.U*C).det.natDegree % 2 ∧ x.D.det = (x.U*C).det.leadingCoeff
  rw [Arr.det_mul,x.one,one_mul,← he,edge_det hc.toShape,rim_eq hc.deg.2]
  exact ⟨by have := hc.deg.2; omega,rfl⟩

private def matIso : Arr K[X] ≃ Mat K[X] where
  toFun := mat
  invFun g := ⟨g 0 0,g 0 1,g 1 0,g 1 1⟩
  left_inv _ := rfl
  right_inv g := (Matrix.eta_fin_two g).symm

private def frame (x y : Site K) : Arr K[X] ≃ Arr K[X] where
  toFun M := x.U*M*y.U.adj
  invFun N := x.U.adj*N*y.U
  left_inv M := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, Arr.adj_mul,x.one,Arr.scalar_one,one_mul,
      mul_assoc,Arr.adj_mul,y.one,Arr.scalar_one,mul_one]
  right_inv N := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, Arr.mul_adj,x.one,Arr.scalar_one,one_mul,
      mul_assoc,Arr.mul_adj,y.one,Arr.scalar_one,mul_one]

omit [Fintype K] in
private theorem frame_meets (x y : Site K) (C D M : Arr K[X]) :
    Meets (rat (x.U*C)) (rat (y.U*D)) (mat (x.U*M*y.U.adj)) ↔
      Meets (rat C) (rat D) (mat M) := by
  have hu : IsUnit (rat x.U).det := by simp [x.one]
  change CGU.qK ((rat (x.U*C))⁻¹ * rat (x.U*M*y.U.adj) * rat (y.U*D)) ↔
    CGU.qK ((rat C)⁻¹ * rat M * rat D)
  rw [rat_mul, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← rat_mul, mul_assoc (x.U*M), ← mul_assoc y.U.adj, Arr.adj_mul, y.one,
    Arr.scalar_one, one_mul, mul_assoc x.U, rat_mul,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu, rat_mul, mul_assoc]

private theorem shifted {M : Arr K[X]} {W V : ℕ} {H : K[X]}
    (hd : M.det = H) (hn : H ≠ 0)
    (he : H.natDegree + (y.ht+V+V) = x.ht+W+W) :
    (Shape (x.ht+W) W (y.ht+V) V M ∧
      edge (x.ht+W) W (y.ht+V) V M * y.D = x.D) ↔
      M ∈ blockSet H x.key y.key := by
  rw [blockSet, mem_filter]
  change _ ↔ M ∈ links y.ht x.ht H ∧ face y.ht x.ht H M * y.D = x.D
  have hm : M.det ≠ 0 := hd.trans_ne hn
  have hed (h : V ≤ W) : drift y.ht x.ht H + V = W := by
    unfold drift
    omega
  have hf (h : V ≤ W) : edge (x.ht+W) W (y.ht+V) V M = face y.ht x.ht H M := by
    have e := edge_shift M (x.ht+drift y.ht x.ht H) (drift y.ht x.ht H) y.ht 0 V
    rw [add_assoc,zero_add,hed h] at e
    exact e
  constructor
  · rintro ⟨s,e⟩
    have h := (s.bounds hm (by omega) (by omega)).2
    rw [hf h] at e
    have hw := hed h
    have t : Shape (x.ht+drift y.ht x.ht H) (drift y.ht x.ht H) y.ht 0 M :=
      ⟨s.a.mono (by omega),s.b.mono (by omega),s.c.mono (by omega),s.d.mono (by omega)⟩
    exact ⟨mem_links.mpr ⟨hd, Tight.of_deg t hm (by rw [hd]; omega)⟩, e⟩
  · rintro ⟨l,e⟩
    have := (link_deg l).1
    have h : V ≤ W := by omega
    have t := (link_tight l).toShape.shift V
    rw [add_assoc,zero_add,hed h] at t
    rw [hf h]
    exact ⟨t,e⟩

theorem at_hits (Q H : K[X]) (hx : At A x) (hy : At B y) (he : A.det = H * B.det) :
    Finite (Corr Q H (rat A) (rat B)) ∧ Nat.card (Corr Q H (rat A) (rat B)) = (hits Q H x y).card := by
  obtain ⟨W,C,hc,ec,rfl⟩ := hx
  obtain ⟨V,D,hd,ed,rfl⟩ := hy
  rw [Arr.det_mul,x.one,one_mul,Arr.det_mul,y.one,one_mul] at he
  have hn : H ≠ 0 := left_ne_zero_of_mul (he ▸ hc.deg.1 : H * D.det ≠ 0)
  have deg : H.natDegree + (y.ht+V+V) = x.ht+W+W := by
    have h := hc.deg.2
    rw [he,natDegree_mul hn hd.deg.1] at h
    have := hd.deg.2
    omega
  have iso : ↥(hits Q H x y) ≃ Corr Q H (rat (x.U*C)) (rat (y.U*D)) := by
    refine Equiv.subtypeEquiv ((frame x y).trans matIso) ?_
    intro M
    change M ∈ hits Q H x y ↔ (mat (x.U*M*y.U.adj)).det = H ∧
      Q ∣ (x.U*M*y.U.adj).c ∧ Meets (rat (x.U*C)) (rat (y.U*D)) (mat (x.U*M*y.U.adj))
    rw [hits,mem_filter, mat_det,Arr.det_mul,Arr.det_mul,Arr.det_adj,x.one,y.one,
      one_mul,mul_one,frame_meets,geo hc hd,ec,ed]
    constructor
    · rintro ⟨l,q⟩
      have hm : M.det = H := link_det (mem_filter.mp l).1
      exact ⟨hm,q,(shifted hm hn deg).mpr l⟩
    · rintro ⟨hm,q,h⟩
      exact ⟨(shifted hm hn deg).mp h,q⟩
  exact ⟨Finite.of_equiv _ iso, (Nat.card_congr iso.symm).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))⟩

end Herm
end
