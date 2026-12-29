import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Serre

noncomputable section
open scoped Classical
open EIC CartanMatrix
namespace ACG

private theorem simple_pair_bounds (i j : I) :
    -1 ≤ ip (e i) (e j) ∧ (i ≠ j → ip (e i) (e j) ≤ 0) := by
  revert i j
  decide +kernel

variable (K : Type) [Field K]

private def concreteGen : Generators I → Space K
  | .H i => cor K (e (num.symm i))
  | .E i => rv K (e (num.symm i))
  | .F i => -rv K (-e (num.symm i))

private theorem root_vanish_nonneg {a b : L} (ha : Rt a) (hb : Rt b)
    (hn : 0 ≤ ip a b) : rootOp K a (rv K b) = 0 := by
  have hne : b ≠ -a := by
    intro he
    rw [he, ip_neg_right, ip_self ha] at hn
    omega
  have hs : ¬ Rt (a + b) := by rw [rt_add_iff ha hb]; omega
  rw [rootOp_rv K ha hb, ite_eq_right hne, ite_eq_right hs]

private theorem root_twice_vanish {a b : L} (ha : Rt a)
    (hn : ip a b = -1) : rootOp K a (rootOp K a (rv K b)) = 0 := by
  have he : -a ≠ b := by
    intro h
    rw [← h, ip_neg_right, ip_self ha] at hn
    omega
  change (rootOp K a * rootOp K a) (rv K b) = 0
  rw [rootOp_sq K ha]
  change (2 : K) • (coord (rv K b) (-a) • rv K a) = 0
  rw [coord_rv K b (rt_neg ha), ite_eq_right he, zero_smul, smul_zero]

private theorem cor_action (a b : L) :
    ad (cor K a) (rv K b) = ip a b • rv K b := by
  change ad (cart (cor K a).1) (rv K b) = _
  rw [ad_cart, torOp_rv, charge_cor, ip_comm, Int.cast_smul_eq_zsmul]

private abbrev Present := FreeLieAlgebra K (Generators I)

-- The two possible exponents are determined by the scalar product of the roots.
private theorem root_relation (f : Present K →ₗ[K] Space K)
    (hbr : ∀ x y, f ⁅x,y⁆ = ad (f x) (f y)) {x y : Present K}
    {a b : L} (ha : Rt a) (hb : Rt b) (hn : -1 ≤ ip a b) (t : K)
    (hx : f x = t • rv K a) (hy : f y = t • rv K b) :
    f ((LieAlgebra.ad K _ x ^ (-ip a b).toNat) ⁅x,y⁆) = 0 := by
  by_cases he : ip a b = -1
  · have hp : (-ip a b).toNat = 1 := by omega
    rw [hp, pow_one, LieAlgebra.ad_apply, hbr, hbr, hx, hy, ad_smul, ad_rv K ha]
    simp only [LinearMap.smul_apply, map_smul, root_twice_vanish K ha he, smul_zero]
  · have hp : (-ip a b).toNat = 0 := by omega
    rw [hp, pow_zero, one_apply_eq_self, hbr, hx, hy, ad_smul, ad_rv K ha,
      LinearMap.smul_apply, map_smul, root_vanish_nonneg K ha hb (by omega), smul_zero, smul_zero]

private theorem concrete_relations (f : Present K →ₗ[K] Space K)
    (hf : ∀ g, f (FreeLieAlgebra.of K g) = concreteGen K g)
    (hbr : ∀ x y, f ⁅x,y⁆ = ad (f x) (f y)) :
    ∀ u ∈ Relations.toSet K (CartanMatrix.E 8), f u = 0 := by
  have hh (i : I) : f (FreeLieAlgebra.of K (.H (num i))) = cor K (e i) := by
    rw [hf, concreteGen, Equiv.symm_apply_apply]
  have he (i : I) : f (FreeLieAlgebra.of K (.E (num i))) = rv K (e i) := by
    rw [hf, concreteGen, Equiv.symm_apply_apply]
  have hF (i : I) : f (FreeLieAlgebra.of K (.F (num i))) = -rv K (-e i) := by
    rw [hf, concreteGen, Equiv.symm_apply_apply]
  intro u hu
  simp only [Relations.toSet, Set.mem_union, Set.mem_range] at hu
  rcases hu with (((((⟨⟨i,j⟩,rfl⟩ | ⟨⟨i,j⟩,rfl⟩) | ⟨⟨i,j⟩,rfl⟩) | ⟨⟨i,j⟩,rfl⟩) |
    ⟨⟨i,j⟩,rfl⟩) | ⟨⟨i,j⟩,rfl⟩)
  all_goals
    obtain ⟨i, rfl⟩ := num.surjective i
    obtain ⟨j, rfl⟩ := num.surjective j
  · simp only [Relations.HH, Function.uncurry_apply_pair, Function.comp_apply, hbr, hh,
      cor, ad_cart, torOp_cart]
  · simp only [Relations.EF, Function.uncurry_apply_pair, Function.comp_apply, Equiv.apply_eq_iff_eq]
    by_cases hij : i = j
    · rw [ite_eq_left hij, map_sub, hbr, he, hF, hh, ad_rv K (rt_e i), map_neg,
        rootOp_rv K (rt_e i) (rt_neg (rt_e i)), ite_eq_left rfl, neg_neg, sub_self]
    · have hn : 0 ≤ ip (e i) (-e j) := by
        rw [ip_neg_right]
        exact neg_nonneg.mpr ((simple_pair_bounds i j).2 hij)
      rw [ite_eq_right hij, hbr, he, hF, ad_rv K (rt_e i), map_neg,
        root_vanish_nonneg K (rt_e i) (rt_neg (rt_e j)) hn, neg_zero]
  · simp only [Relations.HE, Function.uncurry_apply_pair, Function.comp_apply, num_ip,
      map_sub, map_zsmul, hbr, hh, he, cor_action, sub_self]
  · simp only [Relations.HF, Function.uncurry_apply_pair, Function.comp_apply, num_ip,
      map_add, map_zsmul, hbr, hh, hF, map_neg, cor_action, ip_neg_right, neg_smul,
      smul_neg, neg_neg, add_neg_cancel]
  · simp only [Relations.adE, Function.uncurry_apply_pair, Function.comp_apply, num_ip]
    apply root_relation K f hbr (rt_e i) (rt_e j) (simple_pair_bounds i j).1 1
    · rw [he, one_smul]
    · rw [he, one_smul]
  · simp only [Relations.adF, Function.uncurry_apply_pair, Function.comp_apply, num_ip]
    have hn : ip (-e i) (-e j) = ip (e i) (e j) := by rw [ip_neg_left, ip_neg_right, neg_neg]
    rw [← hn]
    apply root_relation K f hbr (rt_neg (rt_e i)) (rt_neg (rt_e j))
      (by rw [hn]; exact (simple_pair_bounds i j).1) (-1)
    · rw [hF, neg_one_smul]
    · rw [hF, neg_one_smul]

private theorem ad_self_zero [CharZero K] (x : Space K) : ad x x = 0 := by
  have h : (2 : K) • ad x x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (ad_skew x x)
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- Send the Serre generators to the Cartan vectors and the signed simple root vectors. -/
theorem exists_model [CharZero K] : ∃ f : V8 K →ₗ[K] Space K, Model K f := by
  let _ : Bracket (Space K) (Space K) := ⟨fun x y => ad x y⟩
  let _ : LieRing (Space K) := LieRing.mk
    (fun x y z => LinearMap.congr_fun (ad_add x y) z)
    (fun x y z => map_add (ad x) y z)
    (ad_self_zero K)
    (by
      intro x y z
      change ad x (ad y z) = ad (ad x y) z + ad y (ad x z)
      rw [ad_bracket_ring, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        sub_add_cancel])
  let _ : LieAlgebra K (Space K) := { lie_smul := fun t x y => map_smul (ad x) t y }
  let g := FreeLieAlgebra.lift K (concreteGen K)
  have hg (x) : g (FreeLieAlgebra.of K x) = concreteGen K x :=
    FreeLieAlgebra.lift_of_apply (concreteGen K) x
  have hbr (u v) : g ⁅u,v⁆ = ad (g u) (g v) := g.map_lie u v
  let J := Relations.toIdeal K (CartanMatrix.E 8)
  have hj : J ≤ g.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    intro x hx
    exact LieHom.mem_ker.mpr (concrete_relations K g.toLinearMap hg hbr x hx)
  let f : V8 K →ₗ[K] Space K := J.toSubmodule.liftQ g.toLinearMap hj
  have hf (x) : f (serreGen K x) = concreteGen K x := hg x
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [se, hf, concreteGen, Equiv.symm_apply_apply]
  · intro i
    rw [sf, hf, concreteGen, Equiv.symm_apply_apply]
  · intro i
    rw [sh, hf, concreteGen, Equiv.symm_apply_apply]
  · intro u v
    obtain ⟨x, rfl⟩ := J.surjective_mkQ u
    obtain ⟨y, rfl⟩ := J.surjective_mkQ v
    exact hbr x y

end ACG
