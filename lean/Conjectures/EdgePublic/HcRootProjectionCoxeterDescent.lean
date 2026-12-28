import Mathlib

open Finset Module LinearMap
noncomputable section
namespace Frame96

variable {r n : ℕ}
abbrev Vec (r : ℕ) := Fin r → ℝ

def dp (x : Vec r) : Vec r →ₗ[ℝ] ℝ where
  toFun y := ∑ i, x i * y i
  map_add' u v := by simp [mul_add, sum_add_distrib]
  map_smul' a y := by simp [mul_left_comm, Finset.mul_sum]

lemma flip (x y : Vec r) : dp x y = dp y x := by
  simp [dp, mul_comm]

lemma pos (x : Vec r) (h : x ≠ 0) : 0 < dp x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
    ⟨i, mem_univ _, mul_self_pos.mpr hi⟩

def pr (x : Vec r) := ((dp x x)⁻¹ • dp x).smulRight x

lemma app (x y : Vec r) : pr x y = (dp y x / dp x x) • x := by
  rw [flip y x, div_eq_inv_mul]
  rfl

lemma self (x : Vec r) (h : x ≠ 0) : pr x x = x := by
  rw [app, div_self (pos x h).ne', one_smul]


lemma refl_dp (w x y : Vec r) (hw : w ≠ 0) :
    dp (x - (2:ℝ) • pr w x) (y - (2:ℝ) • pr w y) = dp x y := by
  rw [app, app, map_sub, map_smul, map_smul, flip _ y, flip (_ - _) w, map_sub,
    map_sub, map_smul, map_smul, map_smul, map_smul, flip w x, flip y x]
  simp only [smul_eq_mul]
  have h := (pos w hw).ne'
  field_simp
  ring

def frm (v : Fin n → Vec r) : Module.End ℝ (Vec r) := ∑ j, pr (v j)
lemma frsym (v : Fin n → Vec r) (x y : Vec r) :
    dp x (frm v y) = dp y (frm v x) := by
  simp only [frm, LinearMap.sum_apply, map_sum, app, map_smul, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma eig (v : Fin n → Vec r) (hn : ∀ j, v j ≠ 0) (j : Fin n)
    (σ : Equiv.Perm (Fin n))
    (he : ∀ l, v (σ l) = v l - (2:ℝ) • pr (v j) (v l)) :
    ∃ a : ℝ, frm v (v j) = a • v j := by
  let g : Module.End ℝ (Vec r) := LinearMap.id - (2:ℝ) • pr (v j)
  have gg (x : Vec r) : g x = x - (2:ℝ) • pr (v j) x := rfl
  have gj : g (v j) = -v j := by rw [gg, self _ (hn j)]; module
  have h : g (frm v (v j)) = frm v (g (v j)) := by
    simp only [frm, LinearMap.sum_apply, map_sum]
    refine (sum_congr rfl (g := fun l => pr (v (σ l)) (g (v j))) ?_).trans
      (Equiv.sum_comp σ fun l => pr (v l) (g (v j)))
    intro l _
    rw [app, map_smul, app, he l, gg, gg, refl_dp _ _ _ (hn j), refl_dp _ _ _ (hn j)]
  rw [gj, map_neg, gg, app] at h
  refine ⟨dp (frm v (v j)) (v j) / dp (v j) (v j), ?_⟩
  apply_fun (fun z => (2⁻¹:ℝ) • z) at h
  exact sub_eq_zero.mp (by
    calc
      _ = (2⁻¹:ℝ) • (frm v (v j) - (2:ℝ) • (dp (frm v (v j)) (v j) / dp (v j) (v j)) • v j) +
          (2⁻¹:ℝ) • frm v (v j) := by module
      _ = 0 := by rw [h]; module)

def linked (v : Fin n → Vec r) :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
    ∃ j ∈ S, ∃ l ∉ S, dp (v j) (v l) ≠ 0

lemma mainScalar (v : Fin n → Vec r) (hr : 0 < r) (hN : 0 < n)
    (hn : ∀ j, v j ≠ 0) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hp : ∀ j, ∃ σ : Equiv.Perm (Fin n), ∀ l,
      v (σ l) = v l - (2:ℝ) • pr (v j) (v l))
    (hc : linked v) :
    frm v = ((n:ℝ)/r) • LinearMap.id := by
  classical
  have eigs (j) : ∃ a : ℝ, frm v (v j) = a • v j := by
    obtain ⟨σ, he⟩ := hp j
    exact eig v hn j σ he
  choose a ha using eigs
  let i : Fin n := ⟨0, hN⟩
  let U := univ.filter fun j => a j = a i
  have full : U = univ := by
    by_contra h
    obtain ⟨j, hj, l, hl, hjl⟩ := hc U ⟨i, by simp [U]⟩ h
    have e := frsym v (v j) (v l)
    rw [ha, ha, map_smul, map_smul, flip (v l) (v j)] at e
    apply hl
    exact mem_filter.mpr ⟨mem_univ _,
      (mul_right_cancel₀ hjl e).trans (mem_filter.mp hj).2⟩
  have all (x : Vec r) : frm v x = a i • x := by
    have hx : x ∈ Submodule.span ℝ (Set.range v) := by rw [hv]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [ha, (mem_filter.mp (show j ∈ U by rw [full]; simp)).2]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul b x _ hx => rw [map_smul, hx, smul_comm]
  have eq : frm v = a i • LinearMap.id := LinearMap.ext all
  have tr := congrArg (trace ℝ (Vec r)) eq
  rw [map_smul, trace_id] at tr
  have one (j) : trace ℝ (Vec r) (pr (v j)) = 1 := by
    rw [pr, trace_smulRight, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ (pos _ (hn j)).ne']
  unfold frm at tr
  simp only [map_sum, one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Vec, finrank_pi, smul_eq_mul] at tr
  rw [eq, (eq_div_iff (by positivity : (r:ℝ) ≠ 0)).mpr tr.symm]


lemma proj (W : Submodule ℝ (Vec r)) :
    ∃ p : Vec r →ₗ[ℝ] W, (∀ y : W, p y = y) ∧
      (∀ x : Vec r, ∀ y : W, dp (p x : Vec r) y = dp x y) := by
  let z : Vec r →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
    { toFun := fun x => (dp x).comp W.subtype
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro y
        change dp (a+b) y = dp a y + dp b y
        rw [flip, map_add, flip a, flip b]
      map_smul' := by
        intro a b
        apply LinearMap.ext
        intro y
        change dp (a • b) y = a • dp b y
        rw [flip, map_smul, flip b] }
  let f := z.comp W.subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    have e : dp (y : Vec r) y = 0 := congrArg (fun l : W →ₗ[ℝ] ℝ => l y)
      (show f y = 0 from hy)
    exact (show y = 0 from Subtype.ext (by
      by_contra h
      exact (pos (y : Vec r) h).ne' e))
  have bij : Function.Bijective f :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℝ W = finrank ℝ (Module.Dual ℝ W) from Subspace.dual_finrank_eq.symm)).mp inj⟩
  let e := LinearEquiv.ofBijective f bij
  refine ⟨e.symm.toLinearMap.comp z, fun y => e.symm_apply_apply y, fun x y => ?_⟩
  exact congrArg (fun l : W →ₗ[ℝ] ℝ => l y) (e.apply_symm_apply (z x))


lemma bound (v : Fin n → Vec r) (hn : ∀ j, v j ≠ 0)
    (hc : linked v) (h : ℝ) (he : frm v = h • LinearMap.id)
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    let D := finrank ℝ (Submodule.span ℝ (v '' (S : Set (Fin n))))
    0 < D ∧ (S.card : ℝ) / D ≤ h ∧
      ((S.card : ℝ) / D = h → S = univ) := by
  classical
  let W := Submodule.span ℝ (v '' (S : Set (Fin n)))
  have mem (j) (hj : j ∈ S) : v j ∈ W := Submodule.subset_span ⟨j,hj,rfl⟩
  obtain ⟨p, hp, horth⟩ := proj W
  have dp0 : 0 < finrank ℝ W := by
    obtain ⟨j,hj⟩ := hs
    haveI : Nontrivial W := ⟨⟨⟨v j, mem _ hj⟩, 0, fun hx => hn j (congrArg Subtype.val hx)⟩⟩
    exact finrank_pos
  let t (j : Fin n) := dp (v j) (p (v j)) / dp (v j) (v j)
  let l (j : Fin n) := (((dp (v j) (v j))⁻¹ • dp (v j)).comp W.subtype).smulRight (p (v j))
  have les : (∑ j, l j) = h • (LinearMap.id : Module.End ℝ W) := by
    apply LinearMap.ext
    intro y
    have e := congrArg (fun f : Module.End ℝ (Vec r) => p (f y)) he
    change p (frm v y) = p (h • (y : Vec r)) at e
    rw [map_smul, hp] at e
    unfold frm at e
    rw [LinearMap.sum_apply, map_sum] at e
    rw [LinearMap.sum_apply]
    exact (sum_congr rfl (fun j _ => (p.map_smul _ (v j)).symm)).trans e
  have tr (j : Fin n) : trace ℝ W (l j) = t j := by
    unfold l t
    rw [trace_smulRight, div_eq_inv_mul]
    rfl
  have total : ∑ j, t j = h * finrank ℝ W := by
    have e := congrArg (trace ℝ W) les
    rw [map_sum, map_smul, trace_id] at e
    simpa only [tr, smul_eq_mul] using e
  have one (j) (hj : j ∈ S) : t j = 1 := by
    have e : p (v j) = ⟨v j, mem _ hj⟩ := hp ⟨v j, mem _ hj⟩
    dsimp [t]
    rw [e]
    exact div_self (pos _ (hn j)).ne'
  have non (j) : 0 ≤ t j := by
    unfold t
    rw [← horth _ (p (v j))]
    exact div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg ((p (v j) : Vec r) i)) (pos _ (hn j)).le
  have eq : (S.card : ℝ) = ∑ j ∈ S, t j := by
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
  have dp' : 0 < (finrank ℝ W : ℝ) := by exact_mod_cast dp0
  refine ⟨dp0, (div_le_iff₀ dp').mpr ?_, fun hS => ?_⟩
  · rw [eq, ← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => non i)
  · by_contra ho
    obtain ⟨j, hj, k, hk, hv⟩ := hc _ hs ho
    have hnz : (p (v k) : Vec r) ≠ 0 := by
      intro hz
      apply hv
      rw [flip, ← horth _ (⟨v j, mem j hj⟩ : W), hz, flip, map_zero]
    have hk' : 0 < t k := by
      unfold t
      rw [← horth _ (p (v k))]
      exact div_pos (pos _ hnz) (pos _ (hn k))
    have hlt : (S.card : ℝ) < h * finrank ℝ W := by
      rw [eq, ← total]
      have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (insert k S))
        (fun i _ _ => non i)
      rw [sum_insert hk] at hh
      exact lt_of_lt_of_le (lt_add_of_pos_left _ hk') hh
    exact (ne_of_lt ((div_lt_iff₀ dp').mpr hlt)) hS

end Frame96
open Frame96

theorem Conjectures.EdgePublic.HcRootProjectionCoxeterDescent : (by
  classical
  exact (∀ (a : ℕ) (N r : Fin a → ℕ), (∀ i, 0 < r i) → (∀ i, 0 < N i) →
    ∀ v : ∀ i, Fin (N i) → Fin (r i) → ℝ,
    let dot := fun {i : Fin a} (x y : Fin (r i) → ℝ) => ∑ k, x k * y k
    let P := fun i j (x : Fin (r i) → ℝ) =>
      (dot (i := i) x (v i j) / dot (i := i) (v i j) (v i j)) • v i j
    let h := fun i => (N i : ℝ) / r i
    let d := fun i (S : Finset (Fin (N i))) =>
      Module.finrank ℝ (Submodule.span ℝ ((v i) '' (S : Set (Fin (N i)))))
    (∀ i j, v i j ≠ 0) →
    (∀ i, Submodule.span ℝ (Set.range (v i)) = ⊤) →
    (∀ i j, ∃ σ : Equiv.Perm (Fin (N i)), ∀ l,
       v i (σ l) = v i l - (2:ℝ) • P i j (v i l)) →
    (∀ i (S : Finset (Fin (N i))), S.Nonempty → S ≠ Finset.univ →
       ∃ j ∈ S, ∃ l ∉ S, dot (i := i) (v i j) (v i l) ≠ 0) →
    (∀ i, (∀ x, ∑ j, P i j x = h i • x) ∧ (r i : ℝ) * h i = N i) ∧
    (∀ i (S : Finset (Fin (N i))), S.Nonempty →
      0 < d i S ∧ (S.card : ℝ) / d i S ≤ h i ∧
      ((S.card : ℝ) / d i S = h i →
        (∀ j ∈ S, ∀ l ∉ S, dot (i := i) (v i j) (v i l) = 0) ∧ S = Finset.univ)) ∧
    (∀ (b : ℕ) (f : Fin b → Fin a) (S : ∀ j, Finset (Fin (N (f j)))),
      (∀ j, (S j).Nonempty) →
      (∀ j k, j ≠ k → f j = f k → S j ≠ Finset.univ) →
      let h' := fun j => ((S j).card : ℝ) / d (f j) (S j)
      ∀ H : ℝ, (∀ i, h i ≤ H) →
      (∀ j, h' j ≤ H) ∧
      (Finset.univ.filter (fun j => h' j = H)).card ≤
        (Finset.univ.filter (fun i => h i = H)).card ∧
      ((∀ i, h i = H) → (∃ i, ∀ j, f j = i → S j ≠ Finset.univ) →
        (Finset.univ.filter (fun j => h' j = H)).card < a)))) := by
  classical
  intro a N r hr hN v dot P h d hn hv hp hcon
  have scalar (i) : frm (v i) = h i • LinearMap.id := by
    apply mainScalar (v i) (hr i) (hN i) (hn i) (hv i) _ (hcon i)
    intro j
    obtain ⟨σ,hs⟩ := hp i j
    exact ⟨σ, fun l => by rw [Frame96.app]; exact hs l⟩
  have sub (i) := Frame96.bound (v i) (hn i) (hcon i) (h i) (scalar i)
  refine ⟨fun i => ⟨?_,?_⟩, ?_, ?_⟩
  · intro x
    have e := DFunLike.congr_fun (scalar i) x
    unfold frm at e
    simp only [LinearMap.sum_apply, Frame96.app] at e
    exact e
  · have := hr i
    dsimp [h]
    field_simp
  · intro i S hs
    obtain ⟨h1,h2,h3⟩ := sub i S hs
    refine ⟨h1,h2,fun he => ⟨?_,h3 he⟩⟩
    intro j hj l hl
    rw [h3 he] at hl
    exact (hl (mem_univ _)).elim
  · intro b f S hs hd g H hH
    let J := univ.filter fun j => g j = H
    have good (j) (hj : j ∈ J) : S j = univ ∧ h (f j) = H := by
      have ee : g j = H := (mem_filter.mp hj).2
      have hh := sub (f j) _ (hs j)
      have le : g j ≤ h (f j) := hh.2.1
      have e := le.antisymm ((hH _).trans_eq ee.symm)
      exact ⟨hh.2.2 e,e.symm.trans ee⟩
    have card : (J.image f).card = J.card := by
      refine card_image_of_injOn ?_
      intro j hj k _ h'
      exact of_not_not (fun hne => hd j k hne h' (good j hj).1)
    refine ⟨fun j => le_trans (sub _ _ (hs j)).2.1 (hH _), ?_, ?_⟩
    · change J.card ≤ _
      rw [← card]
      apply card_le_card
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,(good j hj).2⟩
    · rintro _ ⟨i,hi⟩
      have hlt : J.image f ⊂ univ := by
        refine ⟨subset_univ _,fun ee => ?_⟩
        obtain ⟨j,hj,he⟩ := mem_image.mp (ee (mem_univ i))
        exact hi j he (good j hj).1
      simpa only [card, card_univ, Fintype.card_fin] using card_lt_card hlt

end
