import Mathlib

section
namespace Layers
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : G →* Module.End k V)
def Stable (U : Submodule k V) := ∀ a : G, ∀ v ∈ U, ρ a v ∈ U
def Simple (U W : Submodule k V) :=
  U < W ∧ Stable ρ W ∧ ∀ Z, Stable ρ Z → U ≤ Z → Z ≤ W → Z = U ∨ Z = W
def Next (U : Submodule k V) := U ⊔ sSup {W | Simple ρ U W}
def Soc (j : ℕ) := Nat.rec (motive := fun _ => Submodule k V) ⊥ (fun _ U => Next ρ U) j
def Layer (U W : Submodule k V) :=
  Stable ρ U ∧ Stable ρ W ∧ U ≤ W ∧
    ∀ Z, Stable ρ Z → U ≤ Z → Z ≤ W →
      ∃ Y, Stable ρ Y ∧ U ≤ Y ∧ Y ≤ W ∧ Z ⊓ Y = U ∧ Z ⊔ Y = W
def Short (j : ℕ) (U : Submodule k V) :=
  ∃ L : ℕ → Submodule k V, L 0 = ⊥ ∧ L j = U ∧ ∀ i, i < j → Layer ρ (L i) (L (i+1))
variable {ρ} {U W : Submodule k V}
theorem Stable.sup (h : Stable ρ U) (g : Stable ρ W) : Stable ρ (U ⊔ W) := by
  intro a v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (h a x hx) (g a y hy)
theorem Stable.inf (h : Stable ρ U) (g : Stable ρ W) : Stable ρ (U ⊓ W) :=
  fun a v hv => ⟨h a v hv.1, g a v hv.2⟩
end Layers
end

section
namespace Layers

theorem next_layer {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : G →* Module.End k V} {U : Submodule k V}
    (hu : Stable ρ U) : Layer ρ U (Next ρ U) := by
  have hun : U ≤ Next ρ U := le_sup_left
  have hn : Stable ρ (Next ρ U) := by
    apply hu.sup
    let S := {W | Simple ρ U W}
    intro a
    change sSup S ≤ (sSup S).comap (ρ a)
    refine sSup_le fun W hw v hv => ?_
    exact (show W ≤ sSup S from le_sSup hw) (hw.2.1 a v hv)
  refine ⟨hu, hn, hun, ?_⟩
  intro Z hz huz hzn
  -- Finite dimensionality rules out infinite strictly ascending chains.
  let C : Set (Submodule k V) :=
    {Y | Stable ρ Y ∧ U ≤ Y ∧ Y ≤ Next ρ U ∧ Z ⊓ Y = U}
  have hC : C.Nonempty := ⟨U, hu, le_rfl, hun, inf_eq_right.mpr huz⟩
  obtain ⟨Y, ⟨hy, huy, hyn, hzy⟩, hmax⟩ := wellFounded_gt.has_min C hC
  refine ⟨Y, hy, huy, hyn, hzy, le_antisymm (sup_le hzn hyn) ?_⟩
  have huzY : U ≤ Z ⊔ Y := huz.trans le_sup_left
  refine sup_le huzY (sSup_le fun X hx => ?_)
  change Simple ρ U X at hx
  have hux := hx.1.le
  rcases hx.2.2 (X ⊓ (Z ⊔ Y)) (hx.2.1.inf (hz.sup hy))
      (le_inf hux huzY) inf_le_left with hmeet | hfull
  · have hxn : X ≤ Next ρ U :=
      (show X ≤ sSup {W | Simple ρ U W} from le_sSup hx).trans le_sup_right
    have hmod : (Y ⊔ X) ⊓ (Z ⊔ Y) = Y := by
      rw [sup_inf_assoc_of_le X le_sup_right, hmeet, sup_eq_left.mpr huy]
    have heq : Z ⊓ (Y ⊔ X) = U := by
      refine le_antisymm (?_ : Z ⊓ (Y ⊔ X) ≤ U) (le_inf huz (huy.trans le_sup_left))
      apply le_trans _ hzy.le
      exact le_inf inf_le_left
        ((le_inf inf_le_right (inf_le_left.trans le_sup_left)).trans hmod.le)
    have hmem : Y ⊔ X ∈ C := ⟨hy.sup hx.2.1, huy.trans le_sup_left, sup_le hyn hxn, heq⟩
    have hle : Y ⊔ X ≤ Y := by
      by_contra h
      exact hmax _ hmem (lt_of_le_not_ge le_sup_left h)
    exact le_sup_right.trans (hle.trans le_sup_right)
  · exact hfull.ge.trans inf_le_right

end Layers
end

section
namespace Layers

theorem advance {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : G →* Module.End k V} {U W R : Submodule k V}
    (hl : Layer ρ U W) (hr : Stable ρ R) (hu : U ≤ R) : W ≤ Next ρ R := by
  have hRN : R ≤ Next ρ R := le_sup_left
  have hN : Stable ρ (Next ρ R) := by
    intro g
    have hc : Next ρ R ≤ (Next ρ R).comap (ρ g) := by
      apply sup_le
      · exact fun v hv => hRN (hr g v hv)
      · refine sSup_le ?_
        intro X hX v hv
        exact (show X ≤ Next ρ R from le_sup_of_le_right (le_sSup hX)) (hX.2.1 g v hv)
    exact fun v hv => hc hv
  obtain ⟨_, hw, huw, hc⟩ := hl
  obtain ⟨Y, hy, huy, hyw, him, hsu⟩ :=
    hc (Next ρ R ⊓ W) (hN.inf hw) (le_inf (hu.trans hRN) huw) inf_le_right
  by_contra hbad
  have hlt : U < Y := by
    refine lt_of_le_of_ne huy ?_
    intro he
    apply hbad
    rw [← hsu]
    exact sup_le inf_le_left (he ▸ hu.trans hRN)
  obtain ⟨X, ⟨hx, hux, hxy⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun X : Submodule k V => Stable ρ X ∧ U < X ∧ X ≤ Y)
    (fun X => Module.finrank k X) ⟨Y, hy, hlt, le_rfl⟩
  have hxn : ¬ X ≤ Next ρ R := by
    intro hn
    exact hux.not_ge ((le_inf (le_inf hn (hxy.trans hyw)) hxy).trans_eq him)
  have hs : Simple ρ R (R ⊔ X) := by
    refine ⟨lt_of_le_of_ne le_sup_left ?_, hr.sup hx, ?_⟩
    · intro he
      exact hxn ((le_sup_right.trans_eq he.symm).trans hRN)
    · intro Z hz hrz hzx
      have hmod : R ⊔ X ⊓ Z = Z := by
        rw [← sup_inf_assoc_of_le X hrz, inf_eq_right.mpr hzx]
      have huxz := le_inf hux.le (hu.trans hrz)
      rcases huxz.eq_or_lt with he | he
      · left
        rw [← hmod, ← he, sup_eq_left.mpr hu]
      · right
        have hxx : X ⊓ Z = X := by
          by_contra hne
          have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
          exact hdim.not_ge (hmin ⟨hx.inf hz, he, inf_le_left.trans hxy⟩ hdim.le)
        exact hmod.symm.trans (congrArg (R ⊔ ·) hxx)
  exact hxn (le_sup_right.trans (le_sup_of_le_right (le_sSup hs)))

end Layers
end

section
namespace Layers
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : G →* Module.End k V}

theorem restrict_layer {U W R : Submodule k V} (h : Layer ρ U W) (hr : Stable ρ R) :
    Layer ρ (U ⊓ R) (W ⊓ R) := by
  obtain ⟨hu,hw,huw,hc⟩ := h
  refine ⟨hu.inf hr,hw.inf hr,inf_le_inf_right _ huw,?_⟩
  intro Z hz hz0 hz1
  have hzr : Z ≤ R := hz1.trans inf_le_right
  obtain ⟨Y,hy,huy,hyw,hmeet,hjoin⟩ :=
    hc (U ⊔ Z) (hu.sup hz) le_sup_left (sup_le huw (hz1.trans inf_le_left))
  refine ⟨Y ⊓ R,hy.inf hr,inf_le_inf_right _ huy,inf_le_inf_right _ hyw,?_,?_⟩
  · exact le_antisymm
      (le_inf ((inf_le_inf le_sup_right inf_le_left).trans_eq hmeet) (inf_le_left.trans hzr))
      (le_inf hz0 (inf_le_inf_right _ huy))
  · have he : Z ⊔ Y = W := by
      rw [sup_comm U Z, sup_assoc, sup_eq_right.mpr huy] at hjoin
      exact hjoin
    rw [← sup_inf_assoc_of_le Y hzr, he]

variable [FiniteDimensional k V]

theorem classify (ρ : G →* Module.End k V) (j : ℕ) :
    Short ρ j (Soc ρ j) ∧
    (∀ U, Short ρ j U ↔ Stable ρ U ∧ U ≤ Soc ρ j) ∧
    ∀ U, Short ρ j U → Module.finrank k (V ⧸ Soc ρ j) ≤ Module.finrank k (V ⧸ U) := by
  have h0 : Stable ρ ⊥ := by
    intro g v hv
    simp only [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  have hs (i : ℕ) : Stable ρ (Soc ρ i) := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (next_layer ih).2.1
  have eqv (U : Submodule k V) : Short ρ j U ↔ Stable ρ U ∧ U ≤ Soc ρ j := by
    constructor
    · rintro ⟨L,hl,hr,hf⟩
      have h (i : ℕ) (hi : i ≤ j) : Stable ρ (L i) ∧ L i ≤ Soc ρ i := by
        induction i with
        | zero => rw [hl]; exact ⟨h0, bot_le⟩
        | succ i ih => exact ⟨(hf i hi).2.1, advance (hf i hi) (hs i) (ih (by omega)).2⟩
      rw [← hr]
      exact h j le_rfl
    · rintro ⟨hu,hle⟩
      exact ⟨fun i => Soc ρ i ⊓ U, bot_inf_eq _, inf_eq_right.mpr hle,
        fun i _ => restrict_layer (next_layer (hs i)) hu⟩
  refine ⟨(eqv _).mpr ⟨hs j, le_rfl⟩, eqv, ?_⟩
  intro U hu
  have hm := Submodule.finrank_mono ((eqv U).mp hu).2
  have h1 := U.finrank_quotient_add_finrank
  have h2 := (Soc ρ j).finrank_quotient_add_finrank
  omega

end Layers
end

section
namespace SliceGrowth

private theorem weighted_choose (n : ℕ) :
    256^n ≤ (4*n+1) * (27^n * Nat.choose (4*n) n) := by
  let f (i : ℕ) := 3^(4*n-i) * Nat.choose (4*n) i
  have adj (i : ℕ) (hi : i < 4*n) : f (i+1) * (3*(i+1)) = f i * (4*n-i) := by
    unfold f
    have hpow : 3^(4*n-i) = 3^(4*n-(i+1)) * 3 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow, mul_assoc _ (Nat.choose (4*n) i), ← Nat.choose_succ_right_eq]
    ac_rfl
  have up (i : ℕ) (hi : i < n) : f i ≤ f (i+1) := by
    apply Nat.le_of_mul_le_mul_right (c := 3*(i+1)) _ (by omega)
    rw [adj i (by omega)]
    exact Nat.mul_le_mul_left _ (by omega)
  have down (i : ℕ) (hl : n ≤ i) (hi : i < 4*n) : f (i+1) ≤ f i := by
    apply Nat.le_of_mul_le_mul_right (c := 3*(i+1)) _ (by omega)
    rw [adj i hi]
    exact Nat.mul_le_mul_left _ (by omega)
  have peak (i : ℕ) (hi : i ≤ 4*n) : f i ≤ f n := by
    rcases Nat.le_total i n with h | h
    · have aux (j : ℕ) (hj : i ≤ j) (hj' : j ≤ n) : f i ≤ f j := by
        induction hj with
        | refl => exact le_rfl
        | step hk ih => exact (ih (by omega)).trans (up _ (by omega))
      exact aux n h le_rfl
    · induction h with
      | refl => exact le_rfl
      | step hk ih => exact (down _ hk (by omega)).trans (ih (by omega))
  calc
    (256 : ℕ)^n = (1+3)^(4*n) := by rw [pow_mul]; rfl
    _ = ∑ i ∈ Finset.range (4*n+1), f i := by
      rw [add_pow]
      simp only [one_pow, one_mul, Nat.cast_id, f]
    _ ≤ ∑ _i ∈ Finset.range (4*n+1), f n :=
      Finset.sum_le_sum fun i hi => peak i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      unfold f
      rw [show 4*n-n = 3*n by omega, pow_mul]
      rfl

theorem choose (n : ℕ) :
    ((256:ℝ)/27)^n / ((4:ℝ)*n+1) ≤ (Nat.choose (4*n) n : ℝ) := by
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have hw : (256:ℝ)^n ≤ (4*(n:ℝ)+1) * (27^n * Nat.choose (4*n) n) := by
    exact_mod_cast weighted_choose n
  exact hw.trans_eq (by ac_rfl)

end SliceGrowth
end

section
namespace SliceGrowth

theorem rate (B : ℝ) (g : ℕ) (hB : 1 < B) (L : ℝ)
    (hl : L < Real.rpow B ((1:ℝ)/5)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      let n := (m-g-6)/5
      ∀ X : ℝ, 0 ≤ X → B^n/(4*(n:ℝ)+1)^2 ≤ X + C*(1+ε)^m →
        L ≤ Real.rpow X ((1:ℝ)/m) := by
  let a := Real.rpow B ((1:ℝ)/5)
  have ha : 1 < a := Real.one_lt_rpow hB (by norm_num)
  have hapos : 0 < a := zero_lt_one.trans ha
  have ha5 : a ^ 5 = B := by
    simpa [a, one_div] using Real.rpow_inv_natCast_pow (zero_le_one.trans hB.le)
      (show (5 : ℕ) ≠ 0 by decide)
  obtain ⟨r, hlow, hra⟩ := exists_between (max_lt ha hl)
  obtain ⟨hr, hL⟩ := max_lt_iff.mp hlow
  have hrpos : 0 < r := zero_lt_one.trans hr
  refine ⟨r-1, sub_pos.mpr hr, ?_⟩
  intro C hC
  have hratio : |r/a| < 1 := by
    rw [abs_of_pos (div_pos hrpos hapos), div_lt_one hapos]
    exact hra
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hratio).const_mul
    ((1+C)*25*a^(g+10))
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N 1, ?_⟩
  intro m hm n X hX hx
  have hm' : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hn : n ≤ m := by dsimp [n]; omega
  have hden : (4 * (n:ℝ) + 1)^2 ≤ 25 * (m:ℝ)^2 := by
    have hn' : (n:ℝ) ≤ m := by exact_mod_cast hn
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm'
    calc
      _ ≤ (5 * (m:ℝ))^2 := by gcongr; linarith
      _ = _ := by ring
  have hbnd : a^m ≤ B^n * a^(g+10) := by
    rw [← ha5, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ ha.le (by dsimp [n]; omega)
  have hc : (1+C)*25*a^(g+10) * ((m:ℝ)^2 * (r/a)^m) < 1 :=
    hN m (le_trans (le_max_left _ _) hm)
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (pow_pos hapos _)] at hc
  have hmain : (1+C) * r^m ≤ B^n / (4*(n:ℝ)+1)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (4*(n:ℝ)+1)^2)).mpr
    apply (mul_le_mul_iff_left₀ (pow_pos hapos (g+10))).mp
    calc
      _ ≤ (1+C) * r^m * (25 * (m:ℝ)^2) * a^(g+10) := by gcongr
      _ = (1+C)*25*a^(g+10) * ((m:ℝ)^2 * r^m) := by ring
      _ ≤ _ := hc.le.trans hbnd
  rw [show (1:ℝ)+(r-1) = r by ring] at hx
  have hrX : r^m ≤ X := by linarith only [hmain.trans hx]
  apply hL.le.trans
  change r ≤ X ^ ((1:ℝ) / m)
  rw [one_div, Real.le_rpow_inv_iff_of_pos hrpos.le hX
    (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m), Real.rpow_natCast]
  exact hrX

end SliceGrowth
end

section
namespace SliceGrowth

theorem lower (g l₂ l₅ : ℕ) (hg : 1 < g) (h₅ : 0 < l₅)
    (hchoose : ∀ n : ℕ, ((256:ℝ)/27)^n / ((4:ℝ)*n+1) ≤ (Nat.choose (4*n) n : ℝ)) :
        let w := 2*g-2
        let M := fun m c : ℕ => m-g-c-5
        let p₀ := fun m c => (M m c+2)/3
        let p₁ := fun m c => (M m c-1)/2
        let H := fun m c j : ℕ =>
          (w*l₅*248^g) *
            ∑ p ∈ Finset.Icc (p₀ m c+j) (p₁ m c),
              let u := M m c-2*p
              247^(c+u)*(2*l₂)^p * Nat.choose (c+u+p-1) c * Nat.choose (c+u+p) p
        let valid := fun m c j : ℕ =>
          30*w < m ∧ c < m+1-g ∧ 5 ≤ M m c ∧ j ≤ p₁ m c - p₀ m c
          let n := fun m : ℕ => (m-g-6)/5
          let c := fun m : ℕ => 3*n m+(m-g-6) % 5
          let j := fun m : ℕ => (n m-1)/3
          ∀ m : ℕ, 100*(g+1) ≤ m → valid m (c m) (j m) ∧
            ((247:ℝ)^3 * (2*l₂) * ((256:ℝ)/27)^2)^(n m) / (4*(n m:ℝ)+1)^2 ≤
              (H m (c m) (j m) : ℝ) := by
  intro w M p₀ p₁ H valid n c j m hm
  have hM : M m (c m) = 2*n m + 1 := by
    dsimp only [M,c,n]
    omega
  have hn : 2 ≤ n m := by
    dsimp only [n]
    omega
  have hc : 3*n m ≤ c m := by
    dsimp only [c]
    omega
  have hp₁ : p₁ m (c m) = n m := by
    dsimp only [p₁]
    omega
  have hp₀ : p₀ m (c m) + j m = n m := by
    dsimp only [p₀,j]
    omega
  have hu : M m (c m) - 2*n m = 1 := by omega
  have hw : 0 < w := by dsimp only [w]; omega
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · dsimp only [w]
      omega
    · dsimp only [M] at hM
      omega
    · omega
    · omega
  have hnat : 247^(3*n m) * (2*l₂)^(n m) * (4*n m).choose (n m) *
      (4*n m).choose (n m) ≤ H m (c m) (j m) := by
    dsimp only [H]
    rw [hp₀, hp₁, Finset.Icc_self, Finset.sum_singleton]
    rw [hu, show c m + 1 + n m - 1 = c m + n m by omega, Nat.choose_symm_add]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    apply Nat.mul_le_mul _ (Nat.choose_le_choose _ (by omega))
    apply Nat.mul_le_mul _ (Nat.choose_le_choose _ (by omega))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ = (247:ℝ)^(3*n m) * (2*l₂)^(n m) *
        (((256:ℝ)/27)^(n m) / ((4:ℝ)*n m+1)) *
        (((256:ℝ)/27)^(n m) / ((4:ℝ)*n m+1)) := by
      rw [mul_pow, mul_pow, ← pow_mul ((256:ℝ)/27), mul_comm 2 (n m), pow_mul ((256:ℝ)/27)]
      rw [← pow_mul (247:ℝ), mul_assoc ((247:ℝ)^(3*n m) * (2*l₂)^(n m)), ← sq, div_pow _ _ 2, mul_div_assoc]
    _ ≤ (247:ℝ)^(3*n m) * (2*l₂)^(n m) *
        ((4*n m).choose (n m) : ℝ) * ((4*n m).choose (n m) : ℝ) := by
      have h := hchoose (n m)
      gcongr
    _ ≤ _ := by exact_mod_cast hnat

end SliceGrowth
end

theorem Conjectures.LanglandsBridges.SliceSemisimpleFiltrationQuotients : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (G V : ℕ → ℕ → Type) [∀ m c, Group (G m c)]
      [∀ m c, AddCommGroup (V m c)] [∀ m c, Module k (V m c)]
      [∀ m c, FiniteDimensional k (V m c)]
      (ρ : ∀ m c, G m c →* Module.End k (V m c)),
      let A := fun m c => Submodule k (V m c)
      let stable := fun m c (U : A m c) =>
        ∀ a : G m c, ∀ v ∈ U, ρ m c a v ∈ U
      let simple := fun m c (U W : A m c) =>
        U < W ∧ stable m c W ∧
          ∀ Z : A m c, (stable m c Z → U ≤ Z → Z ≤ W → Z = U ∨ Z = W)
      let soc := fun m c (j : ℕ) => Nat.rec (motive := fun _ => A m c) ⊥
        (fun _ U => U ⊔ sSup {W : A m c | simple m c U W}) j
      let layer := fun m c (U W : A m c) =>
        stable m c U ∧ stable m c W ∧ U ≤ W ∧
        ∀ Z : A m c, (stable m c Z → U ≤ Z → Z ≤ W →
          ∃ Y : A m c, stable m c Y ∧ U ≤ Y ∧ Y ≤ W ∧ Z ⊓ Y = U ∧ Z ⊔ Y = W)
      let short := fun m c (j : ℕ) (U : A m c) =>
        ∃ L : ℕ → A m c, L 0 = ⊥ ∧ L j = U ∧
          ∀ i : ℕ, (i < j → layer m c (L i) (L (i+1)))
      let size := fun m c (U : A m c) => Module.finrank k (V m c ⧸ U)
      let D := fun m c j => size m c (soc m c j)
      (∀ m c j, short m c j (soc m c j) ∧
        (∀ U : A m c, (short m c j U ↔ stable m c U ∧ U ≤ soc m c j)) ∧
        ∀ U : A m c, (short m c j U → D m c j ≤ size m c U)) ∧
      ∀ (g b l₂ l₅ : ℕ), 1 < g → 0 < b → 3876 ≤ l₂ → 0 < l₅ →
        let w := 2*g-2
        let M := fun m c : ℕ => m-g-c-5
        let p₀ := fun m c => (M m c+2)/3
        let p₁ := fun m c => (M m c-1)/2
        let H := fun m c j : ℕ =>
          (w*l₅*248^g) *
            ∑ p ∈ Finset.Icc (p₀ m c+j) (p₁ m c),
              let u := M m c-2*p
              247^(c+u)*(2*l₂)^p * Nat.choose (c+u+p-1) c * Nat.choose (c+u+p) p
        let valid := fun m c j : ℕ =>
          30*w < m ∧ c < m+1-g ∧ 5 ≤ M m c ∧ j ≤ p₁ m c - p₀ m c
        let est := fun (ε C : ℝ) (m₀ : ℕ) =>
          ∀ m c j : ℕ, (m₀ ≤ m → valid m c j →
            (H m c j : ℝ) ≤ (D m c j : ℝ)/b + C*(1+ε)^m)
        (∀ ε C m₀, (est ε C m₀ → ∀ m c j, m₀ ≤ m → valid m c j →
          ∀ U : A m c, (short m c j U →
            (H m c j : ℝ) ≤ (size m c U : ℝ)/b + C*(1+ε)^m))) ∧
        ((∀ ε : ℝ, (0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, est ε C m₀)) →
          let n := fun m : ℕ => (m-g-6)/5
          let c := fun m : ℕ => 3*n m+(m-g-6) % 5
          let j := fun m : ℕ => (n m-1)/3
          let Λ := Real.rpow ((247 : ℝ)^3 * (2*l₂) * ((256 : ℝ)/27)^2)
            ((1 : ℝ)/5)
          400 < Λ ∧
          (∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, (g+11 ≤ m →
            |(j m : ℝ) - (m : ℝ)/15| ≤ a)) ∧
          ∀ L : ℝ, (L < Λ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
            ∀ U : A m (c m), (short m (c m) (j m) U →
              L ≤ Real.rpow ((size m (c m) U : ℝ)/b) ((1 : ℝ)/m))))) := by
  classical
  intro k _ _ G V _ _ _ _ ρ A stable simple soc layer short size D
  have hmin (m c j : ℕ) (U : A m c) (h : short m c j U) : D m c j ≤ size m c U :=
    (Layers.classify (ρ m c) j).2.2 U h
  refine ⟨fun m c j => Layers.classify (ρ m c) j, ?_⟩
  intro g b l₂ l₅ hg hb hl₂ hl₅ w M p₀ p₁ H valid est
  have promote (ε C : ℝ) (m₀ : ℕ) (he : est ε C m₀) (m c j : ℕ)
      (hm : m₀ ≤ m) (hv : valid m c j) (U : A m c) (hu : short m c j U) :
      (H m c j : ℝ) ≤ (size m c U : ℝ)/b + C*(1+ε)^m :=
    (he m c j hm hv).trans (add_le_add
      (div_le_div_of_nonneg_right (by exact_mod_cast hmin m c j U hu) (Nat.cast_nonneg _)) le_rfl)
  refine ⟨promote, ?_⟩
  intro hest n c j Λ
  let B : ℝ := (247:ℝ)^3 * (2*l₂) * ((256:ℝ)/27)^2
  have hbnd : (400 : ℝ)^5 < B := by
    have h₂ : (3876 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl₂
    unfold B
    linarith
  have hB : 1 < B := lt_trans (by norm_num) hbnd
  have hΛ : 400 < Λ := by
    change 400 < B ^ ((1:ℝ)/5)
    rw [one_div, Real.lt_rpow_inv_iff_of_pos (by norm_num) (zero_le_one.trans hB.le)
      (by norm_num : (0:ℝ) < 5)]
    simpa using (show (400:ℝ)^((5:ℕ):ℝ) < B by rw [Real.rpow_natCast]; exact hbnd)
  refine ⟨hΛ, ?_, ?_⟩
  · refine ⟨(g:ℝ)+25, by positivity, ?_⟩
    intro m hm
    have h₁ : 15*j m ≤ m := by dsimp only [j,n]; omega
    have h₂ : m ≤ 15*j m + (g+25) := by dsimp only [j,n]; omega
    have h₃ : 15*(j m:ℝ) ≤ (m:ℝ) := by exact_mod_cast h₁
    have h₄ : (m:ℝ) ≤ 15*(j m:ℝ) + ((g:ℝ)+25) := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  · intro L hL
    obtain ⟨ε,hε,hε'⟩ := SliceGrowth.rate B g hB L hL
    obtain ⟨C,hC,m₀,he⟩ := hest ε hε
    obtain ⟨N,hN⟩ := hε' C hC
    refine ⟨max (100*(g+1)) (max m₀ N), ?_⟩
    intro m hm U hu
    obtain ⟨hv, hH⟩ := SliceGrowth.lower g l₂ l₅ hg hl₅ SliceGrowth.choose m (by omega)
    exact hN m (by omega) _ (by positivity)
      (hH.trans (promote ε C m₀ he m (c m) (j m) (by omega) hv U hu))
