import Conjectures.TriangleLogSaving.Rv03.CoupleDefs

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Finset
open scoped Classical

variable {K p q n j : ℕ}

lemma cube_law (K : ℕ) : μ K = Osc.cube (Fin (K+1)) := by
  rw [Osc.cube_eq];rfl

theorem replace_mp (K : ℕ) :
    MeasurePreserving (Function.uncurry (replace (K := K))) ((μ K).prod (μ K)) (μ K) := by
  rw [cube_law]
  exact Osc.choose_preserving _

lemma flip_mp (K p : ℕ) : MeasurePreserving (flip (K := K) p) (μ K) (μ K) := by
  rw [cube_law]
  exact measurePreserving_arrowCongr' (fun _ => Osc.unitLaw) (fun _ => Osc.unitLaw)
    (Equiv.swap (ix K p) (ix K (p^2))) (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)

lemma flip_twice (p : ℕ) (x : X K) : flip p (flip p x) = x := by
  funext i
  simp [flip]

lemma ix_inj (hn : n ≤ K) (hj : j ≤ K) (e : ix K n = ix K j) : n = j := by
  have h := congrArg Fin.val e
  change n % (K+1) = j % (K+1) at h
  rwa [Nat.mod_eq_of_lt (by omega : n < K+1),Nat.mod_eq_of_lt (by omega : j < K+1)] at h

lemma high_sub (K : ℕ) : high K ⊆ Icc 1 K := by
  intro n hn
  obtain ⟨hi,hp⟩ := mem_filter.mp hn
  exact mem_Icc.mpr ⟨hp.pos,(mem_Ioc.mp hi).2⟩

lemma high_only (hn : n ∈ Icc 1 K) (hj : j ∈ high K) (hd : j ∣ n) : n = j := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have hc := (mem_Ioc.mp (mem_filter.mp hj).1).1
  obtain ⟨m,rfl⟩ := hd
  rcases m with _|_|m
  · simp at ha
  · simp
  change j * (m + 2) ≤ K at hb
  have hw := Nat.mul_le_mul_left j (show 2 ≤ m+2 by omega)
  omega

lemma ix_not_high (hj : j ≤ K) (hn : j ∉ high K) : ix K j ∉ (high K).image (ix K) := by
  intro h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  exact hn ((ix_inj (mem_Icc.mp (high_sub _ hm)).2 hj he) ▸ hm)

lemma fixed_coord (hj : j ≤ K) (hn : j ∉ high K) (x y : X K) :
    coord (replace x y) j = coord x j := ite_eq_right (ix_not_high hj hn)

lemma fresh_coord (hj : j ∈ high K) (x y : X K) :
    coord (replace x y) j = coord y j := ite_eq_left (mem_image_of_mem (ix K) hj)

lemma sq_not_high (hk : 1000 ≤ K) (hq : q^2 ≤ K) : q ∉ high K := by
  intro h
  have hw := (mem_Ioc.mp (mem_filter.mp h).1).1
  nlinarith [show K < 2*q by omega,show 2 ≤ q by omega]

lemma sq_le (hq : q^2 ≤ K) : q ≤ K := by nlinarith

lemma Switch.le (h : Switch K p) : p ≤ K := sq_le h.low

lemma Switch.ne_sq (h : Switch K p) : p ≠ p^2 := by nlinarith [h.prime.two_le]

lemma Switch.square_out (h : Switch K p) : p^2 ∉ TriangleRv03.high K := by
  intro hn
  have hp : p ∣ p^2 := dvd_pow_self _ (by decide)
  exact h.ne_sq (((mem_filter.mp hn).2.eq_one_or_self_of_dvd _ hp).resolve_left h.prime.ne_one)

lemma Switch.swap_fixed (h : Switch K p) (hn : n ∈ TriangleRv03.high K) :
    Equiv.swap (ix K p) (ix K (p^2)) (ix K n) = ix K n := by
  have hl := (mem_Icc.mp (high_sub _ hn)).2
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun e => sq_not_high h.large h.low ((ix_inj hl h.le e) ▸ hn)
  exact fun e => h.square_out ((ix_inj hl h.low e) ▸ hn)

lemma Switch.exchange (h : Switch K p) (x y : X K) :
    flip p (replace x y) = replace (flip p x) y := by
  let s := (TriangleRv03.high K).image (ix K)
  let σ := Equiv.swap (ix K p) (ix K (p^2))
  have hf (i : Fin (K+1)) (hi : i ∈ s) : σ i = i := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact h.swap_fixed hn
  funext i
  change (if σ i ∈ s then y (σ i) else x (σ i)) = if i ∈ s then y i else x (σ i)
  by_cases hi : i ∈ s
  · rw [hf i hi]
  have hn : σ i ∉ s := fun hh => hi ((σ.injective (hf _ hh)) ▸ hh)
  rw [ite_eq_right hn,ite_eq_right hi]

structure Single (K n : ℕ) (d : ℝ) (f : X K → ℝ) : Prop where
  cont : Continuous f
  top : n ∈ high K → ∀ x, f x = 2 * Real.pi * coord x n + d
  fixed : n ∉ high K → ∀ x y, f (replace x y) = f x

lemma Single.swap {d : ℝ} {f : X K → ℝ} (hf : Single K n d f) (h : Switch K p) :
    Single K n d (fun x => f (flip p x)) := by
  refine ⟨hf.cont.comp (continuous_pi fun i => continuous_apply _),?_,?_⟩
  · intro hn x
    rw [hf.top hn]
    change 2 * Real.pi * x (Equiv.swap _ _ (ix K n)) + d = _
    rw [h.swap_fixed hn];rfl
  intro hn x y
  rw [h.exchange,hf.fixed hn]

lemma single_angle (hk : 1000 ≤ K) (hq : q^2 ≤ K) (d : ℕ → ℝ) (hn : n ∈ Icc 1 K) :
    Single K n (d n) (fun x => usual q d x n) := by
  have hr := sq_le hq
  refine ⟨?_,?_,?_⟩
  · simp only [usual,Pi.add_apply,angle_row hr _ hn,coord]
    fun_prop
  · intro hm x
    have hp := (mem_filter.mp hm).2
    simp [usual,angle_row hr _ hn,row_prime hp,delta,show n ∈ PrimeRows.I K from hn]
  intro hm x y
  have h₁ : ∀ j ∈ P q, coord (replace x y) j = coord x j := by
    intro j hj
    have hjq := (PrimeRows.mem.mp hj).2
    exact fixed_coord (hjq.trans hr) (sq_not_high hk ((Nat.pow_le_pow_left hjq 2).trans hq)) _ _
  have h₂ := fixed_coord ((r_le q n).trans (mem_Icc.mp hn).2)
    (fun hh => hm ((high_only hn hh (r_dvd q (mem_Icc.mp hn).1)).symm ▸ hh)) x y
  have he := sum_congr (s₁ := P q) (f := fun j => (n.factorization j:ℝ) * coord (replace x y) j)
    (g := fun j => (n.factorization j:ℝ) * coord x j) rfl
    (fun j hj => by rw [h₁ _ hj])
  simp only [usual,Pi.add_apply,angle,h₂,he]

def sigAtom (n : ℕ) (a : ℝ) (θ z : ℂ) :=
  2 * Complex.cos (θ + (a:ℂ) - z*(Real.log n:ℂ)) / (Real.sqrt n:ℂ)

lemma valid_of_single (d : ℕ → ℝ) (a : Ph K)
    (h : ∀ n ∈ Icc 1 K, Single K n (d n) (fun x => a x n)) : Valid d a := by
  refine ⟨fun n hn => (h n hn).cont,?_⟩
  intro x y θ z
  let φ := fun n : ℕ => θ.re + d n - z.re * Real.log n
  let U := fun (u : X K) (n : ℕ) => 2 * Complex.cos
    (((2*Real.pi*coord u n + φ n : ℝ):ℂ) +
      ((θ.im - z.im * Real.log n : ℝ):ℂ) * Complex.I) / (Real.sqrt n:ℂ)
  have hh (n : ℕ) (hn : n ∈ high K) (u : X K) :
      sigAtom n (a u n) θ z = U u n := by
    have he : a u n = 2*Real.pi*coord u n + d n := (h _ (high_sub K hn)).top hn u
    have hi : θ + (a u n:ℂ) - z*(Real.log n:ℂ) =
        ((2*Real.pi*coord u n + φ n : ℝ):ℂ) +
          ((θ.im - z.im * Real.log n : ℝ):ℂ) * Complex.I := by
      rw [he]
      apply Complex.ext <;> simp [φ] <;> ring
    rw [sigAtom,hi]
  let F := fun n => sigAtom n (a (replace x y) n) θ z - sigAtom n (a x n) θ z
  have he : sig K (a (replace x y)) θ z - sig K (a x) θ z =
      upperBlock K z.im θ.im φ y - upperBlock K z.im θ.im φ x := by
    change (∑ n ∈ Icc 1 K, sigAtom n (a (replace x y) n) θ z) -
      (∑ n ∈ Icc 1 K, sigAtom n (a x n) θ z) =
      (∑ n ∈ high K, U y n) - ∑ n ∈ high K, U x n
    rw [←sum_sub_distrib,←sum_sub_distrib]
    have he' : ∑ n ∈ high K, F n = ∑ n ∈ Icc 1 K, F n := by
      refine sum_subset (high_sub _) fun n hn h' => ?_
      have hf : a (replace x y) n = a x n := (h n hn).fixed h' x y
      simp [F,hf]
    apply he'.symm.trans
    refine sum_congr rfl fun n hn => ?_
    dsimp only [F]
    rw [hh n hn,hh n hn]
    simp only [U,fresh_coord hn]
  change _ = _ - upperBlock K z.im θ.im φ x + upperBlock K z.im θ.im φ y
  linear_combination he

theorem valid_usual {K q : ℕ} (hk : 1000 ≤ K) (hq : q^2 ≤ K) (d : ℕ → ℝ) :
    Valid d (usual (K := K) q d) :=
  valid_of_single _ _ (fun _ hn => single_angle hk hq d hn)

theorem valid_mid {K p : ℕ} (h : Switch K p) (d : ℕ → ℝ) :
    Valid d (mid (K := K) p d) := by
  apply valid_of_single
  intro n hn
  by_cases hv : n.factorization p = 2
  · simpa only [mid,Pi.add_apply,ite_eq_left hv,usual] using
      (single_angle h.large ((Nat.pow_le_pow_left (Nat.sub_le p 1) 2).trans h.low) d hn)
  simpa only [mid,Pi.add_apply,ite_eq_right hv,usual] using (single_angle h.large h.low d hn)

theorem valid_corner {K p : ℕ} (h : Switch K p) (d : ℕ → ℝ) (i j : Bool) :
    Valid d (corner (K := K) p d i j) := by
  apply valid_of_single
  intro n hn
  have hs := single_angle h.large h.low d hn
  have ht := hs.swap h
  by_cases hv : n.factorization p = 2 <;> cases i <;> cases j <;>
    simp only [corner,hv,↓reduceIte] <;> first | exact hs | exact ht

theorem corner_rect {K p : ℕ} (h : Switch K p) (d : ℕ → ℝ)
    (x : X K) (θ z : ℂ) :
    let f := fun i j => sig K (corner p d i j x) θ z
    f false false + f true true = f true false + f false true := by
  simp only [sig,←sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hv : n.factorization p = 2 <;> simp [corner,hv,add_comm]

end TriangleRv03
end
