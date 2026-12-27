import Conjectures.SampleCompression.QuadraticBound.Contraction
import Conjectures.SampleCompression.QuadraticBound.MenuSeed

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Design

open SampleCompression.Score SampleCompression.Contraction
open SampleCompression.Compactness SampleCompression.MenuSeed Finset
open scoped Classical

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable [DecidableEq I] [DecidableEq J]

theorem columns (f : (I → Bool) → ℝ) :
    avg (iid I (fair J)) (fun s => ∑ j, f (fun i => s i j)) =
    Fintype.card J * avg (fair I) f := by
  let e : (I → J → Bool) ≃ (J → I → Bool) :=
    ⟨fun s j i => s i j, fun s i j => s j i, fun _ => rfl, fun _ => rfl⟩
  have he (s) : (iid I (fair J)).prob s = (iid J (fair I)).prob (e s) := by
    simp only [iid,fair,prod_const,card_univ,inv_pow,← pow_mul,mul_comm]
  refine Eq.trans ?_ (iid_count (J := J) (fair I) f)
  exact Fintype.sum_equiv e _ _ (fun s => by rw [he]; rfl)

section Joint

variable [DecidableEq V]

def pairLaw (p : Law U) (f : U → V) : Joint U V where
  prob i z := if f i = z then p.prob i else 0
  nonneg i z := by split; exact p.nonneg i; exact le_rfl
  total := by rw [sum_comm]; simp [p.total]

theorem index_law (p : Law U) (f : U → V) (i : U) :
    prior (pairLaw p f) i = p.prob i := by simp [prior, pairLaw]

theorem index_mean (p : Law U) (f : U → V) (G : U → V → ℝ) :
    mean (pairLaw p f) G = avg p (fun i => G i (f i)) := by
  rw [mean,sum_comm]
  simp [pairLaw,avg]

theorem index_entropy (p : Law U) (f : U → V) :
    Score.entropy (pairLaw p f) = Potential.entropy (Potential.push p.prob f) := by
  rfl

end Joint

def asScore (p : Potential.Law U) : Law U := ⟨p.prob, p.nonneg, p.total⟩

def asOutput [DecidableEq V] (p : Law U) (f : U → V) : Potential.Law V where
  prob := Potential.push p.prob f
  nonneg := Prices.push_nonneg p.nonneg _
  total := (Potential.mass_push _ _).trans p.total

variable {X : Type} {H : Set (X → Bool)} {S : Sample X} [Fintype ↥H]

def transition (a : ↥H → Law (Option I)) (G : ↥H → Option I → ↥H) :
    Potential.Kernel ↥H ↥H :=
  fun h => asOutput (a h) (G h)

def reading (a : ↥H → Law (Option I)) (G : ↥H → Option I → ↥H)
    (V : Finset ↥S) (h : ↥H) : Joint (Option I) (↥S → Bool) :=
  pairLaw (a h) (MenuSeed.trace V ∘ G h)

omit [DecidableEq I] in
theorem reading_entropy (q : Potential.Law ↥H) (a : ↥H → Law (Option I))
    (G : ↥H → Option I → ↥H) (V : Finset ↥S) :
    condEntropy (asScore q) (reading a G V) =
      ∑ h, q.prob h * Potential.entropy (marginal V (transition a G h)) := by
  apply sum_congr rfl
  intro h _
  simp only [reading, index_entropy, marginal, transition, asOutput, push_comp, asScore]

def combined (T : (I → Bool) → Finset ↥S) (s : I → J → Bool) : Finset ↥S :=
  univ.biUnion (fun j => T (fun i => s i j))

def diff (h g : ↥H) (V : Finset ↥S) : Bool :=
  decide (∃ x ∈ V, g.val x.val.1 ≠ h.val x.val.1)

def signals (T : (I → Bool) → Finset ↥S) (s : I → J → Bool)
    (h : ↥H) (z : ↥S → Bool) (j : J) : Bool :=
  decide (∃ x ∈ T (fun i => s i j), z x ≠ h.val x.val.1)

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype ↥H] in
theorem exact_signal (T : (I → Bool) → Finset ↥S) (s : I → J → Bool)
    (h g : ↥H) (j : J) :
    signals T s h (trace (combined T s) g) j = diff h g (T (fun i => s i j)) := by
  unfold signals diff
  apply decide_eq_decide.mpr
  have he : ∀ x ∈ T (fun i => s i j), trace (combined T s) g x = g.val x.val.1 := by
    intro x hx
    have hmem : x ∈ combined T s := mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
    simp [trace,truncate,hmem]
  constructor <;> rintro ⟨x,hx,hne⟩
  · rw [he x hx] at hne
    exact ⟨x,hx,hne⟩
  · exact ⟨x,hx,by rwa [he x hx]⟩

def oneTest (q : Potential.Law ↥H) (a : ↥H → Law (Option I))
    (G : ↥H → Option I → ↥H) (b : I → Bool) (T : Finset ↥S) : ℝ :=
  avg (asScore q) fun h => avg (a h) fun
    | none => 0
    | some i => bitScore (b i) (diff h (G h (some i)) T)

omit [DecidableEq I] [DecidableEq J] in
theorem raw_decomp (q : Potential.Law ↥H) (a : ↥H → Law (Option I))
    (G : ↥H → Option I → ↥H) (T : (I → Bool) → Finset ↥S) (s : I → J → Bool) :
    raw (asScore q) (reading a G (combined T s)) (signals T s) s =
      ∑ j, oneTest q a G (fun i => s i j) (T (fun i => s i j)) := by
  unfold raw condMean
  simp only [reading, index_mean, oneTest]
  rw [← avg_sum (asScore q)]
  apply sum_congr rfl
  intro h _
  congr 1
  dsimp only
  rw [← avg_sum]
  apply sum_congr rfl
  intro i _
  congr 1
  cases i with
  | none => simp [signedScore]
  | some i =>
    simp only [Function.comp_apply,signedScore,wordScore,exact_signal]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem size_le (T : (I → Bool) → Finset ↥S) (s : I → J → Bool) :
    ((combined T s).card : ℝ) ≤ ∑ j, ((T (fun i => s i j)).card : ℝ) := by
  exact_mod_cast card_biUnion_le
    (s := univ) (t := fun j => T (fun i => s i j))

theorem raw_avg (q : Potential.Law ↥H) (a : ↥H → Law (Option I))
    (G : ↥H → Option I → ↥H) (T : (I → Bool) → Finset ↥S) :
    avg (iid I (fair J)) (fun s =>
      raw (asScore q) (reading a G (combined T s)) (signals T s) s) =
    Fintype.card J * avg (fair I) (fun b => oneTest q a G b (T b)) := by
  simp_rw [raw_decomp]
  exact columns (fun b => oneTest q a G b (T b))

theorem size_avg (T : (I → Bool) → Finset ↥S) :
    avg (iid I (fair J)) (fun s => ((combined T s).card : ℝ)) ≤
      Fintype.card J * avg (fair I) (fun b => ((T b).card : ℝ)) :=
  (avg_le_avg _ (size_le T)).trans_eq (columns (fun b => ((T b).card : ℝ)))

theorem witness (q : Potential.Law ↥H) (P : Finset ↥S)
    (p : Law U) (a : U → ↥H → Law (Option I))
    (G : ↥H → Option I → ↥H) (T : U → (I → Bool) → Finset ↥S)
    {θ L : ℝ} {D : ℕ}
    (hsmall : ∀ u h i, (a u h).prob (some i) ≤ 1 / (D : ℝ))
    (keep : ∀ u, Retains q (transition (a u) G) (trace P))
    (move : ∀ u (x : ↥S), movement q (transition (a u) G) x ≤ 1 / (D : ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hL : 0 < L)
    (hD : 20 ≤ Real.log D) (hk : Fintype.card J = ⌊Real.log (D : ℝ) / 10⌋₊)
    (hlarge : 4 ≤ θ ^ 2 * Fintype.card J)
    (hlen : avg p (fun u => avg (fair I) (fun b => ((T u b).card : ℝ))) ≤ L)
    (hraw : θ ≤ avg p (fun u => avg (fair I)
      (fun b => oneTest q (a u) G b (T u b)))) :
    ∃ (V : Finset ↥S) (K : Potential.Kernel ↥H ↥H),
      (V.card : ℝ) ≤ 16 * (Fintype.card J * L) / θ ∧
      Retains q K (trace P) ∧ (∀ x : ↥S, movement q K x ≤ 1 / (D : ℝ)) ∧
      θ ^ 2 / 160 * Real.log D ≤ ∑ h, q.prob h * Potential.entropy (marginal V (K h)) := by
  let B := (Fintype.card J : ℝ) * L
  have hpos : (0 : ℝ) < Fintype.card J := by
    by_contra! hn
    linarith only [hlarge, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hn]
  have hB : 0 < B := mul_pos hpos hL
  let μ := fun u (s : I → J → Bool) => reading (a u) G (combined (T u) s)
  let ω := fun u (s : I → J → Bool) => signals (H := H) (T u) s
  let cost := fun u (s : I → J → Bool) => ((combined (T u) s).card : ℝ)
  have len : avg p (fun u => avg (iid I (fair J)) (cost u)) ≤ B := by
    refine (avg_le_avg p (fun u => size_avg (J := J) (T u))).trans ?_
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left hlen hpos.le
  have raw' : θ * Fintype.card J ≤ avg p (fun u =>
      avg (iid I (fair J)) (fun s => raw (asScore q) (μ u s) (ω u s) s)) := by
    simp only [μ, ω, raw_avg, avg_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hraw hpos.le
  obtain ⟨u,s,_,_,size,_,_,high⟩ :=
    short_design p (asScore q) a μ ω cost θ B D
      (fun u s h i => index_law _ _ i) hsmall hθ hθ' hB hD hk hlarge
      (fun _ _ => Nat.cast_nonneg _) len raw'
  exact ⟨combined (T u) s,transition (a u) G,size,keep u,move u,
    high.trans_eq (reading_entropy q (a u) G _)⟩

section Draw

def prepare (p : Law U) (r : U → J → Law V) : Law (U × (J → V)) where
  prob w := p.prob w.1 * (productLaw (r w.1)).prob w.2
  nonneg w := mul_nonneg (p.nonneg _) ((productLaw (r w.1)).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,(productLaw _).total,mul_one,p.total]

theorem one_coordinate (r : J → Law V) (j : J) (f : V → ℝ) :
    avg (productLaw r) (fun w => f (w j)) = avg (r j) f := by
  let L (k : J) (v : V) := (r k).prob v * (if j = k then f v else 1)
  calc
    _ = ∑ s : J → V, ∏ k, L k (s k) := by
      refine sum_congr rfl (fun s _ => ?_)
      simp only [L, productLaw, prod_mul_distrib]
      rw [Fintype.prod_ite_eq j (fun k => f (s k))]
    _ = ∏ k, ∑ v, L k v := (Fintype.prod_sum L).symm
    _ = ∏ k : J, if j = k then avg (r j) f else 1 := by
      refine prod_congr rfl fun k _ => ?_
      by_cases he : j = k
      · simp [L, he, avg]
      · simp [L, he, (r k).total]
    _ = _ := Fintype.prod_ite_eq j (fun _ => avg (r j) f)

theorem prepare_avg (p : Law U) (r : U → J → Law V) (b : Law J) (f : U → J → V → ℝ) :
    avg (prepare p r) (fun w => avg b (fun j => f w.1 j (w.2 j))) =
    avg p (fun u => avg b (fun j => avg (r u j) (f u j))) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun u _ => ?_)
  simp only [prepare, mul_assoc, ← mul_sum]
  congr 1
  exact (avg_comm (productLaw (r u)) b (fun w j => f u j (w j))).trans
    (congrArg (avg b) (funext (fun j => one_coordinate (r u) j (f u j))))

end Draw

theorem randomized (q : Potential.Law ↥H) (P : Finset ↥S)
    (p : Law U) (a : U → ↥H → Law (Option I)) (G : ↥H → Option I → ↥H)
    (r : U → (I → Bool) → Law V) (T : U → (I → Bool) → V → Finset ↥S)
    {θ : ℝ} {D : ℕ}
    (hsmall : ∀ u h i, (a u h).prob (some i) ≤ 1 / (D : ℝ))
    (keep : ∀ u, Retains q (transition (a u) G) (trace P))
    (move : ∀ u (x : ↥S), movement q (transition (a u) G) x ≤ 1 / (D : ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hd : 0 < (D : ℝ)) (hD : 20 ≤ Real.log D)
    (hlarge : 4 ≤ θ ^ 2 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ))
    (hlen : avg p (fun u => avg (fair I)
      (fun b => avg (r u b) (fun v => ((T u b v).card : ℝ)))) ≤ 2 * D)
    (hraw : θ ≤ avg p (fun u => avg (fair I)
      (fun b => avg (r u b) (fun v => oneTest q (a u) G b (T u b v))))) :
    ∃ (V : Finset ↥S) (K : Potential.Kernel ↥H ↥H),
      V.card ≤ ⌈(4 / θ) * D * Real.log D⌉₊ ∧ Retains q K (trace P) ∧
      (∀ x : ↥S, movement q K x ≤ 1 / (D : ℝ)) ∧
      θ ^ 2 / 160 * Real.log D ≤ ∑ h, q.prob h * Potential.entropy (marginal V (K h)) := by
  let k := ⌊Real.log (D : ℝ) / 10⌋₊
  have hk : Fintype.card (Fin k) = k := Fintype.card_fin _
  have hlarge' : 4 ≤ θ ^ 2 * (Fintype.card (Fin k) : ℝ) := by rwa [hk]
  have step := witness q P (prepare p r) (fun w => a w.1) G
    (fun w b => T w.1 b (w.2 b)) (fun w => hsmall w.1) (fun w => keep w.1)
    (fun w => move w.1) hθ hθ' (show (0 : ℝ) < 2 * D by positivity) hD hk hlarge'
  have len := (prepare_avg p r (fair I) (fun u b v => ((T u b v).card : ℝ))).trans_le hlen
  have raw' := hraw.trans_eq (prepare_avg p r (fair I)
    (fun u b v => oneTest q (a u) G b (T u b v))).symm
  obtain ⟨V,K,hsize,hkeep,hmove,hgain⟩ := step len raw'
  refine ⟨V,K,?_,hkeep,hmove,hgain⟩
  rw [← Nat.cast_le (α := ℝ)]
  refine hsize.trans (le_trans ?_ (Nat.le_ceil _))
  rw [hk,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hθ.le
  have hk' : (k : ℝ) ≤ Real.log D / 10 := Nat.floor_le (by linarith only [hD])
  linarith only [mul_le_mul_of_nonneg_left hk' hd.le,
    mul_nonneg hd.le (show 0 ≤ Real.log D by linarith only [hD])]

end SampleCompression.Design
end
