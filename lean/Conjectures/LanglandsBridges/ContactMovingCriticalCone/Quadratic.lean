import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Support

/- Quadratic identities in the coordinates of the centralizer. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

def rootsPart (a : ℤ → k) : List ℤ → M k
  | [] => 0
  | t :: l => a t • E (unpack t) + rootsPart a l

def weighted (a : ℤ → k) (F : D → k) : List ℤ → k
  | [] => 0
  | t :: l => a t * F (unpack t) + weighted a F l

lemma fst_rootsPart (a : ℤ → k) (l : List ℤ) : (rootsPart a l).1 = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [rootsPart, ih, E]

lemma cf_rootsPart (a : ℤ → k) (l : List ℤ)
    (hn : l.Nodup) (hl : ∀ s ∈ l, norm (unpack s) = 1 ∧ pack (unpack s) = s)
    (d : D) (hd : root d) : cf d (rootsPart a l) = if pack d ∈ l then a (pack d) else 0 := by
  induction l with
  | nil => simp [rootsPart]
  | cons t l ih =>
    obtain ⟨ht, hp⟩ := hl t (by simp)
    obtain ⟨hne, hd'⟩ := List.nodup_cons.mp hn
    simp only [rootsPart, map_add, map_smul, cf_E _ _ hd, root_eq hd ((norm_root _).mp ht), hp,
      ih hd' (fun s hs => hl _ (List.mem_cons_of_mem _ hs)), List.mem_cons]
    by_cases he : pack d = t
    · simp [he, hne]
    · simp [he]

lemma root_apply (a : ℤ → k) (l : List ℤ)
    (hl : ∀ s ∈ l, norm (unpack s) = 1 ∧ pack (unpack s) = s)
    (T : M k →ₗ[k] k) (F : D → k) (he : ∀ d, root d → T (E d) = F d) :
    T (rootsPart a l) = weighted a F l := by
  induction l with
  | nil => simp [rootsPart, weighted]
  | cons t l ih =>
    rw [rootsPart, map_add, map_smul, smul_eq_mul, he _ ((norm_root _).mp (hl t (by simp)).1),
      ih (fun s hs => hl _ (List.mem_cons_of_mem _ hs)), weighted]

lemma weighted_filter (a : ℤ → k) (F : D → k) (p : D → Bool)
    (hp : ∀ r, p r = false → F r = 0) (l : List ℤ) :
    weighted a F l = weighted a F (l.filter (fun t => p (unpack t))) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    cases h : p (unpack t) with
    | false => rw [weighted, hp _ h, mul_zero, zero_add, List.filter_cons_of_neg (by simp [h]), ih]
    | true => simp only [weighted, List.filter_cons, h, ↓reduceIte, ih]

def H₇ : D := ![0,1,1,0,0,0,0,0]
def H₇' : D := ![0,1,0,0,1,0,1,0]

def full7 (v : Fin 24 → k) : M k :=
  rootsPart (val7 v) supp7 + (v 13 • H H₇ + v 14 • H H₇')

def full8 (v : Fin 24 → k) : M k :=
  rootsPart (val8 v) supp8 + v 15 • H θ

lemma cf_full7 (v : Fin 24 → k) (d : D) (hd : root d) :
    cf d (full7 v) = fs7 v (pack d) := by
  simp only [full7, map_add, map_smul, cf_H, smul_zero, add_zero, fs7,
    cf_rootsPart _ _ nd7 good7 d hd]

lemma cf_full_get7 (v : Fin 24 → k) (d : D) :
    cf d (full7 v) = get (fs7 v) d := by
  by_cases hd : root d
  · rw [get, ite_eq_left ((norm_root _).mpr hd), cf_full7 _ _ hd]
  · rw [get, ite_eq_right (mt (norm_root _).mp hd), cf_nonroot _ hd]

lemma cf_full8 (v : Fin 24 → k) (d : D) (hd : root d) :
    cf d (full8 v) = fs8 v (pack d) := by
  simp only [full8, map_add, map_smul, cf_H, smul_zero, add_zero, fs8,
    cf_rootsPart _ _ nd8 good8 d hd]

lemma cf_full_get8 (v : Fin 24 → k) (d : D) :
    cf d (full8 v) = get (fs8 v) d := by
  by_cases hd : root d
  · rw [get, ite_eq_left ((norm_root _).mpr hd), cf_full8 _ _ hd]
  · rw [get, ite_eq_right (mt (norm_root _).mp hd), cf_nonroot _ hd]

end MovingContact.XCalc
end

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

variable [CharP k 2]

def component (c : ℤ → k) (q : D → k) (y d : D) : k :=
  get c (d-y) + if pack d = pack y then q y else 0

def double (c : ℤ → k) (q : D → k) (y z s : D) : k :=
  if norm s = 1 ∧ norm (z-s) = 1 then component c q y (z-s) else 0

def extra (c : ℤ → k) (q : D → k) (x y z r : D) : k :=
  if pack r = pack (-x) then (b x z : k) * component c q y z else double c q y z (x+r)

omit [CharP k 2] in
private lemma fcomponent (Y : M k) (q : D → k) (c : ℤ → k)
    (hc : ∀ d, cf d Y = get c d) (ht : ∀ d, pair d Y = q d)
    (y : D) (hy : root y) (d : D) (hd : root d) :
    cf d (br (E y) Y) = component c q y d := by
  rw [cf_br_E _ _ hd hy, hc, ht, component]
  simp only [root_eq hd hy]

omit [CharP k 2] in
private lemma fdouble (Y : M k) (q : D → k) (c : ℤ → k)
    (hc : ∀ d, cf d Y = get c d) (ht : ∀ d, pair d Y = q d)
    (y z : D) (hy : root y) (hz : root z) (hy0 : cf (-y) Y = 0) (s : D) :
    cf z (br (E s) (br (E y) Y)) = double c q y z s := by
  by_cases hs : root s
  · rw [cf_br_E _ _ hz hs, pair_br_E _ _ hy, hy0, mul_zero, ite_self, add_zero]
    by_cases hd : root (z-s)
    · rw [double, ite_eq_left ⟨(norm_root _).mpr hs, (norm_root _).mpr hd⟩,
        fcomponent _ q c hc ht _ hy _ hd]
    · rw [double, ite_eq_right (fun h => hd ((norm_root _).mp h.2)), cf_nonroot _ hd]
  · rw [E_nonroot _ hs, map_zero, LinearMap.zero_apply, map_zero, double,
      ite_eq_right (fun h => hs ((norm_root _).mp h.1))]

omit [CharP k 2] in
private lemma qa (Y : M k) (q : D → k) (c : ℤ → k)
    (hc : ∀ d, cf d Y = get c d) (ht : ∀ d, pair d Y = q d)
    (x y z : D) (hx : root x) (hy : root y) (hz : root z) (hy0 : cf (-y) Y = 0)
    (T : M k →ₗ[k] k) (hT : ∀ Z, T Z = cf z (br (br (E x) Z) (br (E y) Y)))
    (r : D) (hr : root r) : T (E r) = extra c q x y z r := by
  rw [hT, br_EE _ _ hx hr, extra]
  by_cases h : r = -x
  · rw [ite_eq_left h, ite_eq_left (congrArg pack h), diag_br _ _ hz,
      fcomponent _ q c hc ht _ hy _ hz]
  · rw [ite_eq_right h, ite_eq_right (mt (root_eq hr ((root_neg_iff _).mpr hx)).mpr h),
      fdouble _ q c hc ht _ _ hy hz hy0]

def criticalQ (Y : M k) : Prop :=
  ∀ x y : D, root x → root y → cf (-x) Y = 0 → cf (-y) Y = 0 →
    x + y ≠ 0 → cf (-(x+y)) Y = 0 → br (br (E x) Y) (br (E y) Y) = 0

lemma critOf (Y : M k) (L : M k →ₗ[k] k)
    (hl : ∀ d : D, root d → L (E d) = cf (-d) Y)
    (hx : ∀ x y : M k, br (br Y x) (br Y y) =
      L x • br Y y + L y • br Y x + L (br x y) • Y) :
    criticalQ Y := by
  intro x y h1 h2 h3 h4 h5 h6
  have h7 : L (br (E x) (E y)) = 0 := by
    rw [br_EE _ _ h1 h2, ite_eq_right (show y ≠ -x by intro he; exact h5 (by rw [he, add_neg_cancel]))]
    by_cases hxy : root (x+y)
    · rw [hl _ hxy, h6]
    · rw [E_nonroot _ hxy, map_zero]
  rw [br_comm (E x) Y, br_comm (E y) Y, hx, hl _ h1, hl _ h2, h3, h4, h7,
    zero_smul, zero_smul, zero_smul, zero_add, zero_add]

def keep (x y z r : D) : Bool := decide
  (pack r = pack (-x) ∨ norm (x+r) = 1 ∧ norm (z-(x+r)) = 1 ∧
    (norm (z-(x+r)-y) = 1 ∨ pack (z-(x+r)) = pack y))

omit [CharP k 2] in
private lemma keep_extra (c : ℤ → k) (q : D → k) (x y z r : D)
    (h : keep x y z r = false) : extra c q x y z r = 0 := by
  replace h := of_decide_eq_false h
  rw [extra, ite_eq_right (fun he => h (Or.inl he)), double]
  split_ifs with h'
  · have hn : norm (z-(x+r)-y) ≠ 1 := fun he => h (Or.inr ⟨h'.1, h'.2, Or.inl he⟩)
    have hp : pack (z-(x+r)) ≠ pack y := fun he => h (Or.inr ⟨h'.1, h'.2, Or.inr he⟩)
    rw [component, get, ite_eq_right hn, ite_eq_right hp, zero_add]
  · rfl

def pc7 (v : Fin 24 → k) (r : D) : k := v 13 * (b H₇ r : k) + v 14 * (b H₇' r : k)
def pc8 (v : Fin 24 → k) (r : D) : k := v 15 * (r 7 : k)

omit [CharP k 2] in
private lemma pc_full7 (v : Fin 24 → k) (r : D) : pair r (full7 v) = pc7 v r := by
  have hp : pair r (full7 v) = pair r (v 13 • H H₇ + v 14 • H H₇') := by
    simp only [pair_apply, full7, Prod.fst_add, fst_rootsPart, zero_add]
  rw [hp, pc7]
  simp only [map_add, map_smul, smul_eq_mul, pair_H]

lemma quadTest7 (v : Fin 24 → k)
    (hy : criticalQ (full7 v))
    (x y z : D) (hx : norm x = 1) (hr : norm y = 1) (hz : norm z = 1)
    (hne : pack x ≠ pack (-y))
    (h1 : get (fs7 v) (-x) = 0)
    (h2 : get (fs7 v) (-y) = 0)
    (h3 : get (fs7 v) (-(x+y)) = 0) :
    let c := fs7 v
    let q := pc7 v
    weighted (val7 v) (extra c q x y z) (supp7.filter (fun t => keep x y z (unpack t))) +
      q x * double c q y z x = 0 := by
  let Y := full7 v
  let c := fs7 v
  let q := pc7 v
  have hc : ∀ d, cf d Y = get c d := cf_full_get7 v
  have ht : ∀ d, pair d Y = q d := pc_full7 v
  replace hx := (norm_root _).mp hx
  replace hr := (norm_root _).mp hr
  replace hz := (norm_root _).mp hz
  have hy0 : cf (-y) Y = 0 := (hc _).trans h2
  let T := (cf z).comp ((br (br (E y) Y)).comp (br (E x)))
  have hT (Z : M k) : T Z = cf z (br (br (E x) Z) (br (E y) Y)) := by
    unfold T
    rw [LinearMap.comp_apply, LinearMap.comp_apply, br_comm (br (E y) Y)]
  have hH (s : D) : T (H s) = (b s x : k) * double c q y z x := by
    rw [hT, br_EH _ _ hx, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, fdouble _ q c hc ht _ _ hr hz hy0]
  have hH' : T (v 13 • H H₇ + v 14 • H H₇') = q x * double c q y z x := by
    simp only [map_add, map_smul, smul_eq_mul, hH, q, pc7]
    ring
  dsimp only
  rw [← weighted_filter _ _ _ (keep_extra _ _ _ _ _),
    ← root_apply _ _ good7 T _ (qa Y q c hc ht _ _ _ hx hr hz hy0 T hT), ← hH', ← map_add]
  change T Y = 0
  rw [hT, hy _ _ hx hr ((hc _).trans h1) hy0
    (fun he => hne (congrArg pack (eq_neg_of_add_eq_zero_left he))) ((hc _).trans h3), map_zero]

omit [CharP k 2] in
private lemma pc_full8 (v : Fin 24 → k) (r : D) : pair r (full8 v) = pc8 v r := by
  have hp : pair r (full8 v) = pair r (v 15 • H θ) := by
    simp only [pair_apply, full8, Prod.fst_add, fst_rootsPart, zero_add]
  rw [hp, pc8]
  rw [map_smul, smul_eq_mul, pair_H, b_symm, b_theta]

lemma quadTest8 (v : Fin 24 → k)
    (hy : criticalQ (full8 v))
    (x y z : D) (hx : norm x = 1) (hr : norm y = 1) (hz : norm z = 1)
    (hne : pack x ≠ pack (-y))
    (h1 : get (fs8 v) (-x) = 0)
    (h2 : get (fs8 v) (-y) = 0)
    (h3 : get (fs8 v) (-(x+y)) = 0) :
    let c := fs8 v
    let q := pc8 v
    weighted (val8 v) (extra c q x y z) (supp8.filter (fun t => keep x y z (unpack t))) +
      q x * double c q y z x = 0 := by
  let Y := full8 v
  let c := fs8 v
  let q := pc8 v
  have hc : ∀ d, cf d Y = get c d := cf_full_get8 v
  have ht : ∀ d, pair d Y = q d := pc_full8 v
  replace hx := (norm_root _).mp hx
  replace hr := (norm_root _).mp hr
  replace hz := (norm_root _).mp hz
  have hy0 : cf (-y) Y = 0 := (hc _).trans h2
  let T := (cf z).comp ((br (br (E y) Y)).comp (br (E x)))
  have hT (Z : M k) : T Z = cf z (br (br (E x) Z) (br (E y) Y)) := by
    unfold T
    rw [LinearMap.comp_apply, LinearMap.comp_apply, br_comm (br (E y) Y)]
  have hH (s : D) : T (H s) = (b s x : k) * double c q y z x := by
    rw [hT, br_EH _ _ hx, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, fdouble _ q c hc ht _ _ hr hz hy0]
  have hH' : T (v 15 • H θ) = q x * double c q y z x := by
    simp only [map_smul, smul_eq_mul, hH, q, pc8, b_symm θ, b_theta]
    ring
  dsimp only
  rw [← weighted_filter _ _ _ (keep_extra _ _ _ _ _),
    ← root_apply _ _ good8 T _ (qa Y q c hc ht _ _ _ hx hr hz hy0 T hT), ← hH', ← map_add]
  change T Y = 0
  rw [hT, hy _ _ hx hr ((hc _).trans h1) hy0
    (fun he => hne (congrArg pack (eq_neg_of_add_eq_zero_left he))) ((hc _).trans h3), map_zero]


end MovingContact.XCalc
end
