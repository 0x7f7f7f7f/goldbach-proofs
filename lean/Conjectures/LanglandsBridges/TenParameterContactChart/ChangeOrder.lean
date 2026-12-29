import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeWeight
import Conjectures.LanglandsBridges.TenParameterContactChart.RootSwap

noncomputable section
open scoped Classical
open MvPolynomial
open EIC (ip Rt x Op)
namespace TC.Change

theorem theta_rt : Rt θ := by decide +kernel

private theorem theta_ip (a : L) : ip θ a = a 7 := by
  simp [ip, EIC.D, θ, Fin.sum_univ_succ]
  ring

private theorem theta_of {a : L} (ha : Rt a) (h : 1 < a 7) : a = θ := by
  by_contra hn
  have hm : a ≠ -θ := by
    intro he
    rw [he] at h
    change 1 < -(2 : ℤ) at h
    omega
  have hh := (EIC.ip_bound theta_rt ha hn hm).2
  rw [theta_ip] at hh
  omega

private theorem no_opp {a b : L} (ha : 0 < a 7) (hb : 0 < b 7) : b ≠ -a := by
  intro he
  rw [he, Pi.neg_apply] at hb
  omega

variable {R : Type} [CommRing R] {half : A R}

private theorem theta_central (h2 : half * 2 = 1) {a : L} (ha : Rt a) (hp : 0 < a 7)
    (z u : A R) : x a z * x θ u = x θ u * x a z := by
  have ht : θ 7 = 2 := rfl
  have hn : ¬ Rt (a + θ) := by
    intro h
    have he := theta_of h (by rw [Pi.add_apply, ht]; omega)
    have he' := congrFun he 7
    rw [Pi.add_apply, ht] at he'
    omega
  rw [root_swap h2 _ _ ha theta_rt (no_opp hp (by omega)), ite_eq_right hn]

-- A central parameter must be independent of the coordinate it translates.
def Correction (wt : I → ℕ) (t : Fin 57) (p : A R) : Prop :=
  Hom wt p 0 (wt (.inr t)) ∧ ∀ y : I → A R,
    (∀ i, i ≠ .inr t → y i = X i) → bind₁ y p = p

variable {γ : Fin 57 → L} {wt : I → ℕ} {t : Fin 57}

private theorem corr_zero (wt : I → ℕ) (t : Fin 57) : Correction wt t (0 : A R) :=
  ⟨Hom.zero _ _ _, fun _ _ => map_zero _⟩

private theorem corr_pair (hγ : ∀ i, pos (γ i) ∧ 0 < γ i 7)
    (hw : ∀ i, wt (.inr i) = ht (γ i)) (htop : γ t = θ)
    (i j : Fin 57) (he : γ i + γ j = θ) :
    Correction wt t (v (R := R) j * (v i * EIC.sign (A R) (γ i) (γ j))) := by
  constructor
  · have hw' : wt (.inr j) + wt (.inr i) = wt (.inr t) := by
      rw [hw, hw, hw]
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_add, ht_cast (hγ j).1, ht_cast (hγ i).1, ht_cast (hγ t).1, add_comm,
        ← EIC.ht_add, he, htop]
    have hs : Hom wt (EIC.sign (A R) (γ i) (γ j)) 0 0 := by
      unfold EIC.sign
      split
      · exact Hom.one _ _
      · exact (Hom.one _ _).neg
    rw [← hw']
    have hu := (Hom.X wt (.inr j)).mul ((Hom.X wt (.inr i)).mul hs)
    simpa only [Nat.add_zero, v] using hu
  · intro y hy
    have hi := (hγ i).2
    have hj := (hγ j).2
    have h := congrFun he 7
    rw [Pi.add_apply] at h
    have hit : Sum.inr i ≠ (.inr t : I) := by
      intro e
      rw [Sum.inr.inj e, htop] at h
      omega
    have hjt : Sum.inr j ≠ (.inr t : I) := by
      intro e
      rw [Sum.inr.inj e, htop] at h
      omega
    rw [map_mul, map_mul, v, v, bind₁_X_right, bind₁_X_right, hy _ hit, hy _ hjt]
    simp only [EIC.sign, apply_ite (bind₁ y), map_one, map_neg]

private theorem swap_pair (h2 : half * 2 = 1)
    (hγ : ∀ i, pos (γ i) ∧ 0 < γ i 7)
    (hw : ∀ i, wt (.inr i) = ht (γ i)) (htop : γ t = θ) (i j : Fin 57) :
    ∃ c : A R, Correction wt t c ∧
      x (γ i) (v i) * x (γ j) (v j) = x θ c * (x (γ j) (v j) * x (γ i) (v i)) := by
  rw [root_swap h2 _ _ (hγ i).1.1 (hγ j).1.1 (no_opp (hγ i).2 (hγ j).2)]
  split
  · rename_i h
    have he := theta_of h (by
      have hi := (hγ i).2
      have hj := (hγ j).2
      rw [Pi.add_apply]
      omega)
    refine ⟨_, corr_pair hγ hw htop i j he, ?_⟩
    rw [he, theta_central h2 (hγ j).1.1 (hγ j).2, mul_assoc]
  · exact ⟨0, corr_zero _ _, by rw [EIC.x_zero, one_mul]⟩

def actions {S : Type} [CommRing S] (γ : Fin 57 → L) (z : Fin 57 → S)
    (l : List (Fin 57)) : Op S := (l.map fun i => x (γ i) (z i)).prod

theorem actions_cons {S : Type} [CommRing S] (γ : Fin 57 → L) (z : Fin 57 → S)
    (i : Fin 57) (l : List (Fin 57)) :
    actions γ z (i :: l) = x (γ i) (z i) * actions γ z l := by
  rw [actions, List.map_cons, List.prod_cons]
  rfl

theorem reorder (h2 : half * 2 = 1) (hγ : ∀ i, pos (γ i) ∧ 0 < γ i 7)
    (hw : ∀ i, wt (.inr i) = ht (γ i)) (htop : γ t = θ)
    {l l' : List (Fin 57)} (hp : l.Perm l') :
    ∃ c : A R, Correction wt t c ∧ actions γ v l = x θ c * actions γ v l' := by
  induction hp with
  | nil => exact ⟨0, corr_zero _ _, by rw [EIC.x_zero, one_mul]⟩
  | cons i h ih =>
    obtain ⟨c, hc, he⟩ := ih
    refine ⟨c, hc, ?_⟩
    rw [actions_cons, actions_cons, he, ← mul_assoc, theta_central h2 (hγ i).1.1 (hγ i).2,
      mul_assoc]
  | swap i j l =>
    obtain ⟨c, hc, he⟩ := swap_pair h2 hγ hw htop j i
    refine ⟨c, hc, ?_⟩
    simp only [actions_cons]
    rw [← mul_assoc, he, mul_assoc, mul_assoc]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hc, he⟩ := ih₁
    obtain ⟨d, hd, hf⟩ := ih₂
    refine ⟨c + d, ⟨hc.1.add hd.1, ?_⟩, ?_⟩
    · intro y hy
      rw [map_add, hc.2 y hy, hd.2 y hy]
    · rw [he, hf, ← mul_assoc, EIC.x_add θ theta_rt]


def shift (t : Fin 57) (c : A R) (i : I) : A R :=
  if i = .inr t then c + X i else X i

theorem shift_eq (c : A R) {i : I} (h : i ≠ .inr t) : shift t c i = X i := ite_eq_right h

theorem actions_shift (h2 : half * 2 = 1) (hγ : ∀ i, pos (γ i) ∧ 0 < γ i 7)
    (htop : γ t = θ) (c : A R) {l : List (Fin 57)} (hn : l.Nodup) (hm : t ∈ l) :
    actions γ (fun j => shift t c (.inr j)) l = x θ c * actions γ v l := by
  induction l with
  | nil => simp at hm
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    rw [actions_cons, actions_cons]
    by_cases he : i = t
    · subst i
      have hs : actions γ (fun j => shift t c (.inr j)) l = actions γ v l := by
        unfold actions
        congr 1
        apply List.map_congr_left
        intro j hj
        exact congrArg (x (γ j)) (shift_eq c (i := .inr j) (t := t) (fun h => hi (Sum.inr.inj h ▸ hj)))
      rw [hs, htop, shift, ite_eq_left rfl, ← mul_assoc, EIC.x_add θ theta_rt]
      rfl
    · have hl' := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
      rw [shift_eq c (fun h => he (Sum.inr.inj h)), ih hl hl', ← mul_assoc,
        theta_central h2 (hγ i).1.1 (hγ i).2, mul_assoc]
      rfl

end TC.Change
