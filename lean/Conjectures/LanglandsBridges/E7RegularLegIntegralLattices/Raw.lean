import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.ReachWords
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.RadAction

noncomputable section
open scoped Classical
namespace ERL
namespace Raw

abbrev V (K : Type) := (I → K) × (L → K)

variable {K : Type} [Field K] {k : Type} [Field k] {S : Finset L}

def E (K : Type) [Field K] (a : L) : V K :=
  (0, fun b => if b = a then 1 else 0)

def ad (a : L) (v : V K) : V K :=
  ((fun i => -(a i : K) * v.2 (-a)), fun b =>
    (if b = a then -charge a v.1 else 0) +
    (if Rt b ∧ Rt (b - a) then sign K a (b - a) * v.2 (b - a) else 0))

def step (v : V K) (p : L × K) : V K :=
  v + p.2 • ad p.1 v + (p.2 ^ 2 * v.2 (-p.1)) • E K p.1

def act (w : List (L × K)) (v : V K) : V K := w.foldl step v

def reg (v : V (F k)) : Prop :=
  (∀ i, Intg (v.1 i)) ∧ ∀ b, Rt b → Intg (v.2 b)

def same (f g : V (F k) → V (F k)) : Prop := ∀ v, reg (f v) ↔ reg (g v)

def psi (c : O k) : V (F k) :=
  (∑ i : Fin 6, E (F k) (-e i.castSucc)) + inc k c • E (F k) beta

def fieldAt (S : Finset L) (c : O k) (l : L → O k) : V (F k) :=
  psi c + ∑ b ∈ S, inc k (l b) • E (F k) b

def move (S : Finset L) (n : L → K) : V K → V K := act (steps S n)

def central (S : Finset L) (c : O k) (n : L → F k) : Prop :=
  (∀ b, b ∉ S → n b = 0) ∧ move S n (psi c) = psi c

def normal (S : Finset L) (d : ℕ) (n : L → F k) (v : V (F k)) : V (F k) :=
  let z := move S n v
  (z.1, fun b => tau k ^ (-ip b (mu d)) * z.2 b)

def test (S : Finset L) (c : O k) (l : L → O k) : Prop :=
  (∀ w : List (L × F k), valid w → reg (act w (fieldAt S c l)) →
    ∃ (d : ℕ) (n : L → F k), central S c n ∧ same (act w) (normal S d n)) ∧
  (∀ (d : ℕ) (n : L → F k), central S c n →
    reg (normal S d n (fieldAt S c l)) ∧ ∃ w, valid w ∧ same (act w) (normal S d n)) ∧
  (∀ (d f : ℕ) (n z : L → F k), central S c n → central S c z →
    (same (normal S d n) (normal S f z) ↔
      d = f ∧ ∀ b ∈ S, Level (ip b (mu d)) (n b - z b)))

def res : V K →ₗ[K] Space K where
  toFun v := (v.1, fun b => v.2 b.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem res_surj : Function.Surjective (res (K := K)) := by
  intro v
  refine ⟨(v.1, coord v), Prod.ext rfl (funext ?_)⟩
  intro b
  exact coord_rt v b.property

private theorem coord_res (v : V K) {a : L} (ha : Rt a) : coord (res v) a = v.2 a :=
  coord_rt _ ha

private theorem res_E (a : L) : res (E K a) = rv K a := rfl

private theorem res_ad {a : L} (ha : Rt a) (v : V K) :
    res (ad a v) = rootOp K a (res v) := by
  refine Prod.ext (funext ?_) (funext ?_)
  · intro i
    change -(a i : K) * v.2 (-a) = -(coord (res v) (-a) * (a i : K))
    rw [coord_res _ (rt_neg ha), neg_mul, mul_comm]
  · rintro ⟨b, hb⟩
    change (if b = a then -charge a v.1 else 0) +
        (if Rt b ∧ Rt (b - a) then sign K a (b - a) * v.2 (b - a) else 0) =
      (if b = a then -charge a v.1 else 0) + sign K a (b - a) * coord (res v) (b - a)
    by_cases hc : Rt (b - a)
    · rw [ite_eq_left (And.intro hb hc), coord_res _ hc]
    · rw [ite_eq_right (fun h : Rt b ∧ Rt (b - a) => hc h.2), coord_not _ hc, mul_zero]

private theorem res_step (p : L × K) (hp : Rt p.1) (v : V K) :
    res (step v p) = x p.1 p.2 (res v) := by
  rw [step, map_add, map_add, map_smul, map_smul, res_ad hp, res_E, x_apply,
    coord_res _ (rt_neg hp), smul_smul]

private theorem step_nonroot (p : L × K) (hp : Rt p.1) (v : V K) (b : L) (hb : ¬ Rt b) :
    (step v p).2 b = v.2 b := by
  have hn : b ≠ p.1 := fun h => hb (h.symm ▸ hp)
  simp [step, ad, E, hn, hb]

private theorem act_spec {w : List (L × K)} (hw : valid w) (v : V K) :
    res (act w v) = action w (res v) ∧ ∀ b, ¬ Rt b → (act w v).2 b = v.2 b := by
  induction w generalizing v with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons p w ih =>
    have hp := hw p (by simp)
    have ht : valid w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    obtain ⟨hr, hn⟩ := ih ht (step v p)
    have h : action (p :: w) = action w * x p.1 p.2 := by simp [action]
    refine ⟨?_, fun b hb => (hn b hb).trans (step_nonroot p hp v b hb)⟩
    rw [h, mul_apply_eq_comp, ← res_step p hp]
    exact hr

private theorem res_act {w : List (L × K)} (hw : valid w) (v : V K) :
    res (act w v) = action w (res v) := (act_spec hw v).1

private theorem valid_steps (hS : table S) (n : L → K) : valid (steps S n) := by
  intro p hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  exact ((hS b).mp (Finset.mem_toList.mp hb)).1

private theorem res_psi (c : O k) : res (psi c) = ERL.psi c := by
  simp only [psi, ERL.psi, f, map_add, map_smul, map_sum, res_E]

private theorem res_fieldAt (S : Finset L) (c : O k) (l : L → O k) :
    res (fieldAt S c l) = ERL.fieldAt S c l := by
  simp only [fieldAt, ERL.fieldAt, rad, map_add, map_smul, map_sum, res_psi, res_E,
    Function.comp_apply]

private theorem reg_iff (v : V (F k)) : reg v ↔ Integral (res v) := by
  constructor
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    rw [coord_res _ hb]
    exact h.2 b hb
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    rw [← coord_res v hb]
    exact h.2 b hb

private theorem same_iff {f g : V (F k) → V (F k)} {u v : Op (F k)}
    (hf : ∀ t, res (f t) = u (res t)) (hg : ∀ t, res (g t) = v (res t)) :
    same f g ↔ Same u v := by
  simp only [same, reg_iff, hf, hg]
  constructor
  · intro h t
    obtain ⟨w, rfl⟩ := res_surj t
    exact h w
  · exact fun h t => h (res t)

variable [CharP k 3]

private theorem res_move (hS : table S) (n : L → F k) (v : V (F k)) :
    res (move S n v) = radOp (rad S n) (res v) := by
  rw [move, res_act (valid_steps hS n), radOp_prod hS n]

private theorem central_iff (hS : table S) (c : O k) (n : L → F k) :
    central S c n ↔ ERL.central S c n := by
  have he : res (move S n (psi c)) = radOp (rad S n) (ERL.psi c) := by
    rw [res_move hS, res_psi]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · rw [← he, h, res_psi]
  · have hr : res (move S n (psi c)) = res (psi c) := by rw [he, h, res_psi]
    have hfst := congrArg Prod.fst hr
    refine Prod.ext hfst (funext ?_)
    intro b
    by_cases hb : Rt b
    · exact congrArg (fun v : Space (F k) => v.2 ⟨b,hb⟩) hr
    · exact (act_spec (valid_steps hS n) (psi c)).2 b hb

private theorem res_normal (hS : table S) (d : ℕ) (n : L → F k) (v : V (F k)) :
    res (normal S d n v) = ERL.normal S d n (res v) := by
  rw [ERL.normal, mul_apply_eq_comp, ← res_move hS]
  refine Prod.ext rfl (funext ?_)
  intro b
  change tau k ^ (-ip b.val (mu d)) * (move S n v).2 b.val =
    tau k ^ ip (-mu d) b.val * (move S n v).2 b.val
  rw [ip_neg_left, ip_comm]

end Raw

theorem from_normalTest {k : Type} [Field k] [CharP k 3] (S : Finset L) (c : O k)
    (l : L → O k) (hS : table S) (ht : normalTest S c l) : Raw.test S c l := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw h
    rw [Raw.reg_iff, Raw.res_act hw, Raw.res_fieldAt] at h
    obtain ⟨d, n, hn, he⟩ := ht.1 _ (action_mem hw) h
    exact ⟨d, n, (Raw.central_iff hS c n).mpr hn,
      (Raw.same_iff (Raw.res_act hw) (Raw.res_normal hS d n)).mpr he⟩
  · intro d n hn
    obtain ⟨h, hg⟩ := ht.2.1 d n ((Raw.central_iff hS c n).mp hn)
    obtain ⟨w, hw, he⟩ := action_exists hg
    refine ⟨?_, w, hw, ?_⟩
    · rwa [Raw.reg_iff, Raw.res_normal hS, Raw.res_fieldAt]
    · rw [Raw.same_iff (Raw.res_act hw) (Raw.res_normal hS d n), he]
      exact fun _ => Iff.rfl
  · intro d f n z hn hz
    rw [Raw.same_iff (Raw.res_normal hS d n) (Raw.res_normal hS f z),
      ht.2.2 d f n z ((Raw.central_iff hS c n).mp hn) ((Raw.central_iff hS c z).mp hz)]
    simp only [ip_comm (mu d)]

end ERL
