import Conjectures.LanglandsBridges.HighestRootCommonFibres.Model
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Roots

/-!
Transport from the EIC root space to the unrestricted coordinate functions in the
statement. We use the root-space and valuation APIs of blhqqqqq's verified
E8IntegralCartanObstruction and E7RegularLegIntegralLattices.
-/

noncomputable section
open scoped Classical
namespace HRC
open EIC (L Rt Op Space coord ip D e)
open ERL (F O Intg inc tau)

def Goal (k : Type) [Field k] (n q : ℕ) : Prop :=
  (∀ (i : Fin n) (h l : T n k), flag q h → flag q l → ∀ s : ℕ, s ≤ q →
    (same (large q i (h.take s)) (large q i (l.take s)) ↔
      equal (h.take s) (l.take s))) ∧
  (∀ (i j : Fin n) (h l : T n k), flag q h → flag q l →
    (same (large q i h) (large q j l) ↔ equal h l)) ∧
  (∀ (i : Fin n) (h : T n k), flag q h →
    ∃ w : G k, good q w ∧ ∀ s : ℕ, s ≤ q →
      same (path q i (w.take s)) (large q i (h.take s))) ∧
  (∀ w : Fin n → G k, (∀ i, good q (w i)) →
    (∀ i j, same (path q i (w i)) (path q j (w j))) →
      ∃ h : Fin n → T n k,
        (∀ i, flag q (h i)) ∧ (∀ i j, equal (h i) (h j)) ∧
        (∀ i, ∀ p ∈ w i, p.2 = true) ∧
        ∀ (i : Fin n) (s : ℕ), s ≤ q →
          same (path q i ((w i).take s)) (large q i ((h i).take s)))

namespace Raw

abbrev V (k : Type) [Field k] := (Fin 8 → F k) × (L → F k)

variable {k : Type} [Field k] {n q : ℕ}

def step (v : V k) (p : L × F k) : V k :=
  let a := p.1
  let z := p.2
  let m := EIC.charge a v.1
  ((fun i => v.1 i - z * v.2 (-a) * (a i : F k)),
   (fun b =>
     if Rt b then
       v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
         (if Rt (b - a) then
           (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
          else 0)
     else 0))

def scale (a : L) (v : V k) : V k :=
  (v.1, fun b => tau k ^ (-ip b a) * v.2 b)

def reg (v : V k) : Prop :=
  (∀ i, Intg (v.1 i)) ∧ ∀ b : L, Rt b → Intg (v.2 b)

def same (f g : V k → V k) : Prop := ∀ v, reg (f v) ↔ reg (g v)

def path (q : ℕ) (i : Fin n) (w : G k) (v : V k) : V k :=
  w.foldl (fun z p => scale (if p.2 then theta else 0)
    ((p.1.map (fun b => (b.1, inc k b.2))).foldl step z)) (scale (q • delta i) v)

def large (q : ℕ) (i : Fin n) (h : T n k) (v : V k) : V k :=
  h.foldl (fun z l => scale (beta i) ((l.map incRow).foldl step z))
    (scale (q • delta i) v)

def proj (v : V k) : Space (F k) := (v.1, fun b => v.2 b.val)
def lift (v : Space (F k)) : V k := (v.1, coord v)

theorem proj_lift (v : Space (F k)) : proj (lift v) = v := by
  refine Prod.ext rfl (funext ?_)
  intro b
  exact EIC.coord_rt v b.property

theorem coord_proj (v : V k) {a : L} (ha : Rt a) : coord (proj v) a = v.2 a :=
  EIC.coord_rt _ ha

theorem reg_iff (v : V k) : reg v ↔ HRC.reg (proj v) := by
  constructor
  · exact fun h => ⟨h.1, fun b hb => (coord_proj v hb).symm ▸ h.2 b hb⟩
  · exact fun h => ⟨h.1, fun b hb => (coord_proj v hb) ▸ h.2 b hb⟩

theorem proj_scale (a : L) (v : V k) : proj (scale a v) = HRC.scale k a (proj v) := by
  refine Prod.ext rfl (funext ?_)
  intro b
  change tau k ^ (-ip b.val a) * v.2 b.val = tau k ^ ip (-a) b.val * v.2 b.val
  rw [EIC.ip_neg_left, EIC.ip_comm a]

theorem proj_step (v : V k) (p : L × F k) (hp : Rt p.1) :
    proj (step v p) = EIC.x p.1 p.2 (proj v) := by
  obtain ⟨a,z⟩ := p
  change Rt a at hp
  change proj (step v (a,z)) = EIC.x a z (proj v)
  rw [EIC.x_apply, coord_proj v (EIC.rt_neg hp)]
  apply EIC.space_ext
  · intro i
    change v.1 i - z * v.2 (-a) * (a i : F k) =
      v.1 i + z * -(coord (proj v) (-a) * (a i : F k)) + z^2 * (v.2 (-a) * 0)
    rw [coord_proj v (EIC.rt_neg hp)]
    ring
  · intro b hb
    rw [coord_proj _ hb, EIC.coord_add, EIC.coord_add, EIC.coord_smul, EIC.coord_smul,
      EIC.coord_smul, EIC.coord_rootOp _ _ hb, EIC.coord_rv _ _ hb, coord_proj _ hb]
    have hz : (if Rt (b - a) then
          (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a) else 0) =
        z * (EIC.sign (F k) a (b - a) * coord (proj v) (b - a)) := by
      by_cases h : Rt (b - a)
      · rw [ite_eq_left h, coord_proj v h, EIC.sign]
        split <;> ring
      · rw [ite_eq_right h, EIC.coord_not _ h, mul_zero, mul_zero]
    simp only [step, ite_eq_left hb, hz, show (proj v).1 = v.1 from rfl]
    split <;> ring

theorem proj_fold {α : Type} (l : List α) (act : V k → α → V k) (op : α → Op (F k))
    (h : ∀ a ∈ l, ∀ v, proj (act v a) = op a (proj v))
    {v : V k} {w : Space (F k)} {g : Op (F k)} (hv : proj v = g w) :
    proj (l.foldl act v) = (l.foldl (fun g a => op a * g) g) w := by
  induction l generalizing v g with
  | nil => exact hv
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [h a List.mem_cons_self, hv]
    rfl

theorem proj_word (l : List (L × F k)) (hl : ∀ p ∈ l, Rt p.1) (v : V k) :
    proj (l.foldl step v) = HRC.word l (proj v) :=
  proj_fold l step (fun p => EIC.x p.1 p.2)
    (fun p hp w => proj_step w p (hl p hp)) (v := v) (w := proj v) (g := 1) rfl

theorem proj_path (q : ℕ) (i : Fin n) (w : G k)
    (hw : ∀ p ∈ w, ∀ b ∈ p.1, Rt b.1) (v : V k) :
    proj (path q i w v) = HRC.path q i w (proj v) := by
  unfold path HRC.path
  refine proj_fold w _ (fun p => HRC.scale k (if p.2 then theta else 0) *
    HRC.word (p.1.map (fun b => (b.1, inc k b.2)))) ?_ (proj_scale _ _)
  intro p hp z
  rw [proj_scale, proj_word _ _ z]
  · rfl
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact hw p hp a ha

theorem proj_large (hn : n = 2 ∨ n = 3) (q : ℕ) (i : Fin n) (h : T n k)
    (hh : ∀ l ∈ h, ∀ p ∈ l, p.1 ≠ p.2.1) (v : V k) :
    proj (large q i h v) = HRC.large q i h (proj v) := by
  unfold large HRC.large
  refine proj_fold h _ (fun l => HRC.scale k (beta i) * HRC.word (l.map incRow))
    ?_ (proj_scale _ _)
  intro l hl z
  rw [proj_scale, proj_word _ _ z]
  · rfl
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact Aroot_rt hn (hh l hl p hp)

theorem proj_path_take (i : Fin n) {w : G k} (hw : good q w) (s : ℕ) (v : V k) :
    proj (path q i (w.take s) v) = HRC.path q i (w.take s) (proj v) :=
  proj_path q i _ (fun p hp => hw.2 p (List.mem_of_mem_take hp)) v

theorem proj_large_take (hn : n = 2 ∨ n = 3) (i : Fin n) {h : T n k}
    (hh : flag q h) (s : ℕ) (v : V k) :
    proj (large q i (h.take s) v) = HRC.large q i (h.take s) (proj v) :=
  proj_large hn q i _ (fun l hl => hh.2 l (List.mem_of_mem_take hl)) v

theorem same_iff {f g : V k → V k} {u w : Op (F k)}
    (hf : ∀ v, proj (f v) = u (proj v)) (hg : ∀ v, proj (g v) = w (proj v)) :
    same f g ↔ HRC.same u w := by
  have eq (v : V k) : (reg (f v) ↔ reg (g v)) ↔
      (HRC.reg (u (proj v)) ↔ HRC.reg (w (proj v))) := by
    rw [reg_iff, reg_iff, hf, hg]
  constructor
  · intro h v
    simpa only [proj_lift] using (eq (lift v)).mp (h _)
  · intro h v
    exact (eq v).mpr (h _)

def Goal (k : Type) [Field k] (n q : ℕ) : Prop :=
  (∀ (i : Fin n) (h l : T n k), flag q h → flag q l → ∀ s : ℕ, s ≤ q →
    (same (large q i (h.take s)) (large q i (l.take s)) ↔
      equal (h.take s) (l.take s))) ∧
  (∀ (i j : Fin n) (h l : T n k), flag q h → flag q l →
    (same (large q i h) (large q j l) ↔ equal h l)) ∧
  (∀ (i : Fin n) (h : T n k), flag q h →
    ∃ w : G k, good q w ∧ ∀ s : ℕ, s ≤ q →
      same (path q i (w.take s)) (large q i (h.take s))) ∧
  (∀ w : Fin n → G k, (∀ i, good q (w i)) →
    (∀ i j, same (path q i (w i)) (path q j (w j))) →
      ∃ h : Fin n → T n k,
        (∀ i, flag q (h i)) ∧ (∀ i j, equal (h i) (h j)) ∧
        (∀ i, ∀ p ∈ w i, p.2 = true) ∧
        ∀ (i : Fin n) (s : ℕ), s ≤ q →
          same (path q i ((w i).take s)) (large q i ((h i).take s)))
theorem of_goal (k : Type) [Field k] (n q : ℕ) (hn : n = 2 ∨ n = 3)
    (sol : HRC.Goal k n q) : Goal k n q := by
  obtain ⟨hpre, hfull, hlift, hrev⟩ := sol
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h l hh hl s hs
    exact (same_iff (proj_large_take hn i hh s) (proj_large_take hn i hl s)).trans
      (hpre i h l hh hl s hs)
  · intro i j h l hh hl
    exact (same_iff (proj_large hn q i h hh.2) (proj_large hn q j l hl.2)).trans
      (hfull i j h l hh hl)
  · intro i h hh
    obtain ⟨w, hw, he⟩ := hlift i h hh
    exact ⟨w, hw, fun s hs =>
      (same_iff (proj_path_take i hw s) (proj_large_take hn i hh s)).mpr (he s hs)⟩
  · intro w hw he
    have he' := fun i j => (same_iff (proj_path q i (w i) (hw i).2)
      (proj_path q j (w j) (hw j).2)).mp (he i j)
    obtain ⟨h, hh, heq, ht, hp⟩ := hrev w hw he'
    exact ⟨h, hh, heq, ht, fun i s hs =>
      (same_iff (proj_path_take i (hw i) s) (proj_large_take hn i (hh i) s)).mpr (hp i s hs)⟩

theorem two_ne_zero (h : CharZero k ∨ CharP k 3) : NeZero (2 : F k) := by
  have h2 : (2 : k) ≠ 0 := by
    rcases h with h|h
    · exact OfNat.ofNat_ne_zero _
    · exact_mod_cast (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)
  let f : k →+* F k := (inc k).comp PowerSeries.C
  exact ⟨by simpa only [map_ofNat] using (map_ne_zero_iff f f.injective).mpr h2⟩

end Raw
end HRC
