import Mathlib
import Conjectures.LanglandsBridges.IsolatedE8IntegralOrbit.Proof
import Conjectures.LanglandsBridges.IsolatedE8IntegralOrbit.Matrices

section
namespace LiuA45.Orbit
variable {k : Type} [CommRing k] {d : ℤ} {v w : Space k}
set_option maxHeartbeats 1800000 in
theorem Above.exp (h : Above 2 w) (g : Above d v) : Above d (expAct w v) :=
  (g.add ((h.br g).weaken (by omega))).sub ((h.br (h.br g)).weaken (by omega))
end LiuA45.Orbit
end

/- BCH -/
section
namespace LiuA45.Orbit
variable {k : Type} [CommRing k] {x y b v : Space k}
set_option maxHeartbeats 1800000 in
theorem cent_exp (hx : Above 2 x) (hb : Above 4 b) (hv : Above (-1) v) :
    expAct (x+b) v = expAct x v + bracket b v := by
  rw [expAct,expAct,br_add_l,br_add_l,br_add_r,br_add_r,
      (hx.br (hb.br hv)).zero (by decide),(hb.br (hx.br hv)).zero (by decide),
      (hb.br (hb.br hv)).zero (by decide)]
  abel
set_option maxHeartbeats 1800000 in
theorem bch (h3 : (3:k)=0) (hx : Above 2 x) (hy : Above 2 y) (hv : Above (-1) v) :
    expAct y (expAct x v) = expAct (x+y) v + bracket (bracket x y) v := by
  have hyx : bracket y (expAct x v) = bracket y v + bracket y (bracket x v) := by
    rw [expAct,br_sub_r,br_add_r,(hy.br (hx.br (hx.br hv))).zero (by decide),sub_zero]
  have he := derivation x y v hx.supp hy.supp hv.supp
  have ht := three_zero h3 (bracket y (bracket x v))
  rw [expAct,hyx,br_add_r,(hy.br (hy.br (hx.br hv))).zero (by decide)]
  simp only [expAct,br_add_l,br_add_r,he]
  calc
    _ = expAct (x+y) v + bracket (bracket x y) v +
        (bracket y (bracket x v)+bracket y (bracket x v)+bracket y (bracket x v)) := by
          simp only [expAct,br_add_l,br_add_r,he]; abel
    _ = _ := by rw [ht,add_zero]; simp only [expAct,br_add_l,br_add_r,he]
set_option maxHeartbeats 1800000 in
theorem cent_fixed (hx : Above 2 x) (hb : Above 4 b) (hv : Above (-1) v) :
    bracket b (expAct x v) = bracket b v := by
  rw [expAct,br_sub_r,br_add_r,(hb.br (hx.br hv)).zero (by decide),
      (hb.br (hx.br (hx.br hv))).zero (by decide),add_zero,sub_zero]
set_option maxHeartbeats 1800000 in
def total : List (Space k) → Space k
  | [] => 0
  | x::l => x + total l
set_option maxHeartbeats 1800000 in
def corr : List (Space k) → Space k
  | [] => 0
  | x::l => bracket x (total l) + corr l
set_option maxHeartbeats 1800000 in
def high (l : List (Space k)) := ∀ x ∈ l, Above 2 x
set_option maxHeartbeats 1800000 in
theorem total_high (l : List (Space k)) (h : high l) : Above 2 (total l) ∧ Above 4 (corr l) := by
  induction l with
  | nil => exact ⟨above_zero _,above_zero _⟩
  | cons x l ih =>
    obtain ⟨ht,hc⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    exact ⟨hx.add ht,(hx.br ht).add hc⟩
set_option maxHeartbeats 1800000 in
theorem fold_bch (h3 : (3:k)=0) (l : List (Space k)) (h : high l) (hv : Above (-1) v) :
    l.foldl (fun u a => expAct a u) v = expAct (total l) v + bracket (corr l) v := by
  induction l generalizing v with
  | nil => simp [total,corr,expAct,br_zero_l]
  | cons x l ih =>
    have hl : high l := fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨ht,hc⟩ := total_high l hl
    have hx := h x (by simp)
    rw [List.foldl_cons,ih hl (hx.exp hv),bch h3 hx ht hv,cent_fixed hx hc hv,total,corr,br_add_l,add_assoc]
end LiuA45.Orbit
end

/- OrbitLift -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
noncomputable def mono (n : ℕ) (x : Space k) : Point k :=
  (X:PowerSeries k)^n • transfer C x
set_option maxHeartbeats 1600000 in
theorem mono_add (n : ℕ) (x y : Space k) : mono n (x+y) = mono n x + mono n y := by
  apply Prod.ext <;> funext i <;> simp [mono,transfer,mul_add]
set_option maxHeartbeats 1600000 in
theorem mono_sub (n : ℕ) (x y : Space k) : mono n (x-y) = mono n x - mono n y := by
  apply Prod.ext <;> funext i <;> simp [mono,transfer,mul_sub]
set_option maxHeartbeats 1600000 in
theorem mono_zero (n : ℕ) : mono n (0:Space k) = 0 := by
  apply Prod.ext <;> funext i <;> simp [mono,transfer]
set_option maxHeartbeats 1600000 in
theorem mono_br (n m : ℕ) (x y : Space k) :
    bracket (mono n x) (mono m y) = mono (n+m) (bracket x y) := by
  rw [mono,mono,br_smul_l,br_smul_r,smul_smul,mono,transfer_br,← pow_add]
set_option maxHeartbeats 1600000 in
theorem mono_root (n : ℕ) (z : k) (a : R) :
    mono n (z • rootVec k a) = (C z * X^n) • rootVec (PowerSeries k) a := by
  apply Prod.ext
  · funext i; simp [mono,transfer,rootVec]
  funext b
  by_cases h : b = a <;> simp [mono,transfer,rootVec,h,mul_comm]
set_option maxHeartbeats 1600000 in
theorem mono_above {x : Space k} {d : ℤ} (n : ℕ) (h : Above d x) : Above d (mono n x) := by
  apply Above.smul
  refine ⟨transfer_supp C _ h.supp,?_,?_⟩
  · intro hd; funext i; simp [transfer,h.lo.1 hd]
  intro a ha ht
  simp [transfer,h.lo.2 a ha ht]
set_option maxHeartbeats 1600000 in
theorem jets_mono (i n : ℕ) (x : Space k) :
    jets (mono n x) i = if i=n then x else 0 := by
  by_cases h : i = n
  · subst i; apply Prod.ext <;> funext b <;> simp [mono,jets,transfer,mul_comm]
  apply Prod.ext <;> funext b <;> simp [mono,jets,transfer,h,Ne.symm h,mul_comm,coeff_X_pow]
set_option maxHeartbeats 1600000 in
theorem mono_total (n : ℕ) (l : List (Space k)) :
    total (l.map (mono n)) = mono n (total l) ∧ corr (l.map (mono n)) = mono (n+n) (corr l) := by
  induction l with
  | nil => simp [total,corr,mono_zero]
  | cons x l ih => simp only [List.map_cons,total,corr,ih.1,ih.2,mono_br,mono_add,and_self]
end LiuA45.Orbit
end

/- Fields -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 300000 in
noncomputable def pieces (z : Idx S → k) (j : Fin 3) :=
  S.attach.toList.map fun a => z (j,a) • rootVec k a.val
set_option maxHeartbeats 300000 in
noncomputable def field (z : Idx S → k) (j : Fin 3) := total (pieces z j)
set_option maxHeartbeats 300000 in
noncomputable def adjustY (z : Idx S → k) := field z 1 + corr (pieces z 0)
set_option maxHeartbeats 300000 in
theorem pieces_high (hs : highSet S) (z : Idx S → k) (j : Fin 3) :
    high (pieces z j) := by
  intro x hx
  unfold pieces at hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ha,he⟩ := (hs _).mp a.property
  exact (above_root _ ha (by omega)).smul _
set_option maxHeartbeats 300000 in
theorem field_high (hs : highSet S) (z : Idx S → k) (j : Fin 3) : Above 2 (field z j) :=
  (total_high _ (pieces_high hs z j)).1
set_option maxHeartbeats 300000 in
theorem field_at (z : Idx S → k) (j : Fin 3) (a : ↥S) :
    (field z j).2 a.val = z (j,a) := by
  have e (l : List ↥S) :
      (total (l.map fun b => z (j,b) • rootVec k b.val)).2 a.val =
        (l.map fun b => (z (j,b) • rootVec k b.val).2 a.val).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons,total,Prod.snd_add,Pi.add_apply,ih,List.sum_cons]
  rw [field,pieces,e,sum_one _ _ S.attach.nodup_toList a (by simp)]
  · simp [rootVec]
  intro b hb
  have hn : a.val ≠ b.val := fun h => hb (Subtype.ext h.symm)
  simp [rootVec,hn]
set_option maxHeartbeats 300000 in
theorem field_above (hs : highSet S) (z : Idx S → k) (hz : active z) (j : Fin 3) :
    Above ((j.val:ℤ)+2) (field z j) := by
  have h := field_high hs z j
  refine ⟨h.supp,fun _ => h.lo.1 (by decide),?_⟩
  intro a ha hi
  by_cases he : a 2 < 2
  · exact h.lo.2 a ha he
  let b : ↥S := ⟨a,(hs a).mpr ⟨ha,by omega⟩⟩
  exact (field_at z j b).trans (hz j b (by change a 2 ≤ _; omega))
set_option maxHeartbeats 300000 in
theorem corr_zero (l : List (Space k)) (h : ∀ x ∈ l, Above 3 x) : Above 3 (total l) ∧ corr l = 0 := by
  induction l with
  | nil => exact ⟨above_zero _,rfl⟩
  | cons x l ih =>
    obtain ⟨ht,hc⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    exact ⟨hx.add ht,by rw [corr,(hx.br ht).zero (by decide),hc,add_zero]⟩
set_option maxHeartbeats 300000 in
theorem field_corr (hs : highSet S) (z : Idx S → k) (hz : active z) (j : Fin 3) (hj : 0 < j.val) :
    corr (pieces z j) = 0 := by
  refine (corr_zero (pieces z j) ?_).2
  intro x hx
  unfold pieces at hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ha,he⟩ := (hs _).mp a.property
  by_cases h : a.val 2 ≤ (j.val:ℤ)+1
  · rw [hz j a h,zero_smul]; exact above_zero _
  exact (above_root _ ha (by omega)).smul _
end LiuA45.Orbit
end

/- Formula -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1600000 in
theorem level_on (hs : highSet S) (h3 : (3:PowerSeries k)=0) (z : Idx S → k) (j : Fin 3)
    (v : Point k) (hv : Above (-1) v) :
    (level z j).foldl step v =
    expAct (mono (j.val+1) (field z j)) v +
      bracket (mono (j.val+1+(j.val+1)) (corr (pieces z j))) v := by
  have e (l : List ↥S) (u : Point k) (hu : Supported u) :
      (l.map fun a => (a.val,C (z (j,a)) * X ^ (j.val + 1))).foldl step u =
      ((l.map fun a => z (j,a) • rootVec k a.val).map (mono (j.val+1))).foldl
        (fun y x => expAct x y) u := by
    induction l generalizing u with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.foldl_cons]
      rw [ih _ (supported_step _ _),step_as_exp h3 _ ((hs _).mp a.property).1 _ _ hu,mono_root]
  have h : high ((pieces z j).map (mono (j.val+1))) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact mono_above _ (pieces_high hs z j a ha)
  rw [level,e _ v hv.supp]
  change ((pieces z j).map (mono (j.val+1))).foldl (fun y x => expAct x y) v = _
  rw [fold_bch h3 _ h hv,(mono_total _ _).1,(mono_total _ _).2,field]
set_option maxHeartbeats 1600000 in
theorem upper_on (hs : highSet S) (h3 : (3:PowerSeries k)=0) (z : Idx S → k) (hz : active z)
    (j : Fin 3) (hj : 0 < j.val) (v : Point k) (hv : Above (-1) v) :
    (level z j).foldl step v = v + bracket (mono (j.val+1) (field z j)) v := by
  have h := mono_above (j.val+1) (field_above hs z hz j)
  rw [level_on hs h3 z j v hv,field_corr hs z hz j hj,mono_zero,br_zero_l,add_zero,
    expAct,(h.br (h.br hv)).zero (by omega),sub_zero]
end LiuA45.Orbit
end

/- Combine -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [CommRing k] {x y b d v : Space k}
set_option maxHeartbeats 1600000 in
def expanded (x y d v : Space k) :=
  expAct x v + bracket y v + bracket y (bracket x v) + bracket d v
variable {K : Type} [Field K]
set_option maxHeartbeats 1600000 in
theorem combine {x y b d v : Point K} (hx : Above 2 x) (hy : Above 3 y) (hb : Above 4 b) (hd : Above 4 d)
    (hv : Above (-1) v) :
    let u := expAct x v + bracket b v
    let w := u + bracket y u
    w + bracket d w = expanded x (y+b) d v := by
  have h1 := (hy.br (hb.br hv)).zero (by decide)
  have h2 := (hy.br (hx.br (hx.br hv))).zero (by decide)
  have h3 := (hb.br (hx.br hv)).zero (by decide)
  have h4 := (hd.br (hb.br hv)).zero (by decide)
  have hu : Above (-1) (expAct x v + bracket b v) :=
    (hx.exp hv).add ((hb.br hv).weaken (by decide))
  have h5 := (hd.br (hy.br hu)).zero (by decide)
  dsimp only
  rw [br_add_r d _ _,h5,br_add_r d _ _,h4,cent_fixed hx hd hv,br_add_r y _ _,h1,
    expanded,br_add_l,br_add_l,h3]
  rw [expAct,br_sub_r,br_add_r,h2]
  abel
end LiuA45.Orbit
end

/- WordOn -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1400000 in
theorem word_on (hs : highSet S) (h3 : (3:PowerSeries k)=0) (z : Idx S → k) (hz : active z)
    (v : Point k) (hv : Above (-1) v) :
    (word z).foldl step v = expanded (mono 1 (field z 0)) (mono 2 (adjustY z)) (mono 3 (field z 2)) v := by
  have hx : Above 2 (mono 1 (field z 0)) := mono_above _ (field_high hs z _)
  have hy : Above 3 (mono 2 (field z 1)) := mono_above _ (field_above hs z hz 1)
  have hd : Above 4 (mono 3 (field z 2)) := mono_above _ (field_above hs z hz 2)
  have hb : Above 4 (mono 2 (corr (pieces z 0))) := mono_above _ (total_high _ (pieces_high hs z 0)).2
  have hu : Above (-1) (expAct (mono 1 (field z 0)) v + bracket (mono 2 (corr (pieces z 0))) v) :=
    (hx.exp hv).add ((hb.br hv).weaken (by decide))
  have hw := hu.add ((hy.br hu).weaken (by decide))
  rw [word,show List.finRange 3 = [0,1,2] by decide]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.foldl_append]
  rw [level_on hs h3 z 0 _ hv,show (0:Fin 3).val+1=1 by rfl,show 1+1=(2:ℕ) by rfl,upper_on hs h3 z hz 1 (by decide) _ hu,show (1:Fin 3).val+1=2 by rfl,
    upper_on hs h3 z hz 2 (by decide) _ hw,show (2:Fin 3).val+1=3 by rfl,adjustY,mono_add]
  have H := combine hx hy hb hd hv
  dsimp only at H
  refine Eq.trans ?_ H
  congr 1
end LiuA45.Orbit
end

/- Coeffs -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000 in
theorem mono_action (n m : ℕ) (x : Space k) (v : Point k) :
    jets (bracket (mono m x) v) n =
      if m ≤ n then bracket x (jets v (n-m)) else 0 := by
  rw [jets_br]
  by_cases h : m ≤ n
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem (m,n-m) (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega)]
    · simp [jets_mono]
    intro p hp hp'
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have he : p.1 ≠ m := by
      intro h0; apply hp'; exact Prod.ext h0 (by simp; omega)
    simp [jets_mono,he,br_zero_l]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro p hp
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have he : p.1 ≠ m := by omega
  simp [jets_mono,he,br_zero_l]
set_option maxHeartbeats 1200000 in
def xi (k : Type) [Field k] : Space k := (0,datum (0:k))
set_option maxHeartbeats 1200000 in
def thetaTerm (s : k) := s • rootVec k θ
set_option maxHeartbeats 1200000 in
theorem datum_above (c : PowerSeries k) : Above (-1) (0,datum c) := by
  refine ⟨datum_support _,fun h => by omega,?_⟩
  intro b _ hb
  change datum c b = 0
  unfold datum
  split
  next h =>
    obtain ⟨i,rfl⟩ := h
    simp only [Pi.neg_apply,e] at hb
    split at hb <;> omega
  next =>
    split
    next he =>
      subst b
      have h : θ 2 = 2 := by decide
      omega
    next => rfl
set_option maxHeartbeats 1200000 in
theorem jets_datum (c : PowerSeries k) (n : ℕ) (hn : 0 < n) :
    jets (0,datum c) n = thetaTerm (coeff n c) := by
  apply Prod.ext
  · funext i; simp [jets,thetaTerm,rootVec]
  funext b
  by_cases h : b = θ
  · subst b
    have h' : ¬ ∃ i : Fin 8, θ = -(e i) := by decide
    simp [jets,thetaTerm,rootVec,datum,h']
  by_cases h' : ∃ i : Fin 8, b = -(e i)
  · simp [jets,thetaTerm,rootVec,datum,h,h',coeff_one,hn.ne',Ne.symm hn.ne']
  simp [jets,thetaTerm,rootVec,datum,h,h']
end LiuA45.Orbit
end

/- ThreeJets -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000 in
def Z (s : k) (x : Space k) := thetaTerm s + bracket x (xi k)
set_option maxHeartbeats 1200000 in
def W2 (s c2 : k) (x y : Space k) :=
  thetaTerm c2 + bracket x (thetaTerm s) - bracket x (bracket x (xi k)) + bracket y (xi k)
set_option maxHeartbeats 1200000 in
def P3 (s c2 c3 : k) (x : Space k) :=
  thetaTerm c3 + bracket x (thetaTerm c2) - bracket x (bracket x (thetaTerm s))
set_option maxHeartbeats 1200000 in
def W3 (s c2 c3 : k) (x y d : Space k) :=
  P3 s c2 c3 x + bracket y (Z s x) + bracket d (xi k)
set_option maxHeartbeats 1200000 in
theorem expanded_jets (c : PowerSeries k) (hc : c.order = 1) (x y d : Space k) :
    let u := expanded (mono 1 x) (mono 2 y) (mono 3 d) (0,datum c)
    jets u 0 = xi k ∧ jets u 1 = Z (coeff 1 c) x ∧
    jets u 2 = W2 (coeff 1 c) (coeff 2 c) x y ∧
    jets u 3 = W3 (coeff 1 c) (coeff 2 c) (coeff 3 c) x y d := by
  have h0 : jets (0,datum c) 0 = xi k := by rw [jets_zero,red_initial c hc]; rfl
  have h1 := jets_datum c 1 (by decide)
  have h2 := jets_datum c 2 (by decide)
  have h3 := jets_datum c 3 (by decide)
  simp +decide only [expanded,expAct,jets_add,jsub,mono_action,Nat.reduceSub,
    h0,h1,h2,h3,Z,W2,W3,P3,br_add_r,br_zero_r,add_zero,sub_zero,ite_true,ite_false,and_self_iff]
  all_goals simp [add_assoc]
end LiuA45.Orbit
end

/- Conditions -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1200000 in
def equations (c : PowerSeries k) (x y d : Space k) :=
  window 1 (Z (coeff 1 c) x) ∧ window 2 (W2 (coeff 1 c) (coeff 2 c) x y) ∧
  window 3 (W3 (coeff 1 c) (coeff 2 c) (coeff 3 c) x y d)
set_option maxHeartbeats 1200000 in
theorem xi_window : window 0 (xi k) := by
  refine ⟨fun _ => rfl,?_⟩
  intro b _ hb
  have hne : ¬ ∃ i : Fin 8, b = -(e i) := by
    rintro ⟨i,rfl⟩
    simp only [Pi.neg_apply,e] at hb; split at hb <;> omega
  simp [xi,datum,hne]
set_option maxHeartbeats 1200000 in
theorem bound_expanded (c : PowerSeries k) (hc : c.order = 1) (x y d : Space k) :
    bound 0 (expanded (mono 1 x) (mono 2 y) (mono 3 d) (0,datum c)) ↔ equations c x y d := by
  obtain ⟨h0,h1,h2,h3⟩ := expanded_jets c hc x y d
  rw [bound_window]
  simp only [Nat.cast_zero,sub_zero]
  constructor
  · intro h
    unfold equations
    rw [← h1,← h2,← h3]
    exact ⟨h 1,h 2,h 3⟩
  intro h n
  by_cases hn : n < 4
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · rw [h0,Nat.cast_zero]; exact xi_window
    · rw [h1]; exact h.1
    · rw [h2]; exact h.2.1
    · rw [h3]; exact h.2.2
  refine ⟨fun hi => by omega,?_⟩
  intro a ha hi
  have := grade_four a ha
  omega
set_option maxHeartbeats 1200000 in
theorem ok_iff (hs : highSet S) (h3 : (3:PowerSeries k)=0) (c : PowerSeries k) (hc : c.order = 1)
    (z : Idx S → k) :
    ok c z ↔ active z ∧ equations c (field z 0) (adjustY z) (field z 2) := by
  unfold ok
  apply and_congr_right
  intro hz
  rw [word_on hs h3 z hz _ (datum_above c),bound_expanded c hc]
end LiuA45.Orbit
end

/- MatrixEntry -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 1000000 in
theorem right_root (v : Space k) (hv : Supported v) (hv0 : v.1=0) (a b : R)
    (ha : D a a = 1) (hb : D b b = 1) :
    (bracket v (rootVec k a)).2 b =
      if D (b-a) (b-a) = 1 then eps k (b-a) a * v.2 (b-a) else 0 := by
  rw [br_skew _ _ hv (support_root _ ha),bracket_root a ha]
  have ht : tor a v = 0 := by simp [tor,hv0]
  simp only [Prod.snd_neg,Pi.neg_apply,der,hb,ite_true,ht,neg_zero,ite_self,zero_add]
  split
  next h =>
    have e : H (b-a) a = -1 := by
      have g := plus (b-a) a
      rw [sub_add_cancel,h,ha,hb] at g
      omega
    rw [eps_skew _ _ (Or.inl e),neg_mul]
  next => exact neg_zero
set_option maxHeartbeats 1000000 in
theorem xi_repr : xi k = ∑ i : Fin 8, rootVec k (-e i) := by
  apply Prod.ext
  · simp [xi,Prod.fst_sum,rootVec]
  funext b
  rw [Prod.snd_sum,Finset.sum_apply,show (xi k).2 b = LiuA45.xi k b by simp [xi,datum,LiuA45.xi],
    xi_sum]
  rfl
set_option maxHeartbeats 1000000 in
theorem br_sum_right {ι : Type} (v : Space k) (l : Finset ι) (x : ι → Space k) :
    bracket v (∑ i ∈ l, x i) = ∑ i ∈ l, bracket v (x i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp [br_zero_r]
  | insert a s ha ih => rw [Finset.sum_insert ha,br_add_r,ih,Finset.sum_insert ha]
set_option maxHeartbeats 1000000 in
theorem T_entry (x : Space k) (hx : Supported x) (hx0 : x.1 = 0) (b : R) (hb : D b b = 1) :
    (bracket x (xi k)).2 b = Z11 0 x.2 b := by
  rw [xi_repr,br_sum_right,Prod.snd_sum,Finset.sum_apply,Z11,ite_self,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [right_root x hx hx0 _ b (root_neg_i i) hb,sub_neg_eq_add]
  simp [eps,ite_mul]
set_option maxHeartbeats 1000000 in
theorem Z_entry (s : k) (x : Space k) (hx : Above 2 x) (b : R) (hb : D b b = 1) :
    (Z s x).2 b = Z11 s x.2 b := by
  rw [Z,Prod.snd_add,Pi.add_apply,T_entry x hx.supp (hx.lo.1 (by decide)) _ hb]
  simp [thetaTerm,rootVec,Z11]
end LiuA45.Orbit
end

/- Xlist -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
def xp (s a g l u v : k) : List (Space k) := [
    (a) • rootVec k q21211000,
    (g) • rootVec k q21211110,
    (-g) • rootVec k q21212100,
    (-l) • rootVec k q21211111,
    (l) • rootVec k q21212110,
    (l) • rootVec k q31212100,
    (u) • rootVec k q21212210,
    (u) • rootVec k q31212110,
    (u) • rootVec k q32212100,
    (s) • rootVec k q21212211,
    (s) • rootVec k q31212111,
    (s) • rootVec k q31212210,
    (-s) • rootVec k q32212110,
    (v) • rootVec k q21212221,
    (v) • rootVec k q31212211,
    (v) • rootVec k q31213210,
    (v) • rootVec k q32212111,
    (-v) • rootVec k q32212210]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem xp_high (s a g l u v : k) : high (xp s a g l u v) := by
  intro x h
  simp only [xp,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (above_root q21211000 (by decide) (by decide : 2 ≤ q21211000 2)).smul _
  · exact (above_root q21211110 (by decide) (by decide : 2 ≤ q21211110 2)).smul _
  · exact (above_root q21212100 (by decide) (by decide : 2 ≤ q21212100 2)).smul _
  · exact (above_root q21211111 (by decide) (by decide : 2 ≤ q21211111 2)).smul _
  · exact (above_root q21212110 (by decide) (by decide : 2 ≤ q21212110 2)).smul _
  · exact (above_root q31212100 (by decide) (by decide : 2 ≤ q31212100 2)).smul _
  · exact (above_root q21212210 (by decide) (by decide : 2 ≤ q21212210 2)).smul _
  · exact (above_root q31212110 (by decide) (by decide : 2 ≤ q31212110 2)).smul _
  · exact (above_root q32212100 (by decide) (by decide : 2 ≤ q32212100 2)).smul _
  · exact (above_root q21212211 (by decide) (by decide : 2 ≤ q21212211 2)).smul _
  · exact (above_root q31212111 (by decide) (by decide : 2 ≤ q31212111 2)).smul _
  · exact (above_root q31212210 (by decide) (by decide : 2 ≤ q31212210 2)).smul _
  · exact (above_root q32212110 (by decide) (by decide : 2 ≤ q32212110 2)).smul _
  · exact (above_root q21212221 (by decide) (by decide : 2 ≤ q21212221 2)).smul _
  · exact (above_root q31212211 (by decide) (by decide : 2 ≤ q31212211 2)).smul _
  · exact (above_root q31213210 (by decide) (by decide : 2 ≤ q31213210 2)).smul _
  · exact (above_root q32212111 (by decide) (by decide : 2 ≤ q32212111 2)).smul _
  · exact (above_root q32212210 (by decide) (by decide : 2 ≤ q32212210 2)).smul _
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem X_list (s a g l u v : k) : Xform s a g l u v = total (xp s a g l u v) := by
  apply above_ext 1 (by decide) (Xform_above _ _ _ _ _ _) (total_high _ (xp_high _ _ _ _ _ _)).1
  intro b hb hh
  have hm := high1_mem b hb hh
  simp only [high1,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide only [Xform,projV,xp,total,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,rootVec,ite_true,ite_false,Prod.snd_zero,Pi.zero_apply,mul_zero,mul_one,add_zero,zero_add]
end LiuA45.Orbit
end

/- Projection -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
theorem first_iff (s : k) (x : Space k) (hx : Above 2 x) :
    window 1 (Z s x) ↔ sys1 s x := by
  constructor
  · intro h b hb hh; rw [← Z_entry s _ hx _ hb]; exact h.2 b hb hh
  intro h
  exact ⟨fun h => by omega,fun b hb hh => (Z_entry s _ hx _ hb).trans (h _ hb hh)⟩
set_option maxHeartbeats 1600000 in
def rhs2 (s : k) (x : Space k) := (bracket x (thetaTerm s + Z s x)).2
set_option maxHeartbeats 1600000 in
def rhs3 (s c2 c3 : k) (x y : Space k) := -(P3 s c2 c3 x + bracket y (Z s x)).2
set_option maxHeartbeats 1600000 in
theorem second_iff (h3 : (3:k)=0) (s c2 : k) (x y : Space k) (hy : Above 3 y) :
    window 2 (W2 s c2 x y) ↔ sys2 (rhs2 s x) y := by
  have h (b : R) (hb : D b b = 1) (hh : 2 < b 2) :
      (W2 s c2 x y).2 b = Z11 0 y.2 b - rhs2 s x b := by
    have hn : b ≠ θ := by
      intro he; subst b
      have he : θ 2 = 2 := by decide
      omega
    have ht : (thetaTerm c2).2 b = 0 := by simp [thetaTerm,rootVec,hn]
    simp only [W2,rhs2,Z,Prod.snd_add,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,br_add_r,ht,
      T_entry y hy.supp (hy.lo.1 (by decide)) _ hb]
    linear_combination (bracket x (thetaTerm s)).2 b * h3
  constructor
  · intro hw b hb hh
    exact sub_eq_zero.mp ((h _ hb hh).symm.trans (hw.2 _ hb hh))
  intro g
  exact ⟨fun h => by omega,fun b hb hh => (h _ hb hh).trans (sub_eq_zero.mpr (g _ hb hh))⟩
set_option maxHeartbeats 1600000 in
theorem third_iff (s c2 c3 : k) (x y d : Space k) (hd : Above 4 d) :
    window 3 (W3 s c2 c3 x y d) ↔ sys3 (rhs3 s c2 c3 x y) d := by
  have h (b : R) (hb : D b b = 1) :
      (W3 s c2 c3 x y d).2 b = Z11 0 d.2 b - rhs3 s c2 c3 x y b := by
    simp only [W3,rhs3,Prod.snd_add,Pi.add_apply,Pi.neg_apply,
      T_entry d hd.supp (hd.lo.1 (by decide)) _ hb,sub_neg_eq_add]
    abel
  constructor
  · intro hw b hb hh
    exact sub_eq_zero.mp ((h _ hb).symm.trans (hw.2 _ hb hh))
  intro g
  exact ⟨fun h => by omega,fun b hb hh => (h _ hb).trans (sub_eq_zero.mpr (g _ hb hh))⟩
set_option maxHeartbeats 1600000 in
theorem Zlow (s : k) (x : Space k) (hx : Above 2 x) : Above 1 (Z s x) := by
  have hx0 : Above (-1) (xi k) := by
    refine ⟨datum_support _,fun h => by omega,?_⟩
    intro b _ hb
    have hne : ¬ ∃ i : Fin 8, b = -(e i) := by
      rintro ⟨i,rfl⟩
      simp only [Pi.neg_apply,e] at hb; split at hb <;> omega
    simp [xi,datum,hne]
  exact ((above_root θ (by decide) (by decide : 1 ≤ θ 2)).smul s).add (hx.br hx0)
end LiuA45.Orbit
end

/- Nonlinear -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem left_entry (x : Space k) (a b : R) (ha : D a a=1) (hb : D b b=1) (he : b ≠ a) :
    (bracket (rootVec k a) x).2 b =
      if D (b-a) (b-a)=1 then eps k a (b-a) * x.2 (b-a) else 0 := by
  rw [bracket_root _ ha]; simp [der,hb,he]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
def q21112111 : R := ![2,1,1,1,2,1,1,1]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem zeta21112111 (s a g l u v : k) :
    (Z s (Xform s a g l u v)).2 q21112111 = 0 := by
  rw [Z_entry _ _ (Xform_above _ _ _ _ _ _) _ (by decide)]
  have u2 : q21112111 + e 2 = q21212111 := by decide
  have u5 : (Xform s a g l u v).2 (q21112111 + e 5) = 0 := (Xform_above _ _ _ _ _ _).lo.2 _ (by decide) (by decide)
  simp +decide [Z11,Fin.sum_univ_eight,u2,Xform21212111,u5]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
def q21112210 : R := ![2,1,1,1,2,2,1,0]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem zeta21112210 (s a g l u v : k) :
    (Z s (Xform s a g l u v)).2 q21112210 = u := by
  rw [Z_entry _ _ (Xform_above _ _ _ _ _ _) _ (by decide)]
  have u2 : q21112210 + e 2 = q21212210 := by decide
  have u7 : (Xform s a g l u v).2 (q21112210 + e 7) = 0 := (Xform_above _ _ _ _ _ _).lo.2 _ (by decide) (by decide)
  simp +decide [Z11,Fin.sum_univ_eight,u2,Xform21212210,u7]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
def q21112211 : R := ![2,1,1,1,2,2,1,1]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem zeta21112211 (s a g l u v : k) :
    (Z s (Xform s a g l u v)).2 q21112211 = s := by
  rw [Z_entry _ _ (Xform_above _ _ _ _ _ _) _ (by decide)]
  have u2 : q21112211 + e 2 = q21212211 := by decide
  have u6 : (Xform s a g l u v).2 (q21112211 + e 6) = 0 := (Xform_above _ _ _ _ _ _).lo.2 _ (by decide) (by decide)
  simp +decide [Z11,Fin.sum_univ_eight,u2,Xform21212211,u6]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
def q21112221 : R := ![2,1,1,1,2,2,2,1]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem zeta21112221 (s a g l u v : k) :
    (Z s (Xform s a g l u v)).2 q21112221 = v := by
  rw [Z_entry _ _ (Xform_above _ _ _ _ _ _) _ (by decide)]
  have u2 : q21112221 + e 2 = q21212221 := by decide
  simp +decide [Z11,Fin.sum_univ_eight,u2,Xform21212221]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second52424321 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q52424321 = 0 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h21211000 := hw.2 (q52424321-q21211000) (by decide) (by decide)
  have h21211110 := hw.2 (q52424321-q21211110) (by decide) (by decide)
  have h21212100 := hw.2 (q52424321-q21212100) (by decide) (by decide)
  have h21211111 := hw.2 (q52424321-q21211111) (by decide) (by decide)
  have h21212110 := hw.2 (q52424321-q21212110) (by decide) (by decide)
  have h31212100 := hw.2 (q52424321-q31212100) (by decide) (by decide)
  have h21212210 := hw.2 (q52424321-q21212210) (by decide) (by decide)
  have h31212110 := hw.2 (q52424321-q31212110) (by decide) (by decide)
  have h21212211 := hw.2 (q52424321-q21212211) (by decide) (by decide)
  have h31212111 := hw.2 (q52424321-q31212111) (by decide) (by decide)
  have h31212210 := hw.2 (q52424321-q31212210) (by decide) (by decide)
  have h21212221 := hw.2 (q52424321-q21212221) (by decide) (by decide)
  have h31212211 := hw.2 (q52424321-q31212211) (by decide) (by decide)
  have h31213210 := hw.2 (q52424321-q31213210) (by decide) (by decide)
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h21211000,h21211110,h21212100,h21211111,h21212110,h31212100,h21212210,h31212110,h21212211,h31212111,h31212210,h21212221,h31212211,h31213210]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second53324321 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q53324321 = u*v-s^2 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h32212100 : q53324321-q32212100 = q21112221 := by decide
  have h32212110 : q53324321-q32212110 = q21112211 := by decide
  have h32212111 : q53324321-q32212111 = q21112210 := by decide
  have h32212210 : q53324321-q32212210 = q21112111 := by decide
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h32212100,zeta21112221,h32212110,zeta21112211,h32212111,zeta21112210,h32212210,zeta21112111]
  linear_combination -(u*v) * h3
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second63424321 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q63424321 = 0 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h21211000 := hw.2 (q63424321-q21211000) (by decide) (by decide)
  have h21211110 := hw.2 (q63424321-q21211110) (by decide) (by decide)
  have h21211111 := hw.2 (q63424321-q21211111) (by decide) (by decide)
  have h31212100 := hw.2 (q63424321-q31212100) (by decide) (by decide)
  have h31212110 := hw.2 (q63424321-q31212110) (by decide) (by decide)
  have h32212100 := hw.2 (q63424321-q32212100) (by decide) (by decide)
  have h31212111 := hw.2 (q63424321-q31212111) (by decide) (by decide)
  have h31212210 := hw.2 (q63424321-q31212210) (by decide) (by decide)
  have h32212110 := hw.2 (q63424321-q32212110) (by decide) (by decide)
  have h31212211 := hw.2 (q63424321-q31212211) (by decide) (by decide)
  have h32212111 := hw.2 (q63424321-q32212111) (by decide) (by decide)
  have h32212210 := hw.2 (q63424321-q32212210) (by decide) (by decide)
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h21211000,h21211110,h21211111,h31212100,h31212110,h32212100,h31212111,h31212210,h32212110,h31212211,h32212111,h32212210]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second63425321 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q63425321 = 0 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h21211000 := hw.2 (q63425321-q21211000) (by decide) (by decide)
  have h21212100 := hw.2 (q63425321-q21212100) (by decide) (by decide)
  have h21212110 := hw.2 (q63425321-q21212110) (by decide) (by decide)
  have h31212100 := hw.2 (q63425321-q31212100) (by decide) (by decide)
  have h31212110 := hw.2 (q63425321-q31212110) (by decide) (by decide)
  have h32212100 := hw.2 (q63425321-q32212100) (by decide) (by decide)
  have h31212111 := hw.2 (q63425321-q31212111) (by decide) (by decide)
  have h32212110 := hw.2 (q63425321-q32212110) (by decide) (by decide)
  have h31213210 := hw.2 (q63425321-q31213210) (by decide) (by decide)
  have h32212111 := hw.2 (q63425321-q32212111) (by decide) (by decide)
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h21211000,h21212100,h21212110,h31212100,h31212110,h32212100,h31212111,h32212110,h31213210,h32212111]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second63425421 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q63425421 = 0 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h21212100 := hw.2 (q63425421-q21212100) (by decide) (by decide)
  have h31212100 := hw.2 (q63425421-q31212100) (by decide) (by decide)
  have h21212210 := hw.2 (q63425421-q21212210) (by decide) (by decide)
  have h32212100 := hw.2 (q63425421-q32212100) (by decide) (by decide)
  have h21212211 := hw.2 (q63425421-q21212211) (by decide) (by decide)
  have h31212210 := hw.2 (q63425421-q31212210) (by decide) (by decide)
  have h31212211 := hw.2 (q63425421-q31212211) (by decide) (by decide)
  have h31213210 := hw.2 (q63425421-q31213210) (by decide) (by decide)
  have h32212210 := hw.2 (q63425421-q32212210) (by decide) (by decide)
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h21212100,h31212100,h21212210,h32212100,h21212211,h31212210,h31212211,h31213210,h32212210]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second63425431 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q63425431 = 0 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h21211110 := hw.2 (q63425431-q21211110) (by decide) (by decide)
  have h21212110 := hw.2 (q63425431-q21212110) (by decide) (by decide)
  have h21212210 := hw.2 (q63425431-q21212210) (by decide) (by decide)
  have h31212110 := hw.2 (q63425431-q31212110) (by decide) (by decide)
  have h31212210 := hw.2 (q63425431-q31212210) (by decide) (by decide)
  have h32212110 := hw.2 (q63425431-q32212110) (by decide) (by decide)
  have h21212221 := hw.2 (q63425431-q21212221) (by decide) (by decide)
  have h31213210 := hw.2 (q63425431-q31213210) (by decide) (by decide)
  have h32212210 := hw.2 (q63425431-q32212210) (by decide) (by decide)
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h21211110,h21212110,h21212210,h31212110,h31212210,h32212110,h21212221,h31213210,h32212210]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem second63425432 (h3 : (3:k)=0) (s a g l u v : k) :
    rhs2 s (Xform s a g l u v) q63425432 = 0 := by
  have hw := (first_iff _ _ (Xform_above s a g l u v)).mpr (solves1 s a g l u v h3)
  unfold rhs2
  conv => lhs; arg 1; arg 1; rw [X_list]
  simp only [xp,total,br_add_l,br_smul_l,br_zero_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have h21211111 := hw.2 (q63425432-q21211111) (by decide) (by decide)
  have h21212211 := hw.2 (q63425432-q21212211) (by decide) (by decide)
  have h31212111 := hw.2 (q63425432-q31212111) (by decide) (by decide)
  have h21212221 := hw.2 (q63425432-q21212221) (by decide) (by decide)
  have h31212211 := hw.2 (q63425432-q31212211) (by decide) (by decide)
  have h32212111 := hw.2 (q63425432-q32212111) (by decide) (by decide)
  simp +decide only [left_entry]
  simp +decide [eps,thetaTerm,rootVec,h21211111,h21212211,h31212111,h21212221,h31212211,h32212111]
end LiuA45.Orbit
end

/- OrbitTop -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def line17 (q : k) := q • rootVec k q42313211 + q • rootVec k q42323210
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem Y_move (f : R → k) (p q : k) :
    Yform f p q = Yform f p 0 + line17 q := by
  have h : Above 3 (line17 q) :=
    ((above_root q42313211 (by decide) (by decide : 3 ≤ q42313211 2)).smul q).add
      ((above_root q42323210 (by decide) (by decide : 3 ≤ q42323210 2)).smul q)
  apply above_ext 2 (by decide) (Yform_above _ _ _) ((Yform_above _ _ _).add h)
  intro b hb hh
  have hm := high2_mem b hb hh
  simp only [high2,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide [Yform,projV,line17,rootVec]
  all_goals ring
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem at_top (s a g l u v q : k) :
    (bracket (line17 q) (Z s (Xform s a g l u v))).2 q63425432 = -(q*v) := by
  have he : q63425432-q42313211 = q21112221 := by decide
  simp +decide only [line17,br_add_l,br_smul_l,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,left_entry]
  simp +decide [he,zeta21112221,eps]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem rhs_move (s c2 c3 a g l u v : k) (f : R → k) (p q : k) :
    rhs3 s c2 c3 (Xform s a g l u v) (Yform f p q) q63425432 =
      rhs3 s c2 c3 (Xform s a g l u v) (Yform f p 0) q63425432 + q*v := by
  rw [Y_move f p q]
  simp only [rhs3,br_add_l,Prod.snd_add,Pi.neg_apply,Pi.add_apply,at_top]
  ring
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem relation (h3 : (3:k)=0) (s a g l u v : k) (y : Space k)
    (h : sys2 (rhs2 s (Xform s a g l u v)) y) : u*v=s^2 := by
  have e := (compat2 _ _ h).1
  rw [second52424321 h3,second53324321 h3,zero_add] at e
  exact sub_eq_zero.mp e
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem y_valid (h3 : (3:k)=0) (s a g l u v p q : k) (h : u*v=s^2) :
    let f := rhs2 s (Xform s a g l u v)
    sys2 f (Yform f p q) := by
  apply solves2
  · rw [second52424321 h3,second53324321 h3,h,sub_self,zero_add]
  rw [second63425432 h3]
end LiuA45.Orbit
end

/- Chart -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 1900000 in
def torus (t : Fin 7 → k) := t 0 * t 1 = 1
set_option maxHeartbeats 1900000 in
def xc (s : k) (t : Fin 7 → k) := Xform s (t 2) (t 3) (t 4) (s^2*t 1) (t 0)
set_option maxHeartbeats 1900000 in
def solve17 (s c2 c3 : k) (x : Space k) (p r : k) :=
  -(rhs3 s c2 c3 x (Yform (rhs2 s x) p 0) q63425432) * r
set_option maxHeartbeats 1900000 in
def yc (s c2 c3 : k) (t : Fin 7 → k) :=
  Yform (rhs2 s (xc s t)) (t 5) (solve17 s c2 c3 (xc s t) (t 5) (t 1))
set_option maxHeartbeats 1900000 in
def dc (s c2 c3 : k) (t : Fin 7 → k) :=
  Dform (rhs3 s c2 c3 (xc s t) (yc s c2 c3 t)) (t 6)
set_option maxHeartbeats 1900000 in
def get (s : k) (x y d : Space k) : Fin 7 → k :=
  ![x.2 q21212221,x.2 q32212100 * (s^2)⁻¹,x.2 q21211000,x.2 q21211110,x.2 q21212110,
    y.2 q42313210,d.2 q52424321]
set_option maxHeartbeats 1900000 in
theorem chart_get (s c2 c3 : k) (hs : s ≠ 0) (t : Fin 7 → k) :
    get s (xc s t) (yc s c2 c3 t) (dc s c2 c3 t) = t := by
  have hh : s^2 * (s^2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hs)
  unfold get dc yc xc
  rw [Xform21212221,Xform32212100,Xform21211000,Xform21211110,Xform21212110,
      Yform42313210,Dform52424321,mul_comm (s^2),mul_assoc,hh,mul_one]
  funext i; fin_cases i <;> rfl
set_option maxHeartbeats 1900000 in
def system (s c2 c3 : k) (x y d : Space k) :=
  sys1 s x ∧ sys2 (rhs2 s x) y ∧ sys3 (rhs3 s c2 c3 x y) d
set_option maxHeartbeats 1900000 in
theorem chart_ok (h3 : (3:k)=0) (s c2 c3 : k) (t : Fin 7 → k) (ht : torus t) :
    system s c2 c3 (xc s t) (yc s c2 c3 t) (dc s c2 c3 t) := by
  have hu : s^2*t 1*t 0 = s^2 := by rw [mul_assoc,mul_comm (t 1),show t 0*t 1=1 from ht,mul_one]
  refine ⟨solves1 _ _ _ _ _ _ h3, y_valid h3 _ _ _ _ _ _ _ _ hu,solves3 _ _ ?_⟩
  unfold yc xc
  rw [rhs_move,solve17,mul_assoc,mul_comm (t 1),show t 0*t 1=1 from ht,mul_one,add_neg_cancel]
set_option maxHeartbeats 1900000 in
theorem chart_surj (h3 : (3:k)=0) (s c2 c3 : k) (hs : s ≠ 0) (x y d : Space k)
    (hx : Above 2 x) (hy : Above 3 y) (hd : Above 4 d) (h : system s c2 c3 x y d) :
    ∃ t : Fin 7 → k, torus t ∧ x = xc s t ∧ y = yc s c2 c3 t ∧ d = dc s c2 c3 t := by
  let v := x.2 q21212221
  let u := x.2 q32212100
  let r := u * (s^2)⁻¹
  let t := get s x y d
  have he := recover1 h3 s x hx h.1
  have hh := h.2.1
  rw [he] at hh
  have hv : u*v=s^2 := relation h3 _ _ _ _ _ _ _ hh
  have hs' := pow_ne_zero 2 hs
  have hr : v*r=1 := by
    unfold r
    rw [← mul_assoc,mul_comm v,hv,mul_inv_cancel₀ hs']
  have hu : s^2*r=u := by rw [← hv,mul_assoc,hr,mul_one]
  have hx' : x = xc s t := by
    change x = Xform s (x.2 q21211000) (x.2 q21211110) (x.2 q21212110) (s^2*r) v
    rw [hu]; exact he
  have hy0 := recover2 h3 _ y hy h.2.1
  have ht := compat3 _ d h.2.2
  rw [hy0,he,rhs_move] at ht
  have heq : y.2 q42313211 = solve17 s c2 c3 x (y.2 q42313210) r := by
    have e := eq_neg_of_add_eq_zero_right ht
    have he' := congrArg (fun a => a*r) e
    change y.2 q42313211*v*r = _ at he'
    rw [mul_assoc,hr,mul_one] at he'
    unfold solve17
    rw [he]
    exact he'
  have hy' : y = yc s c2 c3 t := by
    unfold yc
    rw [← hx']
    rw [heq] at hy0
    exact hy0
  refine ⟨t,hr,hx',hy',?_⟩
  unfold dc
  rw [← hx',← hy']
  exact recover3 h3 _ d hd h.2.2
end LiuA45.Orbit
end

/- Decode -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1100000 in
noncomputable def correction (S : Finset R) (x : Space k) :=
  corr (S.attach.toList.map (fun a => x.2 a.val • rootVec k a.val))
set_option maxHeartbeats 1100000 in
noncomputable def pack (S : Finset R) (x y d : Space k) (p : Idx S) : k :=
  ![x,y-correction S x,d] p.1 |>.2 p.2.val
set_option maxHeartbeats 1100000 in
theorem corr_at (z : Idx S → k) : correction S (field z 0) = corr (pieces z 0) := by
  unfold correction pieces
  congr 1
  apply List.map_congr_left
  intro a _
  rw [field_at]
set_option maxHeartbeats 1100000 in
theorem corr_high (hs : highSet S) (x : Space k) : Above 4 (correction S x) :=
  (total_high _ (pieces_high hs (fun p => x.2 p.2.val) 0)).2
set_option maxHeartbeats 1100000 in
theorem adj_high (hs : highSet S) (z : Idx S → k) (hz : active z) : Above 3 (adjustY z) :=
  (field_above hs z hz 1).add ((total_high _ (pieces_high hs z 0)).2.weaken (by decide))
set_option maxHeartbeats 1100000 in
theorem repack (z : Idx S → k) : pack S (field z 0) (adjustY z) (field z 2) = z := by
  funext p
  obtain ⟨j,a⟩ := p
  unfold pack adjustY
  rw [corr_at,add_sub_cancel_right]
  fin_cases j
  · exact field_at z 0 a
  · exact field_at z 1 a
  · exact field_at z 2 a
set_option maxHeartbeats 1100000 in
theorem unpack (hs : highSet S) (x y d : Space k) (hx : Above 2 x) (hy : Above 3 y)
    (hd : Above 4 d) :
    let z := pack S x y d
    active z ∧ field z 0=x ∧ adjustY z=y ∧ field z 2=d := by
  let z := pack S x y d
  have hb := hy.sub ((corr_high hs x).weaken (by decide))
  have he (j : Fin 3) (w : Space k) (hw : Above 2 w) (h : ∀ a : ↥S, z (j,a)=w.2 a.val) :
      field z j = w := by
    apply above_ext 1 (by decide) (field_high hs z j) hw
    intro b hr hi
    let a : ↥S := ⟨b,(hs b).mpr ⟨hr,hi⟩⟩
    exact (field_at z j a).trans (h a)
  have x0 := he 0 x hx (fun _ => rfl)
  have y1 := he 1 _ (hb.weaken (by decide : (2:ℤ) ≤ 3)) (fun _ => rfl)
  have d2 := he 2 d (hd.weaken (by decide)) (fun _ => rfl)
  refine ⟨?_,x0,?_,d2⟩
  · intro j a ha
    have hr := ((hs a.val).mp a.property).1
    fin_cases j
    · exact hx.lo.2 a.val hr (by simp at ha; omega)
    · exact hb.lo.2 a.val hr (by simp at ha; omega)
    · exact hd.lo.2 a.val hr (by simp at ha; omega)
  change adjustY z = y
  rw [adjustY,y1,← corr_at,x0,sub_add_cancel]
end LiuA45.Orbit
end

/- OrbitIso -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1800000 in
noncomputable def chart (S : Finset R) (s c2 c3 : k) (t : Fin 7 → k) :=
  pack S (xc s t) (yc s c2 c3 t) (dc s c2 c3 t)
set_option maxHeartbeats 1800000 in
noncomputable def readout (s : k) (z : Idx S → k) :=
  get s (field z 0) (adjustY z) (field z 2)
set_option maxHeartbeats 1800000 in
theorem good_iff (hs : highSet S) (h3 : (3:k)=0) (c : PowerSeries k) (hc : c.order = 1)
    (z : Idx S → k) :
    ok c z ↔ active z ∧ system (coeff 1 c) (coeff 2 c) (coeff 3 c) (field z 0) (adjustY z) (field z 2) := by
  have h3' : (3:PowerSeries k) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) h3
  rw [ok_iff hs h3' c hc]
  apply and_congr_right
  intro h
  unfold equations system
  rw [first_iff _ _ (field_high hs z 0),second_iff h3 _ _ _ _ (adj_high hs z h),
    third_iff _ _ _ _ _ _ (show Above 4 (field z 2) from field_above hs z h 2)]
set_option maxHeartbeats 1800000 in
theorem chart_decode (hs : highSet S) (s c2 c3 : k) (t : Fin 7 → k) :
    let z := chart S s c2 c3 t
    active z ∧ field z 0 = xc s t ∧ adjustY z = yc s c2 c3 t ∧ field z 2 = dc s c2 c3 t :=
  unpack hs _ _ _ (Xform_above _ _ _ _ _ _) (Yform_above _ _ _) (Dform_above _ _)
set_option maxHeartbeats 1800000 in
theorem lead_ne (c : PowerSeries k) (hc : c.order = 1) : coeff 1 c ≠ 0 :=
  ((order_eq_nat (n:=1)).mp hc).1
set_option maxHeartbeats 1800000 in
theorem chart_in (hs : highSet S) (h3 : (3:k)=0) (c : PowerSeries k) (hc : c.order = 1)
    (t : Fin 7 → k) (ht : torus t) :
    let z := chart S (coeff 1 c) (coeff 2 c) (coeff 3 c) t
    ok c z ∧ readout (coeff 1 c) z=t := by
  obtain ⟨ha,hx,hy,hd⟩ := chart_decode hs (coeff 1 c) (coeff 2 c) (coeff 3 c) t
  dsimp only
  rw [good_iff hs h3 c hc,readout,hx,hy,hd]
  exact ⟨⟨ha,chart_ok h3 _ _ _ _ ht⟩,chart_get _ _ _ (lead_ne c hc) t⟩
set_option maxHeartbeats 1800000 in
theorem chart_out (hs : highSet S) (h3 : (3:k)=0) (c : PowerSeries k) (hc : c.order = 1)
    (z : Idx S → k) (hz : ok c z) :
    torus (readout (coeff 1 c) z) ∧
      chart S (coeff 1 c) (coeff 2 c) (coeff 3 c) (readout (coeff 1 c) z)=z := by
  have h := (good_iff hs h3 c hc z).mp hz
  obtain ⟨t,ht,hx,hy,hd⟩ := chart_surj h3 _ _ _ (lead_ne c hc) _ _ _
    (field_high hs z 0) (adj_high hs z h.1) (field_above hs z h.1 2) h.2
  have he : readout (coeff 1 c) z = t := by
    rw [readout,hx,hy,hd,chart_get _ _ _ (lead_ne c hc)]
  rw [he,chart,← hx,← hy,← hd,repack]
  exact ⟨ht,rfl⟩
end LiuA45.Orbit
end

/- OrbitPoly -/
section
namespace LiuA45.Orbit
variable {k ι : Type} [Field k]
set_option maxHeartbeats 1800000 in
def Pol (f : (ι → k) → k) := ∃ p : MvPolynomial ι k, ∀ t, MvPolynomial.eval t p = f t
set_option maxHeartbeats 1800000 in
def PV (x : (ι → k) → Space k) :=
  (∀ i, Pol (fun t => (x t).1 i)) ∧ ∀ a, Pol (fun t => (x t).2 a)
set_option maxHeartbeats 1800000 in
theorem pconst (c : k) : Pol (ι:=ι) (fun _ => c) :=
  ⟨MvPolynomial.C c,by simp⟩
set_option maxHeartbeats 1800000 in
theorem pvar (i : ι) : Pol (k:=k) (fun t => t i) :=
  ⟨MvPolynomial.X i,by simp⟩
variable {f g : (ι → k) → k} {x y : (ι → k) → Space k}
set_option maxHeartbeats 1800000 in
theorem Pol.add (h : Pol f) (hg : Pol g) : Pol (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,by simp [hp,hq]⟩
set_option maxHeartbeats 1800000 in
theorem Pol.sub (h : Pol f) (hg : Pol g) : Pol (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,by simp [hp,hq]⟩
set_option maxHeartbeats 1800000 in
theorem Pol.mul (h : Pol f) (hg : Pol g) : Pol (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,by simp [hp,hq]⟩
set_option maxHeartbeats 1800000 in
theorem Pol.neg (h : Pol f) : Pol (fun t => -(f t)) := by
  obtain ⟨p,hp⟩ := h; exact ⟨-p,by simp [hp]⟩
set_option maxHeartbeats 1800000 in
theorem pif (b : Prop) [Decidable b] (hf : Pol f) (hg : Pol g) :
    Pol (fun t => if b then f t else g t) := by
  by_cases h : b <;> simp [h,hf,hg]
set_option maxHeartbeats 1800000 in
theorem psum {α : Type} (l : Finset α) (u : (ι → k) → α → k)
    (h : ∀ a, Pol (fun t => u t a)) : Pol (fun t => ∑ a ∈ l, u t a) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using (pconst (ι:=ι) (0:k))
  | insert a l ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih
set_option maxHeartbeats 1800000 in
theorem pvconst (u : Space k) : PV (ι:=ι) (fun _ => u) :=
  ⟨fun _ => pconst _,fun _ => pconst _⟩
set_option maxHeartbeats 1800000 in
theorem PV.add (h : PV x) (g : PV y) : PV (fun t => x t + y t) :=
  ⟨fun i => (h.1 i).add (g.1 i),fun a => (h.2 a).add (g.2 a)⟩
set_option maxHeartbeats 1800000 in
theorem PV.sub (h : PV x) (g : PV y) : PV (fun t => x t - y t) :=
  ⟨fun i => (h.1 i).sub (g.1 i),fun a => (h.2 a).sub (g.2 a)⟩
set_option maxHeartbeats 1800000 in
theorem PV.smul (h : PV x) (hf : Pol f) : PV (fun t => f t • x t) :=
  ⟨fun i => hf.mul (h.1 i),fun a => hf.mul (h.2 a)⟩
set_option maxHeartbeats 1800000 in
theorem PV.tor (h : PV x) (a : R) : Pol (fun t => LiuA45.tor a (x t)) := by
  unfold LiuA45.tor
  apply psum; intro i; exact (pconst _).mul (h.1 i)
set_option maxHeartbeats 1800000 in
theorem PV.der (h : PV x) (a : R) : PV (fun t => LiuA45.der a (x t)) := by
  refine ⟨fun i => ((h.2 (-a)).mul (pconst _)).neg,?_⟩
  intro b
  simp only [LiuA45.der]
  exact pif _ ((pif _ (h.tor a).neg (pconst _)).add
    (pif _ ((pconst _).mul (h.2 (b-a))) (pconst _))) (pconst _)
set_option maxHeartbeats 1800000 in
theorem PV.br (h : PV x) (g : PV y) : PV (fun t => bracket (x t) (y t)) := by
  constructor
  · intro i
    simp only [bracket,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
    apply psum; intro a; exact ((g.der a).smul (h.2 a)).1 i
  intro b
  simp only [bracket,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
  apply Pol.add ((h.tor b).mul (g.2 b))
  apply psum; intro a; exact ((g.der a).smul (h.2 a)).2 b
end LiuA45.Orbit
end

/- FormPoly -/
section
namespace LiuA45.Orbit
variable {k ι : Type} [Field k]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem pvXform (s : k) {a g l u v : (ι → k) → k} (ha : Pol a) (hg : Pol g) (hl : Pol l) (hu : Pol u) (hv : Pol v) :
    PV (fun t => Xform s (a t) (g t) (l t) (u t) (v t)) := by
  constructor
  · intro i; exact pconst 0
  intro b
  simp only [Xform,projV]
  apply pif
  · repeat' first | apply pif | apply Pol.add | apply Pol.sub | apply Pol.neg | assumption | exact pconst _
  exact pconst 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem pvYform {f : (ι → k) → R → k} {p q : (ι → k) → k} (hf : ∀ b, Pol (fun t => f t b)) (hp : Pol p) (hq : Pol q) :
    PV (fun t => Yform (f t) (p t) (q t)) := by
  constructor
  · intro i; exact pconst 0
  intro b
  simp only [Yform,projV]
  apply pif
  · repeat' first | apply pif | apply Pol.add | apply Pol.sub | apply Pol.neg | assumption | exact hf _ | exact pconst _
  exact pconst 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem pvDform {f : (ι → k) → R → k} {w : (ι → k) → k} (hf : ∀ b, Pol (fun t => f t b)) (hw : Pol w) :
    PV (fun t => Dform (f t) (w t)) := by
  constructor
  · intro i; exact pconst 0
  intro b
  simp only [Dform,projV]
  apply pif
  · repeat' first | apply pif | apply Pol.add | apply Pol.sub | apply Pol.neg | assumption | exact hf _ | exact pconst _
  exact pconst 0
end LiuA45.Orbit
end

/- ChartPoly -/
section
namespace LiuA45.Orbit
variable {k ι : Type} [Field k] {x y : (ι → k) → Space k}
set_option maxHeartbeats 1800000 in
theorem PV.data (s : k) (h : PV x) : PV (fun t => Z s (x t)) :=
  (pvconst _).add (h.br (pvconst _))
set_option maxHeartbeats 1800000 in
theorem PV.rhs2 (s : k) (h : PV x) (b : R) : Pol (fun t => Orbit.rhs2 s (x t) b) :=
  (h.br ((pvconst _).add (h.data s))).2 b
set_option maxHeartbeats 1800000 in
theorem PV.rhs3 (s c2 c3 : k) (h : PV x) (g : PV y) (b : R) :
    Pol (fun t => Orbit.rhs3 s c2 c3 (x t) (y t) b) := by
  have hp : PV (fun t => P3 s c2 c3 (x t)) :=
    ((pvconst _).add (h.br (pvconst _))).sub (h.br (h.br (pvconst _)))
  exact ((hp.add (g.br (h.data s))).2 b).neg
set_option maxHeartbeats 1800000 in
theorem chart_PV (s c2 c3 : k) : PV (xc s) ∧ PV (yc s c2 c3) ∧ PV (dc s c2 c3) := by
  have h : PV (xc s) := pvXform s (pvar 2) (pvar 3) (pvar 4) ((pconst (s^2)).mul (pvar 1)) (pvar 0)
  have g := pvYform (h.rhs2 s) (pvar 5) (pconst 0)
  have u : Pol (fun t => solve17 s c2 c3 (xc s t) (t 5) (t 1)) :=
    (h.rhs3 s c2 c3 g q63425432).neg.mul (pvar 1)
  have hy : PV (yc s c2 c3) := pvYform (h.rhs2 s) (pvar 5) u
  exact ⟨h,hy,pvDform (h.rhs3 s c2 c3 hy) (pvar 6)⟩
set_option maxHeartbeats 1800000 in
theorem list_PV {α : Type} (l : List α) (u : (ι → k) → α → Space k) (h : ∀ a, PV (fun t => u t a)) :
    PV (fun t => total (l.map (u t))) ∧ PV (fun t => corr (l.map (u t))) := by
  induction l with
  | nil => exact ⟨pvconst 0,pvconst 0⟩
  | cons a l ih => exact ⟨(h a).add ih.1,((h a).br ih.1).add ih.2⟩
set_option maxHeartbeats 1800000 in
theorem correction_PV (S : Finset R) (h : PV x) :
    PV (fun t => correction S (x t)) :=
  (list_PV S.attach.toList (fun t a => (x t).2 a.val • rootVec k a.val)
    (fun a => (pvconst _).smul (h.2 a.val))).2
set_option maxHeartbeats 1800000 in
theorem chart_pol (S : Finset R) (s c2 c3 : k) (p : Idx S) :
    Pol (fun t => chart S s c2 c3 t p) := by
  obtain ⟨hx,hy,hd⟩ := chart_PV s c2 c3
  obtain ⟨j,b⟩ := p
  fin_cases j
  · exact hx.2 b.val
  · exact (hy.sub (correction_PV S hx)).2 b.val
  · exact hd.2 b.val
set_option maxHeartbeats 1800000 in
theorem read_pol (S : Finset R) (s : k) (i : Fin 7) :
    Pol (fun z : Idx S → k => readout s z i) := by
  have h (j : Fin 3) : PV (fun z : Idx S → k => field z j) ∧ PV (fun z : Idx S → k => corr (pieces z j)) :=
    list_PV S.attach.toList (fun z a => z (j,a) • rootVec k a.val)
      (fun a => (pvconst _).smul (pvar _))
  fin_cases i
  · exact (h 0).1.2 q21212221
  · exact ((h 0).1.2 q32212100).mul (pconst _)
  · exact (h 0).1.2 q21211000
  · exact (h 0).1.2 q21211110
  · exact (h 0).1.2 q21212110
  · exact ((h 1).1.add (h 0).2).2 q42313210
  · exact (h 2).1.2 q52424321
end LiuA45.Orbit
end

/- PolynomialIso -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1500000 in
theorem polynomial_iso (hs : highSet S) (h3 : (3:k) = 0) (c : PowerSeries k) (hc : c.order = 1) :
    ∃ (F : Idx S → MvPolynomial (Fin 7) k) (G : Fin 7 → MvPolynomial (Idx S) k),
      let f := fun (y : Fin 7 → k) (a : Idx S) => MvPolynomial.eval y (F a)
      let g := fun (z : Idx S → k) (i : Fin 7) => MvPolynomial.eval z (G i)
      (∀ y : Fin 7 → k, torus y → ok c (f y) ∧ g (f y) = y) ∧
      (∀ z : Idx S → k, ok c z → torus (g z) ∧ f (g z) = z) := by
  have hf := chart_pol S (coeff 1 c) (coeff 2 c) (coeff 3 c)
  have hg := read_pol S (coeff 1 c)
  unfold Pol at hf hg
  choose F hF using hf
  choose G hG using hg
  have ef : (fun y a => MvPolynomial.eval y (F a)) = chart S (coeff 1 c) (coeff 2 c) (coeff 3 c) :=
    funext fun y => funext fun a => hF a y
  have eg : (fun z i => MvPolynomial.eval z (G i)) = readout (S:=S) (coeff 1 c) :=
    funext fun z => funext fun i => hG i z
  refine ⟨F,G,?_⟩
  exact (show ∀ (f : (Fin 7 → k) → Idx S → k) (g : (Idx S → k) → Fin 7 → k),
    f = chart S (coeff 1 c) (coeff 2 c) (coeff 3 c) → g = readout (coeff 1 c) →
    (∀ y, torus y → ok c (f y) ∧ g (f y) = y) ∧
    (∀ z, ok c z → torus (g z) ∧ f (g z) = z) from by
      rintro _ _ rfl rfl
      exact ⟨chart_in hs h3 c hc,chart_out hs h3 c hc⟩) _ _ ef eg
end LiuA45.Orbit
end

/- OrbitBand -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000 in
def score (b : R) := 100*b 2 + ht b
set_option maxHeartbeats 1600000 in
theorem score_neg (a : R) : score (-a) = -score a := by
  rw [score,score,ht_neg,Pi.neg_apply]; ring
set_option maxHeartbeats 1600000 in
theorem score_sub (a b : R) : score (a-b) = score a - score b := by
  rw [score,score,score,ht_sub,Pi.sub_apply]; ring
set_option maxHeartbeats 1600000 in
theorem score_add (a b : R) : score (a+b) = score a + score b := by
  rw [score,score,score,ht_add,Pi.add_apply]; ring
set_option maxHeartbeats 1600000 in
theorem ht_range (a : R) (ha : D a a = 1) : -29 ≤ ht a ∧ ht a ≤ 29 := by
  have e (b : R) (hb : D b b = 1) : ht b ≤ 29 := by
    by_contra h
    exact gt29 b hb (ht b - 30).toNat (by omega)
  have h := e (-a) (by rw [Dneg,ha])
  rw [ht_neg] at h
  exact ⟨by omega,e a ha⟩
set_option maxHeartbeats 1600000 in
def cap (d : ℤ) (v : Space k) := (d < 0 → v.1=0) ∧ ∀ b : R, D b b=1 → d < score b → v.2 b = 0
set_option maxHeartbeats 1600000 in
theorem cap_zero (d : ℤ) : cap d (0:Space k) := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
set_option maxHeartbeats 1600000 in
theorem cap_sum {ι : Type} (d : ℤ) (l : Finset ι) (v : ι → Space k)
    (h : ∀ i ∈ l, cap d (v i)) : cap d (∑ i ∈ l, v i) := by
  constructor
  · intro hd
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1 hd
  intro b hb he
  rw [Prod.snd_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => (h i hi).2 b hb he
set_option maxHeartbeats 1600000 in
theorem cap_add (d : ℤ) (v w : Space k) (hv : cap d v) (hw : cap d w) :
    cap d (v+w) := by
  exact ⟨fun hd => by simp [hv.1 hd,hw.1 hd],fun b hb he => by simp [hv.2 b hb he,hw.2 b hb he]⟩
set_option maxHeartbeats 1600000 in
theorem cap_sub (d : ℤ) (v w : Space k) (hv : cap d v) (hw : cap d w) :
    cap d (v-w) := by
  exact ⟨fun hd => by simp [hv.1 hd,hw.1 hd],fun b hb he => by simp [hv.2 b hb he,hw.2 b hb he]⟩
set_option maxHeartbeats 1600000 in
theorem cap_br (d e : ℤ) (v w : Space k) (hv : cap d v) (hw : cap e w) :
    cap (d+e) (bracket v w) := by
  constructor
  · intro hd; funext i
    simp only [bracket,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have hr := (root_iff _).mp ha
    by_cases h : d < score a
    · simp [hv.2 a hr h]
    · simp [der,hw.2 (-a) (by rw [Dneg,hr]) (by rw [score_neg]; omega)]
  intro b hb hi
  simp only [bracket,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
  have hz : tor b v * w.2 b = 0 := by
    by_cases h : d < 0
    · simp [tor,hv.1 h]
    · simp [hw.2 b hb (by omega)]
  rw [hz,zero_add]
  apply Finset.sum_eq_zero
  intro a ha
  have hr := (root_iff _).mp ha
  by_cases h : d < score a
  · simp [hv.2 a hr h]
  have hz' : (if b = a then -tor a w else 0) = 0 := by
    split
    next he => subst b; simp [tor,hw.1 (by omega)]
    next => rfl
  simp only [der,hb,ite_true,hz',zero_add,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  split
  next h => rw [hw.2 _ h (by rw [score_sub]; omega),mul_zero,mul_zero]
  next => ring
set_option maxHeartbeats 1600000 in
def Band (h : ℤ) (v : Point k) := ∀ n : ℕ, cap (h + 213*n) (jets v n)
variable {v w : Point k} {h g : ℤ}
set_option maxHeartbeats 1600000 in
theorem Band.add (hv : Band h v) (hw : Band h w) : Band h (v+w) := by
  intro n; rw [jets_add]; exact cap_add _ _ _ (hv _) (hw _)
set_option maxHeartbeats 1600000 in
theorem Band.sub (hv : Band h v) (hw : Band h w) : Band h (v-w) := by
  intro n; rw [jsub]; exact cap_sub _ _ _ (hv _) (hw _)
set_option maxHeartbeats 1600000 in
theorem Band.weaken (hv : Band h v) (he : h ≤ g) : Band g v := by
  intro n
  exact ⟨fun hh => (hv n).1 (by omega),fun b hb hh => (hv n).2 b hb (by omega)⟩
set_option maxHeartbeats 1600000 in
theorem Band.br (hv : Band h v) (hw : Band g w) : Band (h+g) (bracket v w) := by
  intro n; rw [jets_br]
  apply cap_sum
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [show h+g+213*(n:ℤ)=(h+213*(p.1:ℤ))+(g+213*(p.2:ℤ)) by omega]
  exact cap_br _ _ _ _ (hv _) (hw _)
set_option maxHeartbeats 1600000 in
theorem band_mono (n : ℕ) (a : ℤ) (x : Space k) (hx : cap a x) :
    Band (a-213*n) (mono n x) := by
  intro j
  rw [jets_mono]
  split
  next e => rw [e,sub_add_cancel]; exact hx
  next => exact cap_zero _
set_option maxHeartbeats 1600000 in
theorem band_root (b : R) : Band (score b) (rootVec (PowerSeries k) b) := by
  intro n
  constructor
  · intro h; funext i; simp [jets,rootVec]
  intro a _ h
  have he : a ≠ b := by rintro rfl; omega
  simp [jets,rootVec,he]
end LiuA45.Orbit
end

/- OrbitTwin -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
def Twin (h : ℤ) (v w : Point k) := Band h w ∧ Band (h-1) (v-w)
variable {v w x y : Point k} {h g : ℤ}
set_option maxHeartbeats 1400000 in
theorem Twin.left (t : Twin h v w) : Band h v := by
  simpa using (t.2.weaken (by omega : h-1 ≤ h)).add t.1
set_option maxHeartbeats 1400000 in
theorem Twin.add (t : Twin h v w) (u : Twin h x y) : Twin h (v+x) (w+y) := by
  refine ⟨t.1.add u.1,?_⟩
  rw [show v+x-(w+y) = v-w+(x-y) by abel]
  exact t.2.add u.2
set_option maxHeartbeats 1400000 in
theorem Twin.plus (t : Twin h v w) (u : Band (h-1) x) : Twin h (v+x) w := by
  refine ⟨t.1,?_⟩
  rw [show v+x-w=v-w+x by abel]; exact t.2.add u
set_option maxHeartbeats 1400000 in
theorem Twin.sub (t : Twin h v w) (u : Twin h x y) : Twin h (v-x) (w-y) := by
  refine ⟨t.1.sub u.1,?_⟩
  rw [show v-x-(w-y) = v-w-(x-y) by abel]
  exact t.2.sub u.2
set_option maxHeartbeats 1400000 in
theorem Twin.br (t : Twin h v w) (u : Twin g x y) :
    Twin (h+g) (bracket v x) (bracket w y) := by
  refine ⟨t.1.br u.1,?_⟩
  rw [show bracket v x - bracket w y = bracket (v-w) x + bracket w (x-y) by
    rw [br_sub_l,br_sub_r]; abel]
  exact ((t.2.br u.left).weaken (by omega)).add ((t.1.br u.2).weaken (by omega))
set_option maxHeartbeats 1400000 in
theorem band_nil (n : ℤ) : Band n (0 : Point k) := by
  intro i
  rw [show jets (0:Point k) i = 0 by apply Prod.ext <;> funext b <;> simp [jets]]
  exact cap_zero _
set_option maxHeartbeats 1400000 in
theorem twin_self (t : Band h v) : Twin h v v := ⟨t,by rw [sub_self];exact band_nil _⟩
set_option maxHeartbeats 1400000 in
theorem Twin.neg_both (t : Twin h v w) : Twin h (-v) (-w) := by
  simpa using (twin_self (band_nil h)).sub t
set_option maxHeartbeats 1400000 in
theorem Twin.expand (u : Twin 0 x y) (t : Band h v) (b d : Point k)
    (hb : Band (-1) b) (hd : Band (-1) d) : Twin h (expanded x b d v) (expAct y v) := by
  have he := u.br (twin_self t)
  rw [zero_add] at he
  have he' := u.br he
  rw [zero_add] at he'
  have e : Twin h (expAct x v) (expAct y v) := ((twin_self t).add he).sub he'
  exact ((e.plus ((hb.br t).weaken (by omega))).plus
    ((hb.br he.left).weaken (by omega))).plus ((hd.br t).weaken (by omega))
set_option maxHeartbeats 1400000 in
def Matched (F G : Point k → Point k) (b : R) :=
  Twin (score b) (F (rootVec _ b)) (G (rootVec _ b))
set_option maxHeartbeats 1400000 in
theorem match_sum {F G : Point k → Point k} (f : Morph F) (g : Morph G)
    (a b c : R) (ha : D a a=1) (hb : D b b=1) (hc : D c c=1) (he : a+b=c)
    (u : Matched F G a) (v : Matched F G b) : Matched F G c := by
  have hn : b ≠ -a := by
    rintro rfl; rw [← he,add_neg_cancel,zeroD] at hc; contradiction
  have h := Twin.br u v
  rw [← score_add,← f.br _ _ (support_root a ha) (support_root b hb),
    ← g.br _ _ (support_root a ha) (support_root b hb),bracket_rr _ _ ha hb,ite_eq_right hn,
    he,ite_eq_left hc,f.smul _ _ (support_root c hc),g.smul _ _ (support_root c hc)] at h
  unfold eps at h
  split at h
  · simpa [Matched] using h
  simpa [Matched] using h.neg_both
end LiuA45.Orbit
end

/- OrbitCaps -/
section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 1900000 in
def five (v : k) : List (Space k) := [(v) • rootVec k q21212221,
  (v) • rootVec k q31212211,
  (v) • rootVec k q31213210,
  (v) • rootVec k q32212111,
  (-v) • rootVec k q32212210]
set_option maxHeartbeats 1900000 in
def lower (s a g l u : k) : List (Space k) := [(a) • rootVec k q21211000,
  (g) • rootVec k q21211110,
  (-g) • rootVec k q21212100,
  (-l) • rootVec k q21211111,
  (l) • rootVec k q21212110,
  (l) • rootVec k q31212100,
  (u) • rootVec k q21212210,
  (u) • rootVec k q31212110,
  (u) • rootVec k q32212100,
  (s) • rootVec k q21212211,
  (s) • rootVec k q31212111,
  (s) • rootVec k q31212210,
  (-s) • rootVec k q32212110]
set_option maxHeartbeats 1900000 in
theorem cap_letter (n : ℤ) (b : R) (z : k) (h : score b ≤ n) : cap n (z • rootVec k b) := by
  refine ⟨fun _ => by simp [rootVec],?_⟩
  intro a _ ha
  have e : a ≠ b := by rintro rfl; omega
  simp [rootVec,e]
set_option maxHeartbeats 1900000 in
theorem total_append (l m : List (Space k)) : total (l++m)=total l + total m := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp [total,ih,add_assoc]
set_option maxHeartbeats 1900000 in
theorem X_twin (s a g l u v : k) :
    Twin 0 (mono 1 (Xform s a g l u v)) (mono 1 (total (five v))) := by
  have he : Xform s a g l u v = total (lower s a g l u) + total (five v) := by
    rw [X_list,← total_append]; rfl
  have hh : cap 213 (total (five v)) := by
    unfold five
    repeat' first | apply cap_add | apply cap_letter; decide | exact cap_zero _
  have hl : cap 212 (total (lower s a g l u)) := by
    unfold lower
    repeat' first | apply cap_add | apply cap_letter; decide | exact cap_zero _
  rw [he,mono_add]
  exact ⟨band_mono 1 213 _ hh,by rw [add_sub_cancel_right];exact band_mono 1 212 _ hl⟩
set_option maxHeartbeats 1900000 in
theorem Y_band (h3 : (3:k)=0) (s a g l u v p q : k) :
    Band (-1) (mono 2 (Yform (rhs2 s (Xform s a g l u v)) p q)) := by
  apply band_mono 2 425
  refine ⟨fun h => by omega,?_⟩
  intro b hb hh
  have hr := ht_range _ hb
  have hi : 2 < b 2 := by unfold score at hh; omega
  have hm := high2_mem b hb hi
  simp only [high2,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · rw [Yform63425321,second63424321 h3,neg_zero]
  · rw [Yform63425421,second63425321 h3,neg_zero]
  · rw [Yform63425431,second63425421 h3,neg_zero]
  · rw [Yform63425432,second63425431 h3,neg_zero]
set_option maxHeartbeats 1900000 in
theorem D_band (d : Space k) : Band (-1) (mono 3 d) := by
  apply band_mono 3 638
  refine ⟨fun h => by omega,?_⟩
  intro b hb hh
  have h := grade_four b hb
  have hr := ht_range b hb
  unfold score at hh
  omega
end LiuA45.Orbit
end

/- OrbitFive -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
def fixup (v : k) := v^2 • rootVec k q63425321
set_option maxHeartbeats 1800000 in
theorem five_high (v : k) : high (five v) := by
  intro x h
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  all_goals apply Above.smul; apply above_root <;> decide
set_option maxHeartbeats 1800000 in
theorem five_correction (v : k) : corr (five v) = -(fixup v) := by
  have he : q31213210 + q32212111 = q63425321 := by decide
  simp +decide only [five,total,corr,br_add_r,br_smul_r,br_smul_l,br_zero_r,bracket_rr,
    ite_true,ite_false,eps,he,smul_zero,add_zero,zero_add]
  simp [fixup,smul_smul,pow_two]
set_option maxHeartbeats 1800000 in
def fiveLetters : List T := [(q21212221,1,1),(q31212211,1,1),(q31213210,1,1),
  (q32212111,1,1),(q32212210,1,-1)]
set_option maxHeartbeats 1800000 in
def sixLetters : List T := fiveLetters ++ [(q63425321,2,1)]
set_option maxHeartbeats 1800000 in
noncomputable def topWord (v : k) := sixLetters.map (letter (C v * X))
set_option maxHeartbeats 1800000 in
theorem top_valid (v : k) : validWord (topWord v) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change D q.1 q.1 = 1
  simp only [sixLetters,fiveLetters,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with (rfl|rfl|rfl|rfl|rfl)|rfl <;> decide
set_option maxHeartbeats 1800000 in
noncomputable def inLie (p : R × PowerSeries k) := p.2 • rootVec (PowerSeries k) p.1
set_option maxHeartbeats 1800000 in
theorem asLie (h3 : (3:PowerSeries k)=0) (w : Wd k) (hw : validWord w) (v : Point k)
    (hv : Supported v) :
    w.foldl step v = (w.map inLie).foldl (fun u x => expAct x u) v := by
  induction w generalizing v with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨a,z⟩ := p
    rw [List.foldl_cons,ih (fun q h => hw q (List.mem_cons_of_mem _ h)) _ (supported_step _ _),
      step_as_exp h3 a (hw (a,z) (by simp)) z _ hv,List.map_cons,List.foldl_cons]
    rfl
set_option maxHeartbeats 1800000 in
theorem asSix (v : k) :
    (topWord v).map inLie = (five v).map (mono 1) ++ [mono 2 (fixup v)] := by
  simp only [five,fixup,List.map_cons,List.map_nil,mono_root]
  simp [topWord,sixLetters,fiveLetters,inLie,letter,val,five,mono_root,fixup,mul_pow]
end LiuA45.Orbit
end

/- OrbitMax -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1500000 in
theorem cancel_correction {x b u : Point k} (hx : Above 2 x) (hb : Above 4 b)
    (hu : Above (-1) u) :
    expAct b (expAct x u + bracket (-b) u) = expAct x u := by
  have e : bracket b (expAct x u + bracket (-b) u) = bracket b u := by
    rw [br_add_r,cent_fixed hx hb hu,br_neg_l,br_neg_r,(hb.br (hb.br hu)).zero (by decide),
      neg_zero,add_zero]
  rw [expAct,e,(hb.br (hb.br hu)).zero (by decide),br_neg_l]
  abel
set_option maxHeartbeats 1500000 in
theorem top_on (h3 : (3:PowerSeries k)=0) (v : k) (u : Point k) (hu : Above (-1) u) :
    (topWord v).foldl step u = expAct (mono 1 (total (five v))) u := by
  have h : high ((five v).map (mono 1)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact mono_above _ (five_high v a ha)
  have he : mono 2 (-(fixup v)) = -(mono 2 (fixup v)) := by
    simpa only [mono_zero,zero_sub] using mono_sub 2 0 (fixup v)
  have hb : Above 4 (mono 2 (fixup v)) :=
    mono_above _ ((above_root q63425321 (by decide) (by decide : 4 ≤ q63425321 2)).smul _)
  rw [asLie h3 _ (top_valid _) _ hu.supp,asSix,List.foldl_append,List.foldl_cons,List.foldl_nil,
    fold_bch h3 _ h hu,(mono_total _ _).1,(mono_total _ _).2,five_correction,
    show (1:ℕ)+1=2 by rfl,he]
  exact cancel_correction (mono_above _ (total_high _ (five_high v)).1) hb hu
set_option maxHeartbeats 1500000 in
theorem match_letter {S : Finset R} (hs : highSet S) (h3 : (3:k)=0)
    (s c2 c3 : k) (t : Fin 7 → k) (b : R) (hb : D b b=1) (hg : -1 ≤ b 2) :
    Matched (fun u => (word (chart S s c2 c3 t)).foldl step u)
      (fun u => (topWord (t 0)).foldl step u) b := by
  have h3' : (3:PowerSeries k)=0 := by simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) h3
  obtain ⟨ha,hx,hy,hd⟩ := chart_decode hs s c2 c3 t
  have hu : Above (-1) (rootVec (PowerSeries k) b) := above_root _ hb hg
  dsimp only [Matched]
  rw [top_on h3' _ _ hu,word_on hs h3' _ ha _ hu,hx,hy,hd]
  exact (X_twin s (t 2) (t 3) (t 4) (s^2*t 1) (t 0)).expand (band_root b) _ _
    (Y_band h3 s (t 2) (t 3) (t 4) (s^2*t 1) (t 0) (t 5) (solve17 s c2 c3 (xc s t) (t 5) (t 1))) (D_band _)
end LiuA45.Orbit
end

/- OrbitOutside -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
def outB := -q63425432
set_option maxHeartbeats 1800000 in
def outC := e 7 - q63425432
set_option maxHeartbeats 1800000 in
def q10101111 : R := ![1,0,1,0,1,1,1,1]
set_option maxHeartbeats 1800000 in
def q10101110 : R := ![1,0,1,0,1,1,1,0]
set_option maxHeartbeats 1800000 in
def q11110000 : R := ![1,1,1,1,0,0,0,0]
set_option maxHeartbeats 1800000 in
def q21102100 : R := ![2,1,1,0,2,1,0,0]
set_option maxHeartbeats 1800000 in
theorem match_out {F G : Point k → Point k} (f : Morph F) (g : Morph G)
    (h : ∀ b, D b b=1 → -1 ≤ b 2 → Matched F G b) :
    Matched F G outB ∧ Matched F G outC := by
  have h0 := match_sum f g (-q21102100) (-q21112221) (-q42214321) (by decide) (by decide)
    (by decide) (by decide) (h _ (by decide) (by decide)) (h _ (by decide) (by decide))
  have h1 := match_sum f g (-q11110000) (-q42214321) (-q53324321) (by decide) (by decide)
    (by decide) (by decide) (h _ (by decide) (by decide)) h0
  exact ⟨match_sum f g (-q10101111) (-q53324321) outB (by decide) (by decide)
    (by decide) (by decide) (h _ (by decide) (by decide)) h1,
    match_sum f g (-q10101110) (-q53324321) outC (by decide) (by decide)
    (by decide) (by decide) (h _ (by decide) (by decide)) h1⟩
set_option maxHeartbeats 1800000 in
theorem score_bound (a : R) (ha : a 2 = -4) (hh : ht a ≤ -28) (v : Point k)
    (hv : Band (score a) v) : bound 0 v := by
  refine ⟨fun _ => by simp,?_⟩
  intro b hb
  apply X_pow_dvd_iff.mpr
  intro n hn
  apply (hv n).2 _ hb
  have e := ht_range _ hb
  have g := grade_four _ hb
  unfold score
  omega
set_option maxHeartbeats 1800000 in
theorem top_coeff (a b : R) (hb : D b b=1) (h : score a + 852 ≤ score b)
    (v w : Point k) (ht : Twin (score a) v w) :
    coeff 4 (v.2 b) = coeff 4 (w.2 b) := by
  have e := (ht.2 4).2 b hb (by omega)
  rw [jsub] at e
  exact sub_eq_zero.mp e
end LiuA45.Orbit
end

/- OrbitCertificate -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def resultAt (a b : R) :=
  (sixLetters.foldl act [(a,0,1)]).filter (fun p => decide (p.1=b))
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem check_out :
    checks [(outB,0,1)] sixLetters = true ∧ checks [(outC,0,1)] sixLetters = true ∧
    resultAt outB q52424321 = [(q52424321,4,1)] ∧
    resultAt outC q53424321 = [(q53424321,4,1)] := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sieve {K : Type} [CommRing K] (z : K) (l : List T) (b : R) :
    ev z l b = ev z (l.filter fun p => decide (p.1=b)) b := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.1=b <;> simp [ev,term,h,ih]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem entry_four (h3 : (3:PowerSeries k)=0) (v : k) (a b : R) (ha : D a a=1)
    (hc : checks [(a,0,1)] sixLetters = true)
    (hr : resultAt a b = [(b,4,1)]) :
    coeff 4 (((topWord v).foldl step (rootVec (PowerSeries k) a)).2 b) = v^4 := by
  let z := C v * X
  have he : rootVec (PowerSeries k) a = (0,ev z [(a,0,1)]) := by
    apply Prod.ext
    · rfl
    funext d
    simp [rootVec,ev,term,val,eq_comm]
  have hval : Valid [(a,0,1)] := by
    intro p hp; obtain rfl := List.mem_singleton.mp hp; exact ha
  rw [he,topWord,(fold_eq z h3 _ _ hval hc).2]
  change coeff 4 (ev z (sixLetters.foldl act [(a,0,1)]) b) = _
  rw [sieve]
  unfold resultAt at hr
  rw [hr]
  simp [ev,term,val,z,mul_pow,← map_pow]
end LiuA45.Orbit
end

/- OrbitEnd -/
section
namespace LiuA45.Orbit
open PowerSeries
variable {k : Type} [Field k] {S : Finset R}
set_option maxHeartbeats 1600000 in
noncomputable def residue (v : Point k) : Space k :=
  ((fun i => constantCoeff (v.1 i)),fun b => if D b b=1 ∧ 0 ≤ b 2 then coeff (b 2).toNat (v.2 b) else 0)
set_option maxHeartbeats 1600000 in
def outside (v w : Point k) :=
  bound 0 v ∧ bound 0 w ∧ ∀ a b : k, a • residue v + b • residue w = 0 → a=0 ∧ b=0
set_option maxHeartbeats 1600000 in
theorem read_four (v : Point k) (b : R) (hr : D b b=1) (hg : b 2=4) :
    (residue v).2 b = coeff 4 (v.2 b) := by simp [residue,hr,hg]
set_option maxHeartbeats 1600000 in
theorem outside_twin (h3 : (3:PowerSeries k)=0) (r : k) (hr : r ≠ 0) (v w : Point k)
    (h : Twin (score outB) v ((topWord r).foldl step (rootVec _ outB)))
    (g : Twin (score outC) w ((topWord r).foldl step (rootVec _ outC))) : outside v w := by
  refine ⟨score_bound outB (by decide) (by decide) _ h.left,
    score_bound outC (by decide) (by decide) _ g.left,?_⟩
  have hv : (residue v).2 q52424321 = r^4 := by
    rw [read_four _ _ (by decide) (by decide),top_coeff _ _ (by decide) (by decide) _ _ h]
    exact entry_four h3 r _ _ (by decide) check_out.1 check_out.2.2.1
  have hw : (residue w).2 q53424321 = r^4 := by
    rw [read_four _ _ (by decide) (by decide),top_coeff _ _ (by decide) (by decide) _ _ g]
    exact entry_four h3 r _ _ (by decide) check_out.2.1 check_out.2.2.2
  have hz : (residue v).2 q53424321 = 0 := by
    rw [read_four _ _ (by decide) (by decide)]
    exact (h.left 4).2 _ (by decide) (by decide)
  intro a b he
  have e (d : R) : a * (residue v).2 d + b * (residue w).2 d = 0 :=
    congrFun (congrArg Prod.snd he) d
  have hb := e q53424321
  rw [hz,mul_zero,zero_add,hw] at hb
  have hb' := (mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hr)
  have ha := e q52424321
  rw [hb',zero_mul,add_zero,hv] at ha
  exact ⟨(mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ hr),hb'⟩
set_option maxHeartbeats 1600000 in
theorem orbit_end (hs : highSet S) (h3 : (3:k)=0) (c : PowerSeries k) (hc : c.order = 1)
    (z : Idx S → k) (hz : ok c z) :
    outside ((word z).foldl step (rootVec _ outB)) ((word z).foldl step (rootVec _ outC)) := by
  obtain ⟨ht,he⟩ := chart_out hs h3 c hc z hz
  let t := readout (coeff 1 c) z
  have hr : t 0 ≠ 0 := by
    intro e
    have ee : t 0*t 1 = 1 := ht
    rw [e,zero_mul] at ee
    exact zero_ne_one ee
  have h3' : (3:PowerSeries k)=0 := by simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) h3
  have hm := match_letter hs h3 (coeff 1 c) (coeff 2 c) (coeff 3 c) t
  change chart S _ _ _ t = z at he
  rw [he] at hm
  have h := match_out (fold_morph h3 (word z) (valid_flat hs z _))
    (fold_morph h3 (topWord (t 0)) (top_valid _)) hm
  exact outside_twin h3' _ hr _ _ h.1 h.2
end LiuA45.Orbit
end



theorem Conjectures.LanglandsBridges.IsolatedE8IntegralOrbit : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (c : PowerSeries k),
      let K := PowerSeries k
      let t := (PowerSeries.X : K)
      let R := Fin 8 → ℤ
      let V := (Fin 8 → K) × (R → K)
      let W := List (R × K)
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let step := fun (v : (Fin 8 → K) × ((Fin 8 → ℤ) → K)) (p : (Fin 8 → ℤ) × K) =>
        let a := p.1
        let z := p.2
        let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : K) * v.1 i
        ((fun i : Fin 8 => v.1 i - z * v.2 (-a) * (a i : K)),
         (fun b : Fin 8 → ℤ =>
           if D b b = 1 then
             v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
               (if D (b - a) (b - a) = 1 then
                 (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
                else 0)
           else 0))
      let root := fun b : R => D b b = 1
      let A : V := (0, fun b =>
        if ∃ i : Fin 8, b = -(e i) then 1
        else if b = ![3,2,2,1,2,1,0,0] then c else 0)
      let θ : R := ![6,3,4,2,5,4,3,2]
      let E := fun a : R => ((0, fun b => if b = a then 1 else 0) : V)
      let act := fun (w : W) (v : V) => w.foldl step v
      let bound := fun (m : ℕ) (v : V) =>
        (∀ i, t ^ m ∣ v.1 i) ∧ ∀ b : R, root b →
          t ^ ((m : ℤ) + b 2).toNat ∣ v.2 b
      let same := fun (u w : W) =>
        ∀ (m : ℕ) (v : V), (bound m (act u v) ↔ bound m (act w v))
      let red := fun (v : V) =>
        ((fun i : Fin 8 => PowerSeries.constantCoeff (v.1 i)),
         (fun b : R => if root b ∧ 0 ≤ b 2
           then PowerSeries.coeff (b 2).toNat (v.2 b) else 0))
      PowerSeries.order c = 1 →
      ∀ S : Finset R,
        (∀ b : R, (b ∈ S ↔ root b ∧ 1 < b 2)) →
        let I := Fin 3 × ↥S
        let Word := fun z : I → k =>
          (List.finRange 3).flatMap (fun j =>
            S.attach.toList.map (fun a =>
              (a.val, PowerSeries.C (z (j,a)) * t ^ (j.val + 1))))
        let ok := fun z : I → k =>
          (∀ (j : Fin 3) (a : ↥S), a.val 2 ≤ (j.val : ℤ) + 1 → z (j,a) = 0) ∧
          bound 0 (act (Word z) A)
        let torus := fun y : Fin 7 → k => y 0 * y 1 = 1
        (∀ u : W, (∀ p ∈ u, root p.1) → bound 0 (act u A) →
          ∃! z : I → k, ok z ∧ same u (Word z)) ∧
        (∃ (F : I → MvPolynomial (Fin 7) k) (G : Fin 7 → MvPolynomial I k),
          let f := fun (y : Fin 7 → k) (a : I) => MvPolynomial.eval y (F a)
          let g := fun (z : I → k) (i : Fin 7) => MvPolynomial.eval z (G i)
          (∀ y : Fin 7 → k, torus y → ok (f y) ∧ g (f y) = y) ∧
          (∀ z : I → k, ok z → torus (g z) ∧ f (g z) = z)) ∧
        ∀ z : I → k, ok z →
          let v := act (Word z) (E (-θ))
          let w := act (Word z) (E (e 7 - θ))
          bound 0 v ∧ bound 0 w ∧
          ∀ a b : k, a • red v + b • red w = 0 → a = 0 ∧ b = 0) := by
  classical
  intro k _ _ _ c K t R V W D
  have hD : D = LiuA45.D := by
    funext a b
    dsimp only [D,LiuA45.D]
    rw [Fin.sum_univ_eight]
  rw [hD]
  intro e step root A θ E act bound same red hc S hs I Word ok torus
  have h3 : (3:k)=0 := by simpa using CharP.cast_eq_zero k 3
  exact ⟨fun u hu hf => LiuA45.Orbit.canonical hs u hu c hc hf,
    LiuA45.Orbit.polynomial_iso hs h3 c hc,LiuA45.Orbit.orbit_end hs h3 c hc⟩
