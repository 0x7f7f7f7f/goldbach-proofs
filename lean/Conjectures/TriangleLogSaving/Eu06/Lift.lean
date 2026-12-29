import Conjectures.TriangleLogSaving.Eu06.Tables
open Finset Real
open scoped Classical
noncomputable section

namespace EU6.Final
variable {Y Q P d T k M : ℕ} {C : Color d → ℕ} {u : Fin d → ℕ}
  {S S' : Side Y Q P d T} {n x : ZMod P}

lemma gated (hx : x ∈ S.pts) : gate Y Q P x := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hi).2.1

lemma odd_val (hQ : Even Q) (hx : x ∈ S.pts) : Odd x.val := by
  rw [← Nat.mod_add_div x.val Q, (gated hx).2.2]
  exact odd_one.add_even (hQ.mul_right _)

lemma graph_sum (hP : 100*Y^2000 < P) (hx : x ∈ graph S S' n) :
    x.val + (n-x).val = n.val := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have hh : x.val + (n-x).val < P := by
    have h₁ := (gated ha).2.1
    have h₂ := (gated hb).2.1
    omega
  rw [← ZMod.val_add_of_lt hh,add_sub_cancel]

lemma graph_range (hP : 100*Y^2000 < P) (hQ : Even Q)
    (h : (graph S S' n).Nonempty) : 2*Y^2000 ≤ n.val ∧ n.val ≤ 4*Y^2000 ∧ Even n.val := by
  obtain ⟨x,hx⟩ := h
  rw [← graph_sum hP hx]
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂,_⟩ := gated ha
  obtain ⟨h₃,h₄,_⟩ := gated hb
  exact ⟨by omega,by omega,(odd_val hQ ha).add_odd (odd_val hQ hb)⟩

lemma sig_mul {N r z : ℕ} (hN : N < Y^6400) (hr : r.Prime) (hy : Y^400 < r) :
    sig N (z*r) = sig N z := by
  ext i
  simp only [sig,mem_filter,mem_Icc]
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => ⟨h.1,h.2.1,dvd_mul_of_dvd_left h.2.2 _⟩⟩
  have hir : i < r := by
    by_contra! hi
    have hp := Nat.pow_le_pow_left (hy.le.trans hi) 16
    rw [← pow_mul] at hp
    exact hN.not_ge (hp.trans h.2.1)
  exact (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.1.1 hir)).symm.dvd_of_dvd_mul_right h.2.2

def small (A : Product Y Q P d T C k) (z : ℕ) (x : ZMod P) : ℕ :=
  z * A.t (A.v x) * A.h (A.v x) * A.r x

lemma small_prod (A : Product Y Q P d T C k) (z : ℕ) (hx : x ∈ A.toSide.pts) :
    small A z x * A.p (A.v x) = z*x.val := by
  unfold small
  rw [(A.dec x hx).1]
  ac_rfl

lemma small_odd (A : Product Y Q P d T C k) {z : ℕ} (hz : Odd z) (hQ : Even Q)
    (hx : x ∈ A.toSide.pts) : Odd (small A z x) := by
  have hs := hz.mul (odd_val hQ hx)
  rw [← small_prod A z hx] at hs
  exact (Nat.odd_mul.mp hs).1

def Pass (Y M : ℕ) : Prop :=
  ∀ n a b p q : ℕ, n ≤ 12*M^16*Y^2000 →
    a*p+b*q=n → Y^2000 ≤ a*p → Y^2000 ≤ b*q →
    p.Prime → Y^1456 < p → p ≤ Y^1460 →
    q.Prime → Y^1376 < q → q ≤ Y^1380 →
    ((a,b),(p,q)) ∈ edges n

def Stamp (Y Q : ℕ) (C : Color d → ℕ) (u : Fin d → ℕ) : Prop :=
  ∀ (n t h r : ℕ) (i : Color d) (j : Fin d),
    2*Y^2000 ≤ n → n ≤ 4*Y^2000 →
    t.Prime → C i * Y^125 < t → t ≤ 2*C i * Y^125 →
    0 < h → h ≤ Y^7 → Nat.Coprime Q h → r.Prime → Y^400 < r →
    wt (u j*n) (u j*t*h*r) = if i j then 1 else -1

lemma label (A : Product Y Q P d T C k) (j : Fin d)
    (hs : Stamp Y Q C u) (hn : 2*Y^2000 ≤ n.val) (hn' : n.val ≤ 4*Y^2000)
    (hN : u j*n.val < Y^6400) (hx : x ∈ A.toSide.pts) :
    wt (u j*n.val) (small A (u j) x) = sign (A.col (A.v x) j) ∧
    sig (u j*n.val) (small A (u j) x) = sig (u j*n.val) (u j*A.t (A.v x)*A.h (A.v x)) := by
  obtain ⟨_,_,_,_,ht,hl,hu,hr,hy,_,hh,hh',hc⟩ := A.dec x hx
  exact ⟨hs _ _ _ _ _ _ hn hn' ht hl hu hh hh' hc hr hy,sig_mul hN hr hy⟩

lemma transport [NeZero P] (A : Product Y Q P d T C 1456) (B : Product Y Q P d T C 1376)
    (hP : 100*Y^2000 < P) (hQ : Even Q)
    (hY : 2 ≤ Y) (hbig : 12*M^16 < Y)
    (hp : Pass Y M) (hs : Stamp Y Q C u)
    (hn : 2*Y^2000 ≤ n.val) (hn' : n.val ≤ 4*Y^2000)
    (j : Fin d) (ho : Odd (u j)) (hu : u j ≤ 3*M^16)
    (H : Finset (ZMod P)) (hh : H ⊆ graph A.toSide B.toSide n)
    (hb : let U := H.filter fun x => A.col (A.v x) j = B.col (B.v (n-x)) j
          let V := H.filter fun x => A.col (A.v x) j ≠ B.col (B.v (n-x)) j
          ∀ v, (U.filter fun x => A.v x = v).card = (V.filter fun x => A.v x = v).card ∧
          (U.filter fun x => B.v (n-x) = v).card = (V.filter fun x => B.v (n-x) = v).card) :
    u j*n.val ≤ 12*M^16*Y^2000 ∧ ∃ U V, Tables (u j*n.val) U V ∧ 2*U.card = H.card := by
  have hz : 0 < u j := by obtain ⟨k,hk⟩ := ho; omega
  have hub : u j*n.val ≤ 12*M^16*Y^2000 := by
    exact (Nat.mul_le_mul hu hn').trans_eq (by ring)
  have hN : u j*n.val < Y^6400 := by
    calc
      _ ≤ _ := hub
      _ < Y*Y^2000 := Nat.mul_lt_mul_of_pos_right hbig (by positivity)
      _ = Y^2001 := (pow_succ' Y 2000).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  let F : ZMod P → Edge := fun x =>
    ((small A (u j) x,small B (u j) (n-x)),(A.p (A.v x),B.p (B.v (n-x))))
  refine ⟨hub, push (F:=F) A.v (fun x => B.v (n-x)) (fun v => A.col v j) (fun v => B.col v j)
    A.p B.p (fun v => sig (u j*n.val) (u j*A.t v*A.h v))
    (fun v => sig (u j*n.val) (u j*B.t v*B.h v)) ?_ ?_ ?_ ?_ hb⟩
  · intro x hx y hy he
    have he' := congrArg (fun e : Edge => e.1.1*e.2.1) he
    change small A (u j) x * A.p (A.v x) = small A (u j) y * A.p (A.v y) at he'
    rw [small_prod A _ (mem_filter.mp (hh hx)).1,small_prod A _ (mem_filter.mp (hh hy)).1] at he'
    exact ZMod.val_injective P (Nat.mul_left_cancel hz he')
  · intro x hx
    obtain ⟨ha,hb'⟩ := mem_filter.mp (hh hx)
    refine ⟨?_,small_odd A ho hQ ha,small_odd B ho hQ hb'⟩
    obtain ⟨_,ha₁,ha₂,ha₃,_⟩ := A.dec x ha
    obtain ⟨_,hb₁,hb₂,hb₃,_⟩ := B.dec (n-x) hb'
    apply hp _ _ _ _ _ hub _ _ _ ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
    · rw [small_prod A _ ha, small_prod B _ hb',← mul_add,graph_sum hP (hh hx)]
    · rw [small_prod A _ ha]
      exact (gated ha).1.trans (Nat.le_mul_of_pos_left _ hz)
    · rw [small_prod B _ hb']
      exact (gated hb').1.trans (Nat.le_mul_of_pos_left _ hz)
  · exact fun x hx => ⟨rfl,label A j hs hn hn' hN (mem_filter.mp (hh hx)).1⟩
  · exact fun x hx => ⟨rfl,label B j hs hn hn' hN (mem_filter.mp (hh hx)).2⟩
end EU6.Final
