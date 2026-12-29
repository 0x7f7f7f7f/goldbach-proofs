import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Tactic.FieldSimp
import Conjectures.TriangleLogSaving.Hd01.Coefficients
import Conjectures.TriangleLogSaving.Hd01.Detectors
import Conjectures.TriangleLogSaving.Hd01.Adjust
import Conjectures.TriangleLogSaving.Hd01.Reserve
import Conjectures.TriangleLogSaving.Hd01.Combine

-- CountBounds
section
open Real Filter
noncomputable section
namespace HD01.Bounds

theorem lower {Y M : ℕ} {c : ℝ} (hc : 0 < c) (hcY : 1 / c ≤ (Y:ℝ))
    (hy : 1 ≤ Y) (hl : 1 ≤ log Y)
    (h : c*(Y:ℝ)^2000 ≤ (M:ℝ)*(log Y)^2) : Y^1950 ≤ M := by
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have hc' : 1 ≤ c*(Y:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hcY
  have hp : 0 < (log Y)^2 := pow_pos (by linarith) _
  suffices ((Y:ℝ)^1950) * (log Y)^2 ≤ (M:ℝ)*(log Y)^2 by
    exact_mod_cast le_of_mul_le_mul_right this hp
  calc
    _ ≤ (Y:ℝ)^1950 * (Y:ℝ)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (log_le_self (by positivity)) 2) (by positivity)
    _ ≤ (Y:ℝ)^1999 := by rw [← pow_add]; exact pow_le_pow_right₀ hy' (by decide)
    _ ≤ c*(Y:ℝ)^2000 := by
      have ht := le_mul_of_one_le_left (show 0 ≤ (Y:ℝ)^1999 by positivity) hc'
      rw [mul_assoc,← pow_succ'] at ht
      exact ht
    _ ≤ _ := h

theorem loss {Y M J i k : ℕ} (hik : i+1 ≤ k) {ρ : ℝ} (hρ : 0 < ρ)
    (hY : 160*(J:ℝ)/ρ ≤ Y) (hy : 1 ≤ Y) (hm : Y^k ≤ M) :
    160*(J:ℝ)*((Y^i:ℕ):ℝ) ≤ ρ*(M:ℝ) := by
  have h : 160*(J:ℝ) ≤ ρ*(Y:ℝ) := by rw [mul_comm ρ]; exact (div_le_iff₀ hρ).mp hY
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc, ← Nat.cast_mul,← pow_succ']
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((Nat.pow_le_pow_right hy hik).trans hm)) hρ.le

theorem transfer {Y n M K : ℕ} {c : ℝ}
    (hy : 1 ≤ Y) (hl : 1 ≤ log Y) (hn : Y^2000 ≤ n) (hu : n ≤ K*Y^2000)
    (hc : 0 < c) (hm : c*(Y:ℝ)^2000 ≤ (M:ℝ)*(log Y)^2) :
    c*(n:ℝ) ≤ K*(M:ℝ)*(1+log n)^2 := by
  have hYn : Y ≤ n := (Nat.le_self_pow (by decide) _).trans hn
  have hlog : log Y ≤ 1 + log n :=
    (log_le_log (by positivity) (Nat.cast_le.mpr hYn)).trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ c*((K:ℝ)*(Y:ℝ)^2000) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hc.le
    _ = K*(c*(Y:ℝ)^2000) := by rw [mul_left_comm]
    _ ≤ K*((M:ℝ)*(log Y)^2) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog 2) (by positivity)

theorem convert_score {a b c d ρ M n L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) (hl : 0 < L)
    (h : ρ*M ≤ a*d) (hu : c*n ≤ b*M*L) :
    ρ*c/(a*b)*n/L ≤ d := by
  rw [div_le_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = ρ * (c*n) := by ring
    _ ≤ ρ * (b*M*L) := mul_le_mul_of_nonneg_left hu hρ.le
    _ = b*L*(ρ*M) := by ring
    _ ≤ b*L*(a*d) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end HD01.Bounds
end
end

-- Actual
section
/-! Realize a selected multiplier by the same prime adjustment for all samples. -/
open Finset Real
open scoped Classical
noncomputable section
namespace HD01.Out

variable {Y Z z R d b N ℓ n : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {x : Cell Y Z z D → ℤ} {μ : Fin 4 → ℕ × ℕ → ℝ} {η ε c C ρ : ℝ}

theorem value_eq {m r : ℕ} (h : Ar.Good Y Z z R d b N D S μ η ε c C)
    (hm : m.Prime) (hm' : 4*R < m) (hr : 1 ≤ r)
    (ha : SW.Aligned b d (m*r*N))
    (hb : m*r*(9*(z+2)*(z+2)) ≤ Y) (hl : Y^2000 ≤ m*r*N)
    (hu : m*r*N ≤ Y^2001) (x : Cell Y Z z D → ℤ) :
    form S x (m*r) (Cell.reward (m*r*N)) = ∑ e ∈ S, (x e:ℝ) * Win.g b d r e := by
  refine sum_congr rfl fun e he => ?_
  have hp : 0 < e.topL := Nat.mul_pos (by positivity) e.A.pkt.hpos
  have hq : 0 < e.topR := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) e.fr.zone) (by positivity)) e.B.pkt.hpos
  have ht := (h.thin.shape _ e.rowcol.1).1
  have hs := (h.thin.shape _ e.rowcol.2).1
  obtain ⟨a,a'⟩ := h.stable e he
  rw [e.site_reward h.ybig h.dlow h.thin (Nat.mul_pos hm.pos hr) hb hl hu,
    SW.f_corrected h.bhi hr hp ht hm hm' ha a,
    SW.f_corrected h.bhi hr hq hs hm hm' ha a']
  rfl

def denom (R : ℕ) : ℝ := 2560 * (↑((4*R+2)^2:ℕ) : ℝ)

def ratio (R L Z : ℕ) (ρ c : ℝ) : ℝ := ρ*c / (denom R * (↑(75*(L*Z):ℕ) : ℝ))

theorem ratio_pos {L : ℕ} (R : ℕ) (hl : 1 ≤ L) (hz : 4 ≤ Z)
    (hp : 0 < ρ) (hc : 0 < c) : 0 < ratio R L Z ρ c := by
  unfold ratio denom
  positivity

theorem actual {P W L r : ℕ}
    (h : Ar.Good Y Z z R d b N D S μ η ε c C)
    (hZ : 4 ≤ Z) (hL : 1 ≤ L)
    (hρ : 0 < ρ) (hc : 0 < c)
    (hs : Scale Y (L*Z) W P)
    (hsize : L*(9*(2*Z+2)*(2*Z+2)) ≤ Y) (hbig : 75*(L*Z) ≤ Y)
    (ha : SW.Adjust R b d N L)
    (hr : 1 ≤ r) (hr' : r ≤ (4*R)^2)
    (hx : ∀ e ∈ S, |x e| ≤ 1) (h0 : Margins S x)
    (hg : ρ*S.card ≤ denom R * |∑ e ∈ S, (x e:ℝ) * Win.g b d r e|) :
    ∃ n ≥ Y, Even n ∧ Output n (ratio R L Z ρ c*n/(1+log n)^2) := by
  obtain ⟨m,hp,hpm,hml,hma⟩ := ha r hr hr'
  have hmr : 0 < m*r := Nat.mul_pos hp.pos hr
  have hW := Nat.mul_le_mul_right Z hml
  have hlo : Y^2000 ≤ m*r*N :=
    (Nat.le_mul_of_pos_left _ (show 0 < Z by omega)).trans
      (h.nlo.trans (Nat.le_mul_of_pos_left _ hmr))
  have hh : m*r*N ≤ 75*(L*Z)*Y^2000 := by
    obtain ⟨e,he⟩ := h.ne
    rw [← h.same e he]
    exact e.ceiling hW
  have hu : m*r*N ≤ Y^2001 := by
    refine hh.trans ((Nat.mul_le_mul_right _ hbig).trans_eq ?_)
    rw [mul_comm,← pow_succ]
  have hb : m*r*(9*(z+2)*(z+2)) ≤ Y := by
    have hz := Nat.add_le_add_right h.zhi 2
    exact (Nat.mul_le_mul hml (Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hz)).trans hsize
  have hYn : Y ≤ m*r*N := (Nat.le_self_pow (by decide) Y).trans hlo
  have he := even_iff_two_dvd.mpr (dvd_mul_of_dvd_right
    (dvd_trans (by decide : 2 ∣ 4) h.div4) (m*r))
  refine ⟨_,hYn,he,output h hmr (fun e he => ?_) hx h0 ?_⟩
  · rw [← h.same e he]
    exact e.sites_mem hs hW hmr
  · rw [value_eq h hp hpm hr hma hb hlo hu]
    have ht := Bounds.transfer hs.ypos h.hlog hlo hh hc h.lower
    have hlog := h.hlog.trans (log_le_log (Nat.cast_pos.mpr hs.ypos) (Nat.cast_le.mpr hYn))
    exact Bounds.convert_score (by unfold denom; positivity) (by positivity) hρ
      (pow_pos (by linarith) _) hg ht

end HD01.Out
end
end

-- Chosen
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD01.Out

open Res in
def Ready (ρ : ℝ) (Y : ℕ) : Prop :=
    ∀ {α : Type} [DecidableEq α] (S : Finset α) (l : Fin 4 → α → Tag),
      Y^1950 ≤ S.card → S.card ≤ Y^2001 → (∀ i, (S.image (l i)).card ≤ Y^626) →
      ∃ T : Finset α, ∃ b : Fin 4 → Tag → Tag, T ⊆ S ∧ ρ * S.card ≤ (T.card : ℝ) ∧
        (∀ e ∈ T, ∀ f ∈ T, ∀ i : Fin 4,
          (∀ j, j ≠ i → b j (l j e) = b j (l j f)) → b i (l i e) = b i (l i f)) ∧
        Repairs S T l b (Y^640)

theorem ready : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ s : ℕ in atTop, Ready ρ (2^s) := Res.reserve

def Small (ρ C η : ℝ) : Prop :=
  (65 + 48 * (20000*(8*C/ρ))) * (200*(8*C/ρ)*η^2) ≤ 1/2

theorem small_exists {ρ C : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ Small ρ C η := by
  let A := 8*C/ρ
  let B := (65 + 48*(20000*A)) * (200*A)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let η : ℝ := 1/(2*B+1)
  have hη : 0 < η := by unfold η; positivity
  have h1 : η ≤ 1 := by unfold η; rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : η ≤ 1/(2*B) := one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨η,hη,?_⟩
  change (65 + 48*(20000*A)) * (200*A*η^2) ≤ 1/2
  rw [← mul_assoc]
  change B*η^2 ≤ 1/2
  rw [mul_comm, ← le_div_iff₀ hB]
  exact (show η^2 ≤ η from by nlinarith).trans (by rw [div_div]; exact h2)

variable {Y Z z R d b N : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {η ε c C ρ : ℝ}

theorem choose_table (h : Ar.Good Y Z z R d b N D S μ η ε c C)
    (hρ : 0 < ρ) (hC : 1 ≤ C) (hc : 0 < c) (hsmall : Small ρ C η)
    (hw : SW.Windows ε R) (he : 0 < ε) (hR : 1 ≤ R)
    (hr : Ready ρ Y) (hcY : 1 / c ≤ (Y:ℝ))
    (hy : 160*(↑((4*R+2)^2 : ℕ) : ℝ)/ρ ≤ Y) :
    ∃ x : Cell Y Z z D → ℤ, (∀ e ∈ S, |x e| ≤ 1) ∧ Margins S x ∧
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ (4*R)^2 ∧
        ρ*S.card ≤ denom R * |∑ e ∈ S, (x e:ℝ)*Win.g b d r e| := by
  have h1 : 1 ≤ Y := (by decide : 1 ≤ 200).trans h.ybig
  have hmin := Bounds.lower hc hcY h1 h.hlog h.lower
  obtain ⟨T,B,ht,hsize,hclose,hrep⟩ := hr S Ar.lab hmin h.upper h.labels
  obtain ⟨F,W,hj,hb,hd,hw',hmiss,hback⟩ := Win.detectors h hw he hR
  have hl := Bounds.loss (by decide : 640+1 ≤ 1950) hρ hy h1 hmin
  obtain ⟨a,ha,x,hx,hxl,hxw⟩ :=
    Rounding.score S T Ar.lab B μ F W ρ C η _ _ h.ne hj hrep hl
      hρ (zero_le_one.trans hC) hsmall ht hsize hclose h.nonneg h.total h.triple hb hd hw' hmiss
  obtain ⟨r,hr1,hr2,hg⟩ := hback a ha x hxl
  refine ⟨x,hx,hxl,r,hr1,hr2,hxw.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
  unfold denom
  ring

end HD01.Out
end
end
