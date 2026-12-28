import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkLabels
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrbitSlice

section FileWalkKlStage

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Packet


variable (p : Packet) (g : Step)

def slice := p.pairs.filter fun z =>
  g.d.Coprime (z.1*z.2) ∧ g.a = g.e.gcd z.1 ∧ g.b = g.e.gcd z.2

def lowerF := (Icc 1 p.X).filter fun f => g.d*f ∈ p.F ∧ f.Coprime g.E
def lowerI := (Icc 1 p.X).filter fun m => g.e*m ∈ p.I

def stage : Stage where
  P := p.P
  V := p.V
  J := p.J
  M := p.M
  d := g.d
  e := g.e
  E₁ := g.a
  E₂ := g.b
  F := p.lowerF g
  ω := fun f => p.ω (g.d*f)
  I := p.lowerI g
  a := fun m => p.a (g.e*m)
  pairs := (p.slice g).image g.lower
  w₁ := fun q => p.w₁ (g.lift q)
  w₂ := fun q => p.w₂ (g.lift q)
  ψ := fun q => p.ψ (g.lift q)

structure Data (A ρ Z : ℝ) (k : ℕ) : Prop where
  P : 1 ≤ p.P ∧ p.P ≤ p.X
  V : 1 ≤ p.V ∧ p.V ≤ p.X
  J : 1 ≤ p.J ∧ 8*p.J ≤ p.V
  M : 1 ≤ p.M ∧ p.M ≤ p.X ∧ p.M ≤ A*p.V
  level : ∀ l ∈ p.L, p.V ≤ l ∧ (l:ℝ) ≤ 2*p.V ∧ Squarefree l
  rough : ∀ l ∈ p.L, ∀ r : ℕ, r.Prime → r ∣ l → ρ ≤ r ∧ Z*(p.V/p.J) < r
  F : p.F ⊆ Icc 1 p.X
  small : ∀ f ∈ p.F, (f:ℝ)*p.M*p.J ≤ p.P^2*p.V^3
  I : p.I ⊆ Icc 1 p.X
  row : ∀ m ∈ p.I, p.M ≤ m ∧ (m:ℝ) ≤ 2*p.M ∧ ‖p.a m‖ ≤ 1
  coeff : ∀ z ∈ p.pairs, ‖p.c z‖ ≤ 1
  smooth : ∀ z ∈ p.pairs, Cut k A (p.w₁ z) ∧ Cut k A (p.w₂ z) ∧
    (∀ x, Jet k (p.ψ z) x A) ∧ Restricted (p.ψ z)

structure Active : Prop where
  d : g.d ∈ Icc 1 p.X
  e : g.e ∈ Icc 1 p.X
  row : (g.e:ℝ) ≤ 2*p.M
  scale : (g.d:ℝ)*g.e ≤ 8*p.J*p.V
  div : g.E ∣ g.e

variable {p g} {A ρ Z : ℝ} {k : ℕ} {z : Duo} {f m : ℕ}
lemma Active.dpos (a : p.Active g) : 0 < g.d := (mem_Icc.mp a.d).1
lemma Active.epos (a : p.Active g) : 0 < g.e := (mem_Icc.mp a.e).1

lemma pair_mem (hz : z ∈ p.pairs) : z.1 ∈ p.L ∧ z.2 ∈ p.L ∧ z.1.Coprime z.2 :=
  ⟨(mem_product.mp (mem_filter.mp hz).1).1,(mem_product.mp (mem_filter.mp hz).1).2,
    (mem_filter.mp hz).2⟩

namespace Data
variable (h : p.Data A ρ Z k) (a : p.Active g)
include h

lemma qlower (hz : z ∈ p.pairs) : p.V^2 ≤ ((z.1*z.2:ℕ):ℝ) := by
  obtain ⟨hz₁,hz₂,_⟩ := pair_mem hz
  rw [sq,Nat.cast_mul]
  exact mul_le_mul (h.level _ hz₁).1 (h.level _ hz₂).1
    (le_trans zero_le_one h.V.1) (by positivity)

lemma zpos (hz : z ∈ p.pairs) : 0 < z.1*z.2 := by
  have hV := h.V.1
  have hp : (0:ℝ) < ((z.1*z.2:ℕ):ℝ) := lt_of_lt_of_le (by positivity) (h.qlower hz)
  exact_mod_cast hp

lemma good (hd : 0 < g.d) (he : 0 < g.e) (hz : z ∈ p.slice g) : g.Good z := by
  obtain ⟨hz,hu,hg,hh⟩ := mem_filter.mp hz
  exact ⟨hd,he,h.zpos hz,(pair_mem hz).2.2,hu,hg,hh⟩

include a

lemma s_pos : 0 < (p.stage g).s := by
  have hM := h.M.1
  have hJ := h.J.1
  have hV := h.V.1
  have hd := a.dpos
  have he := a.epos
  change 0 < Real.sqrt (p.M/g.e * (p.J*p.V / ((g.d:ℝ)*g.e)))
  positivity

lemma rs : (p.stage g).r*(p.stage g).s = p.P*p.V^2 / ((g.d:ℝ)*g.e) :=
  div_mul_cancel₀ _ (h.s_pos a).ne'

lemma Y : (p.stage g).Y = p.P^2*p.V^3 / (g.d*p.M*p.J) := by
  have hM := h.M.1
  have hJ := h.J.1
  have hV := h.V.1
  have hd := a.dpos
  have he := a.epos
  rw [Stage.Y,Stage.r,div_pow,Stage.s,Real.sq_sqrt (by
    change 0 ≤ p.M/g.e * (p.J*p.V / ((g.d:ℝ)*g.e));positivity)]
  change (p.P*p.V^2 / ((g.d:ℝ)*g.e))^2 / (p.M/g.e * (p.J*p.V / ((g.d:ℝ)*g.e))) = _
  field_simp

lemma good_pair (hz : z ∈ p.slice g) :
    Stage.GoodPair (p.stage g) ρ Z (g.lower z) := by
  have hg := h.good a.dpos a.epos hz
  obtain ⟨hz₁,hz₂,hc⟩ := pair_mem (mem_filter.mp hz).1
  obtain ⟨h₁,h₂,hs₁⟩ := h.level _ hz₁
  obtain ⟨h₃,h₄,hs₂⟩ := h.level _ hz₂
  refine ⟨?_,?_,?_,hg.qunit,?_⟩
  · change p.V ≤ ((g.lower z).1:ℝ)*g.a ∧ ((g.lower z).1:ℝ)*g.a ≤ 2*p.V
    rw [← Nat.cast_mul,hg.first]
    exact ⟨h₁,h₂⟩
  · change p.V ≤ ((g.lower z).2:ℝ)*g.b ∧ ((g.lower z).2:ℝ)*g.b ≤ 2*p.V
    rw [← Nat.cast_mul,hg.second]
    exact ⟨h₃,h₄⟩
  · exact (Nat.squarefree_mul_iff.mpr ⟨hc,hs₁,hs₂⟩).squarefree_of_dvd hg.qdvd
  intro r hr hd
  rcases hr.dvd_mul.mp (hd.trans hg.qdvd) with h'|h'
  · exact h.rough _ hz₁ _ hr h'
  exact h.rough _ hz₂ _ hr h'

lemma valid : Stage.Valid (p.stage g) p.X A ρ Z k := by
  have hd := a.dpos
  have he := a.epos
  have hM := h.M.1
  have hJ := h.J.1
  refine ⟨h.P,h.V,h.J,h.M,⟨hd,?_⟩,⟨he,a.row⟩,a.div,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (mem_Icc.mp a.d).2
  · change 1/8 ≤ p.J*p.V / ((g.d:ℝ)*g.e)
    rw [le_div_iff₀ (by positivity)]
    linarith [a.scale]
  · intro f hf
    obtain ⟨hf,hf',_⟩ := mem_filter.mp (show f ∈ p.lowerF g from hf)
    obtain ⟨hf₁,hf₂⟩ := mem_Icc.mp hf
    refine ⟨hf₁,by exact_mod_cast hf₂,?_⟩
    rw [h.Y a,le_div_iff₀ (by positivity)]
    have hx := h.small _ hf'
    rw [Nat.cast_mul] at hx
    exact le_trans (le_of_eq (by ring)) hx
  · intro m hm
    obtain ⟨h₁,h₂,h₃⟩ := h.row _ (mem_filter.mp (show m ∈ p.lowerI g from hm)).2
    rw [Nat.cast_mul,mul_comm (g.e:ℝ)] at h₁ h₂
    change p.M/g.e ≤ m ∧ (m:ℝ) ≤ 2*(p.M/g.e) ∧ _
    rw [div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact ⟨h₁,h₂,h₃⟩
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact h.good_pair a hz
  intro q hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
  have hg := h.good hd he hz
  simpa only [stage,hg.identity] using h.smooth _ (mem_filter.mp hz).1

end Data

end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlStage

section FileWalkKlPost

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


namespace Step.Good

variable {g : Step} {z : Duo} (h : g.Good z)
include h

lemma revise (j f m : ℕ) (n : ℤ) (hn : (g.D:ℤ) ∣ n) :
    revised (g.D*j*(z.1*z.2)) (g.d*f) (g.e*m) (g.E*n) g.d g.e =
    kl (j*((g.lower z).1*(g.lower z).2)) f (m*(n/g.D)) /
      ((j*((g.lower z).1*(g.lower z).2):ℕ):ℂ) := by
  have hd := h.dpos
  have he := h.epos
  have hD := h.Dpos
  obtain ⟨t,rfl⟩ := hn
  have ht : (g.E:ℤ)*((g.D:ℤ)*t) = g.d*(g.e*t) := by
    rw [← mul_assoc,mul_comm (g.E:ℤ),← Nat.cast_mul,h.expand,Nat.cast_mul,mul_assoc]
  rw [revised,h.modulus,ht,mul_assoc g.d g.e,
    Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel_left _ he]
  simp only [Nat.cast_mul,Int.mul_ediv_cancel_left _ (by positivity : (g.d:ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by positivity : (g.e:ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by positivity : (g.D:ℤ) ≠ 0)]

end Step.Good

namespace Packet
variable (p : Packet) (g : Step) (z : Duo)

def shortMod : Finset ℕ :=
  (p.moduli.filter fun r : ℕ => g.d*g.e ∣ r*(z.1*z.2)).filter fun r : ℕ =>
    (r:ℝ)*(z.1*z.2) / (p.P*p.V^2) ≤ 64

variable {p g z} {A ρ Z : ℝ} {k : ℕ}

namespace Data
variable (h : p.Data A ρ Z k) (a : p.Active g) (hz : z ∈ p.slice g)
include h a hz

lemma ratio (j : ℕ) :
    (↑(g.D*j:ℕ):ℝ)*(z.1*z.2) / (p.P*p.V^2) =
      (↑(j*((g.lower z).1*(g.lower z).2):ℕ):ℝ) / ((p.stage g).r*(p.stage g).s) := by
  have hg := h.good a.dpos a.epos hz
  have he : (↑(g.D*j:ℕ):ℝ)*(z.1*z.2) = (g.d:ℝ)*g.e*↑(j*((g.lower z).1*(g.lower z).2):ℕ) := by
    exact_mod_cast hg.modulus j
  rw [he,h.rs a,div_div_eq_mul_div]
  ring

lemma mod_mem {j : ℕ} :
    j ∈ Icc 1 ⌊64*(p.stage g).r*(p.stage g).s/(↑((g.lower z).1*(g.lower z).2:ℕ):ℝ)⌋₊ ↔
      g.D*j ∈ p.shortMod g z := by
  have hg := h.good a.dpos a.epos hz
  have hq : (0:ℝ) < (↑((g.lower z).1*(g.lower z).2:ℕ):ℝ) := Nat.cast_pos.mpr hg.qpos
  have hQ : (0:ℝ) < (z.1:ℝ)*z.2 := by exact_mod_cast hg.zpos
  have hP := h.P.1
  have hV := h.V.1
  have hd := a.dpos
  have he := a.epos
  have hs : 0 < (p.stage g).r*(p.stage g).s := by rw [h.rs a];positivity
  have hu : j ≤ ⌊64*(p.stage g).r*(p.stage g).s/(↑((g.lower z).1*(g.lower z).2:ℕ):ℝ)⌋₊ ↔
      (↑(g.D*j:ℕ):ℝ)*(z.1*z.2)/(p.P*p.V^2) ≤ 64 := by
    rw [mul_assoc 64,Nat.le_floor_iff (by positivity),h.ratio a hz j,
      le_div_iff₀ hq,div_le_iff₀ hs,Nat.cast_mul j]
  rw [mem_Icc,hu,shortMod,mem_filter,mem_filter,moduli,mem_Icc,hg.test]
  constructor
  · rintro ⟨hj,hu⟩
    refine ⟨⟨⟨Nat.mul_pos hg.Dpos hj,Nat.le_floor ?_⟩,dvd_mul_right _ _⟩,hu⟩
    apply le_of_mul_le_mul_right _ hQ
    apply ((div_le_iff₀ (by positivity)).mp hu).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Nat.cast_mul] using h.qlower (mem_filter.mp hz).1
  rintro ⟨⟨⟨hj,_⟩,_⟩,hu⟩
  refine ⟨?_,hu⟩
  by_contra hx
  rw [show j = 0 by omega,mul_zero] at hj
  omega

lemma post_change (f m : ℕ) (n : ℤ) (hn : (g.D:ℤ) ∣ n) :
    p.post z g.d g.e (g.d*f) (g.e*m) (g.E*n) =
      completed ((g.lower z).1*(g.lower z).2) (p.stage g).r (p.stage g).s (p.ψ z)
        f (m*(n/g.D)) := by
  have hg := h.good a.dpos a.epos hz
  have hr := (h.smooth _ (mem_filter.mp hz).1).2.2.2
  rw [post,completed]
  rw [← sum_subset (show p.shortMod g z ⊆ _ from filter_subset _ _)]
  · symm
    apply sum_bij (fun j _ => g.D*j)
    · exact fun j hj => (h.mod_mem a hz).mp hj
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hg.Dpos he
    · intro r hr
      have hd := (hg.test r).mp (mem_filter.mp (mem_filter.mp hr).1).2
      exact ⟨r/g.D,(h.mod_mem a hz).mpr (by rw [Nat.mul_div_cancel' hd];exact hr),
        Nat.mul_div_cancel' hd⟩
    intro j _
    rw [hg.revise _ _ _ _ hn,vary,h.ratio a hz]
  intro r hr' h0
  have ho : (r:ℝ)*(z.1*z.2)/(p.P*p.V^2) ∉ Set.Icc (1/4) 64 :=
    fun hi => h0 (mem_filter.mpr ⟨hr',hi.2⟩)
  rw [vary,hr _ ho,mul_zero]

end Data

end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlPost

section FileWalkKlCell

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


lemma sum_band_mul {a : ℕ} {J : ℝ} (ha : 0 < a) (hJ : 0 < J)
    (f : ℤ → ℂ) (hs : ∀ i ∈ band (2*J), f i ≠ 0 → (a:ℤ) ∣ i) :
    ∑ i ∈ band (2*J), f i = ∑ i ∈ band (2*(J/a)), f (a*i) := by
  have hb (i : ℤ) : a*i ∈ band (2*J) ↔ i ∈ band (2*(J/a)) := by
    rw [mem_band (by positivity),mem_band (by positivity),Int.cast_mul,Int.cast_natCast,
      abs_mul,Nat.abs_cast,mul_comm (a:ℝ),← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : (band (2*J)).filter (fun i => (a:ℤ) ∣ i) ⊆ band (2*J) := filter_subset _ _
  rw [← sum_subset he (fun i hi ht => by
    by_contra hn
    exact ht (mem_filter.mpr ⟨hi,hs i hi hn⟩))]
  symm
  apply sum_bij (fun (i : ℤ) _ => (a : ℤ)*i)
  · exact fun i hi => mem_filter.mpr ⟨(hb i).mpr hi,dvd_mul_right _ _⟩
  · exact fun i _ j _ he => mul_left_cancel₀ (by positivity : (a:ℤ) ≠ 0) he
  · intro i hi
    obtain ⟨hin,v,rfl⟩ := mem_filter.mp hi
    exact ⟨v,(hb v).mp hin,rfl⟩
  exact fun _ _ => rfl

lemma rescale {a : ℕ} (_ha : 0 < a) (i : ℤ) (J : ℝ) :
    (↑(a*i:ℤ):ℝ)/J = i/(J/a) := by
  rw [Int.cast_mul,Int.cast_natCast,div_div_eq_mul_div]
  ring

namespace Packet
variable {p : Packet} {g : Step} {z : Duo} {A ρ Z : ℝ} {k : ℕ}

lemma cell_eq (p : Packet) (z : Duo) (d e f m : ℕ) :
    p.cell z d e f m =
      ∑ i ∈ band (2*p.J), p.w₁ z (i/p.J) *
        ∑ j ∈ band (2*p.J),
          if det z.1 z.2 i j ≠ 0 ∧ (↑(d*e:ℕ):ℤ) ∣ det z.1 z.2 i j
          then p.w₂ z (j/p.J) * p.post z d e f m (det z.1 z.2 i j) else 0 := by
  simp only [cell,jband,filter_filter,sum_filter]

namespace Data
variable (h : p.Data A ρ Z k) (a : p.Active g) (hz : z ∈ p.slice g)
include h a hz

lemma cell_change (f m : ℕ) :
    p.cell z g.d g.e (g.d*f) (g.e*m) = (p.stage g).cell (g.lower z) f m := by
  have hg := h.good a.dpos a.epos hz
  have hJ := zero_lt_one.trans_le h.J.1
  rw [cell_eq,Stage.cell]
  rw [sum_band_mul hg.apos hJ]
  · apply sum_congr rfl
    intro i _
    change p.w₁ z _ * _ = p.w₁ (g.lift (g.lower z)) (i/(p.J/g.a)) * _
    rw [hg.identity,rescale hg.apos]
    apply congrArg (fun x : ℂ => p.w₁ z (i/(p.J/g.a)) * x)
    rw [sum_band_mul hg.bpos hJ]
    · rw [sum_filter]
      apply sum_congr rfl
      intro j _
      change _ =
        if det (g.lower z).1 (g.lower z).2 i j ≠ 0 ∧
          (g.D:ℤ) ∣ det (g.lower z).1 (g.lower z).2 i j then
            p.w₂ (g.lift (g.lower z)) (j/(p.J/g.b)) *
            completed ((g.lower z).1*(g.lower z).2) (p.stage g).r (p.stage g).s
              (p.ψ (g.lift (g.lower z))) f
              (m*(det (g.lower z).1 (g.lower z).2 i j / g.D)) else 0
      simp only [hg.condition,hg.identity,rescale hg.bpos]
      split
      · rename_i hh
        rw [hg.determinant,h.post_change a hz _ _ _ hh.2]
      rfl
    intro j _ hn
    split at hn
    · rename_i hd
      exact (hg.masks hd.2).2
    exact (hn rfl).elim
  intro i _ hi
  have hn := right_ne_zero_of_mul hi
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hn
  split at hj
  · rename_i hd
    exact (hg.masks hd.2).1
  exact (hj rfl).elim

end Data

end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlCell

section FileWalkKlEntry

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


lemma bounds_of_mul {X d m : ℕ} (hd : 0 < d) (hm : d*m ∈ Icc 1 X) : m ∈ Icc 1 X := by
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hm₁,(Nat.le_mul_of_pos_left m hd).trans hm₂⟩

lemma quotient_sum {S T : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (ht : ∀ m, m ∈ T ↔ d*m ∈ S) (f : ℕ → ℂ) :
    ∑ m ∈ S with d ∣ m, f m = ∑ m ∈ T, f (d*m) := by
  symm
  apply sum_bij (fun m _ => d*m)
  · exact fun m hm => mem_filter.mpr ⟨(ht m).mp hm,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨hin,m,rfl⟩ := mem_filter.mp hn
    exact ⟨m,(ht m).mpr hin,rfl⟩
  exact fun _ _ => rfl

namespace Packet
variable {p : Packet} {g : Step} {z : Duo} {A ρ Z : ℝ} {k : ℕ}

namespace Data
variable (h : p.Data A ρ Z k) (a : p.Active g) (hz : z ∈ p.slice g)
include h a

lemma i_iff (m : ℕ) : m ∈ (p.stage g).I ↔ g.e*m ∈ p.I := by
  change m ∈ p.lowerI g ↔ _
  rw [lowerI,mem_filter]
  exact ⟨And.right,fun hm => ⟨bounds_of_mul a.epos (h.I hm),hm⟩⟩

include hz

lemma f_iff (f : ℕ) : f ∈ (p.stage g).terms (g.lower z) ↔ g.d*f ∈ p.freq z := by
  have hg := h.good a.dpos a.epos hz
  have he : (g.d*f).Coprime (z.1*z.2) ↔
      f.Coprime g.E ∧ f.Coprime ((g.lower z).1*(g.lower z).2) := by
    rw [Nat.coprime_mul_iff_left,and_iff_right hg.unit,← hg.level,
      Nat.coprime_mul_iff_right,and_comm]
  change f ∈ (p.lowerF g).filter _ ↔ _
  rw [lowerF,mem_filter,mem_filter,freq,mem_filter,he]
  exact ⟨fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩,fun hf =>
    ⟨⟨bounds_of_mul a.dpos (h.F hf.1),hf.1,hf.2.1⟩,hf.2.2⟩⟩

lemma entry_change :
    p.entry z g.d g.e = (p.stage g).value (g.lower z) := by
  rw [entry,Stage.value,quotient_sum a.dpos (h.f_iff a hz)]
  apply sum_congr rfl
  intro f _
  rw [quotient_sum a.epos (h.i_iff a)]
  apply congrArg (fun t : ℂ => p.ω (g.d*f) * t)
  apply sum_congr rfl
  intro m _
  exact congrArg (fun x : ℂ => p.a (g.e*m) * x) (h.cell_change a hz f m)

end Data

lemma lower_mass (a : p.Active g) :
    (p.stage g).mass ≤ Stage.sliceMass p.F p.ω g.d := by
  have he : (p.lowerF g).image (fun f => g.d*f) ⊆ p.F.filter (fun f => g.d ∣ f) := by
    intro n hn
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hf).2.1,dvd_mul_right _ _⟩
  unfold Stage.sliceMass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => norm_nonneg _))
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left a.dpos h)]
  exact le_rfl

lemma lower_energy (a : p.Active g) {T : ℝ} (hT : 0 ≤ T) (hw : ∀ f ∈ p.F, ‖p.ω f‖ ≤ T) :
    (p.stage g).energy ≤ T * Stage.sliceMass p.F p.ω g.d := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower_mass a) hT)
  rw [Stage.energy,Stage.mass,mul_sum]
  apply sum_le_sum
  intro f hf
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hw _ (mem_filter.mp (show f ∈ p.lowerF g from hf)).2.1)
    (norm_nonneg _)

lemma lower_energy_sq (a : p.Active g) :
    (p.stage g).energy ≤ (Stage.sliceMass p.F p.ω g.d)^2 := by
  have hm : 0 ≤ (p.stage g).mass := sum_nonneg fun _ _ => norm_nonneg _
  apply le_trans _ (pow_le_pow_left₀ hm (lower_mass a) 2)
  rw [Stage.energy,Stage.mass,sq,sum_mul]
  apply sum_le_sum
  intro f hf
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun _ _ => norm_nonneg _) hf) (norm_nonneg _)

end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlEntry

section FileWalkKlBlock

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Packet


variable {p : Packet} {g : Step} {z : Duo} {A ρ Z : ℝ} {k : ℕ} {d e : ℕ}

lemma entry_unit (he : p.entry z d e ≠ 0) : d.Coprime (z.1*z.2) := by
  obtain ⟨f,hf,_⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  exact (mem_filter.mp hf).2.of_dvd_left hd

namespace Data
variable (h : p.Data A ρ Z k)
include h

lemma det_bound (hz : z ∈ p.pairs) {i j : ℤ} (hi : i ∈ band (2*p.J))
    (hj : j ∈ band (2*p.J)) :
    |(↑(det z.1 z.2 i j):ℝ)| ≤ 8*p.J*p.V := by
  have hJ := h.J.1
  have hi' := (mem_band (by positivity)).mp hi
  have hj' := (mem_band (by positivity)).mp hj
  have hl := h.level _ (pair_mem hz).1
  have hr := h.level _ (pair_mem hz).2.1
  rw [det,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact (add_le_add (mul_le_mul hi' hr.2.1 (by positivity) (by positivity))
    (mul_le_mul hj' hl.2.1 (by positivity) (by positivity))).trans_eq (by ring)

lemma active (hz : z ∈ p.slice g) (hd : g.d ∈ Icc 1 p.X) (he : g.e ∈ Icc 1 p.X)
    (hne : p.entry z g.d g.e ≠ 0) : p.Active g := by
  have hg := h.good (mem_Icc.mp hd).1 (mem_Icc.mp he).1 hz
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨m,hm,hm'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hf)
  obtain ⟨hm,hme⟩ := mem_filter.mp hm
  have hm₀ : 0 < m := (mem_Icc.mp (h.I hm)).1
  have hrow := (Nat.cast_le.mpr (Nat.le_of_dvd hm₀ hme)).trans (h.row m hm).2.1
  refine ⟨hd,he,hrow,?_,hg.div⟩
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hm')
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hi')
  obtain ⟨hj,hij⟩ := mem_filter.mp hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hij)
  apply le_trans _ (h.det_bound (mem_filter.mp hz).1 hi hj)
  simpa [Int.natAbs_natCast] using (Nat.cast_le (α := ℝ)).mpr hl

lemma slice_eq (a : p.Active g) :
    ∑ z ∈ p.slice g, ‖p.entry z g.d g.e‖ = (p.stage g).total := by
  change _ = ∑ q ∈ (p.slice g).image g.lower, ‖(p.stage g).value q‖
  rw [sum_image]
  · exact sum_congr rfl fun z hz => congrArg norm (h.entry_change a hz)
  intro z hz t ht he
  exact (h.good a.dpos a.epos hz).identity.symm.trans
    ((congrArg g.lift he).trans (h.good a.dpos a.epos ht).identity)

lemma block_le (_hd : d ∈ Icc 1 p.X) (he : e ∈ Icc 1 p.X) :
    ‖p.block d e‖ ≤ ∑ a ∈ e.divisors, ∑ b ∈ e.divisors,
      ∑ z ∈ p.slice ⟨d,e,a,b⟩, ‖p.entry z d e‖ := by
  let S := p.pairs.filter fun z => d.Coprime (z.1*z.2)
  have he' : 0 < e := (mem_Icc.mp he).1
  have hs : S ⊆ p.pairs := filter_subset _ _
  have ht (z : Duo) (_hz : z ∈ S) : (e.gcd z.1,e.gcd z.2) ∈ e.divisors ×ˢ e.divisors :=
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,he'.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,he'.ne'⟩⟩
  unfold block
  rw [← sum_subset (f := fun z => p.c z * p.entry z d e) hs (fun z hz hn => by
    rw [show p.entry z d e = 0 from by
      by_contra h0
      exact hn (mem_filter.mpr ⟨hz,entry_unit h0⟩),mul_zero])]
  apply le_trans (b := ∑ z ∈ S, ‖p.entry z d e‖)
  · apply norm_sum_le_of_le
    intro z hz
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.coeff _ (hs hz))
  rw [← sum_fiberwise_of_maps_to ht,sum_product]
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply congrArg (fun T : Finset Duo => ∑ z ∈ T, ‖p.entry z d e‖)
  ext z
  simp only [slice,S,mem_filter,Prod.mk.injEq]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2,h.2.1.symm,h.2.2.symm⟩
  exact fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.1.symm,h.2.2.2.symm⟩

end Data

def cost (p : Packet) (d e : ℕ) :=
  (1/(e:ℝ)) * (Stage.sliceMass p.F p.ω d + Real.sqrt (Stage.sliceMass p.F p.ω d / d))

lemma cost_nn (p : Packet) (d e : ℕ) : 0 ≤ p.cost d e :=
  mul_nonneg (by positivity) (add_nonneg (Stage.sliceMass_nonneg _ _ _) (Real.sqrt_nonneg _))

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma Data.pack_le (h : p.Data A ρ Z k) {R : ℝ} (hr : 0 ≤ R)
    (hs : ∀ g : Step, p.Active g → (p.stage g).total ≤ R * p.cost g.d g.e) :
    ‖p.original‖ ≤ R *
      ∑ d ∈ Icc 1 p.X, ∑ e ∈ Icc 1 p.X, ∑ _ ∈ e.divisors, ∑ _ ∈ e.divisors, p.cost d e := by
  rw [block_eq p (fun _ hz => h.zpos hz) h.F h.I,pack]
  simp only [mul_sum]
  apply norm_sum_le_of_le
  intro d hd
  apply norm_sum_le_of_le
  intro e he
  rw [norm_mul]
  have hμ : ‖(μ d:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  apply (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
  apply (h.block_le hd he).trans
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  let g : Step := ⟨d,e,a,b⟩
  by_cases hn : ∃ z ∈ p.slice g, p.entry z d e ≠ 0
  · obtain ⟨z,hz,hne⟩ := hn
    have hg := h.active hz hd he hne
    exact (h.slice_eq hg).le.trans (hs g hg)
  apply le_trans _ (mul_nonneg hr (cost_nn p d e))
  exact le_of_eq (sum_eq_zero fun z hz => norm_eq_zero.mpr
    (not_not.mp (fun h' => hn ⟨z,hz,h'⟩)))

end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlBlock
