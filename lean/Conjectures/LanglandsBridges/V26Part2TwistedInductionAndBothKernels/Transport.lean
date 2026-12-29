import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Scale
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Vanishing

/-! Transport the two induction laws, including their smoothness
conditions, through the change of coordinates. -/
noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

def source (z₀ s₀ : ℂ) (v : G → ℂ) :=
  (∀ a, R.P a → ∀ c, R.spin a s₀ c → ∀ x, v (a*x) = c * R.A z₀ a * v x) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ a, R.near a ε → ∀ x, v (x*a) = v x

def dst (w : ↥R.H → ℂ) :=
  (∀ a : ↥R.H, R.B a → ∀ c, R.spin a R.s c → ∀ x, w (a*x) = c * R.D a * w x) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ a : ↥R.H, R.near a ε → ∀ x, w (x*a) = w x

theorem weight_eq (a : G) : R.setup.weight a = R.A R.z a := by
  simp only [Setup.weight,A,blockDet,uL,uR,R.setup_entry]
  rfl

theorem weight_dest_eq (a : G) : R.setup.destWeight a = R.D a := by
  simp only [Setup.destWeight,Setup.diag,D,R.setup_entry]
  rfl

theorem spin_iff (a : G) (c : ℂ) : R.setup.spin a c ↔ R.spin a R.s c :=
  R.bridge.spin a R.s c

theorem spin_unique (a : G) (ha : R.P a) : ∃! c, R.spin a R.s c := by
  simp only [← R.spin_iff]
  exact R.setup.spin_par a ((R.setup_par _).mpr ha)

theorem upper_unique (a : ↥R.H) (ha : R.B a) : ∃! c, R.spin a R.s c := by
  simp only [← R.spin_iff]
  exact R.setup.spin_upper a.property ((R.setup_upper _).mpr ha)

theorem src_iff (v : G → ℂ) : v ∈ R.setup.S ↔ R.source R.z R.s v := by
  change R.setup.src v ↔ _
  constructor
  · rintro ⟨hv,ε,hε,hs⟩
    obtain ⟨δ,hδ,h⟩ := R.setup_near' ε hε
    refine ⟨?_,δ,hδ,fun a ha => hs a (h a ha)⟩
    intro a ha c hc x
    rw [hv _ ((R.setup_par _).mpr ha),Setup.chi,R.weight_eq,
      R.setup.spin_val ((R.spin_iff _ _).mpr hc)]
  rintro ⟨hv,ε,hε,hs⟩
  obtain ⟨δ,hδ,h⟩ := R.setup_near ε hε
  refine ⟨?_,δ,hδ,fun a ha => hs a (h a ha)⟩
  intro a ha x
  have hc := R.setup.spin_spec (R.setup.spin_par a ha).exists
  rw [Setup.chi,R.weight_eq]
  exact hv a ((R.setup_par a).mp ha) _ ((R.spin_iff _ _).mp hc) x

theorem dst_iff (w : ↥R.H → ℂ) : R.setup.dst w ↔ R.dst w := by
  constructor
  · rintro ⟨hw,ε,hε,hs⟩
    obtain ⟨δ,hδ,h⟩ := R.setup_near' ε hε
    refine ⟨?_,δ,hδ,fun a ha => hs a (h a ha)⟩
    intro a ha c hc x
    refine (hw a ((R.setup_upper _).mpr ha) x).trans ?_
    rw [Setup.out,R.weight_dest_eq,
      R.setup.spin_val ((R.spin_iff _ _).mpr hc)]
  rintro ⟨hw,ε,hε,hs⟩
  obtain ⟨δ,hδ,h⟩ := R.setup_near ε hε
  refine ⟨?_,δ,hδ,fun a ha => hs a (h a ha)⟩
  intro a ha x
  have hc := R.setup.spin_spec (R.setup.spin_upper a.property ha).exists
  rw [Setup.out,R.weight_dest_eq]
  exact hw a ((R.setup_upper _).mp ha) _ ((R.spin_iff _ _).mp hc) x

theorem source_other (z' : ℂ) (hz' : z' ≠ 0) (v : G → ℂ) :
    v ∈ (R.setup.other z' hz').S ↔ R.source z' (-R.s) v := by
  let R' : Raw k G n := { R with
    z := z'
    zne := hz'
    s := -R.s
    sign := by rcases R.sign with h|h <;> simp [h] }
  exact R'.src_iff v

end TJ.Raw
