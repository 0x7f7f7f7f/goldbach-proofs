import Conjectures.TriangleLogSaving.Rq10.Pages

/- Two free coordinates determine any function on the 171 points with
   zero sum on each row. The coefficients below reduce e_x modulo rows
   to the combination of e_4 and e_6 described by the two RG02 labels.
   The matrix argument follows the parity calculation in Rt09. -/

noncomputable section
namespace Crossing
open Finset PhaseRows JR11Code JG11

def column (i : ℕ) : ℕ :=
  ([0x97fa144398006401c2420509defff4fed24ca2a508,
    0x813044818122e4a8b15945cddedf35ff0100000000,
    0x501e90043a000a508e379cdccd4fff59dfd21401820,
    0x66b8107a3882aa11b0440010080a2c115d30c094000,
    0x490690183882ec413442089c480a3f115d121401820,
    0x121ca54c0102844bbe71940000120ca00d24cabe508,
    0x5b0114221202cc5a490208d09defff076d22d4b4108,
    0x414a354032bc2c5ac422289c480bec115d121421928,
    0x5148105c1290ec4b2679f64cc547df589d140a0bc20,
    0x521825700b82a45ba675940000000010101d2a2a508,
    0x514e90041b02485a512228dccd4c335ff0161e2bd28,
    0x15a10003002884a9711b40c400000101d100001820,
    0xa45943612802a181f11b56295e5d35eb034cabe508,
    0x1142b50a44d200405233bc9c4809e01150121421928,
    0x362357c1382881ad317bcdccc0a3f014d061e0bc27,
    0x535135b3b992a80a9a31b4509dedf35ff030c0b4108,
    0x1a7a351a3882eaee92139cd08d4df349c022d4b4108,
    0x4106902e0901134a8824004cc545d35890140a0bc20,
    0x922345a0310e65a9c22089c480a2c115d161e21928,
    0x121c80683b904e516544000c4003cc000d22d495820,
    0x196b04442012e6405f35201018a9e01770140a0a400,
    0x936ef1219022c4133539cc094a21f163d121400000,
    0x437c802a2a1262184006288d63460c589d32d495820,
    0x495b04561b00081ad717bcc095e4334fe0061e0a400,
    0x43211e1802ee4baf57bc8010a0001630161e0a400,
    0x4307a13c32000c5b3b739cccd5e7df4ead26debfd28,
    0xb6b212e0300c65b6373bcccd5e61f4ead26de9fc20,
    0x530f843a01802201254208dcddedf35ff032d495820,
    0x4032110a31802e00db139c800001c00000061e00800,
    0x531fa1701112a841a960004cd5e5d34ea022d4b4928,
    0x4016ca4022102010502208d09ca9f30760021460108,
    0x435fa0720b80861bb4c2289c58a820177036df95820,
    0x42682536032c4411ab77bc8c414400589036debfd2a,
    0x534fa1302392c2509900201018a8201770100000004,
    0x197eb55a1182864a4d20200c4003cc000d20c021828,
    0x185131482812400b7546288010a1c00620021401928,
    0x493fa11e2a82061057379cccd5e61f589d33d4b5928,
    0x4b33046a0a00625b3771941c58aa2c076028c0b5928,
    0x111a00480100021add0a4a90080bec014d020420108,
    0x11fa5cf9192080a0406088010a20c062d041e0a400,
    0x104e907e38106eeecda400408544135890140a0a480,
    0x5fb1423900aa008735b4508d4fff59dd3dea9e600,
    0x4251b16e5c428641e440201c58abec076d24caafd28,
    0x1337a1763a10885b7d40001018a9c01630140aaa508,
    0x11a005e1100081ac40a4a90080bec014d021422108,
    0xa7fa0620100200a5b13bc9c58abec177d32d49d820,
    0x4a40002e2000844a1804201c480a3f014d24c29fc20,
    0x130fa0283b806811ef51000c50a3cc163d34c0b5928,
    0x4116b5040b12ec5b3062088c4000000620069e0bc20,
    0x4c80000982440122512010080a2c014d200000000,
    0x64f9044e22828a0bbf55b4509defff5fed140a0a400,
    0x1350000021820caffe71945ccd4e3f49dd30c0b5928,
    0xb23041012008cb45822288c50a1c01630b6debfd28,
    0x23b21243a900e120400000d73e5c05eb234ca9fc20,
    0x340006c39904c41eb77bcdccd4e3f47ed26debfd28,
    0x1064800e10822e01ac62bcc08544130880061e2a508,
    0x4b16900e2382e211e351941c4819e0b05034ca9fc20,
    0x5157a13a30817d0a0213bc9018aa0c076d021420108,
    0x4075941a3b92041b7464200c50a080163030c001820,
    0x1216b52c1b800e10c6179cdccd4f3f59dd36debe508,
    0xa6480422902a0404f13bc9c480bec814d22d495820,
    0x182694879012ae004e1194100819e00140040a0a400,
    0x1a6f846a2a10e01a9d0228ccd5e5d15eb030c0b5928,
    0x4217a1663a80ca101f139c8011e61c4ead061e2a50f,
    0x501784542292e41132539cc095e7df4eabc21400000,
    0xa38257e2b90a050480608dccd4e3f49c526de9fc20,
    0x245946223922e5b744228d0bdee3f5ffd121494000,
    0x4055b14428126449a375b4519caa3f177d140a2bd28,
    0x135b21201a3c8c5bad40201c58a820056020c095820,
    0x4023044e19908a43784608d1bea9f31370161e0a400,
    0x6691043a209044520c20002c50a20c062d20c095820,
    0x4910005c2080a643e3739dd1ae0bff115d161e2a508,
    0xa3a100c10022a40c02208ccc5541be88026de9fc20,
    0x193f845e3900c80a4615944095e6134ea0040a2a508,
    0x4a2a00762882e0412f57dc9c480a2c014d26debfd28,
    0x5a27a11a2b11f10b2e5d941c58a820177030c0b5928,
    0x1b1b04740990c201de739c8011e7cc4ead061e0a407,
    0x7f84163a108a1a7f55b44095e5d30620040a0a400,
    0x1b07842228126240c520001c59ac204fed20c095820,
    0x1253043a0b9204513e71b41c59aa2c076d20c0b5928,
    0x204a51432104e313060200c4001c0589034cabfd28,
    0x433ca532009286ca4426088c4003cc000d22d4b5928,
    0x1a3b0416003e70404a35941c58a9e0076024ca9fc20,
    0x497825423a036c512371b410080a2c115d100020108,
    0x5347846e231006196960212e58a1c0163034cabfd28,
    0x4241317e211280400713bc8c58a82017701b3421928,
    0x191321523a022c1b2255941098a8200760000020108,
    0x1150007a13833d5b316420400147cc589d100020108,
    0x195fa15c0188420a1d04201018aa0c062d040a0a400,
    0x1014804a1832ee00992000408545d3488d000020108,
    0x493db13e1680ee5a8820004095f7dffebd140a2a508,
    0x96400446110660a5f11b410080bec014d040a0a400,
    0x4067a50b18804a405824200010a20c5ebd100000000,
    0x4874a5842b12c05b244020000000001010140a0a400,
    0x5248257c10ae8e0a4126208c4003cc101d36debfd28,
    0x1b64a54e210006ef7253944cc5461f488d24cabfd28,
    0x132d94203990cc012862188c50a20c163d32d4b4108,
    0x43530402089117417466a88c50a3cc062d22d4b5928,
    0x4a1f8432002ec40a4c30000c50a3cc163d30c0b5928,
    0x37c003c56520e508515b41c480820014024cabfd28,
    0xb083d660010a2012444005cddedf35ff034cabe508,
    0x597ce18fb89208000633bc90094fec49cd061e0a400,
    0xf30007a12002c0083379cd08c09f30140021400007,
    0x635cca6e2002224ad337bcdcdcabff076d26de9fc20,
    0x126a253839028e412271b41c582a2c076fe4cabfd28,
    0x126a5502390821a98200010180a2c014d021400000,
    0x21e90601980aa4b23579c94080a2c014022d4b4108,
    0x420c807e2a900451e84400044003ec014d24cabfd28,
    0x192a10021b022250dc20004cc5461f488d20c001820,
    0x93b215611006c0b73739cc095e61f4eafc21420108,
    0x4153204612922c1ba373bcd09defff4fefc21400000,
    0xb3c252620028601e440004cc544135892f0c095820,
    0x36f225281882ce1a9613bcdccd4df359d032d495820,
    0x3ccd84540190245b3657bcc095e7df5ebd161e0a400,
    0x3da6805e1010ec5086139c800000001010161e2a508,
    0x1064a55a0380a05ade31b41c480bff014d20c095820,
    0xa4321381a100e5b6440201c58a9f3076020c0b5928,
    0x32b043e1382065b63539cdcddee2c4fed26debfd28,
    0x4075943a33926e11ab73bc8010b000a620021420108,
    0x309311e2b02061163579cccd5f61ffebd36debfd28,
    0x486594202082c04b6060200010b3ccb63d100020108,
    0x5955a1500a90e6109a17bc8010a3cc4ead021400000,
    0x4b4b04383312e8408c00204cd5e413062020c095820,
    0x4304a5203a2ee85bef75940c4001c0000020c095820,
    0x5240006601bec4417af7bcccc54413488026debfd28,
    0x1a2680662312e00ade1dd60c4003cc101d34ca9fc20,
    0x301212a0880865a133bdeccd5e5d34ea022d495820,
    0x582a00480210e44ac528424085461f589d100000000,
    0x23690620a82001a002608dccd4df349c00f3e2bd28,
    0x5b2690720912660b3944000c40000000000d2a0bc20,
    0x420a357a2a0024508315945ccd4fff59dd1d2a0bc20,
    0x87f844a0b92e4116377bc9018abec014d021400000,
    0x5a6ca53a1190200a0e35b41c480820014d20c0b5928,
    0x4278002c3a920e584c04212e4003cc000d24cabfd28,
    0x482480461392ee18142209f28d4c3349c0061e0a400,
    0x5367847e0b9086524920212e50a1c0062024cabfd28,
    0x1b04806c1b92cc181104012e40020c101d34ca9fc20,
    0x414ba1667cd08a00db33bcd09dee3f4fed061e2a508,
    0x923a10274d02e008f15940010a0000620000020108,
    0x597c250465402401614228d08d4c3349c0061e0a400,
    0x1808004c3880ce4be160004cc40013000024ca9fc27,
    0x485b04460312a0104b17bcccd4a013163036debfd2f,
    0x5807a1401182ea0016379cccd4a1d3163032d495827,
    0x4878219d8a9200100711b4408547df488d040a0a400,
    0x31821bfa090e2009335940c400000101034cabfd28,
    0x511480280b0222beda35b4508d4c3349c0000020108,
    0x1974a578229026b4d2379c800001c00000021400000,
    0x137f841038000ca6de15945cddec335ff030c0b5928,
    0x1b6a000e2a91175bb140201c58a820076024ca9fc20,
    0x506800640993f54ba655b4000000001010140a2a508,
    0x1210017a2a80041a5e379cccc54413589036deb5928,
    0x5b7001243392a8105a17bc9c4809e0115032d49fc20,
    0x1a6fa03411108e0a8102289c58aa2c177d32d49fc20,
    0x1b1025322380465a9526289c480a2c014d20c095820,
    0x183b251a38002e4b7a779c9018a9e01770100000000,
    0x5878001c2a90e411b353288000020c000d021400000,
    0x4040005c2190a44bb560b4408545d35890140a0a400,
    0xa77842c1b82a8113a71201c58aa2c177d34ca9fc20,
    0x525a6f6e2b10205b6a57bcccd4a1d3062026de9fc20,
    0x24eca281382ea1b3444200c51e7cc5ebd30c0b5928,
    0x5a42106819820e03a164204de60013101030c0b5928,
    0x4b5784383b0068525822288d73e4004ea022d4b5928,
    0x90c80440212825858200051ae09f31150140a0a400,
    0x4077a11c039000112775b4509dedd34ea0040a0a400,
    0x5840254a11924a00192228900808000000021400000,
    0x4808000633906e11fc6208d08d4c3349c0061e0a400,
    0x0,
    0x185b040238906e4b3a75b41018a8201770100020108,
    0x1a70003209928401ad46289c480a2c115d32d495820,
    0x244a53a0282a0105f15b44cc401d3101030c095820,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0] : List ℕ).getD i 0
def accum (y : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun i a => (if (incident y).testBit i then column i else 0) ^^^ a) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 28000000 in
lemma incidence : ∀ y ∈ D, accum y (List.range 175) =
    unit y ^^^ ((if y = 4 then RGTwo.v0 else 0) ^^^ (if y = 6 then RGTwo.v1 else 0)) := by
  decide +kernel

lemma accumEval {y : ℕ} (hy : y ∈ D) (x : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (accum y l) x = ∑ i ∈ l.toFinset, if y ∈ row i then dig (column i) x else 0 := by
  induction l with
  | nil => simp [accum, digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    change dig ((if (incident y).testBit i then column i else 0) ^^^ accum y l) x = _
    rw [digit_xor, ih hnd]
    simp only [incident_iff hy]
    split <;> simp [digit_zero]

lemma trioDigit {y : ℕ} (hy : y ∈ D) (x : ℕ) :
    (∑ i ∈ range 175, if y ∈ row i then dig (column i) x else 0) =
      (if y = x then (1:K) else 0) +
        ((if y = 4 then dig RGTwo.v0 x else 0) + (if y = 6 then dig RGTwo.v1 x else 0)) := by
  have hh := accumEval hy x (List.range 175) List.nodup_range
  rw [List.toFinset_range, incidence y hy] at hh
  rw [← hh, digit_xor, digit_xor,digit_unit]
  by_cases h4 : y = 4 <;> by_cases h6 : y = 6 <;> simp [h4,h6,digit_zero]

lemma parity (b : ℕ → K) (hb : ∀ i ∈ range 175, ∑ y ∈ row i, b y = 0)
    {x : ℕ} (hx : x ∈ D) :
    b x + (dig RGTwo.v0 x * b 4 + dig RGTwo.v1 x * b 6) = 0 := by
  calc
    _ = ∑ y ∈ D, ((if y = x then (1:K) else 0) +
        ((if y = 4 then dig RGTwo.v0 x else 0) + (if y = 6 then dig RGTwo.v1 x else 0))) * b y := by
      have h4 : 4 ∈ D := by decide
      have h6 : 6 ∈ D := by decide
      simp [add_mul, ite_mul, sum_add_distrib, hx, h4, h6]
    _ = ∑ y ∈ D, ∑ i ∈ range 175, if y ∈ row i then dig (column i) x * b y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [← trioDigit hy x, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum]
      have he : D.filter (fun y => y ∈ row i) = row i := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [he,hb i hi,mul_zero]

lemma sameTone {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (h : RGTwo.code x = RGTwo.code y)
    (b : ℕ → K) (hb : ∀ i ∈ range 175, ∑ z ∈ row i, b z = 0) : b x = b y := by
  have hu : dig RGTwo.v0 x = dig RGTwo.v0 y ∧ dig RGTwo.v1 x = dig RGTwo.v1 y := by
    unfold RGTwo.code at h
    unfold dig
    cases h₁ : RGTwo.v0.testBit x <;> cases h₂ : RGTwo.v1.testBit x <;>
      cases h₃ : RGTwo.v0.testBit y <;> cases h₄ : RGTwo.v1.testBit y <;>
      simp [h₁,h₂,h₃,h₄] at h ⊢
  have e := parity b hb hx
  rw [hu.1,hu.2] at e
  exact add_right_cancel (e.trans (parity b hb hy).symm)

noncomputable def shade (g : ℕ → ℕ) (k x : ℕ) : K := by
  classical
  exact if g x ∈ RGTwo.stripe k then 1 else 0

lemma toneSum {g : ℕ → ℕ} {J : Finset ℕ} (hs : RQTenPub.short g J) (k : ℕ) (i : ℕ)
    (hi : i ∈ range 175) : ∑ x ∈ row i, shade g k x = 0 := by
  classical
  obtain ⟨m, h,_⟩ := hs
  have he := h.2.1 i hi
  have hd := RGTwo.nullCut (mem_powerset.mp he.1) he.2 k
  have heq : RGTwo.stripe k ∩ (row i).image g =
      ((row i).image g).filter (· ∈ RGTwo.stripe k) := by ext; simp [and_comm]
  rw [heq, ← sum_boole, sum_image (show Set.InjOn g (↑(row i) : Set ℕ) from h.1.2.mono (filter_subset _ _))] at hd
  exact hd

lemma colour {g : ℕ → ℕ} {J : Finset ℕ} (hs : RQTenPub.short g J)
    {x y a b : ℕ} (hx : x ∈ D) (hy : y ∈ D) (h : RGTwo.code x = RGTwo.code y)
    (ha : a ∈ D) (hb : b ∈ D) (ga : g x = q a) (gb : g y = q b) :
    RGTwo.code a = RGTwo.code b := by
  classical
  apply Nat.eq_of_testBit_eq
  intro k
  have he := sameTone hx hy h _ (toneSum hs k)
  unfold shade at he
  rw [ga,gb,RQTenNeed.stripe_eq ha k,RQTenNeed.stripe_eq hb k] at he
  simp only [dig] at he
  cases h₁ : (RGTwo.code a).testBit k <;> cases h₂ : (RGTwo.code b).testBit k <;>
    simp [h₁,h₂] at he ⊢

end Crossing
end
