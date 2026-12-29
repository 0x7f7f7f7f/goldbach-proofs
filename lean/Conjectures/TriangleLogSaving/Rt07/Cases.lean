import Conjectures.TriangleLogSaving.Rt07.Modes
import Conjectures.TriangleLogSaving.Rt07.Colours

noncomputable section
namespace Crossing
open RQTenData RQTenRefine JR11Code JG11 Finset

abbrev Trip := ℕ × ℕ × ℕ
abbrev Pair := Trip × Trip
def P : Finset Trip := {(0, 1, 2), (3, 8, 17), (25, 28, 31), (32, 40, 48), (49, 51, 64), (69, 73, 76), (77, 81, 84), (85, 90, 95), (98, 105, 108), (110, 113, 115), (116, 120, 124), (126, 127, 129), (130, 134, 138), (139, 140, 147), (149, 151, 154), (163, 166, 169), (5, 11, 12), (14, 16, 19), (26, 27, 33), (36, 38, 39), (41, 45, 46), (54, 55, 61), (65, 67, 72), (74, 78, 79), (4, 7, 9), (10, 13, 15), (21, 23, 30), (42, 44, 57), (58, 59, 60), (63, 71, 80), (86, 88, 91), (92, 96, 101), (6, 18, 20), (22, 24, 29), (34, 35, 37), (43, 47, 50), (52, 53, 56), (62, 66, 68), (70, 75, 82), (83, 87, 93)}
def pairs := (P ×ˢ P).filter fun p => p.1.1 < p.2.1
def exch (p : Pair) :=
  Equiv.swap p.1.1 p.2.1 * Equiv.swap p.1.2.1 p.2.2.1 * Equiv.swap p.1.2.2 p.2.2.2
def swapped (p : Pair) := fun x => fzero (exch p x)
def Trial (p : Pair) (R : Finset ℕ) : Prop :=
  ∃ g : ℕ → ℕ, turn (swapped p) g ∧ RQTenPub.short g R
def small := RQTenPub.bSet ∪ RQTenPub.hSet ∪ {117}
def large := insert 144 small
def targetRows (z : ℕ) := if z = 37 then large else small

def decoded : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x20100020100) (.tip 0x6c6962403331)) (.fork (.tip 0x392c2a1e1715) (.tip 0x8a86827c7874))) (.fork (.fork (.tip 0x1e1715090704) (.tip 0x5f5a5554514d)) (.tip 0x5f5a55302820))) (.fork (.fork (.fork (.tip 0xa9a6a3020100) (.tip 0x524b4644423e)) (.tip 0x6c69621f1c19)) (.fork (.fork (.tip 0x383534141206) (.tip 0xa9a6a35f5a55)) (.tip 0x484341272624)))) (.fork (.fork (.fork (.fork (.tip 0x5f5a55020100) (.tip 0x44423e383534)) (.fork (.tip 0x44423e1d1816) (.tip 0x938c8b8a8682))) (.fork (.fork (.tip 0x2726240c0b05) (.tip 0xa9a6a354514d)) (.tip 0xa9a6a3302820))) (.fork (.fork (.fork (.tip 0x73716e110803) (.tip 0x73716e4c4945)) (.tip 0x272624211b1a)) (.fork (.fork (.tip 0x5b58560f0d0a) (.tip 0xa9a6a36c6962)) (.tip 0x65605c392c2a))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x302820020100) (.tip 0x8a8682403331)) (.fork (.tip 0x65605c1e1715) (.tip 0x8a8682817f7e))) (.fork (.fork (.tip 0x5b5856090704) (.tip 0x817f7e54514d)) (.tip 0x817f7e302820))) (.fork (.fork (.fork (.tip 0x4c4945110803) (.tip 0x4f4e4a484341)) (.tip 0x8a86821f1c19)) (.fork (.fork (.tip 0x1e17150f0d0a) (.tip 0x817f7e6c6962)) (.tip 0x4f4e4a2e2d29)))) (.fork (.fork (.fork (.fork (.tip 0x817f7e020100) (.tip 0x4f4e4a3d3736)) (.fork (.tip 0x4033311f1c19) (.tip 0xa9a6a3938c8b))) (.fork (.fork (.tip 0x4f4e4a0c0b05) (.tip 0x817f7e5f5a55)) (.tip 0x524b46252322))) (.fork (.fork (.fork (.tip 0x938c8b110803) (.tip 0x938c8b4c4945)) (.tip 0x4f4e4a211b1a)) (.fork (.fork (.tip 0x2e2d2913100e) (.tip 0x938c8b73716e)) (.tip 0x5d5753322f2b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x110803020100) (.tip 0x7c7874403331)) (.fork (.tip 0x50473f1e1715) (.tip 0x9a97957c7874))) (.fork (.fork (.tip 0x3c3b3a090704) (.tip 0x73716e54514d)) (.tip 0x73716e302820))) (.fork (.fork (.fork (.tip 0x302820110803) (.tip 0x5b585650473f)) (.tip 0x7c78741f1c19)) (.fork (.fork (.tip 0x524b46141206) (.tip 0x73716e6c6962)) (.tip 0x3d37362e2d29)))) (.fork (.fork (.fork (.fork (.tip 0x73716e020100) (.tip 0x5d5753383534)) (.fork (.tip 0x5d57531d1816) (.tip 0xa9a6a38a8682))) (.fork (.fork (.tip 0x3d37360c0b05) (.tip 0x73716e5f5a55)) (.tip 0x383534252322))) (.fork (.fork (.fork (.tip 0x817f7e110803) (.tip 0x817f7e4c4945)) (.tip 0x3d3736211b1a)) (.fork (.fork (.tip 0x211b1a13100e) (.tip 0x817f7e73716e)) (.tip 0x44423e322f2b))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x4c4945020100) (.tip 0x9a9795403331)) (.fork (.tip 0x322f2b1d1816) (.tip 0x9a9795817f7e))) (.fork (.fork (.tip 0x13100e0c0b05) (.tip 0x938c8b54514d)) (.tip 0x938c8b302820))) (.fork (.fork (.fork (.tip 0x5f5a55110803) (.tip 0x5f5a554c4945)) (.tip 0x9a97951f1c19)) (.fork (.fork (.tip 0x3c3b3a0f0d0a) (.tip 0x938c8b6c6962)) (.tip 0x50473f392c2a)))) (.fork (.fork (.fork (.fork (.tip 0x938c8b020100) (.tip 0x5b58563c3b3a)) (.tip 0x54514d1f1c19)) (.fork (.fork (.tip 0x252322141206) (.tip 0x938c8b5f5a55)) (.tip 0x2e2d29272624))) (.fork (.fork (.fork (.tip 0xa9a6a3110803) (.tip 0xa9a6a34c4945)) (.tip 0x4c4945302820)) (.fork (.fork (.tip 0x48434113100e) (.tip 0xa9a6a373716e)) (.tip 0x54514d403331))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x20100020100) (.tip 0x73716e403331)) (.fork (.tip 0x3c3b3a1e1715) (.tip 0x938c8b7c7874))) (.fork (.fork (.tip 0x392c2a090704) (.tip 0x6c696254514d)) (.tip 0x6c6962302820))) (.fork (.fork (.fork (.tip 0x1f1c19110803) (.tip 0x5d575344423e)) (.tip 0x73716e1f1c19)) (.fork (.fork (.tip 0x44423e141206) (.tip 0x65605c5b5856)) (.tip 0x4f4e4a272624)))) (.fork (.fork (.fork (.fork (.tip 0x6c6962020100) (.tip 0x524b46383534)) (.fork (.tip 0x524b461d1816) (.tip 0x9a97958a8682))) (.fork (.fork (.tip 0x2e2d290c0b05) (.tip 0x6c69625f5a55)) (.tip 0x322f2b252322))) (.fork (.fork (.fork (.tip 0x7c7874110803) (.tip 0x7c78744c4945)) (.tip 0x2e2d29211b1a)) (.fork (.fork (.tip 0x65605c0f0d0a) (.tip 0x7c787473716e)) (.tip 0x383534322f2b))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x403331020100) (.tip 0x938c8b403331)) (.fork (.tip 0x2523221d1816) (.tip 0x938c8b817f7e))) (.fork (.fork (.tip 0x65605c090704) (.tip 0x8a868254514d)) (.tip 0x8a8682302820))) (.fork (.fork (.fork (.tip 0x54514d110803) (.tip 0x54514d4c4945)) (.tip 0x938c8b1f1c19)) (.fork (.fork (.tip 0x392c2a0f0d0a) (.tip 0x8a86826c6962)) (.tip 0x3c3b3a392c2a)))) (.fork (.fork (.fork (.fork (.tip 0x8a8682020100) (.tip 0x50473f3c3b3a)) (.fork (.tip 0x4c49451f1c19) (.tip 0xa9a6a39a9795))) (.fork (.fork (.tip 0x1d1816141206) (.tip 0x8a86825f5a55)) (.tip 0x5d5753252322))) (.fork (.fork (.fork (.tip 0x9a9795110803) (.tip 0x9a97954c4945)) (.tip 0x403331302820)) (.fork (.fork (.tip 0x3d373613100e) (.tip 0x9a979573716e)) (.tip 0x4c4945403331)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1f1c19020100) (.tip 0x817f7e403331)) (.fork (.tip 0x5b58561e1715) (.tip 0xa9a6a37c7874))) (.fork (.fork (.tip 0x50473f090704) (.tip 0x7c787454514d)) (.tip 0x7c7874302820))) (.fork (.fork (.fork (.tip 0x403331110803) (.tip 0x65605c50473f)) (.tip 0x817f7e1f1c19)) (.fork (.fork (.tip 0x5d5753141206) (.tip 0x7c78746c6962)) (.tip 0x4843412e2d29)))) (.fork (.fork (.fork (.fork (.tip 0x7c7874020100) (.tip 0x4843413d3736)) (.fork (.tip 0x3028201f1c19) (.tip 0x9a9795938c8b))) (.fork (.fork (.tip 0x4843410c0b05) (.tip 0x7c78745f5a55)) (.tip 0x44423e252322))) (.fork (.fork (.fork (.tip 0x8a8682110803) (.tip 0x8a86824c4945)) (.tip 0x484341211b1a)) (.fork (.fork (.tip 0x27262413100e) (.tip 0x8a868273716e)) (.tip 0x524b46322f2b))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x54514d020100) (.tip 0xa9a6a3403331)) (.fork (.tip 0x3835341d1816) (.tip 0xa9a6a3817f7e))) (.fork (.fork (.tip 0x211b1a0c0b05) (.tip 0x9a979554514d)) (.tip 0x9a9795302820))) (.fork (.fork (.fork (.tip 0x6c6962110803) (.tip 0x6c69624c4945)) (.tip 0xa9a6a31f1c19)) (.fork (.fork (.tip 0x50473f0f0d0a) (.tip 0x9a97956c6962)) (.tip 0x5b5856392c2a)))) (.fork (.fork (.fork (.fork (.tip 0x9a9795020100) (.tip 0x65605c3c3b3a)) (.tip 0x5f5a551f1c19)) (.fork (.fork (.tip 0x322f2b141206) (.tip 0x9a97955f5a55)) (.tip 0x3d3736272624))) (.fork (.fork (.fork (.tip 0xf0d0a090704) (.tip 0x5d5753524b46)) (.tip 0x54514d302820)) (.fork (.fork (.tip 0x4f4e4a13100e) (.tip 0x817f7e7c7874)) (.tip 0x5f5a55403331))))))))
def indexTable : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x10000000000000000000000000000f0000000000000000000e00000000000000000d0000000c0000000000000000000b00000000000a0000000000000000000000090000000000000000000000000800000000000000070000000000000006000000000000000000000000000000000000000500000000000000000000000000000000040000000000000300000000000000000000000000000000000000000002000001) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0x68000000000000000000000000006700000000000000000066000000000000000065000000640000000000000000006300000000006200000000000000000000006100000000000000000000000060000000000000005f000000000000005e000000000000000000000000000000000000005d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x250000000000240000000000000000000000000000000000000000000023000000002200000000000000000000000000000021000000000000000000000000000000000000000020000000000000000000001f00000000000000000000) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0x71000000000000000070000000000000000000006f0000000000000000000000006e0000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0x8a0000000000000000000000008900000000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0xc300000000000000000000000000c2000000000000000000c10000000000000000c0000000bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0xca00000000000000000000000000c9000000000000000000c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.tip 0)) (.fork (.fork (.tip 0x6d0000000000000000000000006c000000000000006b0000000000000000006a00000000000000006900000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0xb800000000000000000000000000b7000000000000000000b60000000000000000b5000000b4000000000000000000b30000000000b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0x390000000000380000000000000000000000000000000000000000000037000000003600000000000000000000000000000035000000000000000000000000000000000000000034000000000000000000000000000000000000000000) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0x780000000000770000000000000000000000000000000000000000000076000000007500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0x5c00000000000000005b000000000000000000005a000000000000000000000000590000000058000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0)) (.fork (.tip 0x8f00000000008e000000000000000000000000000000000000000000008d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x330000000000000000000000003200000000000000310000000000000000003000000000000000002f00000000000000002e00000000000000000000002d00000000000000000000000000000000000000000000) (.tip 0)) (.tip 0x9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.fork (.fork (.tip 0) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0x4a0000000000000000000000004900000000000000480000000000000000004700000000000000004600000000000000004500000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0xb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.fork (.tip 0x8c00000000000000008b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0x3f00000000000000003e000000000000000000003d0000000000000000000000003c000000003b0000000000000000003a0000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0xbe00000000000000000000000000bd000000000000000000bc0000000000000000bb000000ba000000000000000000b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0x910000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0xc700000000000000000000000000c6000000000000000000c50000000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0x940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.fork (.fork (.tip 0) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0x8700000000000000000000000000860000000000000000008500000000000000008400000083000000000000000000820000000000810000000000000000000000800000000000000000000000007f000000000000007e000000000000007d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0x740000000000000000730000000000000000000072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0x5700000000000000000000000000560000000000000000005500000000000000005400000053000000000000000000520000000000510000000000000000000000500000000000000000000000004f000000000000004e000000000000004d000000000000000000000000000000000000004c000000000000000000000000000000004b0000000000000000000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x2c00000000000000002b000000000000000000002a000000000000000000000000290000000028000000000000000000270000000000000000000000260000000000000000000000000000) (.tip 0)) (.tip 0x9e000000000000000000000000009d0000000000000000009c00000000000000009b0000009a000000000000000000990000000000980000000000000000000000970000000000000000000000009600000000000000950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.fork (.fork (.tip 0) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0x440000000000430000000000000000000000000000000000000000000042000000004100000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0xcd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.tip 0xb000000000000000000000000000af000000000000000000ae0000000000000000ad000000ac000000000000000000ab0000000000aa0000000000000000000000a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0xa800000000000000000000000000a7000000000000000000a60000000000000000a5000000a4000000000000000000a30000000000a20000000000000000000000a1000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.fork (.tip 0) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x1e000000000000000000000000001d0000000000000000001c00000000000000001b0000001a000000000000000000190000000000180000000000000000000000170000000000000000000000001600000000000000150000000000000014000000000000000000000000000000000000001300000000000000000000000000000000120000000000001100000000000000000000000000000000000000000000000000) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 0xcc00000000000000000000000000cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.tip 0)) (.fork (.tip 0x7c0000000000000000000000007b000000000000007a0000000000000000007900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0))))) (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.fork (.tip 0) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 0)) (.fork (.tip 0x930000000000920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.tip 0))))))))
def friendTable : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip 4)) (.tip 0)) (.fork (.fork (.tip 0) (.tip 4)) (.tip 4))) (.fork (.fork (.fork (.tip 5) (.tip 6)) (.tip 4)) (.fork (.tip 0) (.tip 4)))) (.fork (.fork (.fork (.fork (.tip 0) (.tip 4)) (.tip 5)) (.fork (.fork (.tip 0) (.tip 6)) (.tip 4))) (.fork (.fork (.fork (.tip 6) (.tip 4)) (.tip 4)) (.fork (.tip 6) (.tip 0))))) (.fork (.fork (.fork (.fork (.fork (.tip 10) (.tip 5)) (.tip 6)) (.fork (.fork (.tip 5) (.tip 5)) (.tip 5))) (.fork (.fork (.fork (.tip 6) (.tip 5)) (.tip 0)) (.fork (.tip 6) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 5) (.tip 0)) (.tip 0)) (.fork (.tip 4) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 6)) (.tip 4)) (.fork (.tip 4) (.tip 0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 6)) (.fork (.fork (.tip 6) (.tip 5)) (.tip 0))) (.fork (.fork (.fork (.tip 6) (.tip 5)) (.tip 6)) (.fork (.tip 6) (.tip 5)))) (.fork (.fork (.fork (.fork (.tip 4) (.tip 0)) (.tip 5)) (.fork (.fork (.tip 4) (.tip 6)) (.tip 5))) (.fork (.fork (.fork (.tip 5) (.tip 0)) (.tip 0)) (.fork (.tip 4) (.tip 6))))) (.fork (.fork (.fork (.fork (.fork (.tip 22) (.tip 0)) (.tip 6)) (.fork (.fork (.tip 5) (.tip 0)) (.tip 6))) (.fork (.fork (.fork (.tip 6) (.tip 4)) (.tip 4)) (.fork (.tip 5) (.tip 6)))) (.fork (.fork (.fork (.fork (.tip 5) (.tip 5)) (.tip 5)) (.fork (.tip 5) (.tip 0))) (.fork (.fork (.fork (.tip 4) (.tip 4)) (.tip 5)) (.fork (.tip 6) (.tip 0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0)) (.tip 5)) (.fork (.fork (.tip 5) (.tip 4)) (.tip 5))) (.fork (.fork (.fork (.tip 0) (.tip 5)) (.tip 0)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 4) (.tip 4)) (.tip 0)) (.fork (.fork (.tip 5) (.tip 0)) (.tip 0))) (.fork (.fork (.fork (.tip 0) (.tip 5)) (.tip 5)) (.fork (.tip 4) (.tip 5))))) (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 4)) (.tip 0)) (.fork (.fork (.tip 6) (.tip 5)) (.tip 4))) (.fork (.fork (.fork (.tip 4) (.tip 0)) (.tip 0)) (.fork (.tip 6) (.tip 6)))) (.fork (.fork (.fork (.fork (.tip 4) (.tip 6)) (.tip 0)) (.fork (.tip 5) (.tip 4))) (.fork (.fork (.fork (.tip 6) (.tip 6)) (.tip 6)) (.fork (.tip 5) (.tip 6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 5)) (.tip 5)) (.fork (.fork (.tip 6) (.tip 0)) (.tip 5))) (.fork (.fork (.fork (.tip 5) (.tip 0)) (.tip 6)) (.fork (.tip 0) (.tip 0)))) (.fork (.fork (.fork (.fork (.tip 5) (.tip 0)) (.tip 6)) (.fork (.tip 6) (.tip 6))) (.fork (.fork (.fork (.tip 5) (.tip 4)) (.tip 4)) (.fork (.tip 4) (.tip 4))))) (.fork (.fork (.fork (.fork (.fork (.tip 4) (.tip 6)) (.tip 4)) (.fork (.fork (.tip 5) (.tip 4)) (.tip 4))) (.fork (.fork (.fork (.tip 4) (.tip 0)) (.tip 6)) (.fork (.tip 5) (.tip 4)))) (.fork (.fork (.fork (.fork (.tip 4) (.tip 5)) (.tip 5)) (.fork (.tip 6) (.tip 4))) (.fork (.fork (.fork (.tip 0) (.tip 4)) (.tip 0)) (.fork (.tip 4) (.tip 0))))))))
def candidate (z : ℕ) : Pair :=
  let m := decoded.get z
  ((m % 256,(m >>> 8) % 256,(m >>> 16) % 256),
   ((m >>> 24) % 256,(m >>> 32) % 256,(m >>> 40) % 256))
def indexOf (p : Pair) := (indexTable.get p.1.1 >>> (8 * p.2.1)) % 256
def checkedPair (p : Pair) : Bool :=
  let z := indexOf p
  let x := p.1.1
  let y := friendTable.get x
  decide ((z < 206 ∧ z ≠ 1 ∧ candidate z = p) ∨
      (x ∈ centers ∧ y ∈ centers ∧ RGTwo.code x = RGTwo.code y ∧
       exch p x ∈ D ∧ exch p y ∈ D ∧
       RGTwo.code (baseline.get (exch p x)) ≠ RGTwo.code (baseline.get (exch p y))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 28000000 in
theorem inspected : ∀ p ∈ pairs, checkedPair p = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem locate {p : Pair} (hp : p ∈ pairs) {R : Finset ℕ} (ht : Trial p R) :
    ∃ z, z < 206 ∧ z ≠ 1 ∧ candidate z = p := by
  have e := inspected p hp
  simp only [checkedPair,decide_eq_true_eq] at e
  rcases e with good|⟨hx,hy,eq,ha,hb,ne⟩
  · exact ⟨_,good⟩
  obtain ⟨g,turns,low⟩ := ht
  have h := (turn_iff _ _).mp turns
  have hd (x : ℕ) (hx : x ∈ centers) : x ∈ D := (centers_ok x hx).2.2.2.1
  exact (ne (colour low (hd _ hx) (hd _ hy) eq (base_ok _ ha).1 (base_ok _ hb).1
    ((h _ hx).1.trans (base_ok _ ha).2.1.symm)
    ((h _ hy).1.trans (base_ok _ hb).2.1.symm))).elim

def checkMove (z : ℕ) : Bool := decide (z = 1 ∨ ∀ v ∈ D,
    move z v ∈ D ∧ RGTwo.code (move z v) = RGTwo.code v ∧
    move z (move z v) = v ∧
    exch (candidate z) v ∈ D ∧
    move z (baseline.get v) = baseline.get (exch (candidate z) v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt0 : (List.range 8).all (fun j => (checkMove) (0+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt8 : (List.range 8).all (fun j => (checkMove) (8+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt16 : (List.range 8).all (fun j => (checkMove) (16+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt24 : (List.range 8).all (fun j => (checkMove) (24+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt32 : (List.range 8).all (fun j => (checkMove) (32+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt40 : (List.range 8).all (fun j => (checkMove) (40+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt48 : (List.range 8).all (fun j => (checkMove) (48+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt56 : (List.range 8).all (fun j => (checkMove) (56+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt64 : (List.range 8).all (fun j => (checkMove) (64+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt72 : (List.range 8).all (fun j => (checkMove) (72+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt80 : (List.range 8).all (fun j => (checkMove) (80+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt88 : (List.range 8).all (fun j => (checkMove) (88+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt96 : (List.range 8).all (fun j => (checkMove) (96+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt104 : (List.range 8).all (fun j => (checkMove) (104+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt112 : (List.range 8).all (fun j => (checkMove) (112+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt120 : (List.range 8).all (fun j => (checkMove) (120+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt128 : (List.range 8).all (fun j => (checkMove) (128+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt136 : (List.range 8).all (fun j => (checkMove) (136+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt144 : (List.range 8).all (fun j => (checkMove) (144+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt152 : (List.range 8).all (fun j => (checkMove) (152+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt160 : (List.range 8).all (fun j => (checkMove) (160+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt168 : (List.range 8).all (fun j => (checkMove) (168+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt176 : (List.range 8).all (fun j => (checkMove) (176+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt184 : (List.range 8).all (fun j => (checkMove) (184+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt192 : (List.range 8).all (fun j => (checkMove) (192+j)) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem movesOKAt200 : (List.range 6).all (fun j => (checkMove) (200+j)) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem movesOK : (List.range 206).all (checkMove) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i < 8
  · have he : 0+(i-0) = i := by omega
    have hx : (checkMove) (0+(i-0)) = true := List.all_eq_true.mp movesOKAt0 (i-0) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h8 : i < 16
  · have he : 8+(i-8) = i := by omega
    have hx : (checkMove) (8+(i-8)) = true := List.all_eq_true.mp movesOKAt8 (i-8) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h16 : i < 24
  · have he : 16+(i-16) = i := by omega
    have hx : (checkMove) (16+(i-16)) = true := List.all_eq_true.mp movesOKAt16 (i-16) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h24 : i < 32
  · have he : 24+(i-24) = i := by omega
    have hx : (checkMove) (24+(i-24)) = true := List.all_eq_true.mp movesOKAt24 (i-24) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h32 : i < 40
  · have he : 32+(i-32) = i := by omega
    have hx : (checkMove) (32+(i-32)) = true := List.all_eq_true.mp movesOKAt32 (i-32) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h40 : i < 48
  · have he : 40+(i-40) = i := by omega
    have hx : (checkMove) (40+(i-40)) = true := List.all_eq_true.mp movesOKAt40 (i-40) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h48 : i < 56
  · have he : 48+(i-48) = i := by omega
    have hx : (checkMove) (48+(i-48)) = true := List.all_eq_true.mp movesOKAt48 (i-48) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h56 : i < 64
  · have he : 56+(i-56) = i := by omega
    have hx : (checkMove) (56+(i-56)) = true := List.all_eq_true.mp movesOKAt56 (i-56) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h64 : i < 72
  · have he : 64+(i-64) = i := by omega
    have hx : (checkMove) (64+(i-64)) = true := List.all_eq_true.mp movesOKAt64 (i-64) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h72 : i < 80
  · have he : 72+(i-72) = i := by omega
    have hx : (checkMove) (72+(i-72)) = true := List.all_eq_true.mp movesOKAt72 (i-72) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h80 : i < 88
  · have he : 80+(i-80) = i := by omega
    have hx : (checkMove) (80+(i-80)) = true := List.all_eq_true.mp movesOKAt80 (i-80) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h88 : i < 96
  · have he : 88+(i-88) = i := by omega
    have hx : (checkMove) (88+(i-88)) = true := List.all_eq_true.mp movesOKAt88 (i-88) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h96 : i < 104
  · have he : 96+(i-96) = i := by omega
    have hx : (checkMove) (96+(i-96)) = true := List.all_eq_true.mp movesOKAt96 (i-96) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h104 : i < 112
  · have he : 104+(i-104) = i := by omega
    have hx : (checkMove) (104+(i-104)) = true := List.all_eq_true.mp movesOKAt104 (i-104) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h112 : i < 120
  · have he : 112+(i-112) = i := by omega
    have hx : (checkMove) (112+(i-112)) = true := List.all_eq_true.mp movesOKAt112 (i-112) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h120 : i < 128
  · have he : 120+(i-120) = i := by omega
    have hx : (checkMove) (120+(i-120)) = true := List.all_eq_true.mp movesOKAt120 (i-120) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h128 : i < 136
  · have he : 128+(i-128) = i := by omega
    have hx : (checkMove) (128+(i-128)) = true := List.all_eq_true.mp movesOKAt128 (i-128) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h136 : i < 144
  · have he : 136+(i-136) = i := by omega
    have hx : (checkMove) (136+(i-136)) = true := List.all_eq_true.mp movesOKAt136 (i-136) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h144 : i < 152
  · have he : 144+(i-144) = i := by omega
    have hx : (checkMove) (144+(i-144)) = true := List.all_eq_true.mp movesOKAt144 (i-144) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h152 : i < 160
  · have he : 152+(i-152) = i := by omega
    have hx : (checkMove) (152+(i-152)) = true := List.all_eq_true.mp movesOKAt152 (i-152) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h160 : i < 168
  · have he : 160+(i-160) = i := by omega
    have hx : (checkMove) (160+(i-160)) = true := List.all_eq_true.mp movesOKAt160 (i-160) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h168 : i < 176
  · have he : 168+(i-168) = i := by omega
    have hx : (checkMove) (168+(i-168)) = true := List.all_eq_true.mp movesOKAt168 (i-168) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h176 : i < 184
  · have he : 176+(i-176) = i := by omega
    have hx : (checkMove) (176+(i-176)) = true := List.all_eq_true.mp movesOKAt176 (i-176) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h184 : i < 192
  · have he : 184+(i-184) = i := by omega
    have hx : (checkMove) (184+(i-184)) = true := List.all_eq_true.mp movesOKAt184 (i-184) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h192 : i < 200
  · have he : 192+(i-192) = i := by omega
    have hx : (checkMove) (192+(i-192)) = true := List.all_eq_true.mp movesOKAt192 (i-192) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  by_cases h200 : i < 206
  · have he : 200+(i-200) = i := by omega
    have hx : (checkMove) (200+(i-200)) = true := List.all_eq_true.mp movesOKAt200 (i-200) (List.mem_range.mpr (by omega))
    rwa [he] at hx
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem necessary (z : ℕ) (hz : z < 206) (hz' : z ≠ 1)
    {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn (swapped (candidate z)) g) (hs : RQTenPub.short g J) :
    ∃ σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      ∀ i ∈ J, i < 175 → RQTenNeed.price (move z ∘ σ) i ≤ 73 := by
  have checked := List.all_eq_true.mp movesOK z (List.mem_range.mpr hz)
  simp only [checkMove,decide_eq_true_eq] at checked
  have ok := checked.resolve_left hz'
  have undo (v : ℕ) : move z (move z v) = v := by
    by_cases hv : v < 171
    · exact (ok v (mem_range.mpr hv)).2.2.1
    simp [move,hv]
  have on_baseline (x : ℕ) (hx : x ∈ D) :
      q (move z (baseline.get x)) = swapped (candidate z) x := by
    obtain ⟨_,_,_,hd,he⟩ := ok x hx
    rw [he]
    exact (base_ok _ hd).2.1
  -- Normalize the exchange before applying the Rq10 incidence geometry.
  obtain ⟨m,⟨⟨im,inj⟩,valid,_⟩,small⟩ := hs
  have ex (x) : ∃ y, x ∈ D → y ∈ D ∧ q y = g x := by
    by_cases hx : x ∈ D
    · have hg : g x ∈ D.image q := by rw [imageQ,← im]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := mem_image.mp hg
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose ranks0 hq using ex
  have hd (x) (hx : x ∈ D) : ranks0 x ∈ D := (hq x hx).1
  have hi : Set.InjOn (q ∘ ranks0) (↑D : Set ℕ) := by
    intro x hx y hy he
    exact inj hx hy ((hq x hx).2.symm.trans (he.trans (hq y hy).2))

  let σ := move z ∘ ranks0
  have hd' (x) (hx : x ∈ D) : σ x ∈ D := (ok _ (hd _ hx)).1
  have er : move z ∘ σ = ranks0 := funext (fun x => undo (ranks0 x))
  have hp : Legal σ := by
    intro x hx y hy he
    have hx' : ranks0 x = ranks0 y := by
      have hh : (move z ∘ σ) x = (move z ∘ σ) y := congrArg (move z) he
      rwa [er] at hh
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q hx')
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = swapped (candidate z) y) :
      σ x = baseline.get y := by
    have h := distinct (hd _ hx) (ok _ (base_ok _ hy).1).1
      ((hq _ hx).2.trans (he.trans (on_baseline y hy).symm))
    change move z (ranks0 x) = baseline.get y
    rw [h,undo]
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hm : RGTwo.atRow (q ∘ ranks0) m := by
    intro i h
    have hrow : (row i).image (q ∘ ranks0) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩

  have kept (x : ℕ) (hx : x ∈ D) (he : RQTenNeed.freeBits.testBit x = false) :
      RGTwo.code (ranks0 x) = RGTwo.code x := by
    have hu : x ∈ RQTenPub.uSet := (base_ok x hx).2.2.2 he
    have frozenColor : RGTwo.code (σ x) = RGTwo.code x := (frozen ht' x hu).1
    have same : RGTwo.code (σ x) = RGTwo.code (ranks0 x) := (ok (ranks0 x) (hd x hx)).2.1
    exact same.symm.trans frozenColor
  have col := RQTenNeed.forces_color (σ := ranks0) (m := m) hd hi hm kept
  have colors (x) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x :=
    (ok (ranks0 x) (hd x hx)).2.1.trans (col x hx)
  refine ⟨σ,hp,coverX ht' hp hd' colors,readLaw ht',?_⟩
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  rw [er]
  exact (RQTenNeed.value ranks0 hd hi i hv.1 hv.2).trans (small i hJ)


end Crossing
end
