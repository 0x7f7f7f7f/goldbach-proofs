import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Compact

namespace Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374
namespace HalfFast

/- Bit 64*q+r is set when 0 ≤ r < q ≤ 63 and r is not a square mod q.
The table and the product of small primes are proved sound in HalfFastSound. -/
def mask : Nat := 0x7bfdb7cfedbafd6c36f15c246de2b84808ec196bf5a60dc40ffddeeffcdefdec05d49de7c1846d440185dba18c2edd0c013dd36facf6fd2c00fdefeeedfefcec007dcfeb79ee35cc002db6cb65b6d96c000d228fccfc512c000cfeefddfccdec0005f3e9bdd25dec0001ad6b58d6b5ac0001a74e9d3a74e80000ffedfdfefdec00007bcae4d8ac2000003d66507acca000001eeb7df6f9ec00000fcdfdeeedcc000004a77c5c11ac0000034fad9a7d6c0000004c7d4af8c8000000effceefdec0000006fb5bec9e400000027a864f50c00000009a1dee1640000000fedfeddec000000079dde35ec00000000b9d05ce80000000175be6de400000000fdfcfdec000000006de2b848000000003cd679ac000000000c2edd0c000000000ddefcec0000000005b6d96c00000000013c89e40000000000d6b5ac0000000000feedec00000000007acca000000000002e25c400000000001a7d6c00000000000efdcc000000000004f50c000000000002d96c0000000000005ce8000000000000fdec00000000000079ac000000000000346800000000000009e40000000000000dec00000000000005c4000000000000018c000000000000016c00000000000000ec00000000000000680000000000000024000000000000000c000000000000000c0000000000000004000000000000000000000000000000000000000000000000
def primorial : Nat := 0x444400e079f1f2b550fc47a5eff55819f4b7555520585896b48803944de393b7faa396d6b338dab060818be2db6beb79df80057fb0eeae56159df5aa8d546c661d701b36b12213ed38187dbac4988b1c659435c912124edcd97ba9ff047fbe0bfedf5d614d39f4d539309750a71e68578d140f2b8664e902bdcccfdd0f46b08b89cc112c0186173853ef96b03ddbfc25d1ae7395a7691bfc56ed0f129b2972439a553a9ca9158245e21a28762f3802296395053a0d996883d4c8d12dea0caa23b3dbe3286826d805be3e13b14dbc90f4ef3c55ec21d7fcff4a8a99a9154ffb5865e637f18f033e851ef079031d76325c5942883df6320085a2474f6054f5581907b2d53d585d345c4a4f65e16ad98237cfb5dd68f5f49e882fd041475105355d73b3eed1e3637909240272c18897d0deb4f05d9a72599f417374e6f5cf961256d06327e9893f964fa351dbbec4f8e2dc4eb9ebd1f2b7b5016b850dbb139dcc4f867ec107e21287c43ab27b6615bf6ad0eefb286ce008c6ab0092079b65b215912535989fd83496099d3e347162b79436521116f7a9caf39ad5b64e6a9d49123ac0529175bd265f5191bddc07e9c956e21a367cccaa69299968463157a5b1396c12af0fece7c6920420a35beb0c061e9a24ba604e09052be90c9eaad0c2c58420868e6b691e733621ba0eae08cb98fb59103b04870eeaa87376923e9919e90f35d60dccf69e307bdc6cbe352c763781d4a9850e683d4fc72d2128700e3747fe222ec762cfe9bf61a329175312e6a58fc0223d01068cd764f1136e59f6f7eaa681e8f15d1a355a99fef2d346aef3081ac5b56efda4f1449dc2a94427f5acd9d605e3f7644d5950f247b542cd0d1df78805dd741a8a04bd3ebaffa99e53c0dff3de7525363f93bf35fc41e4e75127853e85d2545d9502e4764492e9d512c4109270409aea7dfa44795e26288a9dfd9058fb04f95044b06d76703588533d2f4bbe803500a9af4f72e7db5b5d6ecf391a9b75ba3d6d4f044270183ae2640962adb3e5d91a4ee2eec23cc5820adf78665b126af3ea5931d0f0294bd9bb70ca0c0544cf143382d4857e7f7d5a312b9e3cfc25918cef104e63fd76f6cce0de58a0308be78aab3d5df4e9b466a37cb79435ea34dd950a9c2de255d2a1a769f1040d0edbffaaca189e987e869651dd70923733dc6c89ed8f5c83cfe77994e9733ecadbd1b3a3ca8c4c90355a0d6fcf118a0a0b0d686c99e181b1ade49e54522e1f8682ad4d58b3cf26e323bb210d8c5a1b3ef0deb396c7bcfaa22abadacf9d8de3295f79dd59e378cfa1c6103aa21a39f4bf78dc100a7e832e452b03c001e5c152eeb0bd58e8514fa26d1fecfb7033881d70f0edacb0307b174b05fb254538a2d82addee44a7232e6b8ebdfbf181a6acc58a7079abda2a0f6a81d112db3eee6fa38faf04ae36ac0c5ad7db82172802562a1fd5bd8da7fd02b8c6326297bf5ee3918d1bb823ed4ed35189b1ab0cdc39cef21123a0223d76fe92100d93e7d6acd584bc5db42daeb0f4b39b41cad8cc9d60fabc5620bef9f44662c5d3df4ed92a5ee97eaa66e6435851850f6c8b154e326d7a0fafba89dbd4ed2a2f76671291154003884022dfac5d83d84f687eee3c44f0f8b1d84e7f49979246a22d94f0b8ce5696a4fb20414d6c41f3ed62a3247566fda87a8b984f106f06877eb5eff083c117a1b4047da30e03d64d8573445bfc8eeaabb20069080cb160dc6dd1588b5b757a381891f5c7c101c7719d27c58438cdf9483bb15806aa55bd33a6ead713ab005c1c873ecc9fff1764a64cd4fbb76e84c6ab66c1bf67e9306cfe3e38eb4a963c9264aac25d08260aa2aaf7f8de06d37cac48277ca7a48c5d50d39aeffcb0ab06c9648f24365da150cba49363ce8c56cf78c6ca36e442c3ab0b447617f378afa81e6289b00452f62e4e232e32052ca1a93bda391edf2bf0a75f1f6ec1ba61168ecc07ca83b9d6316f6d3e35cc057e5564c52e333b48575d1b9cd36657ad77650de1015d2d36058475c047218a2e19af9d9c77a5022

def nonSquare (q z : Nat) : Bool :=
  Nat.ble 1 q && Nat.ble 1 (Nat.mod (Nat.shiftRight mask (Nat.add (Nat.mul 64 q) (Nat.mod z q))) 2)

def sieve (D T N step : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, s, qs =>
    let a := Nat.sub (Nat.mul D s) T
    nonSquare (Nat.mod qs 64) (Nat.sub (Nat.mul a a) N) &&
      sieve D T N step n (Nat.add s step) (Nat.shiftRight qs 6)

def trials (T D : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => Nat.ble 1 (Nat.mod (Nat.sub (Nat.mul T (Nat.sub x 1)) 3)
      (Nat.sub (Nat.mul D x) T)) && trials T D n (Nat.add x 2)

def half (P T m s n j qs : Nat) : Bool :=
  let D := Nat.sub T P
  let M := Nat.div (Nat.mul 2 D) (Nat.gcd (Nat.mul 2 D) P)
  let a := Nat.succ (Nat.mul 2 (Nat.div (Z11Compact.start m T D) 2))
  let l := Nat.add a (Nat.mul 2 n)
  let k := Nat.add s (Nat.mul M j)
  Nat.ble (Nat.succ s) (Nat.add (Nat.div (Nat.mul 2 T) D) M) &&
    Nat.beq (Nat.mod (Nat.mul P s) (Nat.mul 2 D))
      (Nat.mod (Nat.div (Nat.add P 3) 2) (Nat.mul 2 D)) &&
    sieve D T (Nat.sub (Nat.mul P T) (Nat.mul D 3)) M j s qs &&
    trials T D n a &&
    Nat.ble (Nat.succ (Nat.mul (Nat.mul D l) l))
      (Nat.add (Nat.mul (Nat.mul 2 (Nat.sub (Nat.mul D l) T)) k) (Nat.add T 3))

/- An odd code delegates to the existing certified divisor routine. An even code
stores 64 bits of s, 8 bits of trial count, 6 bits of skip count, then 6-bit moduli. -/
def point (P T m c : Nat) : Bool :=
  bif Nat.beq (Nat.mod c 2) 0 then
    half P T m (Nat.mod (Nat.shiftRight c 1) 18446744073709551616)
      (Nat.mod (Nat.shiftRight c 65) 256) (Nat.mod (Nat.shiftRight c 73) 64)
      (Nat.shiftRight c 79)
  else Z11Compact.point P T m c

def drop (P x : Nat) : Bool :=
  Nat.ble 1 (Nat.mod 3 (Nat.gcd P (Nat.sub x 1))) ||
    (Nat.ble 8193 x && Nat.ble 2 (Nat.gcd x primorial))

def jump (P b : Nat) : Nat → Nat → Bool
  | 0, a => Nat.ble b a
  | k+1, a => Nat.ble b a ||
    (drop P (Nat.succ (Nat.mul 2 a)) && jump P b k (Nat.succ a))

def gap (P a b : Nat) := jump P (Nat.div b 2) 700 (Nat.div a 2)

def scan (P T h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, a, c =>
    bif Nat.beq c 0 then gap P a h
    else
      let b := Nat.add a (Nat.mod c 2048)
      let w := Nat.mod (Nat.shiftRight c 11) 4096
      let r := Nat.shiftRight c 23
      gap P a b &&
        point (Nat.mul P b) (Nat.mul T (Nat.sub b 1)) b (Nat.mod r (Nat.shiftLeft 1 w)) &&
        scan P T h k (Nat.succ b) (Nat.shiftRight r w)

def batch (P T h : Nat) : Nat → List Nat → Bool
  | a, [] => Nat.ble h a
  | a, c::cs => scan P T (min h (Nat.add a 1200)) 300 a c &&
      batch P T h (Nat.add a 1200) cs

inductive Ys (P T : Nat) : Nat → Nat → Prop
  | leaf {a b : Nat} (cs : List Nat) : batch P T b a cs = true → Ys P T a b
  | join {a b c : Nat} : Ys P T a b → Ys P T b c → Ys P T a c

end HalfFast

end Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013
