
namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206

namespace Low132
def marker (p : Nat) : Nat :=
  let t := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul p (Nat.add 2 (Nat.div 16384 p)))) 1)
    (Nat.sub (Nat.shiftLeft 1 p) 1)
  if Nat.beq (Nat.mod 1431655765 p) 0 then Nat.lor t (Nat.shiftLeft t (Nat.div p 2)) else
      Nat.shiftLeft t (Nat.div p 2)

def init (ps : List Nat) (a : Nat) : Nat :=
  ps.foldl (fun m p => Nat.lor m (Nat.shiftRight (marker p) (Nat.mod a p))) 0

def seed (ps : List Nat) (a : Nat) : Nat :=
  Nat.xor (Nat.sub (Nat.shiftLeft 1 16384) 1) (Nat.mod (init ps a) (Nat.shiftLeft 1 16384))

def delta (m : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x2090511c1a6a24c241e993604095e9852a4213d4d654dd46094a09accf535e1b8055b6426629fdad3b72cb09ce28ca4af02afa950d89c0167e3bdaa46c1ce1fe7c15f9595b6de642a4b3278a837bb6bd53d55ba42b311014efce72947a0a959f5f6f82dd17eba259161c7d8a33e00285a02fc8edbdda953ff1b7c43a6c620e7f462f0a78c08f15e2cae32dbb2fcdabc2cfb26814ce94f24e286c9be97ede897b00543e2ab91eed5086c9335cc89ce855a5e038cea29953dd22c542f7a99c8d089581c4e0f3033d0e92e5fc1d75eb25fd48cd6075d6fc1f0a4bda022003025148da420181b726efdc6e3e3b0d58dd5133ffc79bbd9e3e98ed1cd9c66275c745bfd43ec6d8f0ddb3d26305fd1f3b960811759abc56665d5bcc198d3f3b4558fc4308c7e17c9c0103114d3074b03bcca69d64a892765356fed730da6e02545aedf03400e354471f25f2b39724786f2f2a94221fbd93a0339bce7b9a29f59e2785bb4d3fef85ae72624ee3b153265aac7c80d2537639750c01f09129f22e5ce344e1133d587dce388b87cbe72d837abe9d5ba87a5d21e01200f1add9b7d78d2631debe923717ad5b07b60ec25bf4ec3f590a9725fd3687ee4517000438203149909234dab6611ae0678a375ef29df7841f767eddb93e49dd9fe359871c31d56009a968024390cd9bcf3ed88790b5d4d50f0848f1a36a338de8e296baf251d562b8d2fd85a2002b1cd1b2adf1178ee414fae24dfdb08c4ff96483347887967524119c63a0b424ac3482c0219eb4bb40dc3f46195e661da81973c91a301d6501f9954346247011fe523000ca00000
    (Nat.mul 9 (Nat.mod (Nat.xor m (Nat.sub m 1)) 523))) 512

def wheel : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 65537]

end Low132

namespace Adaptive157
open Low132 (delta)
def walk (check : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,_,m => Nat.beq m 0
  | f+1,a,m =>
    Nat.beq m 0 ||
    let i := delta m
    let k := Nat.add a i
    Nat.beq (Nat.mod m (Nat.shiftLeft 1 i)) 0 && check k &&
    walk check f (Nat.succ k) (Nat.shiftRight m (Nat.succ i))

def packets (check : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | f+1,a,m =>
    walk check 200 a (Nat.mod m (Nat.shiftLeft 1 512)) &&
    packets check f (Nat.add a 512) (Nat.shiftRight m 512)

end Adaptive157

namespace Z12NeighborScan
def direct (d n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | g+1, w => Nat.ble 1 (Nat.mod n w) && direct d n g (Nat.add w d)

end Z12NeighborScan

namespace Z12Sprint
open Z12NeighborScan
def prod137 (d n w : Nat) : Nat :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 0)))
    (Nat.mod n (Nat.add w (Nat.mul d 1))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 2)))
    (Nat.mod n (Nat.add w (Nat.mul d 3)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 4)))
    (Nat.mod n (Nat.add w (Nat.mul d 5))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 6)))
    (Nat.mod n (Nat.add w (Nat.mul d 7))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 8)))
    (Nat.mod n (Nat.add w (Nat.mul d 9))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 10)))
    (Nat.mod n (Nat.add w (Nat.mul d 11)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 12)))
    (Nat.mod n (Nat.add w (Nat.mul d 13))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 14)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 15)))
    (Nat.mod n (Nat.add w (Nat.mul d 16))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 17)))
    (Nat.mod n (Nat.add w (Nat.mul d 18))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 19)))
    (Nat.mod n (Nat.add w (Nat.mul d 20)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 21)))
    (Nat.mod n (Nat.add w (Nat.mul d 22))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 23)))
    (Nat.mod n (Nat.add w (Nat.mul d 24))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 25)))
    (Nat.mod n (Nat.add w (Nat.mul d 26))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 27)))
    (Nat.mod n (Nat.add w (Nat.mul d 28)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 29)))
    (Nat.mod n (Nat.add w (Nat.mul d 30))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 31)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 32)))
    (Nat.mod n (Nat.add w (Nat.mul d 33)))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 34)))
    (Nat.mod n (Nat.add w (Nat.mul d 35))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 36)))
    (Nat.mod n (Nat.add w (Nat.mul d 37)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 38)))
    (Nat.mod n (Nat.add w (Nat.mul d 39))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 40)))
    (Nat.mod n (Nat.add w (Nat.mul d 41))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 42)))
    (Nat.mod n (Nat.add w (Nat.mul d 43))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 44)))
    (Nat.mod n (Nat.add w (Nat.mul d 45)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 46)))
    (Nat.mod n (Nat.add w (Nat.mul d 47))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 48)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 49)))
    (Nat.mod n (Nat.add w (Nat.mul d 50))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 51)))
    (Nat.mod n (Nat.add w (Nat.mul d 52))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 53)))
    (Nat.mod n (Nat.add w (Nat.mul d 54)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 55)))
    (Nat.mod n (Nat.add w (Nat.mul d 56))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 57)))
    (Nat.mod n (Nat.add w (Nat.mul d 58))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 59)))
    (Nat.mod n (Nat.add w (Nat.mul d 60))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 61)))
    (Nat.mod n (Nat.add w (Nat.mul d 62)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 63)))
    (Nat.mod n (Nat.add w (Nat.mul d 64))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 65)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 66)))
    (Nat.mod n (Nat.add w (Nat.mul d 67))))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 68)))
    (Nat.mod n (Nat.add w (Nat.mul d 69))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 70)))
    (Nat.mod n (Nat.add w (Nat.mul d 71)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 72)))
    (Nat.mod n (Nat.add w (Nat.mul d 73))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 74)))
    (Nat.mod n (Nat.add w (Nat.mul d 75))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 76)))
    (Nat.mod n (Nat.add w (Nat.mul d 77))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 78)))
    (Nat.mod n (Nat.add w (Nat.mul d 79)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 80)))
    (Nat.mod n (Nat.add w (Nat.mul d 81))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 82)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 83)))
    (Nat.mod n (Nat.add w (Nat.mul d 84))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 85)))
    (Nat.mod n (Nat.add w (Nat.mul d 86))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 87)))
    (Nat.mod n (Nat.add w (Nat.mul d 88)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 89)))
    (Nat.mod n (Nat.add w (Nat.mul d 90))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 91)))
    (Nat.mod n (Nat.add w (Nat.mul d 92))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 93)))
    (Nat.mod n (Nat.add w (Nat.mul d 94))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 95)))
    (Nat.mod n (Nat.add w (Nat.mul d 96)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 97)))
    (Nat.mod n (Nat.add w (Nat.mul d 98))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 99)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 100)))
    (Nat.mod n (Nat.add w (Nat.mul d 101)))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 102)))
    (Nat.mod n (Nat.add w (Nat.mul d 103))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 104)))
    (Nat.mod n (Nat.add w (Nat.mul d 105)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 106)))
    (Nat.mod n (Nat.add w (Nat.mul d 107))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 108)))
    (Nat.mod n (Nat.add w (Nat.mul d 109))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 110)))
    (Nat.mod n (Nat.add w (Nat.mul d 111))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 112)))
    (Nat.mod n (Nat.add w (Nat.mul d 113)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 114)))
    (Nat.mod n (Nat.add w (Nat.mul d 115))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 116)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 117)))
    (Nat.mod n (Nat.add w (Nat.mul d 118))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 119)))
    (Nat.mod n (Nat.add w (Nat.mul d 120))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 121)))
    (Nat.mod n (Nat.add w (Nat.mul d 122)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 123)))
    (Nat.mod n (Nat.add w (Nat.mul d 124))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 125)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 126)))
    (Nat.mod n (Nat.add w (Nat.mul d 127)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 128)))
    (Nat.mod n (Nat.add w (Nat.mul d 129))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 130)))
    (Nat.mod n (Nat.add w (Nat.mul d 131)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 132)))
    (Nat.mod n (Nat.add w (Nat.mul d 133))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 134)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 135)))
    (Nat.mod n (Nat.add w (Nat.mul d 136)))))))))))

def prod103 (d n w : Nat) : Nat :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 0)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 1)))
    (Nat.mod n (Nat.add w (Nat.mul d 2)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 3)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 4)))
    (Nat.mod n (Nat.add w (Nat.mul d 5))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 6)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 7)))
    (Nat.mod n (Nat.add w (Nat.mul d 8)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 9)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 10)))
    (Nat.mod n (Nat.add w (Nat.mul d 11)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 12)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 13)))
    (Nat.mod n (Nat.add w (Nat.mul d 14)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 15)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 16)))
    (Nat.mod n (Nat.add w (Nat.mul d 17))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 18)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 19)))
    (Nat.mod n (Nat.add w (Nat.mul d 20)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 21)))
    (Nat.mod n (Nat.add w (Nat.mul d 22))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 23)))
    (Nat.mod n (Nat.add w (Nat.mul d 24))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 25)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 26)))
    (Nat.mod n (Nat.add w (Nat.mul d 27)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 28)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 29)))
    (Nat.mod n (Nat.add w (Nat.mul d 30))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 31)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 32)))
    (Nat.mod n (Nat.add w (Nat.mul d 33)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 34)))
    (Nat.mod n (Nat.add w (Nat.mul d 35))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 36)))
    (Nat.mod n (Nat.add w (Nat.mul d 37)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 38)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 39)))
    (Nat.mod n (Nat.add w (Nat.mul d 40)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 41)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 42)))
    (Nat.mod n (Nat.add w (Nat.mul d 43))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 44)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 45)))
    (Nat.mod n (Nat.add w (Nat.mul d 46)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 47)))
    (Nat.mod n (Nat.add w (Nat.mul d 48))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 49)))
    (Nat.mod n (Nat.add w (Nat.mul d 50)))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 51)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 52)))
    (Nat.mod n (Nat.add w (Nat.mul d 53)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 54)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 55)))
    (Nat.mod n (Nat.add w (Nat.mul d 56))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 57)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 58)))
    (Nat.mod n (Nat.add w (Nat.mul d 59)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 60)))
    (Nat.mod n (Nat.add w (Nat.mul d 61))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 62)))
    (Nat.mod n (Nat.add w (Nat.mul d 63)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 64)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 65)))
    (Nat.mod n (Nat.add w (Nat.mul d 66)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 67)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 68)))
    (Nat.mod n (Nat.add w (Nat.mul d 69))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 70)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 71)))
    (Nat.mod n (Nat.add w (Nat.mul d 72)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 73)))
    (Nat.mod n (Nat.add w (Nat.mul d 74))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 75)))
    (Nat.mod n (Nat.add w (Nat.mul d 76))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 77)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 78)))
    (Nat.mod n (Nat.add w (Nat.mul d 79)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 80)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 81)))
    (Nat.mod n (Nat.add w (Nat.mul d 82))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 83)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 84)))
    (Nat.mod n (Nat.add w (Nat.mul d 85)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 86)))
    (Nat.mod n (Nat.add w (Nat.mul d 87))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 88)))
    (Nat.mod n (Nat.add w (Nat.mul d 89)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 90)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 91)))
    (Nat.mod n (Nat.add w (Nat.mul d 92)))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 93)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 94)))
    (Nat.mod n (Nat.add w (Nat.mul d 95))))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 96)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 97)))
    (Nat.mod n (Nat.add w (Nat.mul d 98)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 99)))
    (Nat.mod n (Nat.add w (Nat.mul d 100))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 101)))
    (Nat.mod n (Nat.add w (Nat.mul d 102))))))))))

def prod69 (d n w : Nat) : Nat :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 0)))
    (Nat.mod n (Nat.add w (Nat.mul d 1))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 2)))
    (Nat.mod n (Nat.add w (Nat.mul d 3)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 4)))
    (Nat.mod n (Nat.add w (Nat.mul d 5))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 6)))
    (Nat.mod n (Nat.add w (Nat.mul d 7))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 8)))
    (Nat.mod n (Nat.add w (Nat.mul d 9))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 10)))
    (Nat.mod n (Nat.add w (Nat.mul d 11)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 12)))
    (Nat.mod n (Nat.add w (Nat.mul d 13))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 14)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 15)))
    (Nat.mod n (Nat.add w (Nat.mul d 16))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 17)))
    (Nat.mod n (Nat.add w (Nat.mul d 18))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 19)))
    (Nat.mod n (Nat.add w (Nat.mul d 20)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 21)))
    (Nat.mod n (Nat.add w (Nat.mul d 22))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 23)))
    (Nat.mod n (Nat.add w (Nat.mul d 24))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 25)))
    (Nat.mod n (Nat.add w (Nat.mul d 26))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 27)))
    (Nat.mod n (Nat.add w (Nat.mul d 28)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 29)))
    (Nat.mod n (Nat.add w (Nat.mul d 30))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 31)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 32)))
    (Nat.mod n (Nat.add w (Nat.mul d 33)))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 34)))
    (Nat.mod n (Nat.add w (Nat.mul d 35))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 36)))
    (Nat.mod n (Nat.add w (Nat.mul d 37)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 38)))
    (Nat.mod n (Nat.add w (Nat.mul d 39))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 40)))
    (Nat.mod n (Nat.add w (Nat.mul d 41))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 42)))
    (Nat.mod n (Nat.add w (Nat.mul d 43))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 44)))
    (Nat.mod n (Nat.add w (Nat.mul d 45)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 46)))
    (Nat.mod n (Nat.add w (Nat.mul d 47))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 48)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 49)))
    (Nat.mod n (Nat.add w (Nat.mul d 50))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 51)))
    (Nat.mod n (Nat.add w (Nat.mul d 52))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 53)))
    (Nat.mod n (Nat.add w (Nat.mul d 54)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 55)))
    (Nat.mod n (Nat.add w (Nat.mul d 56))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 57)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 58)))
    (Nat.mod n (Nat.add w (Nat.mul d 59)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 60)))
    (Nat.mod n (Nat.add w (Nat.mul d 61))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 62)))
    (Nat.mod n (Nat.add w (Nat.mul d 63)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 64)))
    (Nat.mod n (Nat.add w (Nat.mul d 65))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 66)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 67)))
    (Nat.mod n (Nat.add w (Nat.mul d 68))))))))))

def prod35 (d n w : Nat) : Nat :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 0)))
    (Nat.mod n (Nat.add w (Nat.mul d 1))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 2)))
    (Nat.mod n (Nat.add w (Nat.mul d 3)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 4)))
    (Nat.mod n (Nat.add w (Nat.mul d 5))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 6)))
    (Nat.mod n (Nat.add w (Nat.mul d 7))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 8)))
    (Nat.mod n (Nat.add w (Nat.mul d 9))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 10)))
    (Nat.mod n (Nat.add w (Nat.mul d 11)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 12)))
    (Nat.mod n (Nat.add w (Nat.mul d 13))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 14)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 15)))
    (Nat.mod n (Nat.add w (Nat.mul d 16))))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 17)))
    (Nat.mod n (Nat.add w (Nat.mul d 18))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 19)))
    (Nat.mod n (Nat.add w (Nat.mul d 20)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 21)))
    (Nat.mod n (Nat.add w (Nat.mul d 22))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 23)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 24)))
    (Nat.mod n (Nat.add w (Nat.mul d 25)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 26)))
    (Nat.mod n (Nat.add w (Nat.mul d 27))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 28)))
    (Nat.mod n (Nat.add w (Nat.mul d 29)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 30)))
    (Nat.mod n (Nat.add w (Nat.mul d 31))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 32)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 33)))
    (Nat.mod n (Nat.add w (Nat.mul d 34)))))))))

def prod18 (d n w : Nat) : Nat :=
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 0)))
    (Nat.mod n (Nat.add w (Nat.mul d 1))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 2)))
    (Nat.mod n (Nat.add w (Nat.mul d 3)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 4)))
    (Nat.mod n (Nat.add w (Nat.mul d 5))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 6)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 7)))
    (Nat.mod n (Nat.add w (Nat.mul d 8)))))))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 9)))
    (Nat.mod n (Nat.add w (Nat.mul d 10))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 11)))
    (Nat.mod n (Nat.add w (Nat.mul d 12)))))
    (Nat.mul (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 13)))
    (Nat.mod n (Nat.add w (Nat.mul d 14))))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 15)))
    (Nat.mul (Nat.mod n (Nat.add w (Nat.mul d 16)))
    (Nat.mod n (Nat.add w (Nat.mul d 17))))))))


def run (d n k w : Nat) : Bool :=
  if k = 137 then Nat.ble 1 (prod137 d n w) else
  if k = 103 then Nat.ble 1 (prod103 d n w) else
  if k = 69 then Nat.ble 1 (prod69 d n w) else
  if k = 35 then Nat.ble 1 (prod35 d n w) else
  if k = 18 then Nat.ble 1 (prod18 d n w) else
  direct d n k w

end Z12Sprint

namespace Z12Summit

def wheel := Low132.wheel.dropLast.filter (fun p => p != 257)

def test (j : Nat) : Bool :=
  let y := Nat.succ (Nat.mul 2 j)
  let d := Nat.sub y 83623936
  let a := Nat.mul 83623936 (Nat.sub y 1)
  let n := Nat.sub (Nat.mul a (Nat.mul 83623935 y)) (Nat.mul 3 d)
  let s := Nat.mul 2 d
  Nat.beq y 158721509 || Z12Sprint.run s n 18 (Nat.sub s (Nat.mod (Nat.add a d) s))

def tile (f : Nat → Bool) (a i : Nat) : Bool :=
  let j := Nat.add a (Nat.mul i 16384)
  Adaptive157.packets f 32 j (Low132.seed wheel j)

def blocks (f : Nat → Bool) (a : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, i => tile f a i && blocks f a k (Nat.succ i)

end Z12Summit



namespace Z12Summit
variable {f : Nat → Bool} {t : Nat}

def Covers (f : Nat → Bool) (t : Nat) (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → tile f t i = true

theorem Covers.join {a b c : Nat} (l : Covers f t a b) (r : Covers f t b c) : Covers f t a c := by
  intro i ha hc
  rcases Nat.lt_or_ge i b with h|h
  · exact l i ha h
  · exact r i h hc

theorem spread {k i : Nat} (h : blocks f t k i = true) : Covers f t i (i+k) := by
  induction k generalizing i with
  | zero => intro j h₁ h₂; omega
  | succ k ih =>
    rw [blocks,Bool.and_eq_true] at h
    intro j h₁ h₂
    rcases Nat.eq_or_lt_of_le h₁ with e|e
    · subst j; exact h.1
    exact ih h.2 j e (by omega)

end Z12Summit

end Conjectures.OddPerfect.ZelinskyZ12Tail353Part929Tiles0Part206
