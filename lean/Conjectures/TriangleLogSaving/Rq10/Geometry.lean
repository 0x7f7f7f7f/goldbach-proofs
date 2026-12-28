import Conjectures.TriangleLogSaving.Rq10.Data
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

section
namespace RQTenData
open RQTenRefine
def source : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa0))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x7)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x78))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x35)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x94)) (.fork (.tip 0x7d) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x1b)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x4e)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x10)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9d)) (.fork (.tip 0x88) (.tip 0x97))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x47)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x2d)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9e)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x87) (.tip 0x58)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x12)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x88) (.tip 0x86))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x3b)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x23)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x57)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x18)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x92)) (.fork (.tip 0x7b) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x49)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xa8))) (.fork (.fork (.tip 0x72) (.tip 0x9f)) (.fork (.tip 0x8d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x2f)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x69)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0x1))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0xb)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x7f))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x37)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x94)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x28)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x51)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x17)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0xa6))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x77) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x43)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x8d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x2c)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9e)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x87) (.tip 0x60)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0xd)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9d)) (.fork (.tip 0x88) (.tip 0x8c))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x42)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x26)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x5a)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x1c)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x92)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x4b)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0x9f)) (.fork (.tip 0x8d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x33)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7d) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x71)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x8))) (.fork (.fork (.tip 0x75) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa0))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0xb)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x7f))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x37)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x94)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x28)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x51)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x17)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0xa6))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x43)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x2c)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9e)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x87) (.tip 0x60)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0xd)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9d)) (.fork (.tip 0x88) (.tip 0x8c))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x42)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x26)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x5a)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x1c)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x92)) (.fork (.tip 0x7b) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x4b)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xa8))) (.fork (.fork (.tip 0x72) (.tip 0x9f)) (.fork (.tip 0x8d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x33)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x79) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x71)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0x8))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x12)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x86))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x3b)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x23)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x57)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x18)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7b) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x49)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xa8))) (.fork (.fork (.tip 0x72) (.tip 0x9f)) (.fork (.tip 0x8d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x2f)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9e)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x87) (.tip 0x69)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0x1))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8e)) (.fork (.tip 0x75) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x10)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6f) (.tip 0x9d)) (.fork (.tip 0x88) (.tip 0x97))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6b) (.tip 0x9b)) (.fork (.tip 0x85) (.tip 0x47)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x96)) (.fork (.tip 0x7d) (.tip 0xa8))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x99)) (.fork (.tip 0x84) (.tip 0x2d)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6d) (.tip 0x9c)) (.fork (.tip 0x87) (.tip 0x58)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x98)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x8f)) (.fork (.tip 0x76) (.tip 0xa1))) (.fork (.fork (.tip 0x68) (.tip 0x99)) (.fork (.tip 0x83) (.tip 0x1b)))) (.fork (.fork (.fork (.tip 0x64) (.tip 0x92)) (.fork (.tip 0x7b) (.tip 0xa7))) (.fork (.fork (.tip 0x6f) (.tip 0x9e)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x91)) (.fork (.tip 0x79) (.tip 0xa4))) (.fork (.fork (.tip 0x6b) (.tip 0x9c)) (.fork (.tip 0x85) (.tip 0x4e)))) (.fork (.fork (.fork (.tip 0x67) (.tip 0x96)) (.fork (.tip 0x80) (.tip 0xaa))) (.fork (.fork (.tip 0x72) (.tip 0xa0)) (.fork (.tip 0x8d) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x90)) (.fork (.tip 0x77) (.tip 0xa2))) (.fork (.fork (.tip 0x6a) (.tip 0x9b)) (.fork (.tip 0x84) (.tip 0x35)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0x94)) (.fork (.tip 0x7d) (.tip 0xa7))) (.fork (.fork (.tip 0x70) (.tip 0x9f)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x92)) (.fork (.tip 0x7a) (.tip 0xa5))) (.fork (.fork (.tip 0x6d) (.tip 0x9d)) (.fork (.tip 0x87) (.tip 0x78)))) (.fork (.fork (.fork (.tip 0x68) (.tip 0x98)) (.fork (.tip 0x83) (.tip 0x7))) (.fork (.fork (.tip 0x75) (.tip 0xa0)) (.fork (.tip 0x8e) (.tip 0x0)))))))))))
def target : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x61)) (.fork (.tip 0x16) (.tip 0x9f))) (.fork (.fork (.tip 0x9) (.tip 0x80)) (.fork (.tip 0x13) (.tip 0x67)))) (.fork (.fork (.fork (.tip 0x59) (.tip 0x21)) (.fork (.tip 0x16) (.tip 0x29))) (.fork (.fork (.tip 0x96) (.tip 0x34)) (.fork (.tip 0x7d) (.tip 0x7e))))) (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0x22)) (.fork (.tip 0x56) (.tip 0x6a))) (.fork (.fork (.tip 0x8e) (.tip 0x15)) (.fork (.tip 0x91) (.tip 0x3e)))) (.fork (.fork (.fork (.tip 0x12) (.tip 0x99)) (.fork (.tip 0x16) (.tip 0xa0))) (.fork (.fork (.tip 0x56) (.tip 0x15)) (.fork (.tip 0x77) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x99) (.tip 0x41)) (.fork (.tip 0x42) (.tip 0x96))) (.fork (.fork (.tip 0x9f) (.tip 0x59)) (.fork (.tip 0xa4) (.tip 0x26)))) (.fork (.fork (.fork (.tip 0x24) (.tip 0x5)) (.fork (.tip 0x17) (.tip 0xa))) (.fork (.fork (.tip 0x85) (.tip 0x50)) (.fork (.tip 0x88) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x41)) (.fork (.tip 0x29) (.tip 0x5e))) (.fork (.fork (.tip 0x90) (.tip 0x12)) (.fork (.tip 0x88) (.tip 0x64)))) (.fork (.fork (.fork (.tip 0x15) (.tip 0x89)) (.fork (.tip 0x17) (.tip 0x16))) (.fork (.fork (.tip 0x29) (.tip 0x9)) (.fork (.tip 0x46) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0xa2)) (.fork (.tip 0x8d) (.tip 0x1e))) (.fork (.fork (.tip 0x77) (.tip 0xa0)) (.fork (.tip 0x63) (.tip 0x4f)))) (.fork (.fork (.fork (.tip 0x91) (.tip 0x6a)) (.fork (.tip 0x8d) (.tip 0x84))) (.fork (.fork (.tip 0xf) (.tip 0xa8)) (.fork (.tip 0x15) (.tip 0x93))))) (.fork (.fork (.fork (.fork (.tip 0x13) (.tip 0x90)) (.fork (.tip 0x9b) (.tip 0x5))) (.fork (.fork (.tip 0x22) (.tip 0x88)) (.fork (.tip 0x15) (.tip 0x47)))) (.fork (.fork (.fork (.tip 0x7d) (.tip 0x17)) (.fork (.tip 0x8d) (.tip 0x66))) (.fork (.fork (.tip 0x9b) (.tip 0x88)) (.fork (.tip 0x9f) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x29) (.tip 0x8e)) (.fork (.tip 0x7) (.tip 0x21))) (.fork (.fork (.tip 0x41) (.tip 0x91)) (.fork (.tip 0x59) (.tip 0x3d)))) (.fork (.fork (.fork (.tip 0x79) (.tip 0x5e)) (.fork (.tip 0x89) (.tip 0x80))) (.fork (.fork (.tip 0x7) (.tip 0x98)) (.fork (.tip 0x9) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa4) (.tip 0x8e)) (.fork (.tip 0x84) (.tip 0x99))) (.fork (.fork (.tip 0x1e) (.tip 0x7d)) (.fork (.tip 0x12) (.tip 0xa7)))) (.fork (.fork (.fork (.tip 0x88) (.tip 0xa)) (.fork (.tip 0x89) (.tip 0x8d))) (.fork (.fork (.tip 0x84) (.tip 0x77)) (.fork (.tip 0xc) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x24) (.tip 0x84)) (.fork (.tip 0x46) (.tip 0xa))) (.fork (.fork (.tip 0x17) (.tip 0x96)) (.fork (.tip 0x41) (.tip 0xaa)))) (.fork (.fork (.fork (.tip 0x6a) (.tip 0x59)) (.fork (.tip 0x46) (.tip 0x61))) (.fork (.fork (.tip 0xa0) (.tip 0x6b)) (.fork (.tip 0x7) (.tip 0x6c))))) (.fork (.fork (.fork (.fork (.tip 0xa2) (.tip 0x66)) (.fork (.tip 0x88) (.tip 0x91))) (.fork (.fork (.tip 0xa4) (.tip 0x56)) (.fork (.tip 0x7) (.tip 0x65)))) (.fork (.fork (.fork (.tip 0x42) (.tip 0x9)) (.fork (.tip 0x46) (.tip 0x22))) (.fork (.fork (.tip 0x88) (.tip 0x56)) (.fork (.tip 0x89) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x63)) (.fork (.tip 0x7d) (.tip 0xa0))) (.fork (.fork (.tip 0x13) (.tip 0x6a)) (.fork (.tip 0x21) (.tip 0x2b)))) (.fork (.fork (.fork (.tip 0x5e) (.tip 0x24)) (.fork (.tip 0x77) (.tip 0x1e))) (.fork (.fork (.tip 0x98) (.tip 0x85)) (.fork (.tip 0x9b) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x8e) (.tip 0x63)) (.fork (.tip 0x61) (.tip 0x79))) (.fork (.fork (.tip 0xa) (.tip 0x42)) (.fork (.tip 0x9b) (.tip 0x7a)))) (.fork (.fork (.fork (.tip 0x56) (.tip 0x9f)) (.fork (.tip 0x77) (.tip 0x46))) (.fork (.fork (.tip 0x61) (.tip 0x17)) (.fork (.tip 0x8d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x79) (.tip 0x13)) (.fork (.tip 0x12) (.tip 0x80))) (.fork (.fork (.tip 0x89) (.tip 0x21)) (.fork (.tip 0x8e) (.tip 0x9d)))) (.fork (.fork (.fork (.tip 0x5) (.tip 0x91)) (.fork (.tip 0x9) (.tip 0xa2))) (.fork (.fork (.tip 0x50) (.tip 0xf)) (.fork (.tip 0x56) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x41) (.tip 0x13)) (.fork (.tip 0xc) (.tip 0x24))) (.fork (.fork (.tip 0x66) (.tip 0x9b)) (.fork (.tip 0x56) (.tip 0xa9)))) (.fork (.fork (.fork (.tip 0x7) (.tip 0x77)) (.fork (.tip 0x9) (.tip 0x90))) (.fork (.fork (.tip 0xc) (.tip 0x9b)) (.fork (.tip 0x16) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0xa4)) (.fork (.tip 0x15) (.tip 0x59))) (.fork (.fork (.tip 0x63) (.tip 0x7)) (.fork (.tip 0x6a) (.tip 0x44)))) (.fork (.fork (.fork (.tip 0x99) (.tip 0x79)) (.fork (.tip 0x9f) (.tip 0x96))) (.fork (.fork (.tip 0x15) (.tip 0x7)) (.fork (.tip 0x17) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x21) (.tip 0xa4)) (.fork (.tip 0xa2) (.tip 0xc))) (.fork (.fork (.tip 0x80) (.tip 0x6)) (.fork (.tip 0x42) (.tip 0x40)))) (.fork (.fork (.fork (.tip 0x9b) (.tip 0x1e)) (.fork (.tip 0x9f) (.tip 0x78))) (.fork (.fork (.tip 0xa2) (.tip 0x89)) (.fork (.tip 0x29) (.tip 0x0))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x13) (.tip 0x6a)) (.fork (.tip 0x34) (.tip 0x7))) (.fork (.fork (.tip 0xf) (.tip 0x88)) (.fork (.tip 0x24) (.tip 0x4e)))) (.fork (.fork (.fork (.tip 0x61) (.tip 0x29)) (.fork (.tip 0x34) (.tip 0x59))) (.fork (.fork (.tip 0x9b) (.tip 0x46)) (.fork (.tip 0x90) (.tip 0x7c))))) (.fork (.fork (.fork (.fork (.tip 0x91) (.tip 0x42)) (.fork (.tip 0x80) (.tip 0x84))) (.fork (.fork (.tip 0x99) (.tip 0x1e)) (.fork (.tip 0xa2) (.tip 0x94)))) (.fork (.fork (.fork (.tip 0x22) (.tip 0xa4)) (.fork (.tip 0x34) (.tip 0x12))) (.fork (.fork (.tip 0x80) (.tip 0x1e)) (.fork (.tip 0x85) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xa4) (.tip 0x5e)) (.fork (.tip 0x66) (.tip 0x9b))) (.fork (.fork (.tip 0x5) (.tip 0x61)) (.fork (.tip 0xc) (.tip 0xa6)))) (.fork (.fork (.fork (.tip 0x41) (.tip 0x13)) (.fork (.tip 0x50) (.tip 0x15))) (.fork (.fork (.tip 0x89) (.tip 0x77)) (.fork (.tip 0x96) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x79) (.tip 0x5e)) (.fork (.tip 0x59) (.tip 0x63))) (.fork (.fork (.tip 0x7) (.tip 0x22)) (.fork (.tip 0x96) (.tip 0x4c)))) (.fork (.fork (.fork (.tip 0x1e) (.tip 0x98)) (.fork (.tip 0x50) (.tip 0x34))) (.fork (.fork (.tip 0x59) (.tip 0xf)) (.fork (.tip 0x6b) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x5)) (.fork (.tip 0xa8) (.tip 0x56))) (.fork (.fork (.tip 0x85) (.tip 0xc)) (.fork (.tip 0x79) (.tip 0x58)))) (.fork (.fork (.fork (.tip 0xa2) (.tip 0x84)) (.fork (.tip 0xa8) (.tip 0x91))) (.fork (.fork (.tip 0x17) (.tip 0x9)) (.fork (.tip 0x1e) (.tip 0x5a))))) (.fork (.fork (.fork (.fork (.tip 0x24) (.tip 0x5)) (.fork (.tip 0xa0) (.tip 0x13))) (.fork (.fork (.tip 0x42) (.tip 0x96)) (.fork (.tip 0x1e) (.tip 0xa5)))) (.fork (.fork (.fork (.tip 0x90) (.tip 0x50)) (.fork (.tip 0xa8) (.tip 0x7d))) (.fork (.fork (.tip 0xa0) (.tip 0x96)) (.fork (.tip 0x6) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x99)) (.fork (.tip 0xa) (.tip 0x29))) (.fork (.fork (.tip 0x5e) (.tip 0xa2)) (.fork (.tip 0x61) (.tip 0x9e)))) (.fork (.fork (.fork (.tip 0x8e) (.tip 0x63)) (.fork (.tip 0x98) (.tip 0x88))) (.fork (.fork (.tip 0xa) (.tip 0x9f)) (.fork (.tip 0xf) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x99)) (.fork (.tip 0x91) (.tip 0xa4))) (.fork (.fork (.tip 0x56) (.tip 0x90)) (.fork (.tip 0x22) (.tip 0x7b)))) (.fork (.fork (.fork (.tip 0x96) (.tip 0x15)) (.fork (.tip 0x98) (.tip 0xa8))) (.fork (.fork (.tip 0x91) (.tip 0x85)) (.fork (.tip 0x21) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x41) (.tip 0x91)) (.fork (.tip 0x6b) (.tip 0x15))) (.fork (.fork (.tip 0x50) (.tip 0x9b)) (.fork (.tip 0x5e) (.tip 0x5b)))) (.fork (.fork (.fork (.tip 0x84) (.tip 0x61)) (.fork (.tip 0x6b) (.tip 0x6a))) (.fork (.fork (.tip 0x9) (.tip 0x8d)) (.fork (.tip 0xa) (.tip 0x95))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x7d)) (.fork (.tip 0x96) (.tip 0xa2))) (.fork (.fork (.tip 0x12) (.tip 0x80)) (.fork (.tip 0xa) (.tip 0x76)))) (.fork (.fork (.fork (.tip 0x66) (.tip 0xf)) (.fork (.tip 0x6b) (.tip 0x42))) (.fork (.fork (.tip 0x96) (.tip 0x80)) (.fork (.tip 0x98) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x21) (.tip 0x79)) (.fork (.tip 0x90) (.tip 0xc))) (.fork (.fork (.tip 0x24) (.tip 0x84)) (.fork (.tip 0x29) (.tip 0x43)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x41)) (.fork (.tip 0x85) (.tip 0x56))) (.fork (.fork (.tip 0x9f) (.tip 0x89)) (.fork (.tip 0xa0) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x99) (.tip 0x79)) (.fork (.tip 0x6a) (.tip 0x8e))) (.fork (.fork (.tip 0x15) (.tip 0x66)) (.fork (.tip 0xa0) (.tip 0x5f)))) (.fork (.fork (.fork (.tip 0x80) (.tip 0x7)) (.fork (.tip 0x85) (.tip 0x6b))) (.fork (.fork (.tip 0x6a) (.tip 0x50)) (.fork (.tip 0xa8) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x8e) (.tip 0x24)) (.fork (.tip 0x22) (.tip 0x88))) (.fork (.fork (.tip 0x98) (.tip 0x29)) (.fork (.tip 0x99) (.tip 0x82)))) (.fork (.fork (.fork (.tip 0x13) (.tip 0xa2)) (.fork (.tip 0xf) (.tip 0x7))) (.fork (.fork (.tip 0x77) (.tip 0x17)) (.fork (.tip 0x80) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0x24)) (.fork (.tip 0x21) (.tip 0x41))) (.fork (.fork (.tip 0x7d) (.tip 0xa0)) (.fork (.tip 0x80) (.tip 0x52)))) (.fork (.fork (.fork (.tip 0xa) (.tip 0x85)) (.fork (.tip 0xf) (.tip 0x6))) (.fork (.fork (.tip 0x21) (.tip 0xa0)) (.fork (.tip 0x34) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x6a) (.tip 0x12)) (.fork (.tip 0x1e) (.tip 0x61))) (.fork (.fork (.tip 0x79) (.tip 0xa)) (.fork (.tip 0x84) (.tip 0x4d)))) (.fork (.fork (.fork (.tip 0xa4) (.tip 0x8e)) (.fork (.tip 0x6) (.tip 0x9b))) (.fork (.fork (.tip 0x1e) (.tip 0xa)) (.fork (.tip 0x50) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x29) (.tip 0xc)) (.fork (.tip 0x6) (.tip 0x21))) (.fork (.fork (.tip 0x88) (.tip 0x16)) (.fork (.tip 0x66) (.tip 0x20)))) (.fork (.fork (.fork (.tip 0xa0) (.tip 0x56)) (.fork (.tip 0x5) (.tip 0xa3))) (.fork (.fork (.tip 0x6) (.tip 0x98)) (.fork (.tip 0x59) (.tip 0x0)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x63)) (.fork (.tip 0x22) (.tip 0xa0))) (.fork (.fork (.tip 0xa) (.tip 0x85)) (.fork (.tip 0x21) (.tip 0x2e)))) (.fork (.fork (.fork (.tip 0x5e) (.tip 0x24)) (.fork (.tip 0x22) (.tip 0x41))) (.fork (.fork (.tip 0x98) (.tip 0x42)) (.fork (.tip 0x8d) (.tip 0x74))))) (.fork (.fork (.fork (.fork (.tip 0x8e) (.tip 0x34)) (.fork (.tip 0x77) (.tip 0x79))) (.fork (.fork (.tip 0x91) (.tip 0x17)) (.fork (.tip 0x99) (.tip 0x92)))) (.fork (.fork (.fork (.tip 0x16) (.tip 0xa2)) (.fork (.tip 0x22) (.tip 0x6))) (.fork (.fork (.tip 0x77) (.tip 0x17)) (.fork (.tip 0x80) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0xa2) (.tip 0x59)) (.fork (.tip 0x46) (.tip 0x98))) (.fork (.fork (.tip 0xa0) (.tip 0x5e)) (.fork (.tip 0x5) (.tip 0x8c)))) (.fork (.fork (.fork (.tip 0x29) (.tip 0xc)) (.fork (.tip 0x1e) (.tip 0xf))) (.fork (.fork (.tip 0x88) (.tip 0x56)) (.fork (.tip 0x89) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x6a) (.tip 0x59)) (.fork (.tip 0x41) (.tip 0x61))) (.fork (.fork (.tip 0xa8) (.tip 0x16)) (.fork (.tip 0x89) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x17) (.tip 0x96)) (.fork (.tip 0x1e) (.tip 0x22))) (.fork (.fork (.tip 0x41) (.tip 0xa)) (.fork (.tip 0x66) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0xa4)) (.fork (.tip 0x90) (.tip 0x50))) (.fork (.fork (.tip 0x80) (.tip 0x5)) (.fork (.tip 0x6a) (.tip 0x2a)))) (.fork (.fork (.fork (.tip 0x99) (.tip 0x79)) (.fork (.tip 0x90) (.tip 0x8e))) (.fork (.fork (.tip 0x15) (.tip 0x7)) (.fork (.tip 0x17) (.tip 0x28))))) (.fork (.fork (.fork (.fork (.tip 0x21) (.tip 0xa8)) (.fork (.tip 0x9f) (.tip 0xc))) (.fork (.fork (.tip 0x34) (.tip 0x89)) (.fork (.tip 0x17) (.tip 0x83)))) (.fork (.fork (.fork (.tip 0x8d) (.tip 0x1e)) (.fork (.tip 0x90) (.tip 0x6b))) (.fork (.fork (.tip 0x9f) (.tip 0x89)) (.fork (.tip 0xa0) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x41) (.tip 0x91)) (.fork (.tip 0x9) (.tip 0x24))) (.fork (.fork (.tip 0x59) (.tip 0x99)) (.fork (.tip 0x5e) (.tip 0x4)))) (.fork (.fork (.fork (.tip 0x84) (.tip 0x61)) (.fork (.tip 0x96) (.tip 0x85))) (.fork (.fork (.tip 0x9) (.tip 0x9b)) (.fork (.tip 0xa) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x91)) (.fork (.tip 0x8e) (.tip 0xa2))) (.fork (.fork (.tip 0x50) (.tip 0x8d)) (.fork (.tip 0x16) (.tip 0x3b)))) (.fork (.fork (.fork (.tip 0x89) (.tip 0xf)) (.fork (.tip 0x96) (.tip 0x90))) (.fork (.fork (.tip 0x8e) (.tip 0x80)) (.fork (.tip 0x13) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x29) (.tip 0x8e)) (.fork (.tip 0x66) (.tip 0xf))) (.fork (.fork (.tip 0x1e) (.tip 0x98)) (.fork (.tip 0x59) (.tip 0xd)))) (.fork (.fork (.fork (.tip 0x79) (.tip 0x5e)) (.fork (.tip 0x66) (.tip 0x63))) (.fork (.fork (.tip 0x7) (.tip 0x7d)) (.fork (.tip 0x9) (.tip 0x30))))) (.fork (.fork (.fork (.fork (.tip 0xa4) (.tip 0x6b)) (.fork (.tip 0x89) (.tip 0x99))) (.fork (.fork (.tip 0x6) (.tip 0x77)) (.fork (.tip 0x9) (.tip 0x57)))) (.fork (.fork (.fork (.tip 0x46) (.tip 0xa)) (.fork (.tip 0x66) (.tip 0x34))) (.fork (.fork (.tip 0x89) (.tip 0x77)) (.fork (.tip 0x96) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x13) (.tip 0x6a)) (.fork (.tip 0x8d) (.tip 0x5))) (.fork (.fork (.tip 0x21) (.tip 0x79)) (.fork (.tip 0x24) (.tip 0x37)))) (.fork (.fork (.fork (.tip 0x61) (.tip 0x29)) (.fork (.tip 0x80) (.tip 0x50))) (.fork (.fork (.tip 0x9b) (.tip 0x88)) (.fork (.tip 0x9f) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x91) (.tip 0x6a)) (.fork (.tip 0x63) (.tip 0x84))) (.fork (.fork (.tip 0xf) (.tip 0x46)) (.fork (.tip 0x9f) (.tip 0x2)))) (.fork (.fork (.fork (.tip 0x77) (.tip 0xa0)) (.fork (.tip 0x80) (.tip 0x66))) (.fork (.fork (.tip 0x63) (.tip 0x1e)) (.fork (.tip 0x90) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0x21)) (.fork (.tip 0x16) (.tip 0x85))) (.fork (.fork (.tip 0x96) (.tip 0x24)) (.fork (.tip 0x91) (.tip 0x71)))) (.fork (.fork (.fork (.tip 0xc) (.tip 0x99)) (.fork (.tip 0xa) (.tip 0xa4))) (.fork (.fork (.tip 0x56) (.tip 0x15)) (.fork (.tip 0x77) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x21)) (.fork (.tip 0x13) (.tip 0x29))) (.fork (.fork (.tip 0x6b) (.tip 0x9f)) (.fork (.tip 0x77) (.tip 0x38)))) (.fork (.fork (.fork (.tip 0x9) (.tip 0x80)) (.fork (.tip 0xa) (.tip 0xa8))) (.fork (.fork (.tip 0x13) (.tip 0x9f)) (.fork (.tip 0x22) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x63) (.tip 0x6)) (.fork (.tip 0x17) (.tip 0x5e))) (.fork (.fork (.tip 0x6a) (.tip 0x9)) (.fork (.tip 0x79) (.tip 0x45)))) (.fork (.fork (.fork (.tip 0xa2) (.tip 0x84)) (.fork (.tip 0xa0) (.tip 0x98))) (.fork (.fork (.tip 0x17) (.tip 0x9)) (.fork (.tip 0x1e) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x24) (.tip 0x5)) (.fork (.tip 0xa4) (.tip 0x13))) (.fork (.fork (.tip 0x85) (.tip 0x12)) (.fork (.tip 0x46) (.tip 0x1)))) (.fork (.fork (.fork (.tip 0x9f) (.tip 0x50)) (.fork (.tip 0xa0) (.tip 0x6e))) (.fork (.fork (.tip 0xa4) (.tip 0x96)) (.fork (.tip 0x41) (.tip 0x0))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x21) (.tip 0x79)) (.fork (.tip 0x42) (.tip 0x9))) (.fork (.fork (.tip 0x15) (.tip 0x89)) (.fork (.tip 0x29) (.tip 0x4b)))) (.fork (.fork (.fork (.tip 0x63) (.tip 0x41)) (.fork (.tip 0x42) (.tip 0x5e))) (.fork (.fork (.tip 0x9f) (.tip 0x66)) (.fork (.tip 0xa8) (.tip 0x3))))) (.fork (.fork (.fork (.fork (.tip 0x99) (.tip 0x46)) (.fork (.tip 0x85) (.tip 0x8e))) (.fork (.fork (.tip 0xa2) (.tip 0x50)) (.fork (.tip 0xa4) (.tip 0x3c)))) (.fork (.fork (.fork (.tip 0x34) (.tip 0x7)) (.fork (.tip 0x42) (.tip 0x16))) (.fork (.fork (.tip 0x85) (.tip 0x50)) (.fork (.tip 0x88) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5) (.tip 0x61)) (.fork (.tip 0x6b) (.tip 0x9f))) (.fork (.fork (.tip 0xc) (.tip 0x63)) (.fork (.tip 0x13) (.tip 0x18)))) (.fork (.fork (.fork (.tip 0x59) (.tip 0x21)) (.fork (.tip 0x56) (.tip 0x17))) (.fork (.fork (.tip 0x96) (.tip 0x80)) (.fork (.tip 0x98) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x84) (.tip 0x61)) (.fork (.tip 0x5e) (.tip 0x6a))) (.fork (.fork (.tip 0x9) (.tip 0x34)) (.fork (.tip 0x98) (.tip 0x25)))) (.fork (.fork (.fork (.tip 0x50) (.tip 0x9b)) (.fork (.tip 0x56) (.tip 0x42))) (.fork (.fork (.tip 0x5e) (.tip 0x15)) (.fork (.tip 0x7d) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x6a) (.tip 0xc)) (.fork (.tip 0x6) (.tip 0x77))) (.fork (.fork (.tip 0x88) (.tip 0x13)) (.fork (.tip 0x84) (.tip 0x32)))) (.fork (.fork (.fork (.tip 0xa4) (.tip 0x8e)) (.fork (.tip 0x7) (.tip 0x99))) (.fork (.fork (.tip 0x1e) (.tip 0xa)) (.fork (.tip 0x50) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x29) (.tip 0xc)) (.fork (.tip 0x5) (.tip 0x21))) (.fork (.fork (.tip 0x46) (.tip 0x98)) (.fork (.tip 0x50) (.tip 0x54)))) (.fork (.fork (.fork (.tip 0xa8) (.tip 0x56)) (.fork (.tip 0x7) (.tip 0x8d))) (.fork (.fork (.tip 0x5) (.tip 0x98)) (.fork (.tip 0x12) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x5e) (.tip 0xa2)) (.fork (.tip 0xf) (.tip 0x41))) (.fork (.fork (.tip 0x61) (.tip 0xa4)) (.fork (.tip 0x63) (.tip 0x1d)))) (.fork (.fork (.fork (.tip 0x91) (.tip 0x6a)) (.fork (.tip 0x9b) (.tip 0x89))) (.fork (.fork (.tip 0xf) (.tip 0xa0)) (.fork (.tip 0x15) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x13) (.tip 0xa2)) (.fork (.tip 0x99) (.tip 0x5))) (.fork (.fork (.tip 0x77) (.tip 0xa8)) (.fork (.tip 0x34) (.tip 0x33)))) (.fork (.fork (.fork (.tip 0x98) (.tip 0x17)) (.fork (.tip 0x9b) (.tip 0x19))) (.fork (.fork (.tip 0x99) (.tip 0x88)) (.fork (.tip 0x24) (.tip 0x0)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x59) (.tip 0x99)) (.fork (.tip 0x7d) (.tip 0x17))) (.fork (.fork (.tip 0x56) (.tip 0x9f)) (.fork (.tip 0x61) (.tip 0x48)))) (.fork (.fork (.fork (.tip 0x8e) (.tip 0x63)) (.fork (.tip 0x7d) (.tip 0x79))) (.fork (.fork (.tip 0xa) (.tip 0x90)) (.fork (.tip 0xf) (.tip 0x11))))) (.fork (.fork (.fork (.fork (.tip 0xc) (.tip 0x8d)) (.fork (.tip 0x98) (.tip 0xa4))) (.fork (.fork (.tip 0x16) (.tip 0x85)) (.fork (.tip 0xf) (.tip 0x3f)))) (.fork (.fork (.fork (.tip 0x6b) (.tip 0x15)) (.fork (.tip 0x7d) (.tip 0x46))) (.fork (.fork (.tip 0x98) (.tip 0x85)) (.fork (.tip 0x9b) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x24) (.tip 0x84)) (.fork (.tip 0xa8) (.tip 0x13))) (.fork (.fork (.tip 0x29) (.tip 0x8e)) (.fork (.tip 0x41) (.tip 0x10)))) (.fork (.fork (.fork (.tip 0x6a) (.tip 0x59)) (.fork (.tip 0x88) (.tip 0x77))) (.fork (.fork (.tip 0xa0) (.tip 0x96)) (.fork (.tip 0x7) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0xa2) (.tip 0x84)) (.fork (.tip 0x79) (.tip 0x91))) (.fork (.fork (.tip 0x17) (.tip 0x6b)) (.fork (.tip 0x6) (.tip 0xa1)))) (.fork (.fork (.fork (.tip 0x85) (.tip 0x9)) (.fork (.tip 0x88) (.tip 0x7d))) (.fork (.fork (.tip 0x79) (.tip 0x56)) (.fork (.tip 0x5) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x91) (.tip 0x29)) (.fork (.tip 0x34) (.tip 0x89))) (.fork (.fork (.tip 0x9b) (.tip 0x41)) (.fork (.tip 0xa2) (.tip 0xe)))) (.fork (.fork (.fork (.tip 0x21) (.tip 0xa4)) (.fork (.tip 0x15) (.tip 0x9))) (.fork (.fork (.tip 0x80) (.tip 0x1e)) (.fork (.tip 0x85) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x61) (.tip 0x29)) (.fork (.tip 0x24) (.tip 0x59))) (.fork (.fork (.tip 0x8d) (.tip 0x6)) (.fork (.tip 0x85) (.tip 0x1b)))) (.fork (.fork (.fork (.tip 0xf) (.tip 0x88)) (.fork (.tip 0x15) (.tip 0x12))) (.fork (.fork (.tip 0x24) (.tip 0x7)) (.fork (.tip 0x42) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x79) (.tip 0x16)) (.fork (.tip 0x50) (.tip 0x63))) (.fork (.fork (.tip 0x84) (.tip 0xf)) (.fork (.tip 0x8e) (.tip 0x2f)))) (.fork (.fork (.fork (.tip 0x6) (.tip 0x91)) (.fork (.tip 0x12) (.tip 0x9f))) (.fork (.fork (.tip 0x50) (.tip 0xf)) (.fork (.tip 0x56) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x41) (.tip 0x13)) (.fork (.tip 0x12) (.tip 0x24))) (.fork (.fork (.tip 0x89) (.tip 0x22)) (.fork (.tip 0x6b) (.tip 0x8)))) (.fork (.fork (.fork (.tip 0x7) (.tip 0x77)) (.fork (.tip 0xc) (.tip 0x60))) (.fork (.fork (.tip 0x12) (.tip 0x9b)) (.fork (.tip 0x5e) (.tip 0x0)))))))))))
def xlist : ℕ → List ℕ := fun i =>
  ([[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
   [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
   [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56],
   [57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75],
   [76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94],
   [95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107],
   [108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126],
   [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145],
   [146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164],
   [165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177],
   [178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196],
   [197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215],
   [216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234],
   [235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253],
   [254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266],
   [267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279],
   [280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298],
   [299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317],
   [318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330],
   [331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349],
   [350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362],
   [363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381],
   [382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400],
   [401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419],
   [420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438],
   [439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451],
   [452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470],
   [471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489],
   [490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502],
   [503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521],
   [522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540],
   [541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553],
   [554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572],
   [573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591],
   [592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610],
   [611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629],
   [630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648],
   [649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667],
   [668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686],
   [687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699],
   [700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712],
   [713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731],
   [732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750],
   [751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769],
   [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788],
   [789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807],
   [808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826],
   [827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845],
   [846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864],
   [865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877],
   [878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890],
   [891, 892],
   [893, 894],
   [895, 896],
   [897, 898],
   [899, 900],
   [901, 902],
   [903, 904],
   [905, 906],
   [907, 908],
   [909, 910],
   [911, 912],
   [913, 914],
   [915, 916],
   [917, 918],
   [919, 920],
   [921, 922],
   [923, 924],
   [925, 926],
   [927, 928],
   [929, 930],
   [931, 932],
   [933, 934],
   [935, 936],
   [937, 938],
   [939, 940],
   [941, 942],
   [943, 944],
   [945, 946],
   [947, 948],
   [949, 950],
   [951, 952],
   [953, 954],
   [955, 956],
   [957, 958],
   [959, 960],
   [961, 962],
   [963, 964],
   [965, 966],
   [967, 968],
   [969, 970]] : List (List ℕ)).getD i []
def ylist : ℕ → List ℕ := fun i =>
  ([[0, 19, 38, 57, 76, 146, 235, 299, 382, 401, 503, 522, 554, 573, 592, 649, 789, 808, 827],
   [1, 20, 39, 58, 77, 147, 236, 300, 383, 402, 504, 523, 555, 574, 593, 650, 790, 809, 828],
   [2, 21, 40, 59, 78, 148, 237, 301, 384, 403, 505, 524, 556, 575, 594, 651, 791, 810, 829],
   [3, 22, 41, 60, 79, 149, 238, 302, 385, 404, 506, 525, 557, 576, 595, 652, 792, 811, 830],
   [4, 23, 42, 61, 80, 150, 239, 303, 386, 405, 507, 526, 558, 577, 596, 653, 793, 812, 831],
   [5, 24, 43, 62, 81, 151, 240, 304, 387, 406, 508, 527, 559, 578, 597, 654, 794, 813, 832],
   [6, 25, 44, 63, 82, 152, 241, 305, 388, 407, 509, 528, 560, 579, 598, 655, 795, 814, 833],
   [7, 26, 45, 64, 83, 153, 242, 306, 389, 408, 510, 529, 561, 580, 599, 656, 796, 815, 834],
   [8, 27, 46, 65, 84, 154, 243, 307, 390, 409, 511, 530, 562, 581, 600, 657, 797, 816, 835],
   [9, 28, 47, 66, 85, 155, 244, 308, 391, 410, 512, 531, 563, 582, 601, 658, 798, 817, 836],
   [10, 29, 48, 67, 86, 156, 245, 309, 392, 411, 513, 532, 564, 583, 602, 659, 799, 818, 837],
   [11, 30, 49, 68, 87, 157, 246, 310, 393, 412, 514, 533, 565, 584, 603, 660, 800, 819, 838],
   [12, 31, 50, 69, 88, 158, 247, 311, 394, 413, 515, 534, 566, 585, 604, 661, 801, 820, 839],
   [13, 32, 51, 70, 89, 159, 248, 312, 395, 414, 516, 535, 567, 586, 605, 662, 802, 821, 840],
   [14, 33, 52, 71, 90, 160, 249, 313, 396, 415, 517, 536, 568, 587, 606, 663, 803, 822, 841],
   [15, 34, 53, 72, 91, 161, 250, 314, 397, 416, 518, 537, 569, 588, 607, 664, 804, 823, 842],
   [16, 35, 54, 73, 92, 162, 251, 315, 398, 417, 519, 538, 570, 589, 608, 665, 805, 824, 843],
   [17, 36, 55, 74, 93, 163, 252, 316, 399, 418, 520, 539, 571, 590, 609, 666, 806, 825, 844],
   [18, 37, 56, 75, 94, 164, 253, 317, 400, 419, 521, 540, 572, 591, 610, 667, 807, 826, 845],
   [95, 165, 254, 267, 318, 350, 439, 490, 541, 687, 700, 865, 878],
   [96, 166, 255, 268, 319, 351, 440, 491, 542, 688, 701, 866, 879],
   [97, 167, 256, 269, 320, 352, 441, 492, 543, 689, 702, 867, 880],
   [98, 168, 257, 270, 321, 353, 442, 493, 544, 690, 703, 868, 881],
   [99, 169, 258, 271, 322, 354, 443, 494, 545, 691, 704, 869, 882],
   [100, 170, 259, 272, 323, 355, 444, 495, 546, 692, 705, 870, 883],
   [101, 171, 260, 273, 324, 356, 445, 496, 547, 693, 706, 871, 884],
   [102, 172, 261, 274, 325, 357, 446, 497, 548, 694, 707, 872, 885],
   [103, 173, 262, 275, 326, 358, 447, 498, 549, 695, 708, 873, 886],
   [104, 174, 263, 276, 327, 359, 448, 499, 550, 696, 709, 874, 887],
   [105, 175, 264, 277, 328, 360, 449, 500, 551, 697, 710, 875, 888],
   [106, 176, 265, 278, 329, 361, 450, 501, 552, 698, 711, 876, 889],
   [107, 177, 266, 279, 330, 362, 451, 502, 553, 699, 712, 877, 890],
   [108, 127, 178, 197, 216, 280, 331, 363, 420, 452, 471, 611, 630, 668, 713, 732, 751, 770, 846],
   [109, 128, 179, 198, 217, 281, 332, 364, 421, 453, 472, 612, 631, 669, 714, 733, 752, 771, 847],
   [110, 129, 180, 199, 218, 282, 333, 365, 422, 454, 473, 613, 632, 670, 715, 734, 753, 772, 848],
   [111, 130, 181, 200, 219, 283, 334, 366, 423, 455, 474, 614, 633, 671, 716, 735, 754, 773, 849],
   [112, 131, 182, 201, 220, 284, 335, 367, 424, 456, 475, 615, 634, 672, 717, 736, 755, 774, 850],
   [113, 132, 183, 202, 221, 285, 336, 368, 425, 457, 476, 616, 635, 673, 718, 737, 756, 775, 851],
   [114, 133, 184, 203, 222, 286, 337, 369, 426, 458, 477, 617, 636, 674, 719, 738, 757, 776, 852],
   [115, 134, 185, 204, 223, 287, 338, 370, 427, 459, 478, 618, 637, 675, 720, 739, 758, 777, 853],
   [116, 135, 186, 205, 224, 288, 339, 371, 428, 460, 479, 619, 638, 676, 721, 740, 759, 778, 854],
   [117, 136, 187, 206, 225, 289, 340, 372, 429, 461, 480, 620, 639, 677, 722, 741, 760, 779, 855],
   [118, 137, 188, 207, 226, 290, 341, 373, 430, 462, 481, 621, 640, 678, 723, 742, 761, 780, 856],
   [119, 138, 189, 208, 227, 291, 342, 374, 431, 463, 482, 622, 641, 679, 724, 743, 762, 781, 857],
   [120, 139, 190, 209, 228, 292, 343, 375, 432, 464, 483, 623, 642, 680, 725, 744, 763, 782, 858],
   [121, 140, 191, 210, 229, 293, 344, 376, 433, 465, 484, 624, 643, 681, 726, 745, 764, 783, 859],
   [122, 141, 192, 211, 230, 294, 345, 377, 434, 466, 485, 625, 644, 682, 727, 746, 765, 784, 860],
   [123, 142, 193, 212, 231, 295, 346, 378, 435, 467, 486, 626, 645, 683, 728, 747, 766, 785, 861],
   [124, 143, 194, 213, 232, 296, 347, 379, 436, 468, 487, 627, 646, 684, 729, 748, 767, 786, 862],
   [125, 144, 195, 214, 233, 297, 348, 380, 437, 469, 488, 628, 647, 685, 730, 749, 768, 787, 863],
   [126, 145, 196, 215, 234, 298, 349, 381, 438, 470, 489, 629, 648, 686, 731, 750, 769, 788, 864],
   [891, 892],
   [893, 894],
   [895, 896],
   [897, 898],
   [899, 900],
   [901, 902],
   [903, 904],
   [905, 906],
   [907, 908],
   [909, 910],
   [911, 912],
   [913, 914],
   [915, 916],
   [917, 918],
   [919, 920],
   [921, 922],
   [923, 924],
   [925, 926],
   [927, 928],
   [929, 930],
   [931, 932],
   [933, 934],
   [935, 936],
   [937, 938],
   [939, 940],
   [941, 942],
   [943, 944],
   [945, 946],
   [947, 948],
   [949, 950],
   [951, 952],
   [953, 954],
   [955, 956],
   [957, 958],
   [959, 960],
   [961, 962],
   [963, 964],
   [965, 966],
   [967, 968],
   [969, 970]] : List (List ℕ)).getD i []
def scope : ℕ → List ℕ := fun i =>
  ([[9, 66, 69, 82],
   [51, 72, 75, 76, 89],
   [52, 71, 75, 81, 89],
   [3, 53, 55],
   [13, 61, 62],
   [13, 60, 61, 62, 72, 77, 86],
   [39, 53, 74, 89],
   [29, 56, 60, 63],
   [15, 63, 72, 77, 82],
   [47, 51, 57, 60],
   [8, 51, 67, 71],
   [16, 28, 60, 61, 67, 77],
   [25, 67, 68, 78, 83],
   [48, 52, 58, 72, 79],
   [48, 52, 58, 72, 79],
   [36, 53, 54, 57, 68],
   [4, 49, 52, 71, 75, 81],
   [30, 50, 58],
   [16, 28, 77],
   [5, 54, 56, 75, 80, 87],
   [43, 52, 59, 70, 71, 81],
   [43, 52, 59, 70, 71, 81],
   [38, 41, 87],
   [4, 49, 81],
   [30, 61, 67, 79, 86, 89],
   [10, 25, 64],
   [30, 61, 67, 79, 86, 89],
   [0, 45, 84],
   [6, 14, 57, 78],
   [11, 20, 73, 76],
   [4, 46, 59, 76],
   [15, 17, 55, 61],
   [30, 50, 51, 56, 58, 68, 72, 85],
   [23, 50, 55, 70],
   [10, 11, 75, 78],
   [4, 46, 59, 76],
   [32, 41, 65, 66],
   [34, 37, 56, 58],
   [12, 24, 80, 90],
   [2, 35, 76, 88],
   [36, 40, 74, 80, 90],
   [18, 45, 72, 77, 84],
   [1, 40, 65, 70, 82],
   [24, 35, 63, 70, 73],
   [22, 34, 60, 78, 83],
   [19, 27, 54, 69, 81],
   [32, 47, 68, 84, 85],
   [8, 42, 74, 82, 90],
   [7, 14, 64, 65, 66, 69],
   [44, 47, 59, 73, 80, 81],
   [44, 47, 59, 73, 80, 81],
   [26, 50, 56, 64, 66, 87, 88],
   [9, 18, 20, 71, 74],
   [9, 33, 46, 59],
   [2, 18, 23, 79],
   [1, 32, 39, 63],
   [3, 53, 55, 23, 50, 70, 51, 65, 79, 82, 85],
   [5, 17, 43, 60],
   [35, 37, 39, 88],
   [2, 18, 23, 79],
   [9, 33, 46, 59],
   [3, 53, 55, 23, 50, 70, 51, 65, 79, 82, 85],
   [14, 16, 46, 87],
   [25, 27, 38, 58, 77],
   [0, 31, 49, 51, 64, 88],
   [13, 16, 26, 57, 62],
   [12, 17, 21, 53, 79],
   [12, 17, 21, 53, 79],
   [19, 21, 45, 65, 83],
   [6, 27, 49, 55, 62, 89],
   [3, 31, 38, 52, 71, 73],
   [1, 20, 48, 62, 75, 86],
   [22, 28, 31, 61, 68, 85, 86]] : List (List ℕ)).getD i []

def chosen (σ : ℕ → ℕ) (a : ℕ) : Prop := σ (source.get a) = target.get a
def allowed (σ : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, a < 971 → (atoms.get a).testBit i = true → chosen σ a

def clash (a b : ℕ) : Bool :=
  (source.get a == source.get b && target.get a != target.get b) ||
  (source.get a != source.get b && target.get a == target.get b)

def merged (l : List ℕ) : ℕ := l.foldr (fun a r => atoms.get a ||| r) 0
def testGroup (idx pool : ℕ → ℕ) (ls : ℕ → List ℕ) (i : ℕ) : Bool :=
  let l := ls i
  merged l == pool i && l.all fun a => decide (a < 971) && idx a == i &&
    l.all fun b => b == a || clash a b && (atoms.get a &&& atoms.get b == 0)
def testAtom (a : ℕ) : Bool :=
  decide (source.get a < 171) && (base &&& atoms.get a == 2^a) &&
  (decide (xindex.get a < 91) && (xlist (xindex.get a)).contains a) &&
  (decide (yindex.get a < 91) && (ylist (yindex.get a)).contains a)
def testScope (r : ℕ) : Bool :=
  (List.range 91).all fun i => (scope r).contains i || rows.get r &&& xgroup.get i == 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testAtoms : (List.range 971).all testAtom = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testX : (List.range 91).all (testGroup xindex.get xgroup.get xlist) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testY : (List.range 91).all (testGroup yindex.get ygroup.get ylist) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem testR : (List.range 73).all testScope = true := by decide +kernel
end RQTenData
end

section
namespace RQTenData
open RQTenRefine


def Legal (σ : ℕ → ℕ) := ∀ x, x < 171 → ∀ y, y < 171 → σ x = σ y → x = y
def Cover (σ : ℕ → ℕ) (ls : ℕ → List ℕ) :=
  ∀ i, i < 91 → ∃ a ∈ ls i, chosen σ a
def Woven (σ : ℕ → ℕ) (r : ℕ) :=
  ∃ i, (rows.get r).testBit i = true ∧
    ∀ x ∈ scope r, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma facts {a : ℕ} (ha : a < 971) :
    source.get a < 171 ∧ base &&& atoms.get a = 2 ^ a ∧
    (xindex.get a < 91 ∧ a ∈ xlist (xindex.get a)) ∧
    (yindex.get a < 91 ∧ a ∈ ylist (yindex.get a)) := by
  have h := List.all_eq_true.mp testAtoms a (List.mem_range.mpr ha)
  simpa only [testAtom,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.contains_iff_mem,and_assoc] using h

def Group (idx pool : ℕ → ℕ) (ls : ℕ → List ℕ) : Prop :=
  (List.range 91).all (testGroup idx pool ls) = true

variable {idx pool : ℕ → ℕ} {ls : ℕ → List ℕ} {σ : ℕ → ℕ} {a b i x r : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma gro (hg : Group idx pool ls) (hx : x < 91) :
    merged (ls x) = pool x ∧
      ∀ a ∈ ls x, a < 971 ∧ idx a = x ∧
        ∀ b ∈ ls x, b = a ∨ clash a b = true ∧ atoms.get a &&& atoms.get b = 0 := by
  have h := List.all_eq_true.mp hg x (List.mem_range.mpr hx)
  simpa only [testGroup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,and_assoc] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma onPool (hg : Group idx pool ls) (hx : x < 91) (ha : a ∈ ls x)
    (hh : (atoms.get a).testBit i = true) : (pool x).testBit i = true := by
  rw [← (gro hg hx).1]
  suffices ∀ l, a ∈ l → (merged l).testBit i = true from this _ ha
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.mem_cons]
    change _ → (atoms.get d ||| merged l).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rintro (rfl|h)
    · exact Or.inl hh
    exact Or.inr (ih h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma inPool (hg : Group idx pool ls) (hx : x < 91) (h : (pool x).testBit i = true) :
    ∃ a ∈ ls x, (atoms.get a).testBit i = true := by
  rw [← (gro hg hx).1] at h
  suffices ∀ l, (merged l).testBit i = true → ∃ a ∈ l, (atoms.get a).testBit i = true from this _ h
  intro l
  induction l with
  | nil => simp [merged]
  | cons d l ih =>
    change (atoms.get d ||| merged l).testBit i = true → _
    rw [Nat.testBit_or,Bool.or_eq_true]
    rintro (hh|hh)
    · exact ⟨d,List.mem_cons_self,hh⟩
    obtain ⟨a,ha,hb⟩ := ih hh
    exact ⟨a,List.mem_cons_of_mem d ha,hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma unique (hg : Group idx pool ls) (hp : Legal σ) (hx : x < 91)
    (ha : a ∈ ls x) (hb : b ∈ ls x) (ca : chosen σ a) (cb : chosen σ b) : b = a := by
  have e := (gro hg hx).2
  rcases (e a ha).2.2 b hb with h|⟨h,_⟩
  · exact h
  simp only [clash,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  rcases h with ⟨s,t⟩|⟨s,t⟩
  · exact (t (Eq.trans ca.symm ((congrArg σ s).trans cb))).elim
  exact (s (hp _ (facts (e a ha).1).1 _ (facts (e b hb).1).1
    (ca.trans (t.trans cb.symm)))).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma selectY (hp : Legal σ) (hx : Cover σ xlist) : Cover σ ylist := by
  let A := Finset.range 91
  have ex (x) : ∃ a, x < 91 → a ∈ xlist x ∧ chosen σ a := by
    by_cases h : x < 91
    · obtain ⟨a,ha,ca⟩ := hx x h
      exact ⟨a,fun _ => ⟨ha,ca⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose f hf using ex
  let v := fun x => yindex.get (f x)
  have gy {x} (h : x ∈ A) : v x < 91 ∧ f x ∈ ylist (v x) :=
    (facts (((gro testX (Finset.mem_range.mp h)).2 _ (hf x (Finset.mem_range.mp h)).1).1)).2.2.2
  have subA : A.image v ⊆ A := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (gy hx).1
  have inj : Set.InjOn v (↑A : Set ℕ) := by
    intro x hx' y hy' he
    have hx := Finset.mem_range.mp (show x ∈ A from hx')
    have hy := Finset.mem_range.mp (show y ∈ A from hy')
    have yy : f y ∈ ylist (v x) := by rw [he]; exact (gy hy').2
    have ef := unique testY hp (gy hx').1 (gy hx').2 yy (hf x hx).2 (hf y hy).2
    have xx := ((gro testX hx).2 _ (hf x hx).1).2.1
    have yx := ((gro testX hy).2 _ (hf y hy).1).2.1
    rw [ef,xx] at yx
    exact yx
  have allA : A.image v = A :=
    Finset.eq_of_subset_of_card_le subA (Finset.card_image_iff.mpr inj).symm.le
  intro y hy
  have hy' : y ∈ A.image v := by rw [allA]; exact Finset.mem_range.mpr hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy'
  exact ⟨f x,(gy hx).2,(hf x (Finset.mem_range.mp hx)).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma mkBase (ha : a < 971) (ca : chosen σ a) :
    allowed σ a ∧ base.testBit a = true ∧ (atoms.get a).testBit a = true := by
  have h : (base &&& atoms.get a).testBit a = true := by
    rw [(facts ha).2.1,Nat.testBit_two_pow]
    simp
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  refine ⟨?_,h⟩
  intro b hb hh
  have h' : (base &&& atoms.get b).testBit a = true := by
    rw [Nat.testBit_and,h.1,hh]; rfl
  rw [(facts hb).2.1,Nat.testBit_two_pow,decide_eq_true_eq] at h'
  subst b; exact ca

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma livePool (hg : Group idx pool ls) (hc : Cover σ ls) (hx : x < 91) :
    ¬free (allowed σ) (base &&& pool x) := by
  obtain ⟨a,ha,ca⟩ := hc x hx
  obtain ⟨pa,he,hh⟩ := mkBase (((gro hg hx).2 a ha).1) ca
  intro hf
  have t := hf a pa
  rw [Nat.testBit_and,he,onPool hg hx ha hh] at t
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma liveElse (hg : Group idx pool ls) (hc : Cover σ ls) (hx : x < 91)
    (ha : a ∈ ls x) (hna : ¬chosen σ a) :
    ¬free (allowed σ) (base &&& (pool x ^^^ atoms.get a)) := by
  obtain ⟨b,hb,cb⟩ := hc x hx
  obtain ⟨pb,he,hh⟩ := mkBase (((gro hg hx).2 b hb).1) cb
  have hv : (atoms.get a).testBit b = false :=
    Bool.eq_false_iff.mpr fun h => hna (pb a (((gro hg hx).2 a ha).1) h)
  intro hf
  have t := hf b pb
  rw [Nat.testBit_and,Nat.testBit_xor,he,onPool hg hx hb hh,hv] at t
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma freeElse (hg : Group idx pool ls) (hp : Legal σ) (hx : x < 91)
    (ha : a ∈ ls x) (ca : chosen σ a) :
    free (allowed σ) (pool x ^^^ atoms.get a) := by
  intro i hi
  rw [Nat.testBit_xor]
  have he : (pool x).testBit i = (atoms.get a).testBit i := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hh
      obtain ⟨b,hb,ht⟩ := inPool hg hx hh
      have cb := hi b (((gro hg hx).2 b hb).1) ht
      rw [unique hg hp hx ha hb ca cb] at ht
      exact ht
    exact onPool hg hx ha
  rw [he]; cases (atoms.get a).testBit i <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma liveRow (hr : r < 73) (hw : Woven σ r) : ¬free (allowed σ) (rows.get r) := by
  obtain ⟨i,hi,hsel⟩ := hw
  intro hf
  suffices hwit : allowed σ i from by
    have he := hf i hwit
    rw [hi] at he
    contradiction
  intro a ha hh
  obtain ⟨hxi,hxm⟩ := (facts ha).2.2.1
  have hot := onPool testX hxi hxm hh
  have hg := List.all_eq_true.mp (List.all_eq_true.mp testR r
    (List.mem_range.mpr hr)) _ (List.mem_range.mpr hxi)
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at hg
  rcases hg with h|h
  · obtain ⟨b,hb,cb,hit⟩ := hsel _ h
    rcases (((gro testX hxi).2 a hxm).2.2 b hb) with h'|⟨_,h'⟩
    · rwa [h'] at cb
    have t := congrArg (fun n : ℕ => n.testBit i) h'
    simp [Nat.testBit_and,hh,hit] at t
  have t := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and,hi,hot] at t


lemma finishMask {m x a i : ℕ} (hv : m &&& x = m) (ht : (x ^^^ a).testBit i = false)
    (hu : (m &&& a).testBit i = false) : m.testBit i = false := by
  have he := congrArg (fun n : ℕ => n.testBit i) hv
  rw [Nat.testBit_xor] at ht
  rw [Nat.testBit_and] at he hu
  have h : x.testBit i = a.testBit i := by
    cases hx : x.testBit i <;> cases hy : a.testBit i <;> simp [hx,hy] at ht ⊢
  rw [h] at he
  exact he.symm.trans hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem consistent (hp : Legal σ) (hx : Cover σ xlist) (z : ℕ)
    (rowsOK : ∀ r, r < 51 → rowNo z r < 73 ∧ Woven σ (rowNo z r)) :
    Consistent (frame z) (allowed σ) := by
  have hy := selectY hp hx
  have xr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.1
  have yr (a : ℕ) := (facts (Nat.mod_lt a (show 0 < 971 by decide))).2.2.2
  let rr := fun r : ℕ => if r < 51 then rows.get (rowNo z r) else 0
  have rowOK (r : ℕ) (hr : rr r ≠ 0) : ¬free (allowed σ) (rr r) := by
    unfold rr at hr ⊢
    split
    · rename_i h
      exact liveRow (rowsOK r h).1 (rowsOK r h).2
    · rename_i h
      exact (hr (ite_eq_right h)).elim
  have unroll (i : ℕ) : (frame z).goal i =
      (if i < 1024 then base &&& xgroup.get (xindex.get (i % 971)) else
        if i < 2048 then base &&& ygroup.get (yindex.get ((i-1024) % 971)) else
        if rr (i-2048) = 0 then base &&& xgroup.get (xindex.get (0 % 971))
        else rr (i-2048)) := rfl
  constructor
  · intro i
    rw [unroll]
    split
    · exact livePool testX hx (xr i).1
    split
    · exact livePool testY hy (yr (i-1024)).1
    split
    · exact livePool testX hx (xr 0).1
    · rename_i h
      exact rowOK (i-2048) h
  intro a
  by_cases ha : chosen σ (a % 971)
  · have hfx := freeElse testX hp (xr a).1 (xr a).2 ha
    have hfy := freeElse testY hp (yr a).1 (yr a).2 ha
    left
    refine ⟨hfx,hfy,?_⟩
    intro r hr hs hh
    apply rowOK r hr
    intro i hi
    have hv : (frame z).row r &&& (frame z).xm a = (frame z).row r := eq_of_beq hs
    exact finishMask (a := (frame z).atom a) hv (hfx i hi) (hh i hi)
  right
  have hfx := liveElse testX hx (xr a).1 (xr a).2 ha
  have hfy := liveElse testY hy (yr a).1 (yr a).2 ha
  refine ⟨?_,hfx,hfy⟩
  intro i hi
  exact Bool.eq_false_iff.mpr fun h => ha (hi _ (Nat.mod_lt a (by decide)) h)

end RQTenData
end
