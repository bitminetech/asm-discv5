import ImportedProofs.Discv5ENRDecode.ARM64ExpandLayout

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PointAdd (prime)

structure Constants (b : BitVec 64) (m : Memory) : Prop where
  modulus : (readLimbs m (b + 6656#64)).value = prime
  inverse : (m.read64 (b + 6688#64)).toNat = 0xd838091dd2253531
  one : (readLimbs m (b + 6696#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  r2 : (readLimbs m (b + 6728#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  seven : (readLimbs m (b + 6960#64)).value = LiftX.montgomery 7
  root : (readLimbs m (b + 7024#64)).value = LiftX.exponent
  inversePower : (readLimbs m (b + 6992#64)).value = PointAffine.exponent

structure Site (s : State) : Prop where
  live : s.status = .Running
  aligned : s.pc.toNat % 8 = 0
  room : 736 ≤ s.sp.toNat
  sp : s.sp.toNat % 16 = 0
  lr : (s.readReg64 .lr).toNat % 4 = 0
  key : (inputBuffer s).base.toNat % 8 = 0
  point : (outputBuffer s).base.toNat % 8 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  read : Readable s.mem (stackBuffer s)
  write : Writable s.mem (stackBuffer s)
  code : Readable s.mem (image s.pc)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackCode : (stackBuffer s).Disjoint (image s.pc)
  outputInput : (outputBuffer s).Disjoint (inputBuffer s)
  outputCode : (outputBuffer s).Disjoint (image s.pc)
  loaded : ∀ i, (imagesAt s.pc i).CodeLoaded s.mem
  constants : Constants s.pc s.mem

variable {s : State}

theorem Site.slice (h : Site s) (off len : Nat) (bound : off + len ≤ 7056) :
    let part := regionSlice (image s.pc) off len
    Readable s.mem part ∧ (stackBuffer s).Disjoint part ∧ (outputBuffer s).Disjoint part := by
  have inside := regionSlice_inside (image s.pc) off len h.code.valid bound
  exact ⟨⟨regionSlice_valid _ off len h.code.valid bound, fun a hit => h.code.read a (inside a hit)⟩,
    disjoint_subsets h.stackCode (fun _ x => x) inside,
    disjoint_subsets h.outputCode (fun _ x => x) inside⟩

theorem Site.invocation (h : Site s) : Invocation s.pc s := by
  have a := h.aligned
  obtain ⟨primeRead,primeStack,primeOut⟩ := h.slice 6656 104 (by decide)
  obtain ⟨sevenRead,sevenStack,sevenOut⟩ := h.slice 6960 32 (by decide)
  obtain ⟨rootRead,rootStack,rootOut⟩ := h.slice 7024 32 (by decide)
  obtain ⟨affinePrimeRead,affinePrimeStack,affinePrimeOut⟩ := h.slice 6656 104 (by decide)
  obtain ⟨inverseRead,inverseStack,inverseOut⟩ := h.slice 6992 32 (by decide)
  obtain ⟨powRead,powStack,_⟩ := h.slice 5312 244 (by decide)
  obtain ⟨mulRead,mulStack,_⟩ := h.slice 5568 896 (by decide)
  have c := h.constants
  have bits : (s.pc + 6656#64).toNat % 8 = 0 := by bv_omega
  have sevenBits : (s.pc + 6960#64).toNat % 8 = 0 := by bv_omega
  have rootBits : (s.pc + 7024#64).toNat % 8 = 0 := by bv_omega
  have invBits : (s.pc + 6992#64).toNat % 8 = 0 := by bv_omega
  have iv : (s.mem.read64 (s.pc + 6656#64 + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [BitVec.add_assoc]
    exact c.inverse
  have one : (readLimbs s.mem (s.pc + 6656#64 + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1 := by
    rw [BitVec.add_assoc]
    exact c.one
  have r2 : (readLimbs s.mem (s.pc + 6656#64 + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime := by
    rw [BitVec.add_assoc]
    exact c.r2
  have powValid := powRead.valid
  have mulValid := mulRead.valid
  constructor
  · rfl
  · omega
  · exact h.live
  · exact h.room
  · exact h.sp
  · exact h.lr
  · exact h.key
  · exact h.point
  · rw [prime_slice]
    exact bits
  · rw [seven_slice]
    exact sevenBits
  · rw [root_slice]
    exact rootBits
  · exact h.input
  · exact h.output
  · exact h.read
  · exact h.write
  · rw [prime_slice]
    exact primeRead
  · rw [root_slice]
    exact rootRead
  · rw [seven_slice]
    exact sevenRead
  · rw [seven_slice]
    exact sevenStack
  · rw [seven_slice]
    exact sevenOut
  · exact h.stackInput
  · exact h.stackOutput
  · rw [prime_slice]
    exact primeStack
  · rw [root_slice]
    exact rootStack
  · rw [prime_slice]
    exact primeOut
  · rw [root_slice]
    exact rootOut
  · exact h.outputInput
  · rw [pow_slice]
    exact powValid
  · rw [mul_slice]
    exact mulValid
  · rw [pow_slice]
    exact powStack
  · rw [mul_slice]
    exact mulStack
  · exact h.loaded
  · rw [prime_slice]
    exact c.modulus
  · rw [prime_slice]
    exact iv
  · rw [prime_slice]
    exact one
  · rw [prime_slice]
    exact r2
  · rw [seven_slice]
    exact c.seven
  · rw [root_slice]
    exact c.root
  · rw [affinePrime_slice]
    exact bits
  · rw [inverse_slice]
    exact invBits
  · rw [affinePrime_slice]
    exact affinePrimeRead
  · rw [inverse_slice]
    exact inverseRead
  · rw [affinePrime_slice]
    exact affinePrimeStack
  · rw [inverse_slice]
    exact inverseStack
  · rw [affinePrime_slice]
    exact affinePrimeOut
  · rw [inverse_slice]
    exact inverseOut
  · rw [affinePow_slice]
    exact powValid
  · rw [affineMul_slice]
    exact mulValid
  · rw [affinePow_slice]
    exact powStack
  · rw [affineMul_slice]
    exact mulStack
  · rw [affinePrime_slice]
    exact c.modulus
  · rw [affinePrime_slice]
    exact iv
  · rw [affinePrime_slice]
    exact one
  · rw [inverse_slice]
    exact c.inversePower

end Discv5.ENRDecode.ARM64.Expand
