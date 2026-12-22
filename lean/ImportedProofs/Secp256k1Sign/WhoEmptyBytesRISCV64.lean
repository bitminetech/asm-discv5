import ImportedProofs.Secp256k1Sign.WhoEmptyMemoryRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.LogDistance.RISCV64 (encodingAt Encoding)

theorem encoding {m : Memory} {a : Addr} {bs : List (BitVec 8)} {i : Nat} {e : Encoding}
    (h : encodingAt bs i = some e)
    (read : ∀ k < 4, bs[i+k]? = some (m.read8 (a + BitVec.ofNat 64 k))) :
    instructionBits m a = e.fetchResult := by
  have lo := read 0 (by decide)
  rw [Nat.add_zero] at lo
  simp only [encodingAt,read 1 (by decide),lo,read 2 (by decide),read 3 (by decide),
    Option.bind_eq_bind,Option.bind_some] at h
  change (if Functions.isRVC (m.read16 a) then some (Encoding.compressed (m.read16 a)) else
    some (Encoding.base ((m.read8 (a+3#64) ++ m.read8 (a+2#64)) ++ m.read16 a))) = some e at h
  split at h <;> cases h
  · next hit => simp only [instructionBits,hit,if_true, Encoding.fetchResult]
  · next hit =>
    rw [instructionBits, if_neg hit]
    simp only [Encoding.fetchResult,Arm64.Memory.read32,Arm64.Memory.read16]
    rw [BitVec.append_assoc]
    rfl

theorem addr (i : Nat) (bound : i < 542) :
    (cpu.pc + BitVec.ofNat 64 i).toNat = 2097152 + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  change (2097152 + i % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem code (i : Nat) (bound : i < 542) :
    (cpu.mem.perm (cpu.pc + BitVec.ofNat 64 i)).x = true := by
  apply text
  unfold executable ordinary total
  rw [addr _ bound]
  omega

theorem byte (i : Nat) (bound : i < 542) :
    ((bytes .linuxNode).map UInt8.toBitVec)[i]? =
      some (cpu.mem.read8 (cpu.pc + BitVec.ofNat 64 i)) := by
  have len : (bytes .linuxNode).length = 542 := image_extent .linuxNode
  rw [cpu_byte _ (by unfold total;rw [addr _ bound];omega)]
  simp [contents, addr i bound, List.getElem?_eq_getElem (show i < (bytes .linuxNode).length by omega)]

end Discv5.OnWhoareyou.RISCV64.Example
