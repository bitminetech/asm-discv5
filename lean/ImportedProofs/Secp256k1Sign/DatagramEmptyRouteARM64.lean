import ImportedProofs.Secp256k1Sign.DatagramEmptyFrozenARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

variable {u : State}
  (a : Landing decoder .linuxNode cpu.pc (cpu.sp-96) buffers input (toDecoder .linuxNode u))

theorem text_high (j : Nat) (hj : j < (image .linuxNode cpu.pc).code.length) :
    1048576 ≤ ((image .linuxNode cpu.pc).base + BitVec.ofNat 64 j).toNat := by
  have bound : j < 244 := lt_of_lt_of_eq hj (Slot.layout .parent).2.1
  change 1048576 ≤ (BitVec.ofNat 64 0x242510 + BitVec.ofNat 64 j).toNat
  rw [index (by omega)]
  omega

theorem route {t : State} {xs ys : List Copy.ARM64.Observation}
    (c : CopiedPacket .linuxNode buffers input cpu t u xs ys) :
    RouteAccess cpu t u a (schedule a) 0 := by
  refine ⟨proceed a,rfl,(second_resident c).read _ _,Slot.loaded .parent,?_,?_,?_,?_,
    by decide +kernel,fun _ _ h _ => leave a h (mounted c),?_⟩
  · exact fun j hj => not_in_data (by decide +kernel) (text_high j hj)
  · exact fun j hj => not_in_data (by decide +kernel) (text_high j hj)
  · exact fun j hj => frozen a (le_trans (by decide) (text_high j hj))
  · intro j hj
    have hi : 0xe0000 ≤ (cpu.sp - 96 + BitVec.ofNat 64 j).toNat := by
      change 0xe0000 ≤ (BitVec.ofNat 64 0xe0000 + BitVec.ofNat 64 j).toNat
      rw [index (by omega)]
      omega
    refine ⟨?_,frozen a hi,?_⟩
    · rintro p ⟨k,rfl,hk⟩ eq
      change cpu.sp - 96 + BitVec.ofNat 64 j = buffers.scratch + BitVec.ofNat 64 k at eq
      rw [eq] at hi
      change 0xe0000 ≤ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 k).toNat at hi
      rw [index (by omega)] at hi
      omega
    · intro k hk eq
      rw [eq] at hi
      change 0xe0000 ≤ (BitVec.ofNat 64 0x61560 + BitVec.ofNat 64 k).toNat at hi
      rw [index (by omega)] at hi
      omega
  · intro es v h msg arrival
    cases empty.symm.trans arrival.selected

end Discv5.OnDatagram.ARM64.Example
