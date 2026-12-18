import ImportedProofs.Discv5HandleMessage.RISCV64StackAccess

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}


theorem scratch_access {r : Crypto.Baseline.Region}
    (area : Within r l.scratch) (off len : Nat) (fit : off+len ≤ r.bytes) :
    Operand l initial (some (r.base + BitVec.ofNat 64 off,len)) := by
  intro j hj
  right
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact area.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ area.1 _ (by omega))

theorem scratch_zero {r : Crypto.Baseline.Region}
    (area : Within r l.scratch) (fit : 8 ≤ r.bytes) :
    Operand l initial (some (r.base,8)) := by
  have h := scratch_access (initial := initial) area 0 8 fit
  rw [BitVec.add_zero] at h
  exact h

theorem plain_inside (v : l.Valid d) : Within l.plaintext l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem row_inside (v : l.Valid d) (i : Nat) (small : i ≤ 1) :
    Within ⟨row l i,32⟩ l.scratch := by
  have part := items_inside v
  have h := offset_within part.1 (off := 24+32 * i) (n := 32)
    (by change 24+32 * i+32 ≤ 40984; omega) (by decide)
  rw [SendMessage.Layout.atOffset,BitVec.ofNat_add,← BitVec.add_assoc] at h
  exact h.trans part

theorem id_access (v : l.Valid d) (off : Nat) (fit : off+8 ≤ 80) :
    Operand l initial (some (l.scratch.base + BitVec.ofNat 64 off,8)) := by
  intro j hj
  right
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)

end Discv5.HandleMessage.RISCV64
