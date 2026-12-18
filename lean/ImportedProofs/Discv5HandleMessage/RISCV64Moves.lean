import ImportedProofs.Discv5HandleMessage.RISCV64Writes

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 650000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open OnPong.RISCV64 (CopyArgs Returned copyPlacement)
open PacketEncode (SameBytes)

def moveCall (base : Address) (k : SiteIndex) (s : Machine) :=
  called s (childPC base .copy) (sitePC base k)

theorem move_args (base dst src : Address) (n : Nat) (k : SiteIndex) (s : Machine)
    (bound : n < 2^64)
    (x : s.regs.get? .x10 = some dst) (y : s.regs.get? .x11 = some src)
    (z : s.regs.get? .x12 = some (BitVec.ofNat 64 n)) :
    CopyArgs dst src n (moveCall base k s) := by
  constructor <;> simp (disch := decide) only [moveCall,called,Copy.RISCV64.pointer,
    Copy.RISCV64.sourcePointer,Copy.RISCV64.count,read_put_other,x,y,z,Option.getD_some,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem body_args (base : Address) (l : Layout) (s : Machine)
    (small : body.size ≤ 1279) (offset : Nat) :
    CopyArgs ((encodedArea l).base + 24) (inputStart l offset + 1) body.size
      (moveCall base 37 (fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size)
        (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) s)) := by
  obtain ⟨a,b,c⟩ := fill_args p base (encodedArea l).base (BitVec.ofNat 64 body.size)
    (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) s
  refine move_args _ _ _ _ _ _ (by omega) a b ?_
  rw [c,BitVec.ofNat_add,BitVec.add_assoc]
  exact congrArg some (BitVec.add_zero _)

theorem id_args (base : Address) (l : Layout) (s : Machine)
    (n : Nat) (small : n ≤ 8) (off : Address) :
    CopyArgs (l.scratch.base+64) (l.scratch.base+9408+off) n
      (moveCall base 75 (addressState base l.scratch.base (BitVec.ofNat 64 n) off s)) := by
  obtain ⟨a,b,c,_⟩ := address_args base l.scratch.base (BitVec.ofNat 64 n) off s
  exact move_args _ _ _ _ _ _ (by omega) a b c

end Discv5.HandleMessage.RISCV64
