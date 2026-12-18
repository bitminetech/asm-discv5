import ImportedProofs.Discv5HandleMessage.ARM64Writes

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 280000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open OnPong.ARM64 (CopyArgs Returned)
open PacketEncode (SameBytes)

def moveCall (base : Address) (k : Site) (s : State) :=
  (s.writeReg64 .lr (sitePC base k)).setPC (childPC base .copy)

theorem move_args (base dst src : Address) (n : Nat) (k : Site) (s : State)
    (bound : n < 2^64)
    (x : s.readReg64 (.gpr 0) = dst)
    (y : s.readReg64 (.gpr 1) = src)
    (z : s.readReg64 (.gpr 2) = BitVec.ofNat 64 n) :
    CopyArgs dst src n (moveCall base k s) := by
  have eq := congrArg BitVec.toNat z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at eq
  exact ⟨x,y,eq⟩

theorem body_args (base : Address) (small : body.size ≤ 1279)
    (out : s.readReg64 (.gpr 21) = (encodedArea l).base)
    (ptr : s.readReg64 (.gpr 19) = inputStart l offset)
    (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 (body.size+1)) :
    CopyArgs ((encodedArea l).base + 24) (inputStart l offset + 1) body.size
      (moveCall base 28 (fillState base (encodedArea l).base (BitVec.ofNat 64 body.size) s)) := by
  obtain ⟨a,b,c,_⟩ := fill_args base (encodedArea l).base (BitVec.ofNat 64 body.size) s
  rw [out] at a
  rw [ptr] at b
  rw [len,BitVec.ofNat_add] at c
  have e := c.trans (BitVec.add_sub_cancel (BitVec.ofNat 64 body.size) 1#64)
  exact move_args _ _ _ _ _ _ (by omega) a b e

theorem id_args (base off : Address) (n : Nat) (small : n ≤ 8)
    (ptr : s.readReg64 (.gpr 28) = l.scratch.base)
    (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 n) :
    CopyArgs (l.scratch.base+64) (l.scratch.base+9408+off) n
      (moveCall base 62 (addressState base off s)) := by
  obtain ⟨a,b,c,_⟩ := address_args base off s
  rw [ptr] at a b
  rw [len] at c
  exact move_args _ _ _ _ _ _ (by omega) a b c

end Discv5.HandleMessage.ARM64
