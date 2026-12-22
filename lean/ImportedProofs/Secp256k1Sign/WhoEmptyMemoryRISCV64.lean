import ImportedProofs.Secp256k1Sign.WhoUserBoundaryRISCV64
import ImportedProofs.Secp256k1Sign.WhoEmptySpace
import Models.Discv5OnWhoareyouImage

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

/-- The linked node text is placed at a common slide, preserving every
    PC-relative call. Request lookup and byte equality are the two routines
    reached by the empty-table path. -/
def contents (q : Addr) : BitVec 8 :=
  if 2097152 ≤ q.toNat then ((bytes .linuxNode)[q.toNat - 2097152]?.getD 0).toBitVec else
  if 2089616 ≤ q.toNat then (RequestFind.RISCV64.image[q.toNat - 2089616]?.getD 0).toBitVec else
  if 2083168 ≤ q.toNat then Model.ByteEqual.RISCV64.linkedBytes[q.toNat - 2083168]?.getD 0 else
  Empty.byte q

def regs : Vector Addr 32 :=
  (((Vector.replicate 32 0).set 1 3145728).set 2 917616).set 10 393216

def cpu := start 2097152 regs contents
def entered := machine cpu total

theorem initial : VirtualState flat entered cpu := virtualState cpu

theorem cpu_byte (q : Addr) (lo : q.toNat < total) : cpu.mem.read8 q = contents q := by
  simp [cpu,start,memory,Arm64.Memory.read8,lo]

theorem sameInput (q : Addr) (low : q.toNat < 1048576) :
    cpu.mem.read8 q = (Empty.input .riscv64).mem.read8 q := by
  rw [cpu_byte q (Nat.lt_trans low (by decide : 1048576 < total))]
  simp only [contents,if_neg (show ¬2097152 ≤ q.toNat by omega),
    if_neg (show ¬2089616 ≤ q.toNat by omega),if_neg (show ¬2083168 ≤ q.toNat by omega)]
  rfl

theorem text (q : Addr) (range : executable q) : (cpu.mem.perm q).x = true := by
  simp only [cpu,start,memory,Arm64.Memory.perm,if_pos (show q.toNat < total from range.2)]
  exact decide_eq_true range.1

theorem readable (q : Addr) (range : ordinary q) : cpu.mem.canRead q 1 = true := by
  change q.toNat < total at range
  simp [cpu,start,memory,Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,range]
  rfl

end Discv5.OnWhoareyou.RISCV64.Example
