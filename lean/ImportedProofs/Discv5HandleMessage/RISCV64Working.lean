import ImportedProofs.Discv5HandleMessage.RISCV64Transfers

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open OnPong.RISCV64 (Returned)
variable {n : Nat} {t : Machine}

structure Tagged (l : Layout) (tag : UInt8) (s : Machine) : Prop where
  work : s.regs.get? .x26 = some (l.scratch.base)
  label : s.regs.get? .x20 = some (tag.toBitVec.zeroExtend 64)

structure BodyArgs (l : Layout) (tag : UInt8) (n offset : Nat) (s : Machine) : Prop extends Tagged l tag s where
  out : s.regs.get? .x19 = some ((encodedArea l).base)
  src : s.regs.get? .x9 = some (inputStart l offset)
  count : s.regs.get? .x18 = some (BitVec.ofNat 64 (n+1))
  len : s.regs.get? .x5 = some (BitVec.ofNat 64 n)

theorem begin_body (base : Address) (n offset : Nat) (tag : UInt8) :
    BodyArgs l tag n offset (beginState base l (n+1) offset tag s) := by
  obtain ⟨dst,len,kind,_⟩ := begin_args base l n offset tag s
  refine ⟨⟨?_,kind⟩,dst,?_,?_,len⟩ <;>
    simp (disch := decide) only [beginState,tagState,bodyState,messageTagState,payloadBaseState,
      payloadOffsetState,headState,shortBodyState,branchState,countState,plainState,
      read_put_other,advance_other,advance_here]
  rfl

theorem fill_keeps (base : Address) (h : BodyArgs l tag n offset s) :
    let t := fillState p base (encodedArea l).base (BitVec.ofNat 64 n) (inputStart l offset) (BitVec.ofNat 64 (n+1)) s
    Tagged l tag t ∧ t.regs.get? .x19 = some ((encodedArea l).base) ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    simp (disch := decide) only [fillState,bodyLengthState,bodyCapacityState,bodyOffsetState,
      capacityState,offsetValueState,copyBodyArgsState,advance_other,stored_reg,h.work,h.label,h.out]

theorem body_back (ret : Returned (moveCall base 37 s) t)
    (h : Tagged l tag s) (out : s.regs.get? .x19 = some ((encodedArea l).base)) :
    Tagged l tag t ∧ t.regs.get? .x19 = some ((encodedArea l).base) ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨_,sp,saved⟩ := move_back ret
  have work : t.regs.get? .x26 = s.regs.get? .x26 := saved 11 (by decide) (by decide)
  have label : t.regs.get? .x20 = s.regs.get? .x20 := saved 5 (by decide) (by decide)
  have ptr : t.regs.get? .x19 = s.regs.get? .x19 := saved 4 (by decide) (by decide)
  exact ⟨⟨work.trans h.work,label.trans h.label⟩,ptr.trans out,sp⟩

end Discv5.HandleMessage.RISCV64
