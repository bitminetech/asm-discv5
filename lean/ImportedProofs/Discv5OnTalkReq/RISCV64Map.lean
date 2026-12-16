import ImportedProofs.Discv5OnTalkReq.RISCV64Shape

noncomputable section

namespace Discv5.ReqidOut.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Image placement and machine permissions for the resolved first call. -/
structure TalkMapping (placement : Placement) (s : Machine) (base : Address) (image : Address → Prop) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 0x2c60 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : RLPBytes.RISCV64.CodeLoaded (layout placement) (target base) s
  codeApart : (calleeCode base).Disjoint (callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  platform : Boundary placement s base
  text : ∀ q, InputCode base q → image q

end Discv5.ReqidOut.RISCV64

namespace Discv5.OnTalkReq.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

theorem finish_entry (h : Args p l id s) (g : Space l i id code)
    (m : ReqidOut.RISCV64.TalkMapping p s (childPC base .identifier) code)
    (pc : s.regs.get? .PC = some (childPC base .identifier))
    (reg : s.regs.get? .x2 = some (ReqidOut.RISCV64.stackPointer s))
    (work : s.regs.get? .x10 = some (ReqidOut.RISCV64.scratch s))
    (linkReg : s.regs.get? .x1 = some (link s))
    (saved : ∀ j < 13, ∃ w, savedGpr s j = some w) :
    ReqidOut.RISCV64.Entry p s (childPC base .identifier) := by
  have bound : (ReqidOut.RISCV64.length p s).toNat ≤ ReqidOut.requestIdCapacity := by
    rw [h.size,ReqidOut.requestIdCapacity_eq]; exact g.idSize
  refine ⟨pc,m.alignment,m.callerValid,m.calleeValid,m.calleeBelow,m.callerLoaded,m.calleeLoaded,
    m.codeApart,reg,h.aligned g,h.lower g,?_,work,h.capacity g,bound,?_,linkReg,m.linkAligned,
    m.linkExecutable,m.linkApart,saved,m.platform⟩
  · intro q st
    have stack := h.stack_in g st
    refine ⟨fun e => (g.text (.inl (m.text q e))).2.1 stack,?_⟩
    rintro (a|b)
    · exact (g.data (.inr (.inl (h.metadata g a)))).2.2 stack
    · exact (g.data (.inr (.inl (h.scratch_in g b)))).2.2 stack
  · rw [ReqidOut.RISCV64.lengthAddress,h.work]
    exact (SendMessage.offset_aligned g.inner.valid.scratch (off := 72) (n := 8)
      (by have := g.inner.valid.room; omega) (by decide) (by decide)).2

end Discv5.OnTalkReq.RISCV64
