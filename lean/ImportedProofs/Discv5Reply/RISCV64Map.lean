import ImportedProofs.Discv5Reply.RISCV64Read

noncomputable section

namespace Discv5.MsgFinish.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Image placement and machine permissions for the resolved first call. -/
structure ReplyMapping (placement : Placement) (s : Machine) (base : Address) (image : Address → Prop) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  headerValid : (headerCode base).Valid
  copyValid : (copyCode base).Valid
  calleesBelow : 8144 ≤ base.toNat
  callerLoaded : Loaded placement s base
  headerLoaded : RLPHeader.RISCV64.CodeLoaded (headerLayout placement) (headerTarget base) s
  copyLoaded : Copy.RISCV64.CodeLoaded (layout placement) (copyTarget base) s
  headerCallerApart : (headerCode base).Disjoint (callerCode base)
  copyCallerApart : (copyCode base).Disjoint (callerCode base)
  calleeApart : (headerCode base).Disjoint (copyCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  platform : Boundary placement s base
  text : ∀ q, InputCode base q → image q

end Discv5.MsgFinish.RISCV64

namespace Discv5.Reply.RISCV64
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

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

theorem finish_entry (h : Args l r s) (g : Space l i r code)
    (m : MsgFinish.RISCV64.ReplyMapping p s (childPC base .finishMessage) code)
    (pc : s.regs.get? .PC = some (childPC base .finishMessage))
    (reg : s.regs.get? .x2 = some (MsgFinish.RISCV64.stackPointer s))
    (work : s.regs.get? .x10 = some (MsgFinish.RISCV64.scratch s))
    (kind : s.regs.get? .x11 = some (MsgFinish.RISCV64.kind s))
    (last : s.regs.get? .x12 = some (MsgFinish.RISCV64.source s + MsgFinish.RISCV64.length s))
    (linkReg : s.regs.get? .x1 = some (link s))
    (saved : ∀ j < 13, ∃ w, savedGpr s j = some w) :
    MsgFinish.RISCV64.Entry p s (childPC base .finishMessage) := by
  have low : 112 ≤ (stackPointer s).toNat := h.sp.symm ▸ h.room.trans g.valid.stackRoom
  refine ⟨pc,m.alignment,m.callerValid,m.headerValid,m.copyValid,
    m.calleesBelow,m.callerLoaded,m.headerLoaded,m.copyLoaded,m.headerCallerApart,
    m.copyCallerApart,m.calleeApart,reg,h.aligned g,low,
    ?_,work,kind,last,?_,
    ?_,?_,h.lengthFits g,?_,?_,
    linkReg,m.linkAligned,m.linkExecutable,m.linkApart,saved,
    m.platform⟩
  · intro q stack
    have st := h.stack_in g stack
    exact ⟨fun x => (g.text q (m.text q x)).2 (.inl st),
      fun x => g.valid.stackScratch q ⟨st,h.scratch_in g x⟩⟩
  · rw [MsgFinish.RISCV64.input,h.src,h.length,g.count]
    exact g.source.1
  · rw [h.dst,h.size g]
    have room := g.valid.room
    have dst : l.plaintext.base.toNat = l.scratch.base.toNat + 5472 :=
      SendMessage.offset_nat g.valid.scratch.1 (n := 1304) (by omega) (by decide)
    have fit := g.limit.1
    have ok := g.valid.scratch.1
    unfold Crypto.Baseline.Region.Valid at ok
    omega
  · rw [h.dst]
    exact (SendMessage.offset_aligned g.valid.scratch (off := 5472) (n := 1304)
      (by have := g.valid.room; omega) (by decide) (by decide)).2
  · intro q src dst
    exact g.independent q ⟨(h.read g q).mp src,(h.write g q).mp dst⟩
  · intro q hit text
    exact (g.text q (m.text q text)).2 (.inr (.inr (.inl (h.scratch_out g hit))))

end Discv5.Reply.RISCV64
