import ImportedProofs.Discv5OnPong.RISCV64Queue
noncomputable section

namespace Discv5.Action.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer OrdinaryWordWrite savedGpr)

structure PongHost (code : Address → Prop) (p : Placement) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  childValid : (calleeCode base).Valid
  childBelow : 5536 ≤ base.toNat
  codeApart : (calleeCode base).Disjoint (callerCode base)
  callerLoaded : Loaded p s base
  childLoaded : Discv5.Zero.RISCV64.CodeLoaded (zeroPlacement p) s (target base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  text : ∀ q, TextLoan base q → code q
  outside : ¬ (TextLoan base (link s))
  resume : ∀ j < 4, code (link s + BitVec.ofNat 64 j)

end Discv5.Action.RISCV64

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

theorem action_entry {u : Machine} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .action) (sitePC base 62))
    (arg : ActionArgs l u) (data : Supplied l i d (ramView p u))
    (host : Action.RISCV64.PongHost code p u (childPC base .action)) :
    Action.RISCV64.Entry p d.capacity u (childPC base .action) := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have head := scratch_size v
  have work : Action.RISCV64.argScratch u = l.scratch.base := by rw [Action.RISCV64.argScratch,arg.work]; rfl
  have scratch (q : Address) (hit : (Action.RISCV64.scratchLoan u).Contains q) : l.scratch.Contains q := by
    rw [Action.RISCV64.scratchLoan,arg.field] at hit
    exact (o.retire.scratch_inside (by decide : 16+8 ≤ 65536) (by decide)).2 _ hit
  have buf (q : Address) (hit : (Action.RISCV64.bufferLoan p u).Contains q) : l.actions.Contains q := by
    rw [arg.loan data] at hit
    exact hit
  have apart (q : Address) (hit : (stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).separate o.envelope o.retire
    exact fun h => sep (h.imp_left Or.inl)
  have safe (q : Address) (z : code q) :
      ¬ (stack u).Contains q ∧ ¬ (Action.RISCV64.bufferLoan p u).Contains q :=
    ⟨fun h => apart q h (.inl z),fun h => o.envelope.apart q (.inl z) (.inr (.inr (buf q h)))⟩
  exact {
    platform := host.platform
    pc := call.pc
    alignment := host.alignment
    callerValid := host.callerValid
    childValid := host.childValid
    childBelow := host.childBelow
    codeApart := host.codeApart
    callerLoaded := host.callerLoaded
    childLoaded := host.childLoaded
    stackReg := by rw [stackPointer,call.sp]; rfl
    stackAligned := aligned
    stackLower := by omega
    stackApart := by
      intro q hit
      have ban := apart q hit
      have excluded := fun z => ban (.inl z)
      exact ⟨fun text => excluded (host.text q text),
        fun h => ban (.inr (.inr (.inl (scratch q h)))),fun h => ban (.inr (.inr (.inr (buf q h))))⟩
    bufferApart := by
      intro q hit
      have loan := buf q hit
      have excluded := fun (z : code q) => o.envelope.apart q (.inl z) (.inr (.inr loan))
      exact ⟨fun text => excluded (host.text q text),
        fun h => v.scratchActions q ⟨scratch q h,loan⟩⟩
    scratchReg := by rw [work]; exact arg.work
    kindReg := by rw [Action.RISCV64.argKind,arg.kind]; rfl
    sizeReg := by rw [Action.RISCV64.argSize,arg.size]; rfl
    contextValid := by rw [work]; omega
    scratchAligned := by rw [work]; exact v.scratch.2
    bufferValid := by rw [arg.buffer data,← v.queue]; exact v.actions.1
    bufferAligned := by rw [arg.buffer data]; exact v.actions.2
    capacityHeader := arg.capacity data
    usedFits := by rw [arg.used data]; exact v.capacity
    usedAligned := by rw [arg.used data]; exact v.aligned.2
    requestHeader := by rw [arg.bytes]; decide
    requestAligned := by rw [arg.bytes]
    linkReg := by
      obtain ⟨value,hv⟩ := call.live 0 (by decide)
      change u.regs.get? .x1 = some value at hv
      rw [link,hv]
      rfl
    linkAligned := host.linkAligned
    linkExecutable := host.linkExecutable
    linkApart := by
      have h := safe _ (show code (link u) by simpa using host.resume 0 (by decide))
      exact ⟨host.outside,fun a => a.elim h.1 h.2⟩
    saved := call.live }

end Discv5.OnPong.RISCV64
