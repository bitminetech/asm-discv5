import ImportedProofs.Discv5LookupStart.X86_64Host
import ImportedProofs.Discv5RequestEnd.X86_64Bounds
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {feed : LookupAdvance.Input} {u : Cpu} {c : LookupAdvance.X86_64.Driver l feed book d (borrow l code) u}

theorem launch_entry (o : Start l i book d code initial)
    (parent : Located l code initial (lookupArea l feed.lookup).base (sitePC initial.rip 57) s)
    (call : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 60))
    (arg : LaunchArgs l feed.lookup u)
    (data : Launch l feed book d code (byteView u.mem))
    (host : LookupAdvance.X86_64.SeedHost auth c) : LookupAdvance.X86_64.Boundary auth c := by
  obtain ⟨low,alignment,high⟩ := call.bounds o
  have frame : (LookupAdvance.X86_64.stack u).base - 8#64 = level l := by
    change u.regs.rsp - 72#64 - 8#64 = _
    rw [call.sp,top,LookupAdvance.outer,Layout.linkBytes,o.arch]
    change (level l + 8#64 + 80#64) - 8#64 - 72#64 - 8#64 = _
    rw [BitVec.sub_sub _ 8#64 72#64,show 8#64 + 72#64 = 80#64 by rfl,BitVec.add_sub_cancel,BitVec.add_sub_cancel]
  have member (q : Address) (hit : (LookupAdvance.X86_64.stack u).Contains q) : LookupStart.Below l q := by
    change (u.regs.rsp-72#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-72#64).toNat+72 at hit
    rw [BitVec.toNat_sub_of_le (by change 72 ≤ u.regs.rsp.toNat; omega),
      show (72#64).toNat = 72 by rfl] at hit
    unfold LookupStart.Below
    omega
  have apart : (LookupAdvance.X86_64.stack u).Disjoint (LookupAdvance.X86_64.callerCode u) := by
    intro q hit text
    exact (member q hit).separate o.envelope o.space (.inl (host.image q text))
  have ready : LookupAdvance.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  apply host.boundary
  exact {
    entry := ready
    arch := o.arch
    sp := frame
    work := arg.first
    peer := arg.second
    image := host.image
    envelope := o.envelope.child
    validInput := data.valid
    state := data.state
    flag := data.records.header.active
    live := fun _ => data.records
    cap := data.cap
    used := data.used
    direction := call.direction o parent.toPinned
    child := host.child
    valid := host.valid
    back := host.back }

end Discv5.RequestEnd.X86_64
