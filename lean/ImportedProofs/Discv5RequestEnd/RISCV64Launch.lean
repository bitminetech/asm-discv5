import ImportedProofs.Discv5LookupStart.RISCV64Host
import ImportedProofs.Discv5RequestEnd.RISCV64Bounds
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {feed : LookupAdvance.Input} {u : Machine} {c : LookupAdvance.RISCV64.Driver p (childPC base .lookup_advance) l feed book d (borrow l code) u}

theorem launch_entry (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68))
    (arg : LaunchArgs l feed.lookup u)
    (data : Launch l feed book d code (ramView p u))
    (host : LookupAdvance.RISCV64.SeedHost c) : LookupAdvance.RISCV64.Boundary c := by
  obtain ⟨low,alignment,high⟩ := call.bounds o
  change (stackPointer u).toNat = l.sp.toNat + 224 at low
  change (top l).toNat = (stackPointer u).toNat + 0 at high
  have loc : stackPointer u = top l := by rw [stackPointer,call.sp]; rfl
  have frame : (stack u).base = level l := by
    change (stackPointer u) - 112#64 = _
    rw [loc,top,LookupAdvance.outer,Layout.linkBytes,o.arch]
    change (level l + 0#64 + 112#64) - 112#64 = _
    rw [BitVec.add_sub_cancel,BitVec.add_zero]
  have member (q : Address) (hit : (stack u).Contains q) : LookupStart.Below l q := by
    change ((stackPointer u)-112#64).toNat ≤ q.toNat ∧ q.toNat < ((stackPointer u)-112#64).toNat+112 at hit
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (stackPointer u).toNat; omega),
      show (112#64).toNat = 112 by rfl] at hit
    unfold LookupStart.Below
    omega
  have reg : u.regs.get? .x2 = some (stackPointer u) := by rw [loc]; exact call.sp
  have apart : ∀ a b, (LookupAdvance.RISCV64.callerCode (childPC base .lookup_advance)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have text := host.image a ha
    have below := member b hb
    have same := o.linear.unique a b (.inl (.inl text)) (below.area o.envelope o.space) equal
    subst a
    exact below.separate o.envelope o.space (.inl text)
  have ready : LookupAdvance.RISCV64.SaveEntry p u (childPC base .lookup_advance) := {
    pc := call.pc
    stackReg := reg
    stackLower := by omega
    stackAligned := alignment
    saved := call.live
    callerValid := host.callerValid
    alignment := host.alignment
    outside := host.outside
    callerLoaded := host.callerLoaded
    integerM := host.integerM
    optionalM := host.optionalM
    profile := host.profile
    fetchRam := host.fetchRam
    stackWriteRam := host.stackWriteRam
    normal := host.normal
    contiguous := host.contiguous
    disjoint := apart }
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
    linear := o.linear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region
    read := host.read }

end Discv5.RequestEnd.RISCV64
