import ImportedProofs.Discv5LookupStart.ARM64Post
import ImportedProofs.Discv5LookupStart.ARM64Host
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : State} {c : LookupAdvance.ARM64.Driver l (lookup i k) (recipients i book d) d (borrow l code) u}

theorem launch_entry (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51))
    (arg : LaunchArgs l k u)
    (data : Scanned l i book d (reserve l code) k NodeFind.slotCount u.mem)
    (host : LookupAdvance.ARM64.SeedHost c) : LookupAdvance.ARM64.Boundary c := by
  obtain ⟨low,alignment,high⟩ := call.bounds o
  have frame : (stack u).base = level l := by
    change u.sp - 96#64 = _
    rw [call.sp,top,LookupAdvance.outer,Layout.linkBytes,o.arch]
    change (level l + 0#64 + 96#64) - 96#64 = _
    rw [BitVec.add_sub_cancel,BitVec.add_zero]
  have member (q : Address) (hit : (stack u).Contains q) : Below l q := by
    change (u.sp-96#64).toNat ≤ q.toNat ∧ q.toNat < (u.sp-96#64).toNat+96 at hit
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ u.sp.toNat; omega),
      show (96#64).toNat = 96 by rfl] at hit
    unfold Below
    omega
  have apart : (stack u).Disjoint (LookupAdvance.ARM64.callerCode u) := by
    intro q hit text
    exact (member q hit).separate o.envelope o.space (.inl (host.image q text))
  have ready : LookupAdvance.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := by omega
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
  apply host.boundary
  exact {
    entry := ready
    arch := o.arch
    sp := frame
    work := arg.first
    peer := arg.second
    image := host.image
    envelope := o.envelope.child
    validInput := call_valid i k data.state.room.1
    state := data.state
    flag := data.live
    live := fun _ => data.ready
    cap := o.cap
    used := o.used
    read := host.read }

end Discv5.LookupStart.ARM64
