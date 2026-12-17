import ImportedProofs.Discv5OnPong.ARM64Queue
namespace Discv5.Action.ARM64
open Arm64 Discv5.Baseline

structure PongHost (code : Address → Prop) (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Zero.ARM64.ImageLoaded (childBase s.pc) s.mem
  callerValid : (callerCode s).Valid
  childValid : (calleeCode s).Valid
  childBelow : 6320 ≤ s.pc.toNat
  distinctCode : (callerCode s).Disjoint (calleeCode s)
  stackReadable : ∀ i < 96, s.mem.canRead ((frame s).base + BitVec.ofNat 64 i) 1 = true
  stackWritable : s.mem.canWrite (frame s).base 96 = true
  scratchReadable : s.mem.canRead (scratchField s) 8 = true
  countReadable : s.mem.canRead (countField s) 8 = true
  sizeReadable : s.mem.canRead (buffer s) 8 = true
  bufferWritable : s.mem.canWrite (buffer s) (capacity s) = true
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutside : ¬ (callerCode s).Contains (continuation s) ∧ ¬ (calleeCode s).Contains (continuation s)
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q
  resume : ∀ j < 4, code (continuation s + BitVec.ofNat 64 j)

end Discv5.Action.ARM64

namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem action_entry {u : State} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .action) (sitePC initial.pc 55))
    (arg : ActionArgs l u) (data : Supplied l i d u.mem)
    (host : Action.ARM64.PongHost code u) :
    Action.ARM64.Entry d.capacity u := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have head := scratch_size v
  have work : u.readReg64 .x0 = l.scratch.base := arg.work
  have scratch (q : Address) (hit : (Action.ARM64.scratchLoan u).Contains q) : l.scratch.Contains q := by
    rw [Action.ARM64.scratchLoan,arg.field] at hit
    exact (o.retire.scratch_inside (by decide : 16+8 ≤ 65536) (by decide)).2 _ hit
  have buf (q : Address) (hit : (Action.ARM64.loan u).Contains q) : l.actions.Contains q := by
    rw [arg.loan data] at hit
    exact hit
  have apart (q : Address) (hit : (Action.ARM64.frame u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).separate o.envelope o.retire
    exact fun h => sep (h.imp_left Or.inl)
  have safe (q : Address) (z : code q) :
      ¬ (Action.ARM64.frame u).Contains q ∧ ¬ (Action.ARM64.loan u).Contains q :=
    ⟨fun h => apart q h (.inl z),fun h => o.envelope.apart q (.inl z) (.inr (.inr (buf q h)))⟩
  exact {
    running := call.live
    callerImage := host.callerImage
    calleeImage := host.calleeImage
    callerValid := host.callerValid
    childValid := host.childValid
    childBelow := host.childBelow
    distinctCode := host.distinctCode
    stackLower := by omega
    stackAligned := aligned
    stackReadable := host.stackReadable
    stackWritable := host.stackWritable
    inputAddressValid := by rw [work]; omega
    scratchReadable := host.scratchReadable
    countReadable := host.countReadable
    sizeReadable := host.sizeReadable
    scratchAligned := by
      rw [arg.field]
      exact (SendMessage.offset_aligned (off := 16) (n := 8) v.scratch (by have := v.room; omega) (by decide) (by decide)).2
    bufferAligned := by rw [arg.buffer data]; exact v.actions.2
    bufferValid := by rw [arg.buffer data,← v.queue]; exact v.actions.1
    sizeHeader := arg.capacity data
    usedFits := by rw [arg.used data]; exact v.capacity
    usedAligned := by rw [arg.used data]; exact v.aligned.2
    requestFitsHeader := by rw [arg.bytes]; decide
    requestAligned := by rw [arg.bytes]
    bufferWritable := by rw [← arg.capacity data]; exact host.bufferWritable
    frameApart := by
      intro q hit
      have ban := apart q hit
      have excluded := fun z => ban (.inl z)
      exact ⟨fun one => excluded (host.text q (.inl one)),fun two => excluded (host.text q (.inr two)),
        fun h => ban (.inr (.inr (.inl (scratch q h)))),fun h => ban (.inr (.inr (.inr (buf q h))))⟩
    bufferApart := by
      intro q hit
      have loan := buf q hit
      have excluded := fun (z : code q) => o.envelope.apart q (.inl z) (.inr (.inr loan))
      exact ⟨fun one => excluded (host.text q (.inl one)),fun two => excluded (host.text q (.inr two)),
        fun h => v.scratchActions q ⟨scratch q h,loan⟩⟩
    continuationAligned := by rw [show Action.ARM64.continuation u = (sitePC initial.pc 55) from call.back]; exact (o.entry.callerImage 55).1
    continuationExec := host.continuationExec
    continuationOutside := host.continuationOutside
    continuationStable := by
      intro j hj
      exact safe _ (host.resume j hj) }

end Discv5.OnPong.ARM64
