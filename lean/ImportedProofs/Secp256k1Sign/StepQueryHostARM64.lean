import ImportedProofs.Secp256k1Sign.StepQueryData
import ImportedProofs.Secp256k1Sign.StepPacketResumeARM64
import Equal.Discv5LookupStartARM64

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


/-- Workspace and node state grants for a reachable lookup. -/
structure StepHost (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .arm64
  sp : (stack initial).base = top l
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  input : Source l (source initial) code
  state : StateAt l d (reserve l code) i.free initial.mem
  table : Table l i book initial.mem
  flags : ∀ k, initial.mem.read64 ((lookupArea l k).base+32) = i.active k
  cap : d.capacity = i.capacity
  used : d.used = i.used
  read : (first initial).mem.canRead (l.scratch.base+8#64) 8 = true

variable {buf : OnDatagram.Buffers} {size : Nat} {mode : Step.ARM64.LinkLayout}
  {origin : Address} {target : Vector UInt8 32}

theorem StepHost.start (h : StepHost l i book d code initial)
    (entered : Step.ARM64.Entered mode origin buf (.lookup target) size initial)
    (scratch : buf.scratch = l.scratch.base) (typed : i.target = Step.queryId target) :
    Start l i book d code initial := by
  obtain ⟨_,_,data⟩ := entered.data.query_data
  have work := entered.work.trans scratch
  have identified : Identified initial.mem (source initial) i.target := by
    rw [typed]
    intro j hj
    exact data j hj
  exact ⟨h.entry,
    h.arch,
    h.sp,
    work,
    h.image,
    h.envelope,
    h.input,
    ⟨h.state,h.table,identified,h.flags⟩,
    h.cap,
    h.used,
    h.read⟩

end Discv5.LookupStart.ARM64
