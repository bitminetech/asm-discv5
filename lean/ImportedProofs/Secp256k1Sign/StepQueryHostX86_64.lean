import ImportedProofs.Secp256k1Sign.StepQueryData
import ImportedProofs.Secp256k1Sign.StepPacketResumeX86_64
import Equal.Discv5LookupStartX86_64

namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)


/-- Workspace and node state grants for a reachable lookup. -/
structure StepHost (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Prop where
  entry : SaveEntry initial
  arch : l.isa = .x86_64
  sp : (stack initial).base = top l
  image : ∀ q, (callerCode initial).Contains q → code q
  envelope : Bounds l code
  input : Source l (source initial) code
  state : StateAt l d (reserve l code) i.free (byteView initial.mem)
  table : Table l i book (byteView initial.mem)
  flags : ∀ k, (byteView initial.mem).read64 ((lookupArea l k).base+32) = i.active k
  cap : d.capacity = i.capacity
  used : d.used = i.used
  direction : initial.flags.df = false
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true

variable {buf : OnDatagram.Buffers} {size : Nat} {mode : Step.X86_64.LinkLayout}
  {origin : Address} {target : Vector UInt8 32}

theorem StepHost.start (h : StepHost l i book d code initial)
    (entered : Step.X86_64.Entered mode origin buf (.lookup target) size initial)
    (scratch : buf.scratch = l.scratch.base) (typed : i.target = Step.queryId target) :
    Start l i book d code initial := by
  obtain ⟨_,_,data⟩ := entered.data.query_data
  have work := entered.work.trans scratch
  have identified : Identified (byteView initial.mem) (source initial) i.target := by
    rw [typed]
    intro j hj
    rw [Crypto.X86_64.byteView_read]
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
    h.direction,
    h.child,
    h.valid,
    h.back⟩

end Discv5.LookupStart.X86_64
