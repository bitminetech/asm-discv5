import ImportedProofs.Discv5RequestEnd.ARM64Head
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def freed (initial : State) (_l : Layout) (i : Input) :=
  freeState initial.pc i.request (first initial)

def boot (initial : State) (l : Layout) (i : Input) :=
  purposeState initial.pc i.purpose (freed initial l i)

def startTrace (initial : State) (i : Input) :=
  ((setupTrace initial ++ setupEvents initial.pc) ++ freeTrace initial.pc i.request) ++ purposeTrace initial.pc i.request

structure AccessAtStart (initial : State) (l : Layout) (i : Input) : Prop where
  grant : (first initial).mem.canWrite (i.request+124) 1 = true
  read : (freed initial l i).mem.canRead (i.request+126) 1 = true

theorem boot_run (o : Start l i book d code initial) (access : AccessAtStart initial l i) :
    Replay initial.pc (continuation initial) initial (startTrace initial i) (boot initial l i) ∧
    Pinned l code initial (sitePC initial.pc 12) (boot initial l i) ∧
    (boot initial l i).readReg64 (.gpr 21) = (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r (boot initial l i).mem) ∧
    Writes l initial.mem (boot initial l i).mem [cleared i] := by
  obtain ⟨r,data⟩ := o.origin
  have area := record_inside o.space.valid r.isLt
  have byte : SendMessage.Within (⟨i.request+124,1⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [data.layout.req]
    exact (SendMessage.offset_within (off := 124) (n := 1) area.1
      (by change 124+1 ≤ 152; decide) (by decide)).trans area
  let t := (freed initial l i)
  have point := mem_byte byte.1 (j := 0) (by change 0 < 1; decide)
  rw [BitVec.add_zero] at point
  have sep : ¬(callerCode initial).Contains (i.request+124) :=
    fun hit => (o.space.text _ (.inl (.inl (o.image _ hit)))).2
      (.inr (.inl (byte.2 _ point)))
  have cur : Cursor initial 10 (first initial) :=
    ⟨o.head.pc,o.head.live,caller_image_after_pushes (bytes := savedBytes initial 6) o.entry (by rw [saved_length])⟩
  obtain ⟨path,ct⟩ := free_run o.entry cur (o.head.target.trans o.req) access.grant sep
  have write : Clear l (reserve l code) i (first initial).mem t.mem :=
    RequestDispatch.ARM64.store1 (first initial).mem (i.request+124) 0
  have same := (RequestDispatch.Store.edit write byte.1).text o.space byte
  have after := data.release write
  have read := (purpose_run o.entry ct (o.head.target.trans o.req) access.read after.request.purpose).1
  refine ⟨(o.initial_path.append path).append read,?_,?_,⟨r,after⟩,
    Writes.pre (o.save.same o.space) (write_byte o.space write)⟩
  · exact ⟨rfl,o.head.sp,o.head.work,o.head.fixed,o.head.live,
      fun q hit => (same q (.inl (.inl hit))).trans (o.head.frame q hit),o.head.target,o.head.status⟩
  · rfl

end Discv5.RequestEnd.ARM64
