import ImportedProofs.Discv5RequestEnd.X86_64Head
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

def freed (initial : Cpu) (_l : Layout) (i : Input) :=
  freeState initial.rip i.request (first initial)

def boot (initial : Cpu) (l : Layout) (i : Input) :=
  purposeState initial.rip i.purpose (freed initial l i)

def startTrace (initial : Cpu) (i : Input) :=
  (((prologueTrace initial 6 ++ [observe (afterPush initial 6) (instructionAt 6)]) ++ setupEvents initial.rip) ++ freeTrace initial.rip i.request) ++ purposeTrace initial.rip i.request

theorem boot_run (o : Start l i book d code initial) :
    Replay initial.rip (continuation initial) initial (startTrace initial i) (boot initial l i) ∧
    Pinned l code initial (sitePC initial.rip 12) (boot initial l i) ∧
    (boot initial l i).regs.r12 = (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r (byteView (boot initial l i).mem)) ∧
    Writes l (byteView initial.mem) (byteView (boot initial l i).mem) [cleared i] := by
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
    ⟨o.head.pc,o.head.live,afterPush_image o.entry 6 (by decide)⟩
  obtain ⟨path,ct⟩ := free_run o.entry cur (o.head.target.trans o.req) sep
  have write : Clear l (reserve l code) i (byteView (first initial).mem) (byteView t.mem) :=
    RequestDispatch.X86_64.store1 (first initial).mem (i.request+124) 0
  have same := (RequestDispatch.Store.edit write byte.1).text o.space byte
  have after := data.release write
  have read := (purpose_run o.entry ct (o.head.target.trans o.req) after.request.purpose).1
  refine ⟨(o.initial_path.append path).append read,?_,?_,⟨r,after⟩,
    Writes.pre (o.save.same o.space) (write_byte o.space write)⟩
  · exact ⟨rfl,o.head.sp,o.head.work,o.head.fixed,o.head.live,
      fun q hit => (same q (.inl (.inl hit))).trans (o.head.frame q hit),o.head.target,o.head.status⟩
  · rfl

end Discv5.RequestEnd.X86_64
