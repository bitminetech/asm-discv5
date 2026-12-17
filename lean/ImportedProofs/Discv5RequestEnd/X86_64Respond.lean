import ImportedProofs.Discv5RequestEnd.X86_64Write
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

open LookupAdvance (candidateArea flag_in flag_base)
variable {j : Fin 16}

theorem respond_run {r : Fin 32} (o : Start l i book d code initial)
    (h : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 52) s)
    (arg : s.regs.rax = (candidateArea l i.lookup.lookup j).base)
    (data : Released l i book d code r (byteView s.mem))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (guard : Guard initial s) :
    let u := (answerState initial.rip (candidateArea l i.lookup.lookup j).base (answer i) (selected initial.rip i.success s))
    Replay initial.rip (continuation initial) s
      (selectTrace initial.rip ++ answerTrace initial.rip (candidateArea l i.lookup.lookup j).base) u ∧
      Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 57) u ∧
      Writes l (byteView s.mem) (byteView u.mem) [reply i j.val] ∧
      Launch l (updated i j.val) book d code (byteView u.mem) := by
  let t := (selected initial.rip i.success s)
  let u := (answerState initial.rip (candidateArea l i.lookup.lookup j).base (answer i) (selected initial.rip i.success s))
  obtain ⟨path,pt,reg,value,same⟩ := choose_reply o h arg guard
  have sub := lookup_inside o.space.valid i.lookup.lookup
  have cell : SendMessage.Within (⟨(candidateArea l i.lookup.lookup j).base+104,8⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [← flag_base]
    exact (flag_in j sub.1).trans sub
  have cur : Cursor initial 56 t := pt.toPinned.cursor o guard
  obtain ⟨last,cu⟩ := answer_run o.entry cur reg value (o.outside cell)
  have w : RequestDispatch.Store l (reserve l code) (byteView t.mem) (byteView u.mem)
      ((candidateArea l i.lookup.lookup j).base+104) 8 (answer i) :=
    RequestDispatch.X86_64.store8 t.mem ((candidateArea l i.lookup.lookup j).base+104) (answer i)
  have pins := pt.toPinned.edit o cell w cu.pc rfl rfl rfl
  have replied : Answered l (reserve l code) i j (byteView s.mem) (byteView u.mem) := by
    rw [← same]
    exact w
  exact ⟨path.append last,⟨pins,pt.loc⟩,
    data.answer purpose active replied⟩

end Discv5.RequestEnd.X86_64
