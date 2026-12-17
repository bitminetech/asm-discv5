import ImportedProofs.Discv5RequestEnd.ARM64Write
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

open LookupAdvance (candidateArea flag_in flag_base)
variable {j : Fin 16}

theorem respond_run {r : Fin 32} (o : Start l i book d code initial)
    (h : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 56) s)
    (arg : s.readReg64 (.gpr 0) = (candidateArea l i.lookup.lookup j).base)
    (data : Released l i book d code r s.mem)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((candidateArea l i.lookup.lookup j).base+104) 8 = true) :
    let u := (answerState initial.pc (candidateArea l i.lookup.lookup j).base (answer i) (selected initial.pc i.success s))
    Replay initial.pc (continuation initial) s
      (selectTrace initial.pc ++ answerTrace initial.pc (candidateArea l i.lookup.lookup j).base) u ∧
      Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 61) u ∧
      Writes l s.mem u.mem [reply i j.val] ∧
      Launch l (updated i j.val) book d code u.mem := by
  let t := (selected initial.pc i.success s)
  let u := (answerState initial.pc (candidateArea l i.lookup.lookup j).base (answer i) (selected initial.pc i.success s))
  obtain ⟨path,pt,reg,value,same⟩ := choose_reply o h arg guard
  have sub := lookup_inside o.space.valid i.lookup.lookup
  have cell : SendMessage.Within (⟨(candidateArea l i.lookup.lookup j).base+104,8⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [← flag_base]
    exact (flag_in j sub.1).trans sub
  have cur : Cursor initial 60 t := pt.toPinned.cursor o guard
  obtain ⟨last,cu⟩ := answer_run o.entry cur reg value grant (o.outside cell)
  have w : RequestDispatch.Store l (reserve l code) t.mem u.mem
      ((candidateArea l i.lookup.lookup j).base+104) 8 (answer i) :=
    RequestDispatch.ARM64.store8 t.mem ((candidateArea l i.lookup.lookup j).base+104) (answer i)
  have pins := pt.toPinned.edit o cell w cu.pc rfl rfl rfl rfl
  have replied : Answered l (reserve l code) i j s.mem u.mem := by
    rw [← same]
    exact w
  exact ⟨path.append last,⟨pins,pt.loc⟩,
    data.answer purpose active replied⟩

end Discv5.RequestEnd.ARM64
