import ImportedProofs.Discv5RequestEnd.RISCV64Write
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

open LookupAdvance (candidateArea flag_in flag_base)
variable {j : Fin 16}

theorem respond_run {r : Fin 32} (o : Start p base l i book d code initial)
    (h : Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 61) s)
    (arg : s.regs.get? .x10 = some (candidateArea l i.lookup.lookup j).base)
    (data : Released l i book d code r (ramView p s))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (guard : Guard p base initial s)
    (grant : Bucket.RISCV64.OrdinaryWordWrite
      (put (selected base i.success s) .nextPC (fallPC base 64))
      ((candidateArea l i.lookup.lookup j).base+104) (p.physical ((candidateArea l i.lookup.lookup j).base+104))) :
    let u := (answerState p base (candidateArea l i.lookup.lookup j).base (answer i) (selected base i.success s))
    BodyReplay base (link initial) s
      (selectTrace base i.success ++ answerTrace base (candidateArea l i.lookup.lookup j).base) u ∧
      Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 65) u ∧
      Writes l (ramView p s) (ramView p u) [reply i j.val] ∧
      Launch l (updated i j.val) book d code (ramView p u) := by
  let t := (selected base i.success s)
  let u := (answerState p base (candidateArea l i.lookup.lookup j).base (answer i) (selected base i.success s))
  obtain ⟨path,pt,reg,value,same⟩ := choose_reply o h arg guard
  have sub := lookup_inside o.space.valid i.lookup.lookup
  have cell : SendMessage.Within (⟨(candidateArea l i.lookup.lookup j).base+104,8⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [← flag_base]
    exact (flag_in j sub.1).trans sub
  have align := o.aligned_flag (k := i.lookup.lookup) j
  have map := o.linear.mapped o.space cell (by decide) align
  have ready := guard t (select_run guard h.pc (h.status.trans (congrArg some o.ok))).2
    (selection s base i.success).2.1.mem
  have last := answer_run ready pt.pc reg value grant align
  have pc : u.regs.get? .PC = some (sitePC base 65) := by
    unfold u answerState storedWord
    rw [read_put,fallPC,pc_add base 64 65 _ rfl]
  have carry : Carry t u := (Carry.refl _).store (fallPC base 64) rfl
  have w : RequestDispatch.Store l (reserve l code) (ramView p t) (ramView p u)
      ((candidateArea l i.lookup.lookup j).base+104) 8 (answer i) :=
    RequestDispatch.RISCV64.store8 t ((candidateArea l i.lookup.lookup j).base+104) (answer i) map
  have pins := pt.toPinned.edit o cell w pc carry
  have replied : Answered l (reserve l code) i j (ramView p s) (ramView p u) := by
    rw [← same]
    exact w
  exact ⟨path.append last,⟨pins,(carry.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans pt.loc⟩,
    data.answer purpose active replied⟩

end Discv5.RequestEnd.RISCV64
