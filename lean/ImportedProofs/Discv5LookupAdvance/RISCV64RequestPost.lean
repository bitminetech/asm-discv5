import ImportedProofs.Discv5LookupAdvance.RISCV64RequestEntry
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Machine} {io : SendMessage.Input} {args : RequestStart.Args}
variable {c : RequestStart.RISCV64.Driver p (childPC base .request_start) l io args (loan l code) u}

theorem request_post {ys : List RequestStart.RISCV64.Event}
    (o : Start p base l i peers d code initial) (parent : Focus p base l i code initial j progress (sitePC base 58) s) (call : Handoff p l code s u (childPC base .request_start) (sitePC base 61))
    (argsEq : args = parameters l i j cand)
    (ioEq : io = selectedInput l i peers (ramView p initial) d progress j)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (data : Round l i peers (ramView p initial) d code progress j.val (ramView p u))
    (env : RequestStart.RISCV64.Boundary c)
    (run : RequestStart.RISCV64.Execution c ys t) :
    Focus p base l i code initial j progress (sitePC base 61) t ∧
      t.regs.get? .x10 = some (returned l progress.free) ∧
      Answer l i peers (ramView p initial) d code progress j cand (ramView p t) := by
  subst args io
  have checked := (RISCV64.discv5_request_start.equal.reference
    p (childPC base .request_start) l _ _ (loan l code) u c env ys t run).1
  have ret := checked.abi
  have saved : Returned u t := ⟨ret.pc,ret.sp,ret.saved,ret.fixed⟩
  have pass := call.resume o.space saved (checked.text env.env.origin)
  have address := (consume (data.select here).1 checked.effect).1
  refine ⟨pass.focus o parent,?_,⟨here,fresh,(ramView p u),data,checked.effect⟩⟩
  exact checked.value.trans (congrArg some address)

end Discv5.LookupAdvance.RISCV64
