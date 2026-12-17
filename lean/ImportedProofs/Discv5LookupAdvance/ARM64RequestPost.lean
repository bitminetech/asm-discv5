import ImportedProofs.Discv5LookupAdvance.ARM64RequestEntry
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : State} {io : SendMessage.Input} {args : RequestStart.Args}
variable {c : RequestStart.ARM64.Driver l io args (loan l code) u}

theorem request_post {ys : List RequestStart.ARM64.Event}
    (o : Start l i peers d code initial) (parent : Focus l i code initial j progress (sitePC initial.pc 53) s) (call : Handoff l code s u (childPC initial.pc .request_start) (sitePC initial.pc 56))
    (argsEq : args = parameters l i j cand)
    (ioEq : io = selectedInput l i peers initial.mem d progress j)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (data : Round l i peers initial.mem d code progress j.val u.mem)
    (env : RequestStart.ARM64.Boundary c)
    (run : RequestStart.ARM64.Execution c ys t) :
    Focus l i code initial j progress (sitePC initial.pc 56) t ∧
      t.readReg64 (.gpr 0) = (returned l progress.free) ∧
      Answer l i peers initial.mem d code progress j cand t.mem := by
  subst args io
  have checked := (ARM64.discv5_request_start.equal.reference
    l _ _ (loan l code) u c env ys t run).1
  have ret := checked.abi
  have saved : Returned u t := ⟨ret.pc,ret.sp,ret.running,ret.saved,ret.fixed⟩
  have pass := call.resume o.space saved (checked.text env.env.origin)
  have address := (consume (data.select here).1 checked.effect).1
  refine ⟨pass.focus o parent,?_,⟨here,fresh,u.mem,data,checked.effect⟩⟩
  exact checked.value.trans address

end Discv5.LookupAdvance.ARM64
