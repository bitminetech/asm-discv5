import ImportedProofs.Discv5LookupAdvance.X86_64RequestEntry
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Cpu} {io : SendMessage.Input} {args : RequestStart.Args} {auth : MsgFinish.X86_64.Authority}
variable {c : RequestStart.X86_64.Driver l io args (loan l code) u}

theorem request_post {ys : List RequestStart.X86_64.Event}
    (o : Start l i peers d code initial) (parent : Focus l i code initial j progress (sitePC initial.rip 48) s) (call : Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51))
    (argsEq : args = parameters l i j cand)
    (ioEq : io = selectedInput l i peers (byteView initial.mem) d progress j)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (data : Round l i peers (byteView initial.mem) d code progress j.val (byteView u.mem))
    (env : RequestStart.X86_64.Boundary auth c)
    (run : RequestStart.X86_64.Execution c ys t) :
    Focus l i code initial j progress (sitePC initial.rip 51) t ∧
      t.regs.rax = (returned l progress.free) ∧
      Answer l i peers (byteView initial.mem) d code progress j cand (byteView t.mem) := by
  subst args io
  have checked := (X86_64.discv5_request_start.equal.reference
    l _ _ (loan l code) u auth c env ys t run).1
  have ret := checked.abi
  have saved : Returned u t := ⟨ret.pc,ret.sp,ret.running,ret.saved,ret.fixed⟩
  have pass := call.resume o.space saved (checked.text env.env.origin)
  have address := (consume (data.select here).1 checked.effect).1
  refine ⟨pass.focus o parent,?_,⟨here,fresh,(byteView u.mem),data,checked.effect⟩⟩
  exact checked.value.trans address

end Discv5.LookupAdvance.X86_64
