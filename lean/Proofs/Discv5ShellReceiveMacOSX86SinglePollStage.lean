import Proofs.Discv5ShellReceiveMacOSX86SingleResponseStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

theorem single_poll_stage {poll : SocketPoll (waitPlan s c)} {out : PollOutput}
    (d : Decision s exports c u) (a : Layout s p) (space : PollSpace s p)
    (select : NoTimer (waitPlan s c)) (current : LoadedAt s u exports l)
    (area : LoadArea watch s p) (socket : SocketArea watch s)
    (abi : NativeVolatile) (native : out.Matches poll) :
    ∃ v call r, Context s exports v ∧ v.rip = pollTarget s.rip poll ∧ v.regs.r13 = 0 ∧
      v.mem = r.memory ∧ PollResponse poll p (sp s) call r ∧
      Stage watch s exports u v l (l.advance s exports pollImport) 18
        [singleCheck s p (waitPlan s c) abi out] := by
  obtain ⟨v,h,point,args,data,first⟩ := single_setup_stage d space.call select a current area socket
  have middle := single_visit point a args data first.loaded area abi out
  have apart (i : Nat) (hi : i < 2) :
      ApartBytes p.errnoAddress (sp s+158+BitVec.ofNat 64 i) 4 := by
    rw [BitVec.add_assoc]
    have f := a.tls (158+i) (by omega)
    rw [BitVec.ofNat_add] at f
    exact f
  have reply := copied_poll p (sp s) (pollAt exports v) native apart
  have actual : PollResponse poll p v.regs.rsp (pollAt exports v) (out.apply p (sp s) (pollAt exports v)) := by
    rw [show v.regs.rsp = sp s from h.stack];exact reply
  obtain ⟨post,target,clear,mem,last⟩ := single_response_stage h point a space actual abi middle.loaded area
  exact ⟨_,_,_,post,target,clear,mem,reply,(first.append middle).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
