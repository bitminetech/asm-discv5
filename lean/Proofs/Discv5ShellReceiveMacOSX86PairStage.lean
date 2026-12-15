import Proofs.Discv5ShellReceiveMacOSX86PairRouteStage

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

variable {due origin : Nat} {old : CancelState} {q : Queue} {poll : PairPollResult due origin}

theorem pair_stage (a : Layout s p) (t : Targets s) (h : At s exports u 334)
    (held : Held s p old q 0 u.mem) (zero : u.regs.r14 = 0) (clean : u.regs.r13 = 0)
    (abi : NativeVolatile) (out : PairOutput poll)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s) :
    ∃ tr v, PairRun s u exports p q abi out tr v ∧ tr.length ≤ 16 ∧
      Held s p old q 0 v.mem ∧ PairRoute s exports p v poll ∧ v.regs.r13 = 0 ∧
      v.mem = pairMemory s p (pushed s 383 (pairRecord s u.mem)) poll ∧
      Stage watch s exports u v l (l.advance s exports Site.pair.image) 21 [pairCheck s p out abi] := by
  obtain ⟨pre,call,x,y,body,run,n,point,value,f,e,mem,write,kept,first⟩ :=
    pair_call_stage a h held abi out current area socket
  obtain ⟨tail,v,k,branch,same,err,route,last⟩ :=
    pair_route_stage a t point (f.trans zero) out value write first.loaded area
  refine ⟨_,v,⟨pre,call,tail,x,y,rfl,body,run,branch,same.trans write⟩,?_,?_,route,
    (err.trans e).trans clean,?_,first.append last⟩
  · rw [List.length_append,n];omega
  · rw [same];exact kept
  · rw [same,write,mem]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
