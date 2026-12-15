import Proofs.Discv5ShellReceiveMacOSX86StackRun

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

variable {process : ProcessView} {origin due : Nat} {old : CancelState} {q : Queue}
    {reg : Registration origin due}

def registerCheck (s : Cpu) (p : ProcessView) (q : Queue)
    (result : RegisterOutput reg) (abi : NativeVolatile) : Contract :=
  expects .armQueue (armRequest s q) (sp s-8) (s.rip+309) abi
    (fun dest reply => Binding.SameReply reply ⟨result.value,registerMemory s p dest.mem reg⟩)

theorem register_stage (a : Layout s process) (h : At s exports u 199)
    (held : Held s process old q 0 u.mem) (result : RegisterOutput reg) (abi : NativeVolatile)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, RegisterRun s u exports process q result abi tr v ∧ tr.length = 17 ∧
      At s exports v 309 ∧ Held s process old q 0 v.mem ∧ checkReceipt s process v reg ∧
      v.mem = registerMemory s process (pushed s 304 (registerInput s u)) reg ∧
      Stage watch s exports u v l (l.advance s exports Site.arm.image) 22
        [registerCheck s process q result abi] := by
  obtain ⟨pre,x,n,run,point,init,kept⟩ := write_timer a h held
  obtain ⟨args,w,k,prep,site,mem,keep,arg⟩ := arguments a point kept
  have delta := register_delta a w.mem reg
  obtain ⟨tail,v,call,j,post⟩ := invoke site a Site.arm _ arg abi (registerReply s process w.mem result)
    delta.outside
  have memory : w.mem = registerInput s u := by rw [mem,init];rfl
  have final : v.mem = registerMemory s process (pushed s 304 w.mem) reg := post.memory
  have start := Stage.fromBlock (write_block a h) a.outside area current run n
    (by rw [init];exact (timer_frame a _ _).outside) (fun _ => timer_data h.live) h.stack
  have next := Stage.fromBlock (argument_block point) a.outside area start.loaded prep k
    (by rw [mem,noTimeout,← BitVec.add_zero (sp s)]
        exact ((Delta.refl _ _ _).store a 0 .q 0 (by decide)).outside)
    (fun _ => argument_data point.live) point.stack
  have native := (call.registration_visit site a next.loaded area).stage
  refine ⟨_,v,⟨_,w,tail,rfl,run.append prep,memory,call⟩,by simp [n,k,j],post.active,
    ?_,check_receipt a result post.value final,?_,(start.append next).append native⟩
  · rw [final]; exact keep.keep delta.queue
  · rw [final,memory]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
