import Proofs.Discv5ShellReceiveMacOSX86PairData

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

variable {process : ProcessView} {old : CancelState} {q : Queue}
    {due origin : Nat} {poll : PairPollResult due origin}

theorem pair_setup_stage (a : Layout s process) (h : At s exports u 334) (held : Held s process old q 0 u.mem)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) (socket : SocketArea watch s) :
    ∃ tr w, PairSetup s u q tr w ∧ tr.length = 7 ∧ At s exports w 383 ∧
      Held s process old q 0 w.mem ∧ w.mem = pairRecord s u.mem ∧
      w.regs.r13 = u.regs.r13 ∧ w.regs.r14 = u.regs.r14 ∧ stackRequest .poll w = pairArgs s ∧
      Stage watch s exports u w l l 7 [] := by
  obtain ⟨pre,v,k,run,point,mem,e,f⟩ := pair_store a h held
  obtain ⟨body,w,n,path,post,same,e',f',arg⟩ := pair_arguments a point
  have write := same.trans mem
  obtain ⟨_,keep,input⟩ := pair_frame a held
  have first := pair_store_stage a h held run k mem current area socket
  have second := Stage.silent path first.loaded area same n (pair_silent point path n)
  refine ⟨_,w,⟨run.append path,?_⟩,by simp [k,n],post,?_,write,e'.trans e,f'.trans f,arg,first.append second⟩
  · rw [write]; exact input.push 383
  · rw [write]; exact keep

def pairCheck (s : Cpu) (p : ProcessView) (out : PairOutput poll) (abi : NativeVolatile) : Contract :=
  expects .poll (pairArgs s) (sp s-8) (s.rip+388) abi
    (fun dest reply => Binding.SameReply reply ⟨out.value,pairMemory s p dest.mem poll⟩)

theorem pair_call_stage (a : Layout s p) (h : At s exports u 334)
    (held : Held s p old q 0 u.mem) (abi : NativeVolatile) (out : PairOutput poll)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s) :
    ∃ pre call x y, PairSetup s u q pre x ∧
      Invocation s exports Site.pair x (pairArgs s) abi (pairReply s p x.mem out) call y ∧
      (pre ++ call).length = 9 ∧ At s exports y 388 ∧ y.regs.rax = out.value ∧
      y.regs.r14 = u.regs.r14 ∧ y.regs.r13 = u.regs.r13 ∧
      x.mem = pairRecord s u.mem ∧ y.mem = pairMemory s p (pushed s 383 x.mem) poll ∧
      Held s p old q 0 y.mem ∧
      Stage watch s exports u y l (l.advance s exports Site.pair.image) 14 [pairCheck s p out abi] := by
  obtain ⟨pre,x,body,n,point,keep,mem,e,f,args,first⟩ :=
    pair_setup_stage a h held current area socket
  obtain ⟨delta,kept⟩ := pair_post a keep poll
  obtain ⟨call,y,run,k,post⟩ :=
    invoke point a Site.pair _ args abi (pairReply s p x.mem out) delta
  have write : y.mem = pairMemory s p (pushed s 383 x.mem) poll := post.memory
  have last := (run.pair_visit point a first.loaded area).stage
  exact ⟨_,_,x,y,body,run,by rw [List.length_append,n,k],post.active,post.value,
    post.ready.trans f,post.error.trans e,mem,write,by rw [write];exact kept,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
