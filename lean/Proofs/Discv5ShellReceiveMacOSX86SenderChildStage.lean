import Proofs.Discv5ShellReceiveMacOSX86SenderArgsStage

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


open Discv5.ShellEndpoint.X86_64 (input output)
open Discv5.Bucket.X86_64 (call_effect)

theorem sender_child_stage (h : At s exports u 788) (b : ReceiveSpace s p)
    (ok : u.regs.rax.msb = false) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    let v := senderChild u
    v.rip = LocalCall.target s.rip .endpoint ∧
      Discv5.ShellEndpoint.X86_64.continuation v = LocalCall.link s.rip .endpoint ∧
      Action.endpoint (input v) (output v) v.regs.rsp = endpointAction s ∧
      Stage watch s exports u v l l 6 [] := by
  have sign := receive_sign_stage h b current area
  simp only [ok,Bool.false_eq_true,if_false] at sign
  have fall : s.rip + BitVec.ofNat 64 793 = u.rip + 5 := by
    rw [h.site,BitVec.add_assoc];rfl
  rw [fall] at sign
  have args := sender_args_stage sign.1 b sign.2.loaded area
  obtain ⟨delta,memory,running,stack,src,_,_,_⟩ := sender_call_state u h.live
  have callPC : (senderCallState u).rip = pcAt s.rip LocalCall.endpoint.slot := by
    rw [delta,h.site,BitVec.add_assoc];rfl
  have exec := b.grants.child
  obtain ⟨code,sp',link,_,mem⟩ := local_call .endpoint s.rip _ callPC running exec
  have run := actual_step (s := senderCallState u) running
    (callPC ▸ b.outside LocalCall.endpoint.slot) (memory ▸ h.stable.image) LocalCall.endpoint.slot callPC
  have pos : (senderCallState u).regs.rsp = sp s := stack.trans h.stack
  have last : Stage watch s exports (senderCallState u) (senderChild u) l l 1 [] := by
    have frame : Preserves s p (senderCallState u).mem (senderChild u).mem := by
      unfold senderChild
      rw [mem,pos]; exact (Preserves.refl s p _).call _
    apply Stage.segment run args.loaded (args.loaded.frame area frame) area
    intro addr m o ho
    obtain rfl := List.mem_singleton.mp ho
    rw [(local_call_encoded .endpoint).1]
    change DataApart addr _
    have away := (area.data _ m).1
    rw [← pos] at away
    exact DataApart.store away
  refine ⟨code,link,?_,(sign.2.append args).append last⟩
  have source : input (senderChild u) = sp s + 16 := by
    have raw := call_effect _ LocalCall.endpoint.displacement running (by rwa [callPC,local_call_target])
    unfold input senderChild
    rw [(local_call_encoded .endpoint).1,raw,← (show u.regs.rsp = sp s from h.stack)]
    exact src
  have target : output (senderChild u) = s.regs.rdx + 16 := by
    rw [← h.event]; exact (sender_link h.site h.live exec).2.2.2.1
  rw [source,target]
  exact congrArg (Action.endpoint _ _) (sp'.trans (congrArg (fun x => x-8) pos))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
