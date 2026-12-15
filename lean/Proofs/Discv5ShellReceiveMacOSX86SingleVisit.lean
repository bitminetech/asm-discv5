import Proofs.Discv5ShellReceiveMacOSX86SingleSetupStage
import Proofs.Discv5ShellReceiveMacOSX86DatagramLoad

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

def singleCheck (s : Cpu) (p : ProcessView) (mode : WaitPlan) (abi : NativeVolatile) (out : PollOutput) :=
  expects .poll (singleRequest s mode) (sp s-8) (s.rip+724) abi
    (fun dest reply => SingleRecord s (sp s) dest.mem ∧ Binding.SameReply reply (out.apply p (sp s) dest))

theorem record_edited {edits : ByteEdits} {m n : Mem} (area : LoadArea watch s p)
    (supported : Binding.Supported s.rip (sp s-8) edits)
    (same : Binding.SameBytes (Binding.overlay edits m) n)
    (h : SingleRecord s (sp s) m) : SingleRecord s (sp s) n := by
  have kept (off : Nat) (fit : off+4 ≤ 216) :
      n.readSize .d (sp s+BitVec.ofNat 64 off) = m.readSize .d (sp s+BitVec.ofNat 64 off) :=
    (same_readN same _ 4).trans (Binding.overlay_away _ _ _ 4
      (fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 off 4 fit))
  exact ⟨(kept 152 (by decide)).trans h.1,(kept 156 (by decide)).trans h.2⟩

theorem single_visit (h : At s exports (singlePollCall u) 719) (a : Layout s p)
    (args : stackRequest .poll (singlePollCall u) = singleRequest s mode)
    (data : SingleRecord s (sp s) (pushed s 719 (singlePollCall u).mem))
    (current : LoadedAt s (singlePollCall u) exports l) (area : LoadArea watch s p)
    (abi : NativeVolatile) (out : PollOutput) :
    let reply := out.apply p (sp s) (pollAt exports u)
    Stage watch s exports (singlePollCall u) (afterPoll exports u abi reply) l
      (l.advance s exports pollImport) 7 [singleCheck s p mode abi out] := by
  let v := singlePollCall u
  let reply := out.apply p (sp s) (pollAt exports u)
  have invoke : Invocation s exports singleSite v (singleRequest s mode) abi reply
      (path singleSite v) (afterPoll exports u abi reply) := ⟨enter h a singleSite _ args,rfl⟩
  have mem : (pollAt exports u).mem = pushed s 719 v.mem := invoke.call.memory
  have delta : Preserves s p v.mem reply.memory := by
    unfold reply PollOutput.apply
    simp only [mem]
    exact (((pushed_frame s 719 v.mem p).localWrite 158 .w _ (by decide)).write .d _
      (fun _ h => h.tls))
  have visit : Visit watch s v exports singleSite (singleRequest s mode) abi reply
      (afterPoll exports u abi reply) l (fun dest result =>
        SingleRecord s (sp s) dest.mem ∧ Binding.SameReply result (out.apply p (sp s) dest)) := by
    apply invoke.visit h a current area delta
    intro writes support dest same
    refine ⟨record_edited area support same data,?_⟩
    apply Binding.poll_reply
    · intro w m
      have free := (area.data _ (.inl (support w m))).2
      exact ⟨part_frame free.1 158 2 (by decide),free.2⟩
    · rw [mem];exact same
  exact visit.stage

end Timer

end Discv5.ShellReceive.MacOS.X86_64
