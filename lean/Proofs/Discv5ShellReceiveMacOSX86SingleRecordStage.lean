import Proofs.Discv5ShellReceiveMacOSX86SingleChoiceStage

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

theorem single_record_stage (h : At s exports u 686) (loans : PollLoans s)
    (a : Layout s p) (current : LoadedAt s u exports l)
    (area : LoadArea watch s p) (socket : SocketArea watch s) :
    At s exports (singlePollCall u) 719 ∧ Stage watch s exports u (singlePollCall u) l l 5 [] := by
  obtain ⟨xs,k,run,_,pc,live,stack,event,_⟩ := poll_setup_segment h.toContext loans.outside h.site
    (by rw [h.stack];exact loans.record)
  have writes : Preserves s p u.mem (singlePollCall u).mem := by
    change Preserves s p u.mem ((u.mem.writeSize .d (u.regs.rsp+152)
      (Value.trunc .d (pollLoaded u).regs.rax)).writeSize .d (u.regs.rsp+156) 1)
    rw [show u.regs.rsp = sp s from h.stack]
    exact ((Preserves.refl _ _ _).localWrite 152 .d _ (by decide)).localWrite 156 .d 1 (by decide)
  refine ⟨⟨preserved_context a h.toContext writes live rfl stack rfl event,pc⟩,?_⟩
  rw [← k]
  apply Stage.segment run current (current.frame area writes) area
  rw [record_trace h.toContext h.site run k,recordTrace]
  intro addr m o ho
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl
  · exact DataApart.load (fun i hi => socket _ m i (by omega))
  · exact DataApart.store (part_frame (area.data _ m).2.1 152 4 (by decide))
  · exact DataApart.store (part_frame (area.data _ m).2.1 156 4 (by decide))
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.X86_64
