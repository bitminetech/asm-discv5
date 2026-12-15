import Proofs.Discv5ShellReceiveMacOSX86MarkStage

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


variable {process : ProcessView} {p x y : Val} {old : CancelState} {q : Queue} {size : Nat}

theorem save_pointer_stage (a : Layout s process) (h : At s exports u 486) (ptr : u.regs.rax = p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, tr.length = 1 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 494 ∧
      v.mem = saveSet s u.mem p ∧ v.regs = u.regs ∧ Stage watch s exports u v l l 1 [] := by
  have run := h.retire a.outside 89 (by decide +kernel)
    ⟨.mov .q (.mem (atStack 208)) (.reg .rax),8⟩ (by decide +kernel)
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  rw [stack_register _ _ _ _ _ h.live,full,show u.regs.rsp = sp s from h.stack,
    show u.regs.get .rax = p from ptr] at run
  let v := {u with rip := u.rip+8,mem := saveSet s u.mem p}
  have d : Preserves s process u.mem v.mem :=
    (Preserves.refl s process _).localWrite 208 .q p (by decide)
  have ctx := preserved_context a h.toContext d h.live rfl rfl rfl rfl
  have stage : Stage watch s exports u v l l 1 [] := by
    refine Stage.segment run current (current.frame area d) area ?_
    intro addr m o j
    obtain rfl := List.mem_singleton.mp j
    have frame : ApartBytes u.regs.rsp addr 216 := by rw [h.stack];exact (area.data _ m).2.1
    simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    exact DataApart.store (part_frame frame 208 8 (by decide))
  refine ⟨_,v,rfl,run,⟨ctx,?_⟩,rfl,rfl,stage⟩
  change u.rip+8 = _
  rw [h.site,BitVec.add_assoc];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
