import Proofs.Discv5ShellReceiveMacOSX86InstallData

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

theorem Stage.block {start : Nat} {code : List Instr}
    (block : Block s.rip u code start) (outside : ReturnOutside s)
    (area : LoadArea watch s p) (current : LoadedAt s u exports l)
    (finish : LoadedAt s v exports l) (eq : code.foldl (fun t op => step op t) u = v)
    (away : ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → ∀ i : Fin code.length,
      DataApart a (observe (prefixState u code i.val) code[i.val])) :
    Stage watch s exports u v l l code.length [] := by
  obtain ⟨xs,len,run,ok⟩ := block.accesses outside
    (fun o => ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → DataApart a o)
    (fun i a m => away a m i) code.length (Nat.le_refl _)
  rw [prefixState,List.take_length,eq] at run
  have result := Stage.segment run current finish area (fun a m o ho => ok o ho a m)
  rwa [len] at result

def HandlerArea (watch : Val → Prop) (s : Cpu) (p : ProcessView) :=
  ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → WordApart (p.thread+8) a

theorem install_stage (h : At s exports u 110) (a : Layout s p) (thread : u.regs.rax = p.thread)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (ha : HandlerArea watch s p) :
    Stage watch s exports u (installedCleanup u) l l 10 [] := by
  have endState : LoadedAt s (installedCleanup u) exports l := by
    apply current.frame area
    have callback : u.rip + 806 = s.rip+916 := by rw [h.site,BitVec.add_assoc];rfl
    unfold installedCleanup
    dsimp only
    rw [thread,callback,h.stack]
    exact link_frame s u.mem p
  refine Stage.block (install_block a h) a.outside area current endState
    (cleanup_installation u h.live) ?_
  intro addr m
  apply install_data h.live
  · rw [h.stack];exact (area.data _ m).2.1
  · rw [thread];exact ha _ m

end Timer

end Discv5.ShellReceive.MacOS.X86_64
