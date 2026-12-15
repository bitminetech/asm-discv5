import Proofs.Discv5ShellReceiveMacOSX86SetupStage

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

theorem Stage.fromBlock {start : Nat} {code : List Instr}
    (block : Block s.rip u code start) (outside : ReturnOutside s)
    (area : LoadArea watch s p) (current : LoadedAt s u exports l)
    (path : Segment s.rip (continuation s) u xs v) (len : xs.length = code.length)
    (delta : Preserves s p u.mem v.mem)
    (away : ∀ a, ApartBytes u.regs.rsp a 216 → ∀ i : Fin code.length,
      DataApart a (observe (prefixState u code i.val) code[i.val]))
    (stack : u.regs.rsp = sp s) : Stage watch s exports u v l l code.length [] := by
  obtain ⟨_,n,ref⟩ := block.run outside
  have eq := (Retired.same_length (step := LinkedStep s.rip (continuation s))
    linked_unique ref.block path.block (n.trans len.symm)).2
  refine Stage.block block outside area current (current.frame area delta) eq ?_
  intro a m
  exact away a (by rw [stack];exact (area.data _ m).2.1)

theorem timer_data {a : Val} (live : u.ms = none) (frame : ApartBytes u.regs.rsp a 216)
    (i : Fin timerWrites.length) :
    DataApart a (observe (prefixState u timerWrites i.val) timerWrites[i.val]) := by
  rcases i with ⟨n,fit⟩
  change n < 8 at fit
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [prefixState,timerWrites,← List.map_take,run_stack_writes _ _ live,
      timerFields,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,StackWrite.effect]
    simp [StackWrite.instruction,observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  · exact DataApart.store (part_frame frame 16 8 (by decide))
  · exact DataApart.store (part_frame frame 24 2 (by decide))
  · exact DataApart.store (part_frame frame 26 2 (by decide))
  · exact DataApart.store (part_frame frame 28 4 (by decide))
  · exact DataApart.store (part_frame frame 32 8 (by decide))
  · exact DataApart.store (part_frame frame 40 8 (by decide))
  · exact DataApart.store (part_frame frame 48 8 (by decide))
  · exact DataApart.store (part_frame frame 56 8 (by decide))

theorem argument_data {a : Val} (live : u.ms = none) (frame : ApartBytes u.regs.rsp a 216)
    (i : Fin timerArguments.length) :
    DataApart a (observe (prefixState u timerArguments i.val) timerArguments[i.val]) := by
  rcases i with ⟨n,fit⟩
  change n < 7 at fit
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [prefixState,timerArguments,List.take_succ_cons,List.take_zero,List.foldl_cons,
      List.foldl_nil,stack_load32,live,argument_immediate32,stack_address]
    simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  · exact DataApart.load (part_frame frame 160 4 (by decide))
  · exact DataApart.quiet
  · exact DataApart.quiet
  · exact DataApart.quiet
  · exact DataApart.quiet
  · exact DataApart.quiet
  · exact DataApart.store (fun j hj => frame j (by omega))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
