import Proofs.Discv5ShellReceiveMacOSX86SetStage

namespace Discv5.ShellReceive.MacOS.X86_64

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

theorem select_data {a : Val} (live : u.ms = none) (frame : ApartBytes u.regs.rsp a 216)
    (i : Fin prepareSelect.length) :
    DataApart a (observe (prefixState u prepareSelect i.val) prepareSelect[i.val]) := by
  rcases i with ⟨n,fit⟩
  change n < 5 at fit
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases slots with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [prefixState,prepareSelect,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
    simp [observe,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,atStack,
      wellFormed2,Operand.isMem,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  · exact DataApart.quiet
  · exact DataApart.load (part_frame frame 208 8 (by decide))
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.X86_64
