import Proofs.Discv5ShellReceiveMacOSX86ReceiveStage
import Proofs.Discv5ShellReceiveMacOSX86IdleStage
import Proofs.Discv5ShellReceiveMacOSX86LookupStage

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


def datagramErrorSite : Site 866 .errnoPointer :=
  ⟨errnoImport,List.getElem_mem (by decide : 17 < intelImages.length),rfl,rfl,rfl,
    by decide +kernel,174,by decide +kernel⟩

variable {process : ProcessView}

theorem error_to_return_stage (h : At s exports u 866) (a : Layout s process) (b : ReceiveSpace s process)
    (code : UInt32) (read : u.mem.readSize .d process.errnoAddress = code.toBitVec.zeroExtend 64)
    (abi : NativeVolatile) (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (output : IdleArea watch s) :
    Stage watch s exports u (returnedError s u exports process abi) l (l.advance s exports errnoImport)
      20 [lookupCheck s process 866 abi] := by
  obtain ⟨front,w,call,k,post⟩ := invoke h a datagramErrorSite .errno rfl abi (lookupReply s u 866 process)
    (pushed_frame s 866 u.mem process)
  have actual : w.mem.readSize .d w.regs.rax = code.toBitVec.zeroExtend 64 := by
    rw [post.memory,post.value]
    exact (b.link.preserves h.stable.image h.stable.saved
      (s.rip + 871)).2.2.trans read
  have load := post.active.retire a.outside 175 (by decide +kernel) loadErrno (by decide +kernel)
  rw [load_errno_execution w post.active.live code actual] at load
  let v := {w with rip := w.rip + 3,regs := {w.regs with r13 := code.toBitVec.zeroExtend 64}}
  have f : Pure w v 3 {w.regs with r13 := code.toBitVec.zeroExtend 64} :=
    ⟨post.active.live,rfl,rfl,rfl,rfl⟩
  have first := (call.lookup_visit h a current area).stage
  have last : Stage watch s exports w v (l.advance s exports errnoImport) (l.advance s exports errnoImport) 1 [] := by
    apply Stage.segment load first.loaded (first.loaded.same rfl) area
    intro addr allowed o m
    obtain rfl := List.mem_singleton.mp m
    change DataApart addr _
    simp [loadErrno,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    have value : w.regs.rax = process.errnoAddress := post.value
    rw [value]
    exact DataApart.load (area.data _ allowed).2.2

  have tail := idle_return_stage (f.advance post.active rfl rfl rfl) b last.loaded area output
  have all := (first.append last).append tail
  have eq : v = errorFetched (completedErrno exports process u abi) := by
    have same : w = completedErrno exports process u abi := by
      rw [call.finish, lookupReply, ← call.call.memory]
      rfl
    rw [← same,errorFetched,load_errno_execution _ post.active.live code actual]
  rw [eq] at all
  exact all

end Timer

end Discv5.ShellReceive.MacOS.X86_64
