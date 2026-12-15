import Proofs.Discv5ShellReceiveMacOSX86ToSelectStage
import Proofs.Discv5ShellReceiveMacOSX86SelectReply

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

variable {origin due : Nat} {result : SelectCompletion due origin} {writes : ByteEdits}

theorem ReadySet.edited {m n : Mem} (ready : ReadySet s process old q p x m)
    (area : LoadArea watch s process) (ha : HandlerArea watch s process) (heap : BitmapArea watch s process p x q.fd.toBitVec)
    (supported : Binding.Supported s.rip (sp s-8) writes)
    (same : Binding.SameBytes (Binding.overlay writes m) n) :
    ReadySet s process old q p x n := by
  refine ⟨ready.queue.edited area ha supported same,?_,?_⟩
  · exact (same_readN same _ 4).trans ((Binding.overlay_away _ _ _ 4
      (fun w hw => part_frame (area.data _ (.inl (supported w hw))).2.1 152 4 (by decide))).trans ready.socket)
  · intro i hi
    rw [← same]
    refine ByteEdits.preserve (P := fun v : Mem => v.read (p+BitVec.ofNat 64 i) =
      selectByte x.toNat q.fd.toNat true true i) (ready.data i hi) ?_
    intro t prev w hw
    exact (Discv5.ShellSend.X86_64.Linux.patch_outside _ _ _ _
      (heap.data _ (.inl (supported w hw)) i hi).symm).trans prev

theorem select_overlay {m n : Mem} (area : LoadArea watch s process) (heap : BitmapArea watch s process p x y)
    (supported : Binding.Supported s.rip (sp s-8) writes)
    (same : Binding.SameBytes (Binding.overlay writes m) n) (r : SelectCompletion due origin) :
    Binding.SameBytes (Binding.overlay writes (selectedMem process m p x y r))
      (selectedMem process n p x y r) := by
  cases r with
  | error err _ => exact overlay_field same (fun w h => (area.data _ (.inl (supported w h))).2.2) _
  | socket | queue => exact overlay_copy same p _ _ (fun w h => heap.data _ (.inl (supported w h)))
  | pending | canceled | allocationError => exact same

theorem select_delta (s : Cpu) (process : ProcessView) (m : Mem) (p x y : Val)
    (r : SelectCompletion due origin) (a : Val) (h : setOutside s process p x y a) :
    (selectedMem process (pushed s 547 m) p x y r).read a = m.read a := by
  have frame := pushed_frame s 547 m process
  cases r with
  | error err _ => exact frame.errno err a h.1
  | socket | queue => exact (copy_outside _ _ _ _ a h.2).trans (frame a h.1)
  | pending | canceled | allocationError => exact frame a h.1

end Timer

end Discv5.ShellReceive.MacOS.X86_64
