import Proofs.Discv5ShellReceiveMacOSX86NoSetPhysical
import Proofs.Discv5ShellReceiveMacOSX86SetRun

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

def setOutside (s : Cpu) (process : ProcessView) (p x y a : Val) :=
  Outside s process a ∧ ApartBytes p a (bitmapBytes x y)

structure BitmapArea (watch : Val → Prop) (s : Cpu) (process : ProcessView) (p x y : Val) : Prop where
  data : ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → ApartBytes p a (bitmapBytes x y)
  keep : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint s.rip j pending (setOutside s process p x y)

theorem LoadedAt.bitmap (h : LoadedAt s u exports l) (heap : BitmapArea watch s process p x y)
    (mem : ∀ a, setOutside s process p x y a → v.mem.read a = u.mem.read a) :
    LoadedAt s v exports l := by
  refine ⟨h.table.frame ?_ mem,h.support⟩
  exact fun j m => heap.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)

def setAllocationChecks (s : Cpu) (process : ProcessView) (old : CancelState) (abi : SetABI)
    (p x y : Val) :=
  allocationChecks s process old abi x y
    (fun dest reply => Binding.SameReply reply
      (allocateSetReturn process dest.mem (some p) (bitmapBytes x y) 0))

theorem overlay_copy {edits : ByteEdits} {m n : Mem}
    (h : Binding.SameBytes (Binding.overlay edits m) n) (ptr : Val) (bytes : Nat → BitVec 8)
    (count : Nat) (apart : ∀ w ∈ edits, ApartBytes ptr w.1 count) :
    Binding.SameBytes (Binding.overlay edits (copyOut ptr bytes count m)) (copyOut ptr bytes count n) := by
  induction count with
  | zero => exact h
  | succ k ih =>
    exact overlay_byte (ih (fun w hw i hi => apart w hw i (by omega))) _ _
      (fun w hw => apart w hw k (by omega))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
