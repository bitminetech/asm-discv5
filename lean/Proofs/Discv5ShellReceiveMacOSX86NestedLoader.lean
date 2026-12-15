import Proofs.Discv5ShellReceiveMacOSX86Trim
import Proofs.Discv5ShellReceiveMacOSX86LoadedAt
import Proofs.Discv5ShellReceiveMacOSX86FreeFrame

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


open Binding (Clear Footprint Table)

def NestedArea (s : Cpu) :=
  ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
    Footprint s.rip j pending (Clear (sp s-8-16))

noncomputable def Loader.trimmed (l : Loader) (s : Cpu) : Loader :=
  ⟨l.binder,Binding.trim (sp s-8) l.writes,l.flags⟩

noncomputable def Loader.nested (l : Loader) (s : Cpu) (exports : String → Val) (i : Image UInt8) : Loader :=
  ⟨l.binder,Binding.trim (sp s-8) l.writes ++ Binding.bindingWrites s.rip
    (sp s-8-16) (exports i.symbol) i (l.flags i.pointerSlot),clearSlot l.flags i.pointerSlot⟩

theorem LoadedAt.trimmed (h : LoadedAt s u exports l) (a : LoadArea watch s p) :
    LoadedAt s u exports (l.trimmed s) :=
  ⟨h.table.move (fun j m => a.stack j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot))
      (fun _ free => Binding.trim_eq _ _ _ free),
    fun w m => h.support w (Binding.trim_mem m).1⟩

theorem LoadedAt.nested (h : LoadedAt s u exports l) (a : LoadArea watch s p) (room : NestedArea s)
    {i : Image UInt8} (member : i ∈ intelImages) :
    LoadedAt s u exports (l.nested s exports i) :=
  ⟨(h.trimmed a).table.step (Binding.table_space _ _ room) member,
    h.support.nested member _ _ (fun lazy => ((h.table i member).mapping lazy).lazySlot)⟩

theorem LoadedAt.spilled (h : LoadedAt s u exports l) (a : LoadArea watch s p)
    (chg : Cleanup.Changes p (sp s-8) u.mem v.mem) : LoadedAt s v exports l := by
  apply h.frame a
  intro z outside
  apply chg
  refine ⟨?_,?_,outside.tls⟩
  · rw [BitVec.sub_sub]
    exact outside.spill
  rw [BitVec.sub_sub,BitVec.sub_sub]
  exact outside.helper

end Timer

end Discv5.ShellReceive.MacOS.X86_64
