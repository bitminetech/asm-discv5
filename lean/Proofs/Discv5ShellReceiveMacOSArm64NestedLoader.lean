import Proofs.Discv5ShellReceiveMacOSArm64Trim
import Proofs.Discv5ShellReceiveMacOSArm64LoadedAt
import Proofs.Discv5ShellReceiveMacOSArm64FreeFrame

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Binding (Clear Footprint Table)
open Discv5.Zero.ARM64 (Within)

def NestedArea (c : Context) :=
  ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Footprint (c.base-Linked.base) j pending (Clear (c.sp-16))

noncomputable def Loader.trimmed (l : Loader) (c : Context) : Loader :=
  ⟨l.binder,Binding.trim c.sp l.writes,l.flags⟩

noncomputable def Loader.nested (l : Loader) (c : Context) (i : Image (BitVec 32)) : Loader :=
  ⟨l.binder,Binding.trim c.sp l.writes ++ Binding.bindingWrites (c.base-Linked.base)
    (c.sp-16) (c.exports i.symbol) i (l.flags i.pointerSlot),clearSlot l.flags i.pointerSlot⟩

theorem LoadedAt.trimmed (h : LoadedAt c s l) (a : LoadArea watch c) :
    LoadedAt c s (l.trimmed c) := by
  refine ⟨h.table.move (keep := Clear c.sp)
    (fun j m => a.stack j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)) ?_ ?_,
    fun w m => h.support w (Binding.trim_mem m).1⟩
  · intro z free
    rw [Binding.edited_memory,Binding.edited_memory]
    exact Binding.trim_eq _ _ _ free
  intro test p n
  rw [changed_perm,changed_perm]

theorem LoadedAt.nested (h : LoadedAt c s l) (a : LoadArea watch c) (room : NestedArea c)
    {i : Image (BitVec 32)} (member : i ∈ armImages) :
    LoadedAt c s (l.nested c i) :=
  ⟨(h.trimmed a).table.step (Binding.table_space _ _ room) member,
    h.support.nested member _ _ (fun lazy => ((h.table i member).mapping lazy).lazySlot)⟩

theorem LoadedAt.spilled (h : LoadedAt c s l) (a : LoadArea watch c)
    (chg : Changes (Within (c.sp-16) 16) s.mem t.mem) : LoadedAt c t l := by
  refine ⟨h.table.move (keep := Clear c.sp)
    (fun j m => a.stack j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)) ?_ ?_,h.support⟩
  · intro z free
    apply changed_cell
    apply chg.cells
    rintro ⟨j,hj,rfl⟩
    by_cases small : j < 8
    · exact free.2 ⟨j,small,rfl⟩
    apply free.1
    refine ⟨j-8,by omega,?_⟩
    rw [BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add,
      Nat.add_sub_of_le (by omega : 8 ≤ j)]
  intro test p n
  rw [changed_perm,changed_perm,chg.perms]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
