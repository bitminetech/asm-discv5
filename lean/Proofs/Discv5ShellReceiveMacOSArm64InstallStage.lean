import Proofs.Discv5ShellReceiveMacOSArm64InstallData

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

theorem Stage.block {start count : Nat} {states : Nat → State} {ins : Fin count → Instr}
    (block : Block c.base start count states ins) (outside : ∀ i : Slot, sitePC c.base i.val ≠ c.stop)
    (area : LoadArea watch c) (current : LoadedAt c (states 0) l) (finish : LoadedAt c (states count) l)
    (away : ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → ∀ i : Fin count,
      DataApart a (observe (ins i) (states i.val))) :
    Stage watch c (states 0) (states count) l l count [] := by
  obtain ⟨xs,len,run,_,_,ok⟩ := block.accesses outside
    (fun o => ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → DataApart a o)
    (fun i a m => away a m i) count (Nat.le_refl _)
  have result := Stage.segment run current finish area (fun a m o ho => ok o ho a m)
  rwa [len] at result

open Discv5.ShellSockaddr.ARM64 (Within)

def handlerWrite (c : Context) (a : Address) :=
  Within c.sp 272 a ∨ Within (c.process.thread+8) 8 a

structure HandlerArea (watch : Address → Prop) (c : Context) : Prop where
  keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ handlerWrite c a)
  head : ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → Apart a (c.process.thread+8) 8

theorem LoadedAt.handler (h : LoadedAt c s l) (ha : HandlerArea watch c)
    (mem : Changes (handlerWrite c) s.mem t.mem) : LoadedAt c t l := by
  refine ⟨h.table.frame ?_ mem,h.support⟩
  exact fun j m => ha.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)

theorem link_delta (c : Context) (m : Memory) :
    Changes (handlerWrite c) m (linkedMemory c m) := by
  have stack : Changes.Allows (handlerWrite c) c.sp 272 := fun i hi => .inl ⟨i,hi,rfl⟩
  have h := quad (Changes.refl (handlerWrite c) m) c.process.thread (stack.part 256 8 (by decide))
  have b := quad h 0 (stack.part 264 8 (by decide))
  have cb := quad b (LocalCall.target c.base .cleanup) (stack.part 232 8 (by decide))
  have arg := quad cb (atOffset c.sp 208) (stack.part 240 8 (by decide))
  have prior := quad arg (m.read64 (c.process.thread+8)) (stack.part 248 8 (by decide))
  exact quad prior (atOffset c.sp 232) (p := c.process.thread+8) (fun i hi => .inr ⟨i,hi,rfl⟩)

theorem install_stage (h : Active c s) (a : Area c) (pc : s.pc = sitePC c.base 48)
    (pthread : Thread c s) (thread : s.readReg64 .x0 = c.process.thread)
    {old : CancelState} (saved : SavedMode c s old) (writable : s.mem.canWrite c.sp 272 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) (ha : HandlerArea watch c) :
    Stage watch c s (installComplete s) l l 11 [] := by
  have space := install_space h a pthread writable saved.grant
  have endState : LoadedAt c (installComplete s) l := by
    apply current.handler ha
    rw [install_memory h pc pthread thread];exact link_delta c s.mem
  refine Stage.block (install_block h space pc) h.loans.idle.outside area current endState ?_
  intro addr m
  apply install_data
  · rw [h.stack];exact (area.data _ m).1
  · rw [thread];exact ha.head _ m

end Timer

end Discv5.ShellReceive.MacOS.ARM64
