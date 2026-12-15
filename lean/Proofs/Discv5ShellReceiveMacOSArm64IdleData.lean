import Proofs.Discv5ShellReceiveMacOSArm64ReleaseStage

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


open Discv5.ShellSockaddr.ARM64 (Within)

structure IdleArea (watch : Address → Prop) (c : Context) : Prop where
  keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ Within c.event 24 a)
  output : ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → Apart a c.event 24

theorem return_data {a : Address} (frame : Apart a s.sp 272)
    (o : Observation) (m : o ∈ returnAccess s) : DataApart a o := by
  simp only [returnAccess,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact DataApart.quiet
  · exact DataApart.load (frame.subspan 48 16 (by decide))
  · exact DataApart.load (frame.subspan 32 16 (by decide))
  · exact DataApart.load (frame.subspan 16 16 (by decide))
  · have span := frame.subspan 0 16 (by decide)
    rw [BitVec.add_zero] at span
    exact DataApart.load span
  · exact DataApart.quiet

theorem idle_data {a : Address} (output : Apart a (s.readReg64 (.gpr 21)) 24)
    (o : Observation) (m : o ∈ idleAccess s) : DataApart a o := by
  simp only [idleAccess,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact DataApart.quiet
  · exact DataApart.store (output.subspan 0 8 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (output.subspan 8 8 (by decide))
  · exact DataApart.store (output.subspan 16 8 (by decide))

theorem LoadedAt.idle {code : Address} (h : LoadedAt c s l) (a : IdleArea watch c)
    (mem : t.mem = idleBytes s.mem c.event code) : LoadedAt c t l := by
  refine ⟨h.table.frame (fun j m => a.keep j m _ (fun b => ((h.table j m).mapping b).lazySlot)) ?_,h.support⟩
  rw [mem]
  have safe : Changes.Allows (Within c.event 24) c.event 24 := fun j hj => ⟨j,hj,rfl⟩
  have first := quad (Changes.refl _ s.mem) 24 (p := c.event)
    (show Changes.Allows (Within c.event 24) c.event 8 from fun j hj => safe j (by omega))
  have second := quad first 8 (safe.part 8 8 (by decide))
  exact quad second code (safe.part 16 8 (by decide))

theorem idle_return_stage (h : Active c s) (pc : s.pc = sitePC c.base 212)
    (current : LoadedAt c s l) (area : LoadArea watch c) (output : IdleArea watch c) :
    Stage watch c s (returnState (idleWritten s)) l l 11 [] := by
  have loans : IdleLoans c.base c.stop s.mem s.sp (s.readReg64 (.gpr 21)) := by
    rw [h.stack,h.event]; exact h.loans.idle
  obtain ⟨path,mem,_⟩ := idle_return_exact (s := s) loans.image h.live pc
    (fun i => loans.outside (idleSlot i)) (fun i => loans.outside (returnSlot i))
    loans.separate loans.writable h.aligned loans.saved
  rw [h.event] at mem
  apply Stage.segment path current (current.idle output (code := s.readReg64 (.gpr 9)) mem) area
  intro addr m o ho
  rcases List.mem_append.mp ho with left|right
  · exact idle_data (by rw [h.event];exact output.output addr m) o left
  · have frame : Apart addr s.sp 272 := by rw [h.stack];exact (area.data _ m).1
    exact return_data (s := idleWritten s) frame o right

end Timer

end Discv5.ShellReceive.MacOS.ARM64
