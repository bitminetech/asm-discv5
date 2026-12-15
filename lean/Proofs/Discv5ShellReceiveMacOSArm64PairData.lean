import Proofs.Discv5ShellReceiveMacOSArm64RegistrationStage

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

def SocketArea (watch : Address → Prop) (c : Context) (s : State) :=
  ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → Apart a (s.readReg64 (.gpr 19)) 8

theorem poll_data {a : Address} (s : State) (frame : Apart a s.sp 272)
    (fd : Apart a (s.readReg64 (.gpr 19)) 8) (i : Fin 8) :
    DataApart a (observe (pollIns i) (pollArgs s i.val)) := by
  rcases i with ⟨n,hn⟩
  rcases datagramCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h : Apart a (s.readReg64 (.gpr 19)+0#64) 8 := by rw [BitVec.add_zero]; exact fd
    exact DataApart.load h
  · exact DataApart.store (frame.subspan 200 4 (by decide))
  · exact DataApart.quiet
  · exact DataApart.store (frame.subspan 204 4 (by decide))
  · exact DataApart.store (frame.subspan 212 4 (by decide))
  all_goals exact DataApart.quiet

theorem pair_setup_stage (a : Area c) (x : WritePoint c s 82)
    (read : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s) :
    Stage watch c s (pollArgs s 8) l l 8 [] := by
  obtain ⟨block,_⟩ := poll_block a x read
  have delta : Changes (localWrite c) s.mem (pollArgs s 8).mem := by
    have frame : Changes.Allows (localWrite c) s.sp 272 := by
      rw [x.active.stack];exact local_stack c
    have first := (Changes.refl _ s.mem).word ((pollSocket s).truncate 32) (frame.part 200 4 (by decide))
    exact (first.word 1 (frame.part 204 4 (by decide))).word 1 (frame.part 212 4 (by decide))
  refine Stage.block block x.active.loans.idle.outside area current (current.frame area delta) ?_
  intro addr m
  exact poll_data s (by rw [x.active.stack];exact (area.data _ m).1) (socket addr m)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
