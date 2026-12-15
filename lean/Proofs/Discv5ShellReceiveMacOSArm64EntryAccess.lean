import Proofs.Discv5ShellReceiveMacOSArm64BlockAccess
import Proofs.Discv5ShellReceiveMacOSArm64WholePrefix

namespace Discv5.ShellReceive.MacOS.ARM64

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
open Discv5.Bucket.ARM64 (savePair)
open Now (childState)

theorem Segment.fetch_sites {base stop : Address} {s t : State} {xs : List Observation}
    (h : Segment base stop s xs t) : ∀ o ∈ xs, ∃ i : Slot, o.pc = sitePC base i.val := by
  induction h with
  | done => simp
  | step i _ _ pc _ _ _ ih =>
    intro o mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨i, (observe_pc _ _).trans pc⟩
    · exact ih o tail

def EntryAccess (s : State) (o : Observation) : Prop :=
  o.read = none ∧ (o.write = none ∨
    ∃ i : Fin 4, o.write = some (savedBase s + BitVec.ofNat 64 (16*i.val), 16))

theorem save_access (s : State) (i : Fin 8) :
    EntryAccess s (observe (saveInstruction i) (saveState s i.val)) := by
  rcases i with ⟨n,h⟩
  rcases saveCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, .inr ⟨0, ?_⟩⟩
    change some (s.sp + (-272#64), 16) = some (s.sp - 272#64 + 0#64, 16)
    rw [BitVec.add_zero, BitVec.sub_eq_add_neg]
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr ⟨1, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨2, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨3, rfl⟩⟩
  all_goals exact ⟨rfl, .inl rfl⟩

namespace Timer
variable {s t : State} {api : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}

theorem Execution.entry_access (r : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) : ∀ o ∈ tr.start.entry, EntryAccess s o := by
  obtain ⟨_,front,_⟩ := r
  have image := e.ordinary.idle.image
  have space := e.save
  have aligned := Discv5.Bucket.ARM64.sp_aligned e.clock.aligned
  have frame := e.frame
  have live := e.live
  have outside := e.ordinary.idle.outside
  have images := save_images image space
  have block : Block s.pc 0 8 (saveState s) saveInstruction := by
    refine ⟨by rw [Linked.length]; decide, ?_, live, ?_, ?_,
      entry_execution_from_grant s.pc s aligned frame, ?_⟩
    · simp [sitePC, saveState]
    · exact fun i => images ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    · decide +kernel
    · rintro ⟨n,h⟩
      change (saveState s (n+1)).pc = (saveState s n).pc + 4 ∧
        (saveState s (n+1)).status = (saveState s n).status
      rcases saveCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [saveState, entryState, enterStack, enterFrame, save19, save21, save23,
          State.advancePC, State.writeReg64, State.setMem, savePair] <;> constructor <;> first | rfl | trivial
  obtain ⟨xs,_,run,pc,active,ok⟩ := block.accesses outside (EntryAccess s) (save_access s) 8 (by decide)
  have pre : Segment s.pc (s.readReg64 .lr) s xs (entryState s) := run
  have call := (local_call .now s.pc (s.readReg64 .lr) (entryState s)
    pc active (pc ▸ outside LocalCall.now.slot) (images ⟨8,by decide⟩)).1
  have last := clock_external e
  rw [(LinkedRun.unique front.block (pre.append call).block last last).1]
  intro o mem
  rcases List.mem_append.mp mem with m | m
  · exact ok o m
  · rw [List.mem_singleton] at m
    rw [m]
    exact ⟨rfl, .inl rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
