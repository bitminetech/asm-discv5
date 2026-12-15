import Proofs.Discv5ShellReceiveMacOSArm64Measured

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Returned importPC slot stack continuation)
open Now (childState)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Clock

variable {s v : State} {base api stop a : Address}
    {b : BitVec 8} {abi : ABICompletion}
    {tr : List Discv5.ShellNow.ARM64.System.Observation}

abbrev Part := Discv5.ShellNow.ARM64.System.Segment

theorem split_at (h : Returned .macos base api stop abi s tr v) (n : Nat) :
    ∃ mid, Part .macos base api stop abi s (tr.take n) mid ∧
      Returned .macos base api stop abi mid (tr.drop n) v := by
  induction h generalizing n with
  | done ret =>
    rw [List.take_nil,List.drop_nil]
    exact ⟨_,.empty _,.done ret⟩
  | instruction live away ordinary inside fetched tail ih =>
    cases n with
    | zero => exact ⟨_,.empty _,.instruction live away ordinary inside fetched tail⟩
    | succ n =>
      obtain ⟨v,front,rest⟩ := ih n
      exact ⟨v,.instruction live away ordinary inside fetched front,rest⟩
  | boundary live away site args link tail ih =>
    cases n with
    | zero => exact ⟨_,.empty _,.boundary live away site args link tail⟩
    | succ n =>
      obtain ⟨v,front,rest⟩ := ih n
      exact ⟨v,.boundary live away site args link front,rest⟩

structure Elsewhere (child : State) (a : Address) : Prop where
  code : Apart a child.pc 60
  stub : Apart a (importPC .macos child.pc) 12
  pointer : Apart a (slot .macos child.pc) 8
  scratch : Apart a (stack child) 64

variable {exports : String → Address} {process : ProcessView}

theorem links (e : WaitLoans s api exports process) :
    (childState s).pc = LocalCall.target s.pc .now ∧
      continuation (childState s) = LocalCall.link s.pc .now := by
  obtain ⟨_,_,_,pc,live,mapped⟩ :=
    save_segment e.ordinary.idle.image e.save (Discv5.Bucket.ARM64.sp_aligned e.clock.aligned)
      e.frame e.live e.ordinary.idle.outside
  obtain ⟨_,childPC,childLink,_⟩ := local_call .now s.pc (s.readReg64 .lr) (entryState s)
    pc live (pc ▸ e.ordinary.idle.outside LocalCall.now.slot) mapped
  exact ⟨childPC,childLink⟩

abbrev Portion (s : State) (api : Address) (abi : ABICompletion) :=
  Part .macos (LocalCall.target s.pc .now) api (LocalCall.link s.pc .now) abi

abbrev Complete (s : State) (api : Address) (abi : ABICompletion) :=
  Returned .macos (LocalCall.target s.pc .now) api (LocalCall.link s.pc .now) abi

theorem shift (e : WaitLoans s api exports process) (safe : Elsewhere (childState s) a)
    (h : Portion s api abi (childState s) tr v) (b : BitVec 8) :
    Portion s api abi (patch (childState s) a b) tr (patch v a b) := by
  have entry := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
  obtain ⟨pc,link⟩ := links e
  unfold Portion at h ⊢
  rw [← pc,← link] at h ⊢
  exact prefix_patch entry h safe.code safe.stub safe.pointer safe.scratch b

theorem shift_full (e : WaitLoans s api exports process) (safe : Elsewhere (childState s) a)
    (h : Complete s api abi (childState s) tr v) (b : BitVec 8) :
    Complete s api abi (patch (childState s) a b) tr (patch v a b) := by
  obtain ⟨mid,front,last⟩ := split_at h tr.length
  rw [List.take_length] at front
  rw [List.drop_length] at last
  cases last with
  | done ret => exact (shift e safe front b).finish ret

end Clock

end Discv5.ShellReceive.MacOS.ARM64
