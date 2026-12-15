import Proofs.Discv5ShellReceiveMacOSArm64ClockSpills
import Proofs.Discv5ShellNowARM64SystemRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Now
open Discv5.ShellNow.ARM64.System (Entry Returned execute continuation)
open Discv5.Bucket.ARM64 (savedBytes saved_length write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_outside)

def afterSaves (s : State) : Memory :=
  (s.mem.writeBytes (savedBase s) (savedBytes s 4)).writeBytes
    (stackBase s) (savedBytes (childState s) 4)

private theorem clock_store (api : Address) (c : ABICompletion) (v : State) :
    (Discv5.ShellNow.ARM64.System.epilogueState .macos api c v).mem =
      v.mem.writeBytes (Discv5.ShellNow.ARM64.System.stack v) (savedBytes v 4) := by
  rfl

theorem returned_memory {s t : State} {api : Address} {c : ABICompletion} {events}
    (entry : Entry .macos api (childState s))
    (body : Returned .macos (LocalCall.now.target s.pc) api (LocalCall.now.link s.pc)
      c (childState s) events t) : t.mem = afterSaves s := by
  have called : (childState s).pc = LocalCall.now.target s.pc := by
    change (s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) +
      LocalCall.now.displacement = _
    simp [LocalCall.target, LocalCall.displacement, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.sub_eq_add_neg]
  have link : continuation (childState s) = LocalCall.now.link s.pc := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 =
      s.pc + 32#64 + 4#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have canonical := execute c entry
  rw [called,link] at canonical
  rw [(body.unique canonical).1, clock_store, child_memory]
  have stackEq : Discv5.ShellNow.ARM64.System.stack (childState s) = stackBase s := rfl
  rw [stackEq]
  rfl

theorem saved_loans {s : State} {stop : Address} {exports : String → Address}
    {process : ProcessView}
    (loans : ErrorLoans s.pc stop exports process (savedBase s) (s.readReg64 .x2) s.mem)
    (main : WritableSpan s.pc (savedBase s) 64) (clock : WritableSpan s.pc (stackBase s) 64) :
    ErrorLoans s.pc stop exports process (savedBase s) (s.readReg64 .x2) (afterSaves s) := by
  apply ErrorLoans.bytes
  · apply loans.bytes
    rw [saved_length]; exact main
  · rw [saved_length]; exact clock

theorem saved_readable (s : State) (a : Address) (n : Nat) (h : s.mem.canRead a n = true) :
    (afterSaves s).canRead a n = true :=
  write_bytes_preserves_read _ _ _ _ _ (write_bytes_preserves_read _ _ _ _ _ h)

theorem saved_writable (s : State) (a : Address) (n : Nat) (h : s.mem.canWrite a n = true) :
    (afterSaves s).canWrite a n = true := by
  unfold afterSaves Memory.canWrite
  rw [writeBytes_allPerm,writeBytes_allPerm]
  exact h

def FixedWord (s : State) (p : Address) : Prop :=
  ∀ i < 8, Fixed s (p + BitVec.ofNat 64 i) ∧ ¬ Within (stackBase s) 64 (p + BitVec.ofNat 64 i)

theorem saved_input {s : State} {p : Address} (h : FixedWord s p) :
    (afterSaves s).read64 p = s.mem.read64 p := by
  apply same_word
  intro j hj
  unfold afterSaves
  rw [writeBytes_outside,writeBytes_outside]
  · rw [saved_length]; exact (h j hj).1
  · rw [saved_length]; exact (h j hj).2

end Now

end Discv5.ShellReceive.MacOS.ARM64
