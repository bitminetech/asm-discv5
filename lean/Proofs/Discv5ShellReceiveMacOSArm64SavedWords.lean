import Proofs.Discv5ShellReceiveMacOSArm64ClockGrant
import Proofs.Discv5BucketARM64Saved

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Now
open Discv5.Bucket.ARM64 (slot savedBytes saved_length saveOrder saved_pair append_word_pair)

private def view (s : State) := s.writeReg64 .sp (savedBase s + 96#64)
private def bytes (s : State) (n : Nat) := s.mem.writeBytes (savedBase s) (savedBytes (view s) n)

private theorem next_pair (s : State) (n : Nat) :
    bytes s (n+1) = ((bytes s n).write64 (savedBase s + BitVec.ofNat 64 (16*n))
      ((view s).readReg64 (saveOrder n).1)).write64
        (savedBase s + BitVec.ofNat 64 (16*n) + 8) ((view s).readReg64 (saveOrder n).2) := by
  have step := append_word_pair s.mem (savedBase s) (savedBytes (view s) n)
    ((view s).readReg64 (saveOrder n).1) ((view s).readReg64 (saveOrder n).2)
  dsimp only at step
  rw [saved_length] at step
  exact step.symm

private theorem save_bytes (s : State) : bytes s 4 = (childState s).mem := by
  have a : bytes s 1 = (enterFrame s).mem := by
    rw [next_pair s 0, show BitVec.ofNat 64 (16 * 0) = 0#64 by rfl, BitVec.add_zero]
    rfl
  have b : bytes s 2 = (save19 s).mem := by rw [next_pair s 1,a]; rfl
  have c : bytes s 3 = (save21 s).mem := by rw [next_pair s 2,b]; rfl
  rw [next_pair s 3,c]
  rfl

theorem child_memory (s : State) :
    (childState s).mem = s.mem.writeBytes (savedBase s) (savedBytes s 4) := (save_bytes s).symm

theorem saved_words (s : State) (k : Nat) (inside : k < 4) :
    (childState s).mem.read64 (slot (savedBase s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    (childState s).mem.read64 (slot (savedBase s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  have eq : (Discv5.Bucket.ARM64.stack (view s)).base = savedBase s := by
    change savedBase s + 96#64 - 96#64 = savedBase s
    exact BitVec.add_sub_cancel _ _
  have result := saved_pair (view s) 4 (by decide) inside
  dsimp only at result
  rw [eq] at result
  rw [← save_bytes]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact result

end Now

end Discv5.ShellReceive.MacOS.ARM64
