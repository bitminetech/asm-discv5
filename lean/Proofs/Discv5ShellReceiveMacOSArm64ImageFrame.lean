import Proofs.Discv5ShellReceiveMacOSArm64Segment
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_outside)
open Discv5.Bucket.ARM64 (write64_bytes read32_agrees)

theorem loaded_write_bytes {words : List (BitVec 32)} {base dst : Address} {m : Memory}
    (image : Loaded words base m) (bytes : List (BitVec 8))
    (apart : ∀ a, Within base (4 * words.length) a → ¬ Within dst bytes.length a) :
    Loaded words base (m.writeBytes dst bytes) := by
  intro slot
  obtain ⟨aligned, exec, encoded⟩ := image slot
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec at *
    rw [writeBytes_allPerm]
    exact exec
  · refine (read32_agrees fun j hj => ?_).trans encoded
    apply writeBytes_outside
    apply apart
    refine ⟨4 * slot.val + j, by have := slot.isLt; omega, ?_⟩
    simp [sitePC, BitVec.ofNat_add, BitVec.add_assoc]

theorem loaded_write_word {words : List (BitVec 32)} {base dst : Address} {m : Memory}
    (image : Loaded words base m) (word : Address)
    (apart : ∀ a, Within base (4 * words.length) a → ¬ Within dst 8 a) :
    Loaded words base (m.write64 dst word) := by
  rw [write64_bytes]
  apply loaded_write_bytes image
  exact apart

end Discv5.ShellReceive.MacOS.ARM64
