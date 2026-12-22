import ImportedProofs.Secp256k1Sign.StepOwnedARM64
import ImportedProofs.Secp256k1Sign.StepRetainARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open RecordBuild.Change (window)
open OwnedKey.ARM64 (Entry Completed Access stack)

theorem key_frame (l : LinkLayout) (base : Word) (s u : State) (n : Nat)
    (entry : Entry (keyEntry l base s)) {trace : List Access}
    (done : Completed (keyEntry l base s) u trace)
    (region : ∀ i < n, ¬(stack (keyEntry l base s)).Contains (position s + BitVec.ofNat 64 i)) :
    Retained s u n := by
  have equal := _root_.ARM64.discv5_owned_key.equal
  have regs := (equal.abi _ _ _ entry done).2.2
  have outside := (equal.memorySafety _ _ _ entry done).2
  refine ⟨regs 24 (by decide) (by decide),regs 25 (by decide) (by decide),
    regs 26 (by decide) (by decide),fun i hi => ?_⟩
  unfold window Memory.read8
  rw [outside _ (region i hi)]
  rfl

end Discv5.Step.ARM64
