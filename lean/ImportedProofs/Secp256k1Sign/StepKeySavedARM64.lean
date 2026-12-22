import ImportedProofs.Secp256k1Sign.StepKeyRunARM64
import ImportedProofs.Secp256k1Sign.StepScanFrameARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

variable {P : Word → Prop} {l : LinkLayout} {base : Word} {s u : State} {n : Nat}

theorem KeyRun.saved {trace : List OwnedKey.ARM64.Access}
    (h : KeyRun l base s u n trace)
    (sep : ∀ a, P a → ¬(OwnedKey.ARM64.stack (keyEntry l base s)).Contains a) :
    ScanFrame P s u := by
  have equal := _root_.ARM64.discv5_owned_key.equal
  obtain ⟨_,sp,regs⟩ := equal.abi _ _ _ h.entry h.done
  have outside := (equal.memorySafety _ _ _ h.entry h.done).2
  refine ⟨sp,regs 19 (by decide) (by decide),regs 20 (by decide) (by decide),
    regs 21 (by decide) (by decide),regs 22 (by decide) (by decide),
    regs 23 (by decide) (by decide),regs 25 (by decide) (by decide),
    h.done.2.2.trans h.entry.running.symm,fun a ha => ?_⟩
  exact outside _ (sep a ha)

theorem KeyRun.resumed {trace : List OwnedKey.ARM64.Access}
    (h : KeyRun l base s u n trace)
    (sep : ∀ a, P a → ¬(OwnedKey.ARM64.stack (keyEntry l base s)).Contains a) :
    ScanFrame P s (keyResume u) := by
  have f := (key_path u base h.done.2.1).2.2
  exact (h.saved sep).trans (f.scan_frame P)

end Discv5.Step.ARM64
