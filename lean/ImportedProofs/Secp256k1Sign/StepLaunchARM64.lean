import ImportedProofs.Secp256k1Sign.StepInvokeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

variable {c : Command}

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem launch (pc : s.pc = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    Run l base s (decodedEvents [branch l (commandEdge c)] s) (invoke l base c s) := by
  have ran := branch_run l (commandEdge c) base s pc code live
  rw [call_effect l (commandEdge c) base s pc] at ran
  exact ran

end Discv5.Step.ARM64
