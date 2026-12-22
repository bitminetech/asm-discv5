import ImportedProofs.Secp256k1Sign.StepSeedFrameARM64
import ImportedProofs.Secp256k1Sign.StepQueueFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}


theorem Queued.dispatch (q : Queued base s t)
    (src : Restart (s.mem) (s.readReg64 .x21) (limit s) i es)
    (apart : ∀ p, Within (firstEvent (s.mem) (s.readReg64 .x21)) i.count p → ¬Within (s.readReg64 (.gpr 23)+8) 16 p) :
    Cursor t.mem.read8 (position t) (limit t) i.events 0 i.count es := by
  rw [position,limit,q.cursor,q.args 25 (by decide) (by decide),q.memory]
  exact src.queued apart

end Discv5.Step.ARM64
