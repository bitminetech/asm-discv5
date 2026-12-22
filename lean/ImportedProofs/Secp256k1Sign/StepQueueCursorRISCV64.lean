import ImportedProofs.Secp256k1Sign.StepSeedFrameRISCV64
import ImportedProofs.Secp256k1Sign.StepQueueFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}


theorem Queued.dispatch (q : Queued base s t)
    (src : Restart (s.mem) (s.reg 19) (s.reg 23) i es)
    (apart : ∀ p, Within (firstEvent (s.mem) (s.reg 19)) i.count p → ¬Within (s.reg 21+8) 16 p) :
    Cursor t.mem.read8 (t.reg 22) (t.reg 23) i.events 0 i.count es := by
  rw [q.cursor,q.args 23 (by decide) (by decide),q.memory]
  exact src.queued apart

end Discv5.Step.RISCV64
