import ImportedProofs.Secp256k1Sign.StepQueueCursorARM64
import ImportedProofs.Secp256k1Sign.StepInitialized

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.ARM64
open AES128GHASH.RV64 (octets)

theorem Reseeding.Return.publish {sha word tr u}
    (r : Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word
      (seedEntry l base t) u i tr)
    (h : BeforeReseed base s t (now s))
    (time : now s = (Discv5.Step.start i es).now)
    (clock : ClockWords (t.mem) (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (now s))
    (apart : ∀ p, ClockBytes (s.readReg64 .x19) (s.readReg64 (.gpr 22)) p →
      ¬(stackRegion (seedEntry l base t)).Contains p ∧ ¬(keyRegion (seedEntry l base t)).Contains p) :
    ClockWords (u.mem) (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (Discv5.Step.start i es).now ∧
    octets (u.mem) (s.readReg64 .x19+112) 32 = (Discv5.Step.start i es).key.toList := by
  rw [time] at clock
  refine ⟨clock.keep ?_,?_⟩
  · intro p hp
    have sep := apart p hp
    exact read8_of_cell p (r.frame p sep.1 sep.2)
  · rw [← h.state]
    exact r.digest

end Discv5.Step.ARM64
