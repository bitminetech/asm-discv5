import ImportedProofs.Secp256k1Sign.StepClockEnterARM64
import ImportedProofs.Secp256k1Sign.StepRestart

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}


theorem StreamStart.restart (h : StreamStart i.events s i.count) (ready : i.check = .ready es)
    (r : Range s t) : Restart t.mem (t.readReg64 .x21) (limit t) i es := by
  have event : t.readReg64 .x21 = s.readReg64 .x21 := r.args 21 (by decide) (by decide)
  rw [limit,r.stop,r.memory,event]
  exact Restart.begin ready (by rw [BitVec.toNat_add,h.length,Nat.mod_eq_of_lt h.ordered];rfl) h.aligned h.contents

theorem ScanFrame.restart (f : ScanFrame P s t)
    (src : Restart (s.mem) (s.readReg64 .x21) (limit s) i es)
    (keep : ∀ p, StreamBytes (s.mem) (s.readReg64 .x21) i.count p → P p) :
    Restart (t.mem) (t.readReg64 .x21) (limit t) i es := by
  rw [f.stop,show t.readReg64 .x21 = s.readReg64 .x21 from f.events]
  exact (src.keep (n := t.mem) (fun p hp => f.memory _ (keep p hp))).1

end Discv5.Step.ARM64
