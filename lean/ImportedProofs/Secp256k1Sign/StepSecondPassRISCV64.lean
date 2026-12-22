import ImportedProofs.Secp256k1Sign.StepClockEnterRISCV64
import ImportedProofs.Secp256k1Sign.StepRestart

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}


theorem StreamStart.restart (h : StreamStart i.events s i.count) (ready : i.check = .ready es)
    (r : Range s t) : Restart t.mem (t.reg 19) (t.reg 23) i es := by
  have event : t.reg 19 = s.reg 19 := r.args 19 (by decide) (by decide)
  rw [r.stop,r.memory,event]
  exact Restart.begin ready (by rw [BitVec.toNat_add,h.length,Nat.mod_eq_of_lt h.ordered];rfl) h.aligned h.contents

theorem ScanFrame.restart (f : ScanFrame P s t)
    (src : Restart (s.mem) (s.reg 19) (s.reg 23) i es)
    (keep : ∀ p, StreamBytes (s.mem) (s.reg 19) i.count p → P p) :
    Restart (t.mem) (t.reg 19) (t.reg 23) i es := by
  rw [f.stop,f.events]
  exact (src.keep (n := t.mem) (fun p hp => f.memory _ (keep p hp))).1

end Discv5.Step.RISCV64
