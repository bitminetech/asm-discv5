import Proofs.Discv5DeriveKeysDisclosure
import Proofs.Discv5DeriveKeysRISCV64Frame

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure Public (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  link : s.reg 1 = t.reg 1
  pointers : buffers s = buffers t
  disclosure : Disclosure (inputs s) (inputs t)

variable {t : CPU}

theorem Public.frame (p : Public s t) : frameSP s = frameSP t := by
  unfold frameSP
  rw [p.stack]

theorem Public.workspace (p : Public s t) :
    Discv5.DeriveKeys.RISCV64.workspace s = Discv5.DeriveKeys.RISCV64.workspace t := by
  unfold Discv5.DeriveKeys.RISCV64.workspace
  rw [p.frame]


end Discv5.DeriveKeys.RISCV64
