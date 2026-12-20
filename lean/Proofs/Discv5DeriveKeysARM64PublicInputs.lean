import Proofs.Discv5DeriveKeysDisclosure
import Proofs.Discv5DeriveKeysARM64Frame

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure Public (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  pointers : buffers s = buffers t
  disclosure : Disclosure (inputs s) (inputs t)

variable {t : State}

theorem Public.frame (p : Public s t) : frameSP s = frameSP t := by
  unfold frameSP
  rw [p.stack]

theorem Public.workspace (p : Public s t) :
    Discv5.DeriveKeys.ARM64.workspace s = Discv5.DeriveKeys.ARM64.workspace t := by
  unfold Discv5.DeriveKeys.ARM64.workspace
  rw [p.frame]


end Discv5.DeriveKeys.ARM64
