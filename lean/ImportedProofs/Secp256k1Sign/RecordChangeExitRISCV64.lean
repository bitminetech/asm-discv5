import ImportedProofs.Secp256k1Sign.RecordChangeTrailRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild.Change

variable {s t v : CPU} {live : Addr → Prop}


open Discv5.RecordBuild (Input)


structure StackLoan (layout : TranslatedMemory) (p : Placement) (s : CPU) (m : RegisterMachine) (live : Addr → Prop) : Prop where
  save : SaveGrant layout p s m
  span : covers live (frameSP s) 104
  apart : ∀ q, live q → ∀ j < 1544, p.physical q ≠ p.physical (tmpPtr s + BitVec.ofNat 64 j)
  off : ∀ q, live q → ∀ j < 1544, p.physical q ≠ p.physical (rootPtr s + 496 + BitVec.ofNat 64 j)
  visible : ∀ q, live q → layout.observed q
  even : s.reg 1 &&& ~~~(1#64) = s.reg 1

def returnedState (v : CPU) := exitState v

structure SafeExit (s v : CPU) : Prop where
  last : Positioned (addresses s) v .exit
  abi : WrapperReturnABI s (returnedState v)
  memory : (returnedState v).mem = v.mem

variable {layout : TranslatedMemory} {p : Placement} {m n : RegisterMachine}

theorem Closing.returned {tr} (h : Closing s v)
    (loan : StackLoan layout p s m live)
    (save : Saved p s m n tr)
    (mapped : VirtualState layout n t)
    (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (kept : Retained live t.mem.read8 v.mem.read8) :
    SafeExit s v := by
  have stack := save.frame loan.save mapped loan.visible gp tp loan.span loan.apart kept
  obtain ⟨last,abi,mem⟩ := h.finish stack loan.even
  exact ⟨last,abi,mem⟩

end Discv5.RecordChange.RISCV64
