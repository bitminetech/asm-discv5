import ImportedProofs.Secp256k1Sign.RecordChangeTrailX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute

open Discv5.RecordBuild.Change

variable {s t v : Cpu} {live : Address → Prop}


open Discv5.RecordBuild (Input)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

structure StackLoan (g : Grants) (s : Cpu) (live : Address → Prop) : Prop where
  save : SaveGrant g s
  span : covers live (savedBase s) 56
  apart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j
  off : ∀ q, live q → ∀ j < 1544, q ≠ rootPtr s + 496 + BitVec.ofNat 64 j
  push : ∀ q, live q → 8 ≤ (q - (s.regs.rsp - 56 - 8)).toNat
  target : canonical (returnPC s) = true

def returnedState (v : Cpu) := execute leave v

structure SafeExit (s v : Cpu) : Prop where
  last : Positioned (addresses s) v .exit
  abi : Returned s v (returnedState v)
  memory : (returnedState v).mem = v.mem

variable {g : Grants}

theorem Closing.returned {tr} (h : Closing s v)
    (loan : StackLoan g s live)
    (save : Saved s t tr)
    (kept : Retained live t.mem.read v.mem.read) :
    SafeExit s v := by
  have stack := save.frame loan.save loan.span loan.apart kept
  obtain ⟨last,abi,mem⟩ := h.finish stack loan.save.live loan.target
  exact ⟨last,abi,mem⟩

end Discv5.RecordChange.X86_64
