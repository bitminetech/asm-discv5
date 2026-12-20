import ImportedProofs.Secp256k1Sign.RecordChangeTrailARM64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveARM64
import ImportedProofs.Secp256k1Sign.RecordChangeFinishARM64
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change (Same Snapshot window)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

open Discv5.RecordBuild.Change

variable {s t v : State} {live : Address → Prop}


open Discv5.RecordBuild (Input)


structure StackLoan (s : State) (live : Address → Prop) : Prop where
  save : SaveGrant s
  span : covers live (s.sp - 96) 96
  apart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j
  off : ∀ q, live q → ∀ j < 1544, q ≠ rootPtr s + 496 + BitVec.ofNat 64 j
  aligned : (s.sp - 96) &&& 15#64 = 0#64
  read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def returnedState (v : State) := runDecoded leave v

structure SafeExit (s v : State) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  last : Positioned (addresses s) x req sk v .exit
  abi : RecordBuild.ARM64.Returned s (returnedState v)
  memory : (returnedState v).mem = v.mem

variable {x : Input} {req : Request} {sk : Vector UInt8 32}

def CanLeave (initial t : State) :=
  ∀ i : Fin 12, t.mem.canRead (initial.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem Closing.returned {tr} (h : Closing s v)
    (loan : StackLoan s live)
    (save : Saved s t tr)
    (readable : CanLeave s v)
    (kept : Retained live t.mem.read8 v.mem.read8) :
    SafeExit s v x req sk := by
  have stack := save.frame loan.save loan.span loan.apart kept
  have access : BlockAccess v .exit := by
    constructor
    · simpa [State.spAligned,h.stack] using loan.aligned
    · intro i
      rw [h.stack]
      exact readable i
  obtain ⟨last,abi,mem⟩ := h.finish (x := x) (req := req) (sk := sk) stack access
  exact ⟨last,abi,mem⟩

end Discv5.RecordChange.ARM64
