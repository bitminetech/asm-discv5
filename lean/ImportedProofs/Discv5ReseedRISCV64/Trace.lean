import ImportedProofs.Discv5ReseedRISCV64.Peer
import ImportedProofs.Discv5ReseedRISCV64.AccessPrefix

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

/-- Real Sail fetch granules, including the high halfword of an unaligned
base instruction and the complete word of an aligned compressed instruction. -/
def fetchGranules (pc : Addr) (width : Nat) : List Access :=
  if pc.toNat % 4 = 0 then [.fetch pc 4]
  else if width = 2 then [.fetch pc 2]
  else [.fetch pc 2, .fetch (pc + 2#64) 2]

def nativeObservation : Access → List Access
  | .fetch pc width => fetchGranules pc width
  | a => [a]

def publicSHAObserve (s : CPU) (bytes : Nat) : List Access :=
  (accessTrace (callCode bytes) s).flatMap nativeObservation

theorem public_sha {base : Addr} {s t : CPU} {a b : Crypto.Reference.ByteList} {n m : Nat}
    (left : CallerEntry base s a n) (right : CallerEntry base t b m)
    (publicData : SamePublicCall s t a b) :
    publicSHAObserve s a.bytes.size = publicSHAObserve t b.bytes.size :=
  congrArg (fun events : List Access => events.flatMap nativeObservation)
    (caller_public_trace base s t a b n m left right publicData)

def publicWrapperFetch (base : Addr) (code : List Site) : List Access :=
  code.flatMap (fun site => fetchGranules (base + BitVec.ofNat 64 site.offset) site.encoding.width)

theorem prefix_public_data {a b : CPU}
    (publicStack : a.reg 2 = b.reg 2) (publicState : a.reg 10 = b.reg 10) :
    dataTrace (prefixSites.filterMap projectedInstruction) a =
      dataTrace (prefixSites.filterMap projectedInstruction) b := by
  rw [prefix_trace, prefix_trace]
  have sp : frame a = frame b := by unfold frame; rw [publicStack]
  simp only [prefixData, sp, publicState]

theorem restore_public_data {a b : CPU} (publicStack : a.reg 2 = b.reg 2)
    (locations : List (Reg × Nat)) (notStack : ∀ x ∈ locations, x.1 ≠ (2 : Reg)) :
    dataTrace (locations.map restoreInstruction) a =
      dataTrace (locations.map restoreInstruction) b := by
  rw [stack_restore_trace _ _ notStack, stack_restore_trace _ _ notStack, publicStack]

def traceCost (charge : Access → Nat) (trace : List Access) : Nat := (trace.map charge).sum

theorem cost_of_public_trace (charge : Access → Nat) {a b : List Access} (same : a = b) :
    traceCost charge a = traceCost charge b := congrArg (traceCost charge) same

end Discv5.Reseed.RISCV64
