import ImportedProofs.Secp256k1LiftX.RISCV64.NativeStack

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (RegisterMachine)
open LeanRV64D
open Discv5.Reseed.RISCV64

/-- Native Linux user-mode entry with exact linked children, a stable compressed
    point and immutable table, and caller loans for the 96-byte output and
    512-byte stack. Architectural status, output, return address and ABI are
    derived from the SEC1 contract in NativeResult. -/
def firstReturnRequirements : Prop :=
  ∀ {s : CPU} (c : NativeCall s),
    ∃ events : List (List Access), events.length ≤ stepBound ∧ c.follows events ∧ c.commonPrefix events

/-- Tag and coordinate bytes, arguments, image address, stack and continuation
    are public. Admitted runs have equal observations and retirement count
    for arbitrary independent environments and peer schedules. -/
def publicReturnRequirements : Prop :=
  ∀ {s t : CPU}, SamePublic s t → ∀ (a : NativeCall s) (b : NativeCall t),
    ∃ events : List (List Access), events.length ≤ stepBound ∧ a.follows events ∧ b.follows events ∧
      a.commonPrefix events ∧ b.commonPrefix events

/-- Every retirement boundary stays within the aligned stack loan. -/
def stackRequirements : Prop :=
  ∀ {s : CPU} (c : NativeCall s),
    ∃ events : List (List Access), events.length ≤ stepBound ∧ c.follows events ∧ c.commonPrefix events ∧
      ∀ (peers : List (Option (PeerWrite c.layout c.ordinary))) (seen : List instruction) (endpoint : RegisterMachine),
        peers.length ≤ events.length → PeerLocalPath c.layout c.ordinary c.entry peers seen endpoint →
        NativeStackEndpoint (s.reg 2) endpoint

end Discv5.Imported.Secp256k1LiftX.RISCV64
