import ImportedProofs.Secp256k1Sign.InitFrontARM64
import ImportedProofs.Secp256k1Sign.InitAdmissionARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.EntrySet.ARM64
open Discv5.RecordChange.ARM64

set_option maxRecDepth 45000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f}

structure TablePlan (p : LeafPlan f) where
  config : OutsideStage p f.config 152
  pool : OutsideStage p f.pool labels.length

variable {g : TablePlan p} {s t : State} {e : Edge} {q : Address} {n : Nat}

abbrev EntryTrace := List EntrySet.ARM64.Event
abbrev EndpointTrace := List SetEndpoint.ARM64.Event

structure EntryLoan (_g : TablePlan p) (e : Edge) (s : State) : Prop where
  grant : EntryAccess.Grant (invoke p.link f e s).mem (EntryAccess.layout (invoke p.link f e s))
  config : ∀ i < 152, let b := f.config + BitVec.ofNat 64 i
                      ¬(stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b
  pool : ∀ i < labels.length, let b := f.pool + BitVec.ofNat 64 i
                              ¬(stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b

structure EntryRun (r : EntryLoan g e s) (t : State) (tr : EntryTrace) : Prop where
  pos : At f s (site e)
  entry : EntrySet.ARM64.Entry (invoke p.link f e s)
  run : EntrySet.ARM64.Completed (invoke p.link f e s) t tr
  bound : tr.length ≤ 6500

structure EndpointLoan (_g : TablePlan p) (e : Edge) (s : State) : Prop where
  grant : EndpointAccess.Grant (invoke p.link f e s).mem (EndpointAccess.layout (invoke p.link f e s))

structure EndpointRun (r : EndpointLoan g e s) (t : State) (tr : EndpointTrace) : Prop where
  pos : At f s (site e)
  entry : SetEndpoint.ARM64.Entry (invoke p.link f e s)
  run : SetEndpoint.ARM64.Completed (invoke p.link f e s) t tr
  bound : tr.length ≤ 13200

theorem EntryRun.outside {r : EntryLoan g e s} {tr} (h : EntryRun r t tr)
    (away : ∀ i < n, let b := q + BitVec.ofNat 64 i
                     ¬(stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  intro i hi
  have frame := (_root_.ARM64.discv5_entry_set.equal.reference _ _ _ h.entry h.run).2.2.2.2
  exact read8_of_cell _ (frame _ (away i hi).1 (away i hi).2)

end Discv5.Init.ARM64
