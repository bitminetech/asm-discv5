import ImportedProofs.Secp256k1Sign.InitFrontX86_64
import ImportedProofs.Secp256k1Sign.InitAdmissionX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.EntrySet.X86_64
open Discv5.RecordChange.X86_64

set_option maxRecDepth 45000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f}

structure TablePlan (p : LeafPlan f) where
  config : OutsideStage p f.config 152
  pool : OutsideStage p f.pool labels.length

variable {g : TablePlan p} {s t : Cpu} {e : Edge} {q : Address} {n : Nat}

abbrev EntryTrace := List EntrySet.X86_64.Event
abbrev EndpointTrace := List SetEndpoint.X86_64.Event

structure EntryLoan (_g : TablePlan p) (e : Edge) (s : Cpu) where
  rights : Grants
  grant : EntryAccess.Grant rights (invoke p.link f e s).mem (EntryAccess.layout (invoke p.link f e s))
  config : ∀ i < 152, let b := f.config + BitVec.ofNat 64 i
                      ¬(stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b
  pool : ∀ i < labels.length, let b := f.pool + BitVec.ofNat 64 i
                              ¬(stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b

structure EntryRun (r : EntryLoan g e s) (t : Cpu) (tr : EntryTrace) : Prop where
  pos : At f s (site e)
  entry : EntrySet.X86_64.Entry r.rights (invoke p.link f e s)
  run : EntrySet.X86_64.Completed (invoke p.link f e s) t tr
  bound : tr.length ≤ 6500

structure EndpointLoan (_g : TablePlan p) (e : Edge) (s : Cpu) where
  rights : Grants
  grant : EndpointAccess.Grant rights (invoke p.link f e s).mem (EndpointAccess.layout (invoke p.link f e s))

structure EndpointRun (r : EndpointLoan g e s) (t : Cpu) (tr : EndpointTrace) : Prop where
  pos : At f s (site e)
  entry : SetEndpoint.X86_64.Entry r.rights (invoke p.link f e s)
  run : SetEndpoint.X86_64.Completed r.rights (invoke p.link f e s) t tr
  bound : tr.length ≤ 13200

theorem EntryRun.outside {r : EntryLoan g e s} {tr} (h : EntryRun r t tr)
    (off : OutsideStage p q n)
    (away : ∀ i < n, let b := q + BitVec.ofNat 64 i
                     ¬(stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b) :
    ∀ i < n, window t.mem.read q i = window s.mem.read q i := by
  intro i hi
  have frame := (_root_.X86_64.discv5_entry_set.equal.reference.1 _ _ _ _ h.entry h.run).2.2.2.2
  exact (frame _ (away i hi).1 (away i hi).2).trans
    (h.pos.push_keeps (l := p.link) off.link i hi)

end Discv5.Init.X86_64
