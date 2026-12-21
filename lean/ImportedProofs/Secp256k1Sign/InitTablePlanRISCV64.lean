import ImportedProofs.Secp256k1Sign.InitFrontRISCV64
import ImportedProofs.Secp256k1Sign.InitAdmissionRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeMappedRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.EntrySet.RISCV64
open Discv5.RecordChange.RISCV64
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 45000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f}

structure TablePlan (p : LeafPlan f) where
  config : OutsideStage p f.config 152
  pool : OutsideStage p f.pool labels.length
  place : Placement
  map : TableMap p.layout place f

variable {g : TablePlan p} {s t : CPU} {e : Edge} {q : Address} {n : Nat}

abbrev EntryTrace := List EntrySet.RISCV64.Access
abbrev EndpointTrace := List SetEndpoint.RISCV64.Event

structure EntryLoan (g : TablePlan p) (e : Edge) (s : CPU) where
  m : RegisterMachine
  view : VirtualState p.layout m (invoke p.link f e s)
  grant : EntryAccess.Grant g.place m (EntryAccess.layout m (f.target p.link e))
  platform : EntrySet.RISCV64.Boundary g.place m (f.target p.link e)
  outside : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
    ¬EntrySet.RISCV64.OwnsWrite g.place m (g.place.physical (f.stage + BitVec.ofNat 64 i))
  config : ∀ i < 152, ¬EntrySet.RISCV64.OwnsWrite g.place m (g.place.physical (f.config + BitVec.ofNat 64 i))
  pool : ∀ i < labels.length, ¬EntrySet.RISCV64.OwnsWrite g.place m (g.place.physical (f.pool + BitVec.ofNat 64 i))

structure EntryRun (r : EntryLoan g e s) (t : CPU) (tr : EntryTrace) : Prop where
  pos : At f s (site e)
  entry : EntrySet.RISCV64.Entry g.place r.m (f.target p.link e)
  run : ∃ m, EntrySet.RISCV64.Completed (f.target p.link e) r.m m tr ∧
    Projected p.layout g.place.ordinary r.m m (invoke p.link f e s) ∧
    t = projection p.layout m (invoke p.link f e s)
  bound : tr.length ≤ 14504

structure EndpointLoan (g : TablePlan p) (e : Edge) (s : CPU) where
  m : RegisterMachine
  view : VirtualState p.layout m (invoke p.link f e s)
  grant : EndpointAccess.Grant g.place m (EndpointAccess.layout m (f.target p.link e))
  platform : SetEndpoint.RISCV64.Boundary g.place m (f.target p.link e)
  outside : ∀ i < 2096, i < 496 ∨ 2040 ≤ i →
    ¬SetEndpoint.RISCV64.OwnsPhysical g.place m (g.place.physical (f.stage + BitVec.ofNat 64 i))

structure EndpointRun (r : EndpointLoan g e s) (t : CPU) (tr : EndpointTrace) : Prop where
  pos : At f s (site e)
  entry : SetEndpoint.RISCV64.Entry g.place r.m (f.target p.link e)
  run : ∃ m, SetEndpoint.RISCV64.Completed g.place (f.target p.link e) r.m m tr ∧
    Projected p.layout g.place.ordinary r.m m (invoke p.link f e s) ∧
    t = projection p.layout m (invoke p.link f e s)
  bound : tr.length ≤ 29089

theorem EntryRun.outside {r : EntryLoan g e s} {tr} (h : EntryRun r t tr)
    (off : OutsideStage p q n)
    (away : ∀ i < n, let b := q + BitVec.ofNat 64 i
                     ¬OwnsWrite g.place r.m (g.place.physical b)) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  intro i hi
  obtain ⟨m,done,proj,rfl⟩ := h.run
  have frame := (_root_.RISCV64.discv5_entry_set.equal.memorySafety _ _ _ _ _ h.entry done).2.2
  have kept := congrArg (fun b => b.getD 0) (frame _ (away i hi))
  rw [g.map.physical] at kept
  exact (proj.mapped.ram _ (off.visible i hi)).symm.trans
    (kept.trans (incoming_memory r.view _ (off.visible i hi)))

end Discv5.Init.RISCV64
