import ImportedProofs.Secp256k1Sign.RecordChangeActiveARM64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

/-- A nested call need only preserve permissions on the borrowed addresses.
    The peer can advance other memory. -/
structure AccessFrame (held : Address → Prop) (m n : Memory) : Prop where
  perm : ∀ q, held q → n.perm q = m.perm q
  read : ∀ p k, covers held p k → m.canRead p k = true → n.canRead p k = true

namespace AccessFrame

variable {m n : Memory} {p : Address} {k : Nat}

theorem canWrite (h : AccessFrame keep m n) (span : covers keep p k)
    (old : m.canWrite p k = true) : n.canWrite p k = true := by
  apply (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mpr
  intro j hj
  rw [h.perm _ (span j hj)]
  exact (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mp old j hj

theorem canExec (h : AccessFrame keep m n) (span : covers keep p k)
    (old : m.canExec p k = true) : n.canExec p k = true := by
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro j hj
  rw [h.perm _ (span j hj)]
  exact (allPerm_true_iff _ (·.x) _ _).mp old j hj

theorem store (h : AccessFrame keep m n) (dst value : Address) :
    AccessFrame keep m (n.write64 dst value) := by
  refine ⟨?_,fun q w span ok => canRead_write64 _ _ _ _ _ (h.read q w span ok)⟩
  intro q hq
  simp only [Memory.write64,perm_write8]
  exact h.perm q hq

theorem stack (h : AccessFrame keep s.mem t.mem) (span : covers keep (s.sp - 96) 96)
    (read : CanLeave s s) : CanLeave s t := by
  intro i
  refine h.read _ _ ?_ (read i)
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact span _ (by have := i.isLt;omega)

theorem fetch (h : AccessFrame keep m n) (bytes : Retained live m.read8 n.read8)
    (span : covers keep p 4) (text : covers live p 4)
    {word : BitVec 32} (old : p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = word) :
    p.toNat % 4 = 0 ∧ n.canExec p 4 = true ∧ n.read32 p = word := by
  refine ⟨old.1,h.canExec span old.2.1,Eq.trans ?_ old.2.2⟩
  unfold Memory.read32
  rw [bytes _ (text 3 (by decide)),bytes _ (text 2 (by decide)),
    bytes _ (text 1 (by decide)),bytes _ (text 0 (by decide))]

end AccessFrame

theorem AtBuild.rights {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (held : ∀ q, more q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q) :
    AccessFrame more s.mem (runDecoded RecordBuild.ARM64.leave y).mem := by
  have cells := fun q hq => Rejoined.frame run q (held q hq).1 (held q hq).2
  constructor
  · intro q hq
    refine Eq.trans ?_ (h.site.permission q)
    unfold Memory.perm
    rw [cells _ hq]
  · intro p k span old
    exact (canRead_cells_eq _ _ p k (fun j hj => cells _ (span j hj))).trans (h.site.readable p k old)

end Discv5.RecordChange.ARM64
