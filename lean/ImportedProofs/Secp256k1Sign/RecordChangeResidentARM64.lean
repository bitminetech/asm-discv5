import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangePrepareARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild.Change (covers Retained)
open Discv5.Baseline (Address Region)
open Arm64
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxHeartbeats 4000000
set_option maxRecDepth 42000

structure Resident (live : Address → Prop) (m n : Memory) : Prop where
  perm : ∀ q, n.perm q = m.perm q
  reads : ∀ a len, m.canRead a len = true → n.canRead a len = true
  text : ∀ q, (m.perm q).x = true → live q
  bytes : Retained live m.read8 n.read8

variable {live : Address → Prop} {m n : Memory}

theorem Resident.fetch (h : Resident live m n) {a : Address} {word : BitVec 32}
    (old : a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = word) :
    a.toNat % 4 = 0 ∧ n.canExec a 4 = true ∧ n.read32 a = word := by
  have exec := (allPerm_true_iff _ (·.x) _ _).mp old.2.1
  have byte (i : Nat) (hi : i < 4) :
      n.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i) :=
    h.bytes _ (h.text _ (exec i hi))
  refine ⟨old.1,?_,Eq.trans ?_ old.2.2⟩
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro i hi
    rw [h.perm]
    exact exec i hi
  · unfold Memory.read32
    rw [byte 3 (by decide),byte 2 (by decide),byte 1 (by decide),byte 0 (by decide)]

theorem Resident.canRead (h : Resident live m n) {a : Address} {len : Nat}
    (old : m.canRead a len = true) : n.canRead a len = true := by
  exact h.reads a len old

theorem Resident.canWrite (h : Resident live m n) {a : Address} {len : Nat}
    (old : m.canWrite a len = true) : n.canWrite a len = true := by
  apply (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mpr
  intro i hi
  rw [h.perm]
  exact (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mp old i hi

theorem Resident.canExec (h : Resident live m n) {a : Address} {len : Nat}
    (old : m.canExec a len = true) : n.canExec a len = true := by
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro i hi
  rw [h.perm]
  exact (allPerm_true_iff _ (·.x) _ _).mp old i hi

namespace EntryAccess
open Discv5.EntrySet.ARM64

theorem Grant.rebase {l : Layout} (a : Grant m l)
    (h : Resident live m n) :
    Grant n l := by
  refine ⟨?_,?_,a.below,a.codeValid,a.codeDisjoint,a.spAligned,
    a.stackLower,a.stateValid,a.stateAligned,a.readValid,?_,?_,
    a.stackApart,a.tableApart,a.returnAligned,?_,a.returnOutside,a.returnPreserved⟩
  · exact fun i => h.fetch (a.callerImage i)
  · exact fun i => h.fetch (a.copyImage i)
  · exact fun r hr => h.canRead (a.readGrant r hr)
  · exact fun r hr => h.canWrite (a.writeGrant r hr)
  · exact h.canExec a.returnExec

end EntryAccess

namespace EndpointAccess
open Discv5.SetEndpoint.ARM64

theorem Grant.rebase {l : Layout} (a : Grant m l)
    (h : Resident live m n)
    (constants : ∀ d ∈ literalBindings, covers live (literalRegion l.ip d).base d.2.length) :
    Grant n l := by
  refine ⟨?_,?_,?_,?_,?_,a.below,
    a.codeValid,a.stackAligned,a.stackLower,a.stateValid,a.stateAligned,a.readValid,
    ?_,?_,a.stackApart,a.tableApart,a.returnAligned,?_,
    a.returnOutside,a.returnPreserved⟩
  · exact fun i => h.fetch (a.callerImage i)
  · exact fun i => h.fetch (a.tableImage i)
  · exact fun i => h.fetch (a.copyImage i)
  · exact fun i => h.fetch (a.storeImage i)
  · exact fun d hd j hj => (h.bytes _ (constants d hd j hj)).trans (a.constants d hd j hj)
  · exact fun r hr => h.canRead (a.readGrant r hr)
  · exact fun r hr => h.canWrite (a.writeGrant r hr)
  · exact h.canExec a.returnExec

end EndpointAccess

end Discv5.RecordChange.ARM64
