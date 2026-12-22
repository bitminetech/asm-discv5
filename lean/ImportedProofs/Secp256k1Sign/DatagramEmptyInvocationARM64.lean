import ImportedProofs.Secp256k1Sign.DatagramEmptyLoaderARM64
import ImportedProofs.Secp256k1Sign.DatagramEmptyRouteARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

def ticket : Ticket .linuxNode decoder buffers input cpu where
  start := start
  next := next
  off := off
  state := state
  access _ _ _ _ c := (second_resident c).read _ _
  copy := separate (by decide +kernel)
  loadBE := separate (by decide +kernel)
  load _ _ _ _ c := loader (mounted c)
  tick := 0
  schedule _ a := schedule a
  route _ _ _ _ c a := route a c

def scope : Crypto.Baseline.BorrowScope :=
  ⟨fun q => 1048576 ≤ q.toNat ∨ (⟨buffers.event,56⟩ : Region).Contains q,
    fun q => (⟨buffers.scratch,65536⟩ : Region).Contains q ∨
      (⟨cpu.sp-96,96⟩ : Region).Contains q⟩

theorem cover {p : Address} {n j : Nat} (h : p.toNat + n ≤ 2^64) (hj : j < n) :
    (⟨p,n⟩ : Region).Contains (p + BitVec.ofNat 64 j) := by
  unfold Region.Contains
  simp only [BitVec.toNat_add_of_lt (show p.toNat + (BitVec.ofNat 64 j).toNat < 2^64 from by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  omega

theorem rights : FrameRights scope cpu buffers := by
  refine ⟨?_,fun _ hj => .inr (cover (by decide +kernel) hj),
    fun _ hj => .inl (cover (by decide +kernel) hj),
    fun _ hj => .inl (.inr (cover (by decide +kernel) hj))⟩
  intro j hj
  exact .inl (.inl (text_high j (by
    change j < 244 at hj
    exact lt_of_lt_of_eq hj (Slot.layout .parent).2.1.symm)))

def parameters : Parameters := ⟨buffers,.linuxNode,decoder⟩

def invocation : Invocation parameters := ⟨input,cpu,ticket,scope,rights⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem comparable : SamePublic invocation invocation := by
  refine ⟨⟨rfl,rfl,Iff.rfl⟩,rfl,rfl,rfl,?_⟩
  intro a b d e arrived
  cases empty.symm.trans arrived.selected

theorem witness : (∃ z rest, Ran invocation z rest ∧ Agrees z.through z.child z.final ∧
    Returns invocation z ∧ Safe invocation z rest ∧ Bounded invocation z rest) ∧
    ∃ u v rest, Together invocation invocation u v rest := by
  constructor
  · obtain ⟨z,bounds⟩ := invocation.ticket.complete
    obtain ⟨rest,log⟩ := z.log
    exact ⟨z,rest,log.ran,log.agrees,log.returns,
      ⟨z.through.checks,log.agrees,log.protected invocation.rights⟩,
      ⟨bounds,z.through.checks,z.through.path,path_bound _ _,
        by rw [accesses,List.length_map];exact log.count,log.agrees⟩⟩
  · obtain ⟨u,v,rest,both,left,right,eq⟩ := invocation.ticket.joint invocation.ticket comparable
    exact ⟨u,v,rest,left.ran,right.ran,both,eq,left.agrees,right.agrees⟩

end Discv5.OnDatagram.ARM64.Example
