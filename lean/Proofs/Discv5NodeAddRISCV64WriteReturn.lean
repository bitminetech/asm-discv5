import Proofs.Discv5NodeAddRISCV64TailReference
import Models.Discv5NodeAddRISCV64Contract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (mapped_bytes_congr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem refresh_region {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (refreshLoan p s).Valid ∧ (refreshLoan p s).Disjoint (tableLoan p s) ∧
    (refreshLoan p s).Disjoint (stack s) := by
  have extent := entry.stateExtent
  have offset (n : Nat) (fit : n ≤ 2096) :
      (stateBase p s + BitVec.ofNat 64 n).toNat = (stateBase p s).toNat + n := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show (stateBase p s).toNat+n < 2^64 by omega)]
  refine ⟨entry.writeValid _ (by simp [writeRegions]),?_,?_⟩
  · intro a refresh table
    have upper := refresh.2
    have lower := table.1
    change (stateBase p s + BitVec.ofNat 64 168).toNat + 8 > a.toNat at upper
    change (stateBase p s + BitVec.ofNat 64 2096).toNat ≤ a.toNat at lower
    rw [offset 168 (by decide)] at upper
    rw [offset 2096 (by decide)] at lower
    omega
  · intro a refresh stk
    have lo := refresh.1
    have hi := refresh.2
    change (stateBase p s + BitVec.ofNat 64 168).toNat ≤ a.toNat at lo
    change a.toNat < (stateBase p s + BitVec.ofNat 64 168).toNat + 8 at hi
    rw [offset 168 (by decide)] at lo hi
    exact (entry.stackApart (stateHeader p s) (by simp)) a stk
      (show (stateBase p s).toNat ≤ a.toNat ∧ a.toNat < (stateBase p s).toNat + 2096 from ⟨by omega,by omega⟩)

theorem WritesWithin.keepsRefresh {p : Placement} {s t u : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (row : i < 442)
    (slotOnly : WritesWithin p t u (slotAddress (tableView p s) i) 448) :
    mappedBytes (view p u) (stateBase p s + 168#64) 8 = mappedBytes (view p t) (stateBase p s + 168#64) 8 := by
  obtain ⟨valid,_,_,inTable⟩ := slot_region entry row
  obtain ⟨refreshValid,apart,_⟩ := refresh_region entry
  apply mapped_bytes_congr
  intro j hj
  have refresh := offset_in_region refreshValid hj
  exact slotOnly.preserveByte entry (fun k hk => slot_write_byte entry row k hk)
    (.inr ⟨refreshLoan p s,by simp [writeRegions],refresh⟩)
    (fun k hk alias => apart _ refresh (inTable _ (alias ▸ offset_in_region valid hk)))

theorem StackFrame.keepsRefresh {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (stackOnly : StackFrame p s t) :
    mappedBytes (view p t) (stateBase p s + 168#64) 8 = nextRefresh p s := by
  unfold nextRefresh
  obtain ⟨valid,_,apart⟩ := refresh_region entry
  apply mapped_bytes_congr
  intro j hj
  have refresh := offset_in_region valid hj
  exact stackOnly.byte entry ⟨stateHeader p s,by simp [readRegions],by
    have upper := entry.stateExtent
    change (stateBase p s + BitVec.ofNat 64 168).toNat ≤
      (stateBase p s + 168#64 + BitVec.ofNat 64 j).toNat ∧
      (stateBase p s + 168#64 + BitVec.ofNat 64 j).toNat <
        (stateBase p s + BitVec.ofNat 64 168).toNat + 8 at refresh
    change (stateBase p s).toNat ≤ (stateBase p s + 168#64 + BitVec.ofNat 64 j).toNat ∧
      (stateBase p s + 168#64 + BitVec.ofNat 64 j).toNat < (stateBase p s).toNat + 2096
    have offset : (stateBase p s + BitVec.ofNat 64 168).toNat = (stateBase p s).toNat + 168 := by
      rw [BitVec.toNat_add]
      change ((stateBase p s).toNat+168) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [offset] at refresh
    exact ⟨by omega,by omega⟩⟩ (apart _ refresh)

theorem refresh_write_return {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t) (row : i < 442)
    (pc : t.regs.get? .PC = some (base + 248#64)) (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i)) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 2837 ∧ Frame p s u ∧
      u.regs.get? .PC = some (continuation s) ∧ u.regs.get? .x10 = some (slotAddress (tableView p s) i) ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧
      (∀ j < 448, slotByte p u (slotAddress (tableView p s) i) j =
        setPayload (decodedRecord p s enr) (EndpointResult p s).2 (slotByte p s (slotAddress (tableView p s) i)) j) ∧
      mappedBytes (view p u) (stateBase p s + 168#64) 8 = nextRefresh p s ∧
      (∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
        u.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ post, post.regs.get? .x2 = some (localStack s).base ∧
        trace = tailWritesTrace p s base i ++ slotReturnTrace s post base (slotAddress (tableView p s) i) := by
  obtain ⟨v,_,write,writeLen,frame,loc,sp,selected,effect,writeCert,writeTrace⟩ :=
    tail_writes entry ready.frame row pc slot ready.enr ready.record ready.stack
  obtain ⟨u,_,exit,exitLen,finish,ret,value,stack,saved,mem,exitCert,exitTrace⟩ :=
    slot_return entry frame loc selected sp ((effect.outside entry.recordBound.2).saved entry row ready.saved)
  have viewEq : view p u = view p v := by unfold view; rw [mem]
  have slotOnly := effect.outside entry.recordBound.2
  refine ⟨u,_,write.append exit,by rw [List.length_append,exitLen]; omega,finish,ret,value,stack,saved,?_,?_,?_,
    ⟨writeCert.1.append exitCert.1,writeCert.2.append exitCert.2⟩,v,sp,by rw [writeTrace,exitTrace]⟩
  · intro j hj
    unfold slotByte
    rw [viewEq,effect.reference entry row ready.frame ready.endpoint hj]
    unfold setPayload
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    exact congrArg UInt8.ofBitVec (ready.stackOnly.slotByte entry row hj)
  · rw [viewEq,slotOnly.keepsRefresh entry row,ready.stackOnly.keepsRefresh entry]
  · intro a stk dst
    rw [mem]
    obtain ⟨valid,_,_,_⟩ := slot_region entry row
    exact (slotOnly _ (fun j hj alias => dst ⟨_,offset_in_region valid hj,
      (BitVec.eq_of_toNat_eq alias).symm⟩)).trans (ready.stackOnly a stk)

end Discv5.NodeAdd.RISCV64
