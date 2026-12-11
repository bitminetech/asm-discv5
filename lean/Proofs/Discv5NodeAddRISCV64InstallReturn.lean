import Proofs.Discv5NodeAddRISCV64TimerEffect

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (mapped_bytes_congr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem endpoint_unchanged {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (byte : ∀ a, (stack s).Contains a → (view p u).byteAt a = (view p t).byteAt a) :
    readEndpoint (view p u) (endpointBuffer s).base = readEndpoint (view p t) (endpointBuffer s).base := by
  have words (i : Nat) (fit : i+8 ≤ 32) :
      mappedBytes (view p u) ((endpointBuffer s).base + BitVec.ofNat 64 i) 8 =
        mappedBytes (view p t) ((endpointBuffer s).base + BitVec.ofNat 64 i) 8 := by
    apply mapped_bytes_congr
    intro j hj
    apply byte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have geometry := endpoint_buffer_geometry entry
    exact geometry.2.2 _ (offset_in_region geometry.1 (show i+j < 32 by omega))
  unfold readEndpoint
  rw [show mappedBytes (view p u) (endpointBuffer s).base 8 = mappedBytes (view p t) (endpointBuffer s).base 8 from by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using words 0 (by decide),
    words 8 (by decide),words 16 (by decide),words 24 (by decide)]

theorem install_write_return {p : Placement} {s t : Machine} {base marker bucket : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t) (row : i < 442)
    (pc : t.regs.get? .PC = some (base + 198#64)) (slot : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (markerReg : t.regs.get? .x21 = some marker) (bucketReg : t.regs.get? .x20 = some bucket) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 5092 ∧ Frame p s u ∧
      u.regs.get? .PC = some (continuation s) ∧ u.regs.get? .x10 = some (slotAddress (tableView p s) i) ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧
      (∀ j < 448, slotByte p u (slotAddress (tableView p s) i) j =
        installSlot (tableView p s) (decodedRecord p s enr) (marker.setWidth 8) (bucket.setWidth 8) (EndpointResult p s).2 j) ∧
      mappedBytes (view p u) (stateBase p s + 168#64) 8 = refreshTime (tableView p s) ∧
      (∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
        ¬RegionOwns p (refreshLoan p s) physical → u.mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ post, post.regs.get? .x2 = some (localStack s).base ∧
      trace = clearSlotTrace base (slotAddress (tableView p s) i) ++
        (installMetadataTrace base (slotAddress (tableView p s) i) (scratchBase s) ++
          (refreshTimerTrace base (scratchBase s) (stateBase p s) (nextRefresh p s) ++
            (tailWritesTrace p s base i ++ slotReturnTrace s post base (slotAddress (tableView p s) i)))) := by
  obtain ⟨a,_,init,initLen,frame,slotPatch,metadata,loc,clock,reg,initCert,initExact⟩ :=
    install_prelude entry ready row pc slot markerReg bucketReg
  obtain ⟨b,_,timer,timerLen,frameB,locB,regB,timerPatch,timerValue,timerCert,timerExact⟩ :=
    refreshed_timer entry frame ((reg .x2 (by simp)).trans ready.stack) loc ((reg .x26 (by simp)).trans ready.context) clock
      ((slotPatch.keepsRefresh entry row).trans (ready.stackOnly.keepsRefresh entry))
  let dst := slotAddress (tableView p s) i
  obtain ⟨valid,_,_,inTable⟩ := slot_region entry row
  have prepKeepsStack (address : Address) (owned : (stack s).Contains address) :
      (view p a).byteAt address = (view p t).byteAt address :=
    slotPatch.preserveByte entry (fun j hj => slot_write_byte entry row j hj)
      (.inr ⟨stack s,by simp [writeRegions],owned⟩)
      (fun j hj alias => (entry.stackApart (tableLoan p s) (by simp)) _ owned
        (inTable _ (alias ▸ offset_in_region valid hj)))
  have timerKeepsStack (address : Address) (owned : (stack s).Contains address) :
      (view p b).byteAt address = (view p a).byteAt address :=
    timerPatch.refreshKeepsByte entry (.inl owned)
  have endpoint := (endpoint_unchanged entry
    (fun address owned => (timerKeepsStack address owned).trans (prepKeepsStack address owned))).trans ready.endpoint
  have savedB : SavedImage p s b := by
    intro j hj
    rw [← ready.saved j hj]
    apply mapped_bytes_congr
    intro k hk
    have spill := (spill_slot entry j hj).1 k hk
    exact (timerKeepsStack _ spill).trans (prepKeepsStack _ spill)
  have keep (r : Register) (allowed : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19) :
      b.regs.get? r = t.regs.get? r :=
    (regB r allowed).trans (reg r (by rcases allowed with rfl | rfl | rfl | rfl <;> simp))
  obtain ⟨c,_,write,writeLen,frameC,locC,sp,selected,effect,writeCert,writeExact⟩ :=
    tail_writes entry frameB row locB ((keep .x19 (by simp)).trans slot) ((keep .x9 (by simp)).trans ready.enr)
      ((keep .x18 (by simp)).trans ready.record) ((keep .x2 (by simp)).trans ready.stack)
  have tailPatch := effect.outside entry.recordBound.2
  obtain ⟨u,_,exit,exitLen,finish,ret,value,stack,saved,mem,exitCert,exitExact⟩ :=
    slot_return entry frameC locC selected sp (tailPatch.saved entry row savedB)
  have viewEq : view p u = view p c := by unfold view; rw [mem]
  refine ⟨u,_,init.append (timer.append (write.append exit)),by simp only [List.length_append,initLen,exitLen]; omega,finish,ret,value,stack,saved,?_,?_,?_,
    ⟨initCert.1.append (timerCert.1.append (writeCert.1.append exitCert.1)),
      initCert.2.append (timerCert.2.append (writeCert.2.append exitCert.2))⟩,c,sp,?_⟩
  · intro j hj
    unfold slotByte
    rw [viewEq,effect.reference entry row frameB endpoint hj]
    unfold installSlot setPayload
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    change slotByte p b dst j = installedMetadata (now p s) (marker.setWidth 8) (bucket.setWidth 8) j
    rw [← metadata j hj]
    exact congrArg UInt8.ofBitVec (timerPatch.refreshKeepsByte entry (.inr (inTable _ (offset_in_region valid hj))))
  · rw [viewEq,tailPatch.keepsRefresh entry row,timerValue]
  · intro physical stk selectedSlot timerAddress
    rw [mem]
    have slotDenied (j : Nat) (hj : j < 448) :
        physical.toNat ≠ (p.physical (dst + BitVec.ofNat 64 j)).toNat :=
      fun equal => selectedSlot ⟨_,offset_in_region valid hj,(BitVec.eq_of_toNat_eq equal).symm⟩
    have timerDenied (j : Nat) (hj : j < 8) :
        physical.toNat ≠ (p.physical ((refreshLoan p s).base + BitVec.ofNat 64 j)).toNat :=
      fun equal => timerAddress ⟨_,offset_in_region (refresh_region entry).1 hj,(BitVec.eq_of_toNat_eq equal).symm⟩
    exact (tailPatch _ slotDenied).trans ((timerPatch _ timerDenied).trans
      ((slotPatch _ slotDenied).trans (ready.stackOnly _ stk)))

  · rw [initExact,timerExact,writeExact,exitExact,List.append_assoc]

end Discv5.NodeAdd.RISCV64
