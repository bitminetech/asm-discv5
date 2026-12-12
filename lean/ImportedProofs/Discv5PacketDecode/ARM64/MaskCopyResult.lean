import ImportedProofs.Discv5PacketDecode.ARM64.MaskCopy
import Proofs.Discv5CopyARM64Memory

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess BorrowScope)
open Crypto.HMACSHA256 (regionSlice_inside)
open Discv5.Copy.ARM64 (Within readBytes readBytes_length)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem readBytes_nth (m : Memory) (a : Addr) (n i : Nat) (fit : i < n) :
    (readBytes m a n)[i]'(by rw [readBytes_length]; exact fit) = m.read8 (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (m.read8 a :: readBytes m (a + 1#64) n)[i + 1]'_ = _
      rw [List.getElem_cons_succ, ih (a + 1#64) i (by omega), BitVec.ofNat_add]
      congr 1
      ac_rfl

private theorem masked_nth (packet : ByteArray) (i : Nat) (inside : i < (masked packet).length) :
    (masked packet)[i] = packet[16 + i]'(by
      rw [masked_length] at inside
      have bound := Nat.min_le_right 496 (packet.size - 16)
      omega) := by
  unfold masked
  rw [List.getElem_take, List.getElem_drop, Array.getElem_toList]
  rfl

private theorem maskSource_read {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet) (i : Nat) (inside : i < (masked packet.bytes).length) :
    (maskMemory s packet).read8 ((maskedSource s packet).base + BitVec.ofNat 64 i) =
      (masked packet.bytes)[i].toBitVec := by
  let p := (maskedSource s packet).base + BitVec.ofNat 64 i
  have packetFit := masked_source_fit entry.packetLayout size
  have borrowed : (inputBuffer s packet.size).Contains p := by
    change (inputBuffer s packet.size).Contains
      ((s.readReg64 .x0 + BitVec.ofNat 64 (packet.offset + 16)) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.packetAccess.valid _ (by change packet.offset + 16 + i < packet.size; omega)
  have header : ¬ (headerBuffer s).Contains p :=
    fun h => entry.exclusive p (.inl h) (.inl borrowed)
  have stack : ¬ (stackBuffer s).Contains p :=
    fun h => entry.exclusive p (.inr h) (.inl borrowed)
  rw [read8_of_cell p (entry.maskMemory_frame p header stack)]
  rw [masked_nth packet.bytes i inside]
  have within : 16 + i < packet.bytes.size := by
    rw [masked_length] at inside
    have bound := Nat.min_le_right 496 (packet.bytes.size - 16)
    omega
  have input := entry.packetEncoding.bytes ⟨16 + i, within⟩
  rw [getElem!_pos packet.bytes (16 + i) within] at input
  change s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 (packet.offset + 16) + BitVec.ofNat 64 i) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  exact input

def throughMaskedCopyTrace (base copy : Addr) (s : State) (packet : ByteList) : List InstructionObservation :=
  firstCopyPrefixTrace base copy s packet ++
    copyObservations (localBase s) (base + 156#64)
      (Discv5.Copy.ARM64.callTrace copy (maskedTarget s packet).base (maskedSource s packet).base
        (masked packet.bytes).length)

theorem Entry.mask_copy_execute {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (well : wellSized packet) (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base)) :
    let u := called (maskCopyState s packet) copy
    ∃ t events copied, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      LinkedExecution (imageAt base copy ctr loadBE calls) u copied t ∧
      events.length ≤ 43 + 5 * (masked packet.bytes).length ∧
      t.pc = base + 156#64 ∧ t.status = .Running ∧ Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept u ∧
      Bytes t.mem (maskedTarget s packet).base (masked packet.bytes) ∧
      (∀ e ∈ copied, CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e)) ∧
      (∀ p, ¬(maskedTarget s packet).Contains p → t.mem.cells p = (maskMemory s packet).cells p) ∧
      (∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) ∧
      events = throughMaskedCopyTrace base copy s packet := by
  let u := called (maskCopyState s packet) copy
  obtain ⟨headEvents, initial, budget, first, exactHead⟩ := entry.mask_copy_entry well placed
  let permission := scope base copy ctr loadBE s packet.size
  have permittedFetch (p : Addr) (hit : Within u.pc 48 p) : permission.protected p := by
    have yes := within_region (r := ⟨u.pc, 48⟩) first.admitted.codeValid hit
    rw [first.pc] at yes
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl yes))))))
  have permittedRead (p : Addr) (hit : Within (Discv5.Copy.ARM64.source u) (Discv5.Copy.ARM64.size u) p) :
      permission.protected p := by
    have yes := within_region (r := ⟨Discv5.Copy.ARM64.source u, Discv5.Copy.ARM64.size u⟩) first.admitted.sourceValid hit
    rw [first.src, first.size] at yes
    exact .inl (.inl (regionSlice_inside _ _ _ entry.packetAccess.valid
      (masked_source_fit entry.packetLayout well) p yes))
  have permittedWrite (p : Addr) (hit : Within (Discv5.Copy.ARM64.destination u) (Discv5.Copy.ARM64.size u) p) :
      permission.exclusive p := by
    have yes := within_region (r := ⟨Discv5.Copy.ARM64.destination u, Discv5.Copy.ARM64.size u⟩) first.admitted.outputValid hit
    rw [first.dest, first.size] at yes
    exact .inr (regionSlice_inside _ _ _ entry.stackAccess.valid (masked_target_fit s packet) p yes)
  obtain ⟨t, _, events, complete, ran, steps, kept, _, bytes, granted, untouched, read, exactCopy⟩ :=
    copy_call (base := base) (ctr := ctr) (loadBE := loadBE) (calls := calls)
      first.admitted permittedFetch permittedRead permittedWrite
  have linked : LinkedExecution (imageAt base copy ctr loadBE calls) u events t := first.pc ▸ ran
  have exactBytes : Bytes t.mem (maskedTarget s packet).base (masked packet.bytes) := by
    unfold Discv5.Copy.reference at bytes
    rw [first.dest, first.src, first.size, first.memory] at bytes
    intro i inside
    have points := List.getElem_of_eq bytes (by rw [readBytes_length]; exact inside)
    rw [readBytes_nth _ _ _ _ inside, readBytes_nth _ _ _ _ inside] at points
    exact points.trans (maskSource_read entry well i inside)
  have runSize : (headEvents ++ events).length ≤ 43 + 5 * (masked packet.bytes).length := by
    rw [first.size] at steps
    rw [List.length_append]
    omega
  refine ⟨t, _, events, initial.append linked, linked, runSize, complete.2.1.trans first.link,
    complete.2.2, kept, exactBytes, granted, ?_, ?_, ?_⟩
  · intro p outside
    rw [first.memory] at untouched
    apply untouched p
    intro within
    have inside := within_region (r := ⟨Discv5.Copy.ARM64.destination u, Discv5.Copy.ARM64.size u⟩)
      first.admitted.outputValid within
    rw [first.dest, first.size] at inside
    exact outside inside
  · intro p n h
    apply read p n
    rw [first.memory]
    exact maskMemory_read _ _ _ _ h
  · unfold throughMaskedCopyTrace
    rw [exactHead, exactCopy, first.pc, first.stack, first.link, first.dest, first.src, first.size]

end Discv5.PacketDecode.ARM64
