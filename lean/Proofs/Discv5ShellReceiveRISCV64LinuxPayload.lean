import Proofs.Discv5ShellReceiveRISCV64LinuxIdle

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

private theorem foldPayloadByte {place : Placement} {destination : Nat → Address} {physical : Address}
    {items : List (UInt8 × Nat)} {index : Nat} {value : UInt8}
    (writeAt : place.backing (destination index) = physical)
    (present : (value, index) ∈ items) (unique : (items.map Prod.snd).Nodup)
    (away : ∀ item ∈ items, item.2 ≠ index → place.backing (destination item.2) ≠ physical)
    (old : RAM) :
    (items.foldl (fun m item => storeByte place m (destination item.2) item.1.toBitVec) old)[physical.toNat]? =
      some value.toBitVec := by
  induction items generalizing old with
  | nil => simp at present
  | cons head tail ih =>
    simp only [List.foldl_cons]
    have restUnique := (List.nodup_cons.mp unique).2
    by_cases first : head = (value, index)
    · subst head
      have apart : ∀ item ∈ tail, item.2 ≠ index := by
        intro item member same
        exact (List.nodup_cons.mp unique).1
          (List.mem_map.mpr ⟨item, member, same⟩)
      have outside : Outside place (fun a => ∃ item ∈ tail, a = destination item.2)
          (storeByte place old (destination index) value.toBitVec)
          (tail.foldl (fun m item => storeByte place m (destination item.2) item.1.toBitVec)
            (storeByte place old (destination index) value.toBitVec)) :=
        Outside.fold tail (fun item => destination item.2) (fun item => item.1.toBitVec)
          (fun item member => ⟨item, member, rfl⟩) _
      rw [outside physical (by rintro _ ⟨item, member, rfl⟩; exact away item (List.mem_cons_of_mem _ member) (apart item member))]
      unfold storeByte
      rw [writeAt, Std.ExtHashMap.getElem?_insert, if_pos (beq_self_eq_true _)]
    · exact ih ((List.mem_cons.mp present).resolve_left (Ne.symm first)) restUnique
        (fun item member => away item (List.mem_cons_of_mem _ member)) _

theorem receivePayload {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before trap : RunState}
    (entry : Entry place table socket deadline initial)
    (ready : ReceiveReady place initial original socket before trap)
    {reply : ReceiveCompletion} {packet : Datagram} (received : reply.reply = .transferred packet)
    (i : Fin (packet.bytes.take packetCapacity).length) :
    (receiveMemory place trap.machine reply)[(place.backing (eventAddress initial (56 + i.val))).toNat]? =
      some (packet.bytes.take packetCapacity)[i].toBitVec := by
  let bytes := packet.bytes.take packetCapacity
  let call := receiveCall place trap.machine
  let address := fun j => call.buffer + BitVec.ofNat 64 j
  let physical := place.backing (eventAddress initial (56 + i.val))
  have width : bytes.length ≤ packetCapacity := by simp only [bytes, List.length_take]; exact Nat.min_le_left ..
  have iFits : i.val < packetCapacity := Nat.lt_of_lt_of_le i.isLt width
  have same (j : Nat) : address j = eventAddress initial (56 + j) := by
    unfold address call
    rw [ready.buffer]
    exact eventOffset 56 j
  have saved (j : Nat) (hj : j < packetCapacity) :
      (eventStorage initial).Contains (address j) := by
    have bound : 56 + packetCapacity ≤ eventCapacity := by decide
    rw [same]
    have inStorage := eventSpan entry (offset := 56) bound j hj
    rw [eventOffset] at inStorage
    exact inStorage
  let payload := (bytes.zipIdx).foldl (fun m (item : UInt8 × Nat) =>
    storeByte place m (address item.2) item.1.toBitVec) trap.machine.mem
  have listed : (bytes[i], i.val) ∈ bytes.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩
  have unique : ((bytes.zipIdx).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have written : payload[physical.toNat]? = some bytes[i].toBitVec := by
    apply foldPayloadByte (by rw [same]) listed unique
    intro item member different
    have jSmall : item.2 < bytes.length := by
      obtain ⟨byte, index⟩ := item
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at member
      exact member.1
    have jFits := Nat.lt_of_lt_of_le jSmall width
    have distinct : address item.2 ≠ address i := by
      intro equal
      have n := congrArg BitVec.toNat ((BitVec.add_right_inj call.buffer).mp equal)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show item.2 < 2^64 by change item.2 < 1280 at jFits; omega),
        Nat.mod_eq_of_lt (show i.val < 2^64 by change i.val < 1280 at iFits; omega)] at n
      exact different n
    unfold physical
    rw [← same]
    exact entry.scratchAliases _ _
      ⟨eventStorage initial, by simp [writableRegions], saved _ jFits⟩
      ⟨eventStorage initial, by simp [writableRegions], saved _ iFits⟩ distinct
  let allowed := fun v => InSpan call.sender senderCapacity v ∨ InSpan call.lengthWord 4 v
  let sender := storePartial place payload call.sender reply.senderBytes
  have remaining : Outside place allowed payload (receiveMemory place trap.machine reply) := by
    have senderOnly : Outside place allowed payload sender :=
      Outside.storePartial (a := call.sender) (fun j hj => Or.inl ⟨j, hj, rfl⟩) _ reply.senderBytes
    unfold receiveMemory
    rw [received]
    change Outside place allowed payload (reply.senderLength.elim sender (fun n => storeWord place sender call.lengthWord 4 n))
    cases result : reply.senderLength with
    | none => exact senderOnly
    | some len =>
      exact senderOnly.trans (Outside.storeWord (a := call.lengthWord) (n := 4)
        (fun j hj => Or.inr ⟨j, hj, rfl⟩) sender len)
  have disjoint : ∀ addr, allowed addr → place.backing addr ≠ physical := by
    intro a affected
    have inEvent : (eventStorage initial).Contains (eventAddress initial (56 + i.val)) := by
      rw [← same]
      exact saved _ iFits
    have inStack : (frame initial).Contains a := by
      rcases affected with ⟨j, hj, eq⟩ | ⟨j, hj, eq⟩
      · unfold call at eq
        rw [ready.sender] at eq
        rw [eq]
        exact frameSpan entry (offset := 80) (width := 128) (by decide) j hj
      · unfold call at eq
        rw [ready.length] at eq
        rw [eq]
        exact frameSpan entry (offset := 208) (width := 4) (by decide) j hj
    exact entry.scratchAliases _ _
      ⟨frame initial, by simp [writableRegions], inStack⟩
      ⟨eventStorage initial, by simp [writableRegions], inEvent⟩
      (fun equal => entry.distinctScratch _ inStack (equal ▸ inEvent))
  exact (remaining physical disjoint).trans written

def PayloadImage (place : Placement) (initial state : Machine) (bytes : List UInt8) : Prop :=
  ∀ i : Fin bytes.length, ByteAt place state (eventAddress initial (56 + i.val)) bytes[i]

def SenderImage (place : Placement) (initial state : Machine)
    (sender : Discv5.ENREndpoint.Endpoint) : Prop :=
  Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint (endpointPlacement place state) state
    (endpointPointer initial) = sender

theorem SenderImage.transfer {place : Placement} {initial before after : Machine}
    {sender : Discv5.ENREndpoint.Endpoint} (image : SenderImage place initial before sender)
    (same : ∀ i < 32,
      after.mem[(place.backing (eventAddress initial 16 + BitVec.ofNat 64 i)).toNat]? =
      before.mem[(place.backing (eventAddress initial 16 + BitVec.ofNat 64 i)).toNat]?) :
    SenderImage place initial after sender := by
  have word (off : Nat) (small : off + 8 ≤ 32) :
      mappedBytes (memoryView place after) (endpointPointer initial + BitVec.ofNat 64 off) 8 =
      mappedBytes (memoryView place before) (endpointPointer initial + BitVec.ofNat 64 off) 8 := by
    apply mappedChildren
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same (off + i) (by omega)
  unfold SenderImage Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint at image ⊢
  change (⟨mappedBytes (memoryView place after) (endpointPointer initial) 8,
    mappedBytes (memoryView place after) (endpointPointer initial + 8#64) 8,
    mappedBytes (memoryView place after) (endpointPointer initial + 16#64) 8,
    mappedBytes (memoryView place after) (endpointPointer initial + 24#64) 8⟩ : Discv5.ENREndpoint.Endpoint) = _
  have first := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  exact image

theorem PayloadImage.transfer {place : Placement} {initial before after : Machine} {bytes : List UInt8}
    (image : PayloadImage place initial before bytes)
    (same : ∀ i < bytes.length,
      after.mem[(place.backing (eventAddress initial 56 + BitVec.ofNat 64 i)).toNat]? =
      before.mem[(place.backing (eventAddress initial 56 + BitVec.ofNat 64 i)).toNat]?) :
    PayloadImage place initial after bytes := by
  intro i
  have sameByte := same i.val i.isLt
  rw [eventOffset] at sameByte
  have val := image i
  unfold ByteAt memoryView at val ⊢
  exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) sameByte).trans val

theorem endpointPayload {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before trap state : RunState}
    {reply : ReceiveCompletion} {packet : Datagram} (entry : Entry place table socket deadline initial)
    (ready : ReceiveReady place initial original socket before trap)
    (endpoint : EndpointExit place initial original trap.machine before reply packet state)
    (received : reply.reply = .transferred packet) :
    PayloadImage place initial state.machine (packet.bytes.take packetCapacity) := by
  intro i
  unfold ByteAt memoryView
  have before := receivePayload entry ready received i
  have bound : 56 + (packet.bytes.take packetCapacity).length ≤ eventCapacity := by
    have limit := Nat.min_le_left packetCapacity packet.bytes.length
    rw [← List.length_take] at limit
    change 56 + (packet.bytes.take packetCapacity).length ≤ 1336
    change (packet.bytes.take packetCapacity).length ≤ 1280 at limit
    omega
  let physical := place.backing (eventAddress initial (56 + i.val))
  have disjoint : ¬Discv5.ShellEndpoint.LinuxRISCV64.Owned (endpointPlacement place state.machine)
      (endpointPointer initial) physical := by
    rintro ⟨v, mem, alias⟩
    have valid := entry.valid (eventStorage initial) (by simp [writableRegions])
    obtain ⟨j, hj, eq⟩ := (region_offset_exists
      (show (Discv5.ShellEndpoint.LinuxRISCV64.output (endpointPointer initial)).Valid from by
        have base := valid
        change (eventStorage initial).base.toNat + eventCapacity ≤ 2^64 at base
        change ((eventStorage initial).base + 16#64).toNat + 32 ≤ 2^64
        rw [BitVec.toNat_add]
        change ((eventStorage initial).base.toNat + 16) % 2^64 + 32 ≤ 2^64
        have cap : eventCapacity = 1336 := rfl
        rw [Nat.mod_eq_of_lt (by omega)]
        omega) mem)
    have apart : v ≠ eventAddress initial (56 + i.val) := by
      rw [eq, ← eventOffset]
      exact eventOffsetsDistinct (left := 16) (right := 56) (wl := 32)
        (wr := (packet.bytes.take packetCapacity).length) (by decide) bound (Or.inl (by decide)) hj i.isLt
    have payload := eventSpan entry (offset := 56) bound i.val i.isLt
    rw [eventOffset] at payload
    exact entry.scratchAliases _ _ (endpointWrite entry mem)
      ⟨eventStorage initial, by simp [writableRegions], payload⟩ apart alias
  have same := endpoint.outsideEndpoint physical disjoint
  change (state.machine.mem[physical.toNat]?).getD 0 = _
  rw [same, before]
  rfl

end Discv5.ShellReceive.RISCV64.Linux
