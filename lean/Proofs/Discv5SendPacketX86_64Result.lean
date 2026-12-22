import Proofs.Discv5SendPacketX86_64Deterministic

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
open Discv5.Copy.X86_64 (readBytes readBytes_length)

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

private theorem read_index (m : Mem) (base : Address) (n i : Nat) (fits : i < n) :
    (readBytes m base n)[i]'(by rwa [readBytes_length]) = m.read (base + BitVec.ofNat 64 i) := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (readBytes m (base + 1#64) n)[i]'(by rw [readBytes_length]; omega) = m.read (base + BitVec.ofNat 64 (i + 1))
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.add_comm 1 i]

theorem count_offset {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (fits : Fits s) :
    (usedWord s).base.toNat + 8 ≤ (actionBytes s).base.toNat := by
  have cap := loan_valid entry
  change (Discv5.Action.X86_64.buffer s).toNat + Discv5.Action.X86_64.capacity s ≤ 2^64 at cap
  have bound := entry.usedFits
  rw [← entry.capacityHeader] at bound
  have room : Action.bufferHeader + Discv5.Action.X86_64.used s + (length (packetLength s)) ≤ Discv5.Action.X86_64.capacity s := by
    unfold Fits at fits
    omega
  have pos : 0 < (length (packetLength s)) := by have h := (packet_length_bounds (packetLength s)).1; omega
  have small : Action.bufferHeader + Discv5.Action.X86_64.used s < 2^64 := by omega
  have before : (Discv5.Action.X86_64.buffer s).toNat + (Action.bufferHeader + Discv5.Action.X86_64.used s) < 2^64 :=
    by omega
  unfold Action.bufferHeader at bound
  change (Discv5.Action.X86_64.buffer s + 16#64).toNat + 8 ≤
    (Discv5.Action.X86_64.buffer s + BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.X86_64.used s)).toNat
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt before]
  change ((Discv5.Action.X86_64.buffer s).toNat + 16) % 2^64 + 8 ≤ _
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold Action.bufferHeader
  omega

theorem copy_byte {g : Grants} {c t : Cpu} {trace : List Discv5.Copy.X86_64.Observation}
    (copy : CheckedCopy) (entry : Discv5.Copy.X86_64.Entry (copyGrants g) c)
    (done : Discv5.Copy.X86_64.Completed c t trace) (i : Nat) (inside : i < c.regs.rdx.toNat) :
    t.mem.read (c.regs.rdi + BitVec.ofNat 64 i) = c.mem.read (c.regs.rsi + BitVec.ofNat 64 i) := by
  have bytes := (copy.reference (copyGrants g) c t trace entry done).1
  have point := congrArg (fun l : List (BitVec 8) => l[i]?) bytes
  change (readBytes t.mem c.regs.rdi c.regs.rdx.toNat)[i]? =
    (readBytes c.mem c.regs.rsi c.regs.rdx.toNat)[i]? at point
  rw [List.getElem?_eq_getElem (by rwa [readBytes_length]),
    List.getElem?_eq_getElem (by rwa [readBytes_length])] at point
  have byte := Option.some.inj point
  rwa [read_index _ _ _ _ inside, read_index _ _ _ _ inside] at byte

theorem byte_address {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (i : Nat) (within : i < length (packetLength s)) :
    ((actionBytes s).base + BitVec.ofNat 64 i).toNat = (actionBytes s).base.toNat + i := by
  have valid := action_valid entry fits
  change (actionBytes s).base.toNat + length (packetLength s) ≤ 2^64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (actionBytes s).base.toNat + i < 2^64 by omega)]

theorem no_write_at {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (off n : Nat) (fitsBytes : off + n ≤ length (packetLength s)) (a : Address)
    (away : a.toNat < (actionBytes s).base.toNat + off ∨ (actionBytes s).base.toNat + off + n ≤ a.toNat) :
    ¬(Region.mk ((actionBytes s).base + BitVec.ofNat 64 off) n).Contains a := by
  intro inside
  change ((actionBytes s).base + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
    a.toNat < ((actionBytes s).base + BitVec.ofNat 64 off).toNat + n at inside
  have positive : n > 0 := by omega
  rw [byte_address entry fits off (by omega)] at inside
  omega

theorem no_length_write {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r13 = (actionBytes s).base) (a : Address)
    (away : a.toNat < (actionBytes s).base.toNat + 48 ∨ (actionBytes s).base.toNat + 56 ≤ a.toNat) :
    (lengthStored s v).mem.read a = v.mem.read a := by
  change (v.mem.writeSize .q (v.regs.r13 + 48#64) v.regs.r12).read a = _
  rw [out]
  apply writeN_outside
  intro i hi eq
  have extent := (packet_length_bounds (packetLength s)).1
  have valid := action_valid entry fits
  have regionValid : (Region.mk ((actionBytes s).base + BitVec.ofNat 64 48) 8).Valid := by
    change ((actionBytes s).base + BitVec.ofNat 64 48).toNat + 8 ≤ 2^64
    rw [byte_address entry fits 48 (by omega)]
    change (actionBytes s).base.toNat + length (packetLength s) ≤ 2^64 at valid
    omega
  exact no_write_at entry fits 48 8 (by omega) a away (eq ▸ offset_in regionValid hi)

theorem accepted_result {g : Grants} {actual : Nat} {s t : Cpu} {trace : Transcript}
    {destination : Discv5.SendPacket.Destination} {padding : Fin 32 → UInt8} {packet : ByteArray}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry g actual s)
    (fits : Fits s) (run : Accepted g s trace t) (data : Inputs s destination padding packet) :
    Result s t destination padding packet := by
  let v := run.actionOut
  let w := run.endpointOut
  let c := endpointEntryState s v
  let d := packetEntryState s w
  have out := run.allocation
  have ptr := run.outputReg
  have len := run.packetLengthReg
  have shape := packet_length_bounds (packetLength s)
  have header := (checked_result entry
    (action.reference g actual (actionEntryState s) v trace.action (action_entry entry) run.actionRun)).2
  rw [if_pos fits] at header
  have eFrame := (copy.memorySafety (copyGrants g) c w trace.endpointCopy run.firstEntry run.firstRun).2
  have pFrame := (copy.memorySafety (copyGrants g) d run.packetOut trace.copy run.secondEntry run.secondRun).2
  have eRegion := endpoint_copy_destination out
  have pRegion := packet_copy_destination ptr len
  have keepsE (a : Address) (stack : ¬(stack s).Contains a)
      (outside : ¬(Discv5.Copy.X86_64.destination c).Contains a) :
      w.mem.read a = v.mem.read a :=
    keeps_call_byte (s := s) (v := endpointArgs s v) (w := w) (resume := endpointResume s.rip)
      a eFrame outside (call_slot_outside entry stack)
  have keepsP (a : Address) (stack : ¬(stack s).Contains a)
      (outside : ¬(Discv5.Copy.X86_64.destination d).Contains a) :
      t.mem.read a = (lengthStored s w).mem.read a := by
    rw [run.finalMem]
    exact keeps_call_byte (s := s) (v := packetArgs s w) (w := run.packetOut) (resume := packetResume s.rip)
      a pFrame outside (call_slot_outside entry stack)
  let base := (actionBytes s).base
  have missE (a : Address) (away : a.toNat < base.toNat + 16 ∨ base.toNat + 48 ≤ a.toNat) :
      ¬(Discv5.Copy.X86_64.destination c).Contains a := by
    rw [eRegion]
    exact no_write_at entry fits 16 32 (by omega) a away
  have missP (a : Address) (away : a.toNat < base.toNat + 56 ∨
      base.toNat + 56 + packetLength s ≤ a.toNat) :
      ¬(Discv5.Copy.X86_64.destination d).Contains a := by
    rw [pRegion]
    exact no_write_at entry fits 56 (packetLength s) shape.1 a away
  have preserve (a : Address) (stack : ¬(stack s).Contains a)
      (outsideE : ¬(Discv5.Copy.X86_64.destination c).Contains a)
      (outsideP : ¬(Discv5.Copy.X86_64.destination d).Contains a)
      (outsideLength : a.toNat < base.toNat + 48 ∨ base.toNat + 56 ≤ a.toNat) :
      t.mem.read a = v.mem.read a :=
    (keepsP a stack outsideP).trans ((no_length_write entry fits ptr a outsideLength).trans
      (keepsE a stack outsideE))
  have spanE := endpoint_copy_span entry fits out
  have spanP := packet_copy_span entry fits ptr len
  have nonstack (a : Address) (loan : (Discv5.Action.X86_64.loan s).Contains a) :
      ¬(stack s).Contains a := (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a loan
  have actionOwned (i : Nat) (inside : i < length (packetLength s)) :
      ¬(stack s).Contains (base + BitVec.ofNat 64 i) :=
    nonstack _ (action_in_loan entry fits _ (offset_in (action_valid entry fits) inside))
  unfold Result reference
  rw [data.packetLength, Action.reference_fits fits]
  dsimp only [Option.map]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← header.2.1]
    apply read_word_unchanged
    intro i hi
    let a := (usedWord s).base + BitVec.ofNat 64 i
    have endCount : (usedWord s).base.toNat + 8 ≤ base.toNat := count_offset entry fits
    have baseLt := base.isLt
    have aSmall : a.toNat < base.toNat := by
      unfold a
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
      omega
    have valid : (usedWord s).Valid := by
      change (usedWord s).base.toNat + 8 ≤ 2^64
      omega
    exact preserve a (nonstack a (count_in_loan entry _ (offset_in valid hi)))
      (missE a (.inl (by omega))) (missP a (.inl (by omega))) (.inl (by omega))
  · intro i hi
    change i < 16 at hi
    let a := base + BitVec.ofNat 64 i
    have inside : i < length (packetLength s) := by omega
    have eq : a.toNat = base.toNat + i := byte_address entry fits i inside
    exact (preserve a (actionOwned i inside) (missE a (.inl (by omega))) (missP a (.inl (by omega)))
      (.inl (by omega))).trans (header.2.2.1 i inside)
  · intro i
    let a := base + BitVec.ofNat 64 (16 + i.val)
    have small := i.isLt
    have inside : 16 + i.val < length (packetLength s) := by omega
    have eq : a.toNat = base.toNat + (16 + i.val) := byte_address entry fits _ inside
    have eByte := copy_byte copy run.firstEntry run.firstRun i.val (show i.val < 32 from small)
    have eAddress : c.regs.rdi + BitVec.ofNat 64 i.val = a := by
      change (v.regs.rax + 16#64) + BitVec.ofNat 64 i.val = _
      rw [out, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [eAddress, show c.regs.rsi = (endpoint s).base from run.endpointSource] at eByte
    have src := read_out_of_loan entry (call_frame (v := endpointArgs s v) entry (endpointResume s.rip) run.firstFrame)
      (endpoint s) (by simp [readRegions]) _ (offset_in (entry.readValid _ (by simp)) small)
    have beforeLength : a.toNat < base.toNat + 48 := by omega
    exact (keepsP a (actionOwned _ inside) (missP a (.inl (by omega)))).trans
      ((no_length_write entry fits ptr a (.inl beforeLength)).trans
        (eByte.trans (src.trans (data.endpointBytes i))))
  · have stored : s.mem.readSize .q (lengthField s) = BitVec.ofNat 64 packet.size := by
      rw [data.packetLength]
      unfold packetLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change t.mem.readSize .q (base + 48#64) = _
    rw [← stored]
    have written : (lengthStored s w).mem.readSize .q (base + 48#64) = s.mem.readSize .q (lengthField s) := by
      change (w.mem.writeSize .q (w.regs.r13 + 48#64) w.regs.r12).readSize .q (base + 48#64) = _
      rw [ptr, len, read_write_word]
    rw [← written]
    apply read_word_unchanged
    intro i hi
    let a := base + 48#64 + BitVec.ofNat 64 i
    have same : a = base + BitVec.ofNat 64 (48+i) := by
      unfold a
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside : 48 + i < length (packetLength s) := by omega
    have eq : a.toNat = base.toNat + (48+i) := same ▸ byte_address entry fits _ inside
    exact keepsP a (same ▸ actionOwned _ inside) (missP a (.inl (by omega)))
  · intro i hi
    have within : i < packetLength s := data.packetLength ▸ hi
    have byte := copy_byte copy run.secondEntry run.secondRun i (show i < w.regs.r12.toNat by
      rw [len]
      exact within)
    have addr : d.regs.rdi + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (56+i) := by
      change (w.regs.r13 + 56#64) + BitVec.ofNat 64 i = _
      rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have source : d.regs.rsi = (input s).base := by
      change w.regs.rbp + 24#64 = _
      rw [run.packetBaseReg]
      rfl
    rw [addr, source] at byte
    have src := read_out_of_loan entry
      (call_frame (v := packetArgs s w) entry (packetResume s.rip) (payload_frame entry fits run.secondFrame ptr))
      (input s) (by simp [readRegions]) _ (offset_in (entry.readValid _ (by simp)) within)
    rw [run.finalMem]
    exact byte.trans (src.trans (data.packetBytes i hi))
  · intro i lower within
    change 56 + packet.size ≤ i at lower
    rw [data.packetLength] at lower within
    let a := base + BitVec.ofNat 64 i
    have eq : a.toNat = base.toNat + i := byte_address entry fits _ within
    have zero := header.2.2.1 i within
    unfold Action.Reservation.byte at zero
    rw [if_neg (by omega : ¬i < 8), if_neg (by unfold Action.actionHeader; omega)] at zero
    exact (preserve a (actionOwned _ within) (missE a (.inr (by omega))) (missP a (.inr (by omega)))
      (.inr (by omega))).trans zero
  · intro a localOut actionOut countOut
    exact (keepsP a (fun h => localOut (.inl h)) (fun h => actionOut (spanP a h))).trans
      ((length_store_keeps entry fits ptr actionOut).trans
        ((keepsE a (fun h => localOut (.inl h)) (fun h => actionOut (spanE a h))).trans
          ((header.2.2.2 a (fun h => localOut (.inr h)) actionOut countOut).trans
            (action_frame entry a (fun h => localOut (.inl h))))))

end Discv5.SendPacket.X86_64
