import Proofs.Discv5EmitFoundX86_64Emit

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress writeN_outside read_write_word read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
open Discv5.Copy.X86_64 (readBytes readBytes_length)
attribute [local irreducible] byteList
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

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
  have room : Action.bufferHeader + Discv5.Action.X86_64.used s + (length (cachedLength s)) ≤ Discv5.Action.X86_64.capacity s := by
    unfold Fits at fits
    omega
  have pos : 0 < (length (cachedLength s)) := by have h := (record_length_bounds (cachedLength s)).1; omega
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


theorem published_preserved {g : Grants} {actual : Nat} {s v w z : Cpu}
    {idEvents dataEvents : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base)
    (recordOut : w.regs.r12 = (actionBytes s).base)
    (recordLength : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (idDone : Copied (idEntryState s v) w idEvents)
    (dataDone : Copied (recordEntryState s w) z dataEvents)
    (a : Address) (stackApart : ¬ (stack s).Contains a)
    (noId : a.toNat < (actionBytes s).base.toNat + 16 ∨
      (actionBytes s).base.toNat + 48 ≤ a.toNat)
    (noLength : a.toNat < (actionBytes s).base.toNat + 48 ∨
      (actionBytes s).base.toNat + 56 ≤ a.toNat)
    (noData : a.toNat < (actionBytes s).base.toNat + 56 ∨
      (actionBytes s).base.toNat + 56 + cachedLength s ≤ a.toNat) :
    z.mem.read a = v.mem.read a := by
  let dst := (actionBytes s).base
  change a.toNat < dst.toNat + 16 ∨ dst.toNat + 48 ≤ a.toNat at noId
  change a.toNat < dst.toNat + 48 ∨ dst.toNat + 56 ≤ a.toNat at noLength
  change a.toNat < dst.toNat + 56 ∨ dst.toNat + 56 + cachedLength s ≤ a.toNat at noData
  have min := (record_length_bounds (cachedLength s)).1
  have dstNat (off : Nat) (hi : off < length (cachedLength s)) :
      (dst + BitVec.ofNat 64 off).toNat = dst.toNat + off := by
    have valid := action_valid entry fits
    change dst.toNat + length (cachedLength s) ≤ 2^64 at valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show dst.toNat + off < 2^64 by omega)]
  have skipId : ¬(Discv5.Copy.X86_64.destination (idEntryState s v)).Contains a := by
    intro h
    unfold Discv5.Copy.X86_64.destination at h
    change ((idEntryState s v).regs.rdi).toNat ≤ a.toNat ∧
      a.toNat < ((idEntryState s v).regs.rdi).toNat + 32 at h
    rw [id_dest out] at h
    change (dst + BitVec.ofNat 64 16).toNat ≤ _ ∧ _ at h
    rw [dstNat 16 (by omega)] at h
    omega
  have skipData : ¬(Discv5.Copy.X86_64.destination (recordEntryState s w)).Contains a := by
    intro h
    unfold Discv5.Copy.X86_64.destination at h
    change ((recordEntryState s w).regs.rdi).toNat ≤ a.toNat ∧
      a.toNat < ((recordEntryState s w).regs.rdi).toNat + w.regs.rbp.toNat at h
    rw [record_dest recordOut, recordLength] at h
    change (dst + BitVec.ofNat 64 56).toNat ≤ a.toNat ∧ a.toNat < (dst + BitVec.ofNat 64 56).toNat + cachedLength s at h
    by_cases empty : cachedLength s = 0
    · omega
    · rw [dstNat 56 (by omega)] at h
      omega
  have skipSlot (m : Mem) (ret : Address) :
      (m.writeSize .q (spillAddress s 8) ret).read a = m.read a := by
    apply writeN_outside
    intro i hi same
    exact stackApart (same ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)
  have skipLength : (v.mem.writeSize .q (dst + 48#64) v.regs.rbp).read a = v.mem.read a := by
    apply writeN_outside
    intro i hi same
    have h : ((dst + 48#64) + BitVec.ofNat 64 i).toNat = dst.toNat + (48+i) := by
      rw [BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add, dstNat]
      change i < 8 at hi
      omega
    change i < 8 at hi
    rw [← same] at h
    omega
  rw [dataDone.outside a skipData]
  change (w.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
  rw [skipSlot, idDone.outside a skipId]
  change ((lengthStore s v).mem.writeSize .q (spillAddress s 8) (idResume s.rip)).read a = _
  rw [skipSlot, stored_memory out, skipLength]

theorem published_edges {g : Grants} {actual : Nat} {s v w z : Cpu}
    {idEvents dataEvents : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base)
    (recordOut : w.regs.r12 = (actionBytes s).base)
    (recordLength : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (idDone : Copied (idEntryState s v) w idEvents)
    (dataDone : Copied (recordEntryState s w) z dataEvents)
    (used : v.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.X86_64.used s + length (cachedLength s)))
    (header : ∀ i < length (cachedLength s), v.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.X86_64.used s, length (cachedLength s),
        Discv5.Action.X86_64.used s + length (cachedLength s), kind⟩ : Action.Reservation).byte i) :
    z.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.X86_64.used s + length (cachedLength s)) ∧
    (∀ i < 16, z.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.X86_64.used s, length (cachedLength s),
        Discv5.Action.X86_64.used s + length (cachedLength s), kind⟩ : Action.Reservation).byte i) ∧
    (∀ i, 56 + cachedLength s ≤ i → i < length (cachedLength s) →
      z.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) = 0) := by
  have min := (record_length_bounds (cachedLength s)).1
  let dst := (actionBytes s).base
  have dstNat (off : Nat) (hi : off < length (cachedLength s)) :
      (dst + BitVec.ofNat 64 off).toNat = dst.toNat + off := by
    have valid := action_valid entry fits
    change dst.toNat + length (cachedLength s) ≤ 2^64 at valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show dst.toNat + off < 2^64 by omega)]
  have dstEq : dst.toNat = (actionBytes s).base.toNat := rfl
  have notStack {a : Address} (h : (Discv5.Action.X86_64.loan s).Contains a) : ¬(stack s).Contains a :=
    (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a h
  refine ⟨?_, ?_, ?_⟩
  · rw [← used]
    apply read_word_unchanged
    intro i hi
    let a := (usedWord s).base + BitVec.ofNat 64 i
    have before : (usedWord s).base.toNat + 8 ≤ dst.toNat := count_offset entry fits
    have small : a.toNat < dst.toNat := by
      have q := (usedWord s).base.isLt
      have nat := dst.isLt
      unfold a
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show (usedWord s).base.toNat + i < 2^64 by omega)]
      omega
    have loan := count_in_loan entry a (by
      have extent : (usedWord s).Valid := by change (usedWord s).base.toNat + 8 ≤ 2^64; have := dst.isLt; omega
      exact offset_in extent hi)
    exact published_preserved entry fits out recordOut recordLength idDone dataDone a (notStack loan)
      (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  · intro i hi
    let a := dst + BitVec.ofNat 64 i
    have eqNat : a.toNat = dst.toNat + i := dstNat i (by omega)
    have loan := action_in_loan entry fits a (offset_in (action_valid entry fits) (by change i < length (cachedLength s); omega))
    exact (published_preserved entry fits out recordOut recordLength idDone dataDone a (notStack loan)
      (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans (header i (by omega))
  · intro i lower hi
    let a := dst + BitVec.ofNat 64 i
    have eqNat : a.toNat = dst.toNat + i := dstNat i hi
    have loan := action_in_loan entry fits a (offset_in (action_valid entry fits) hi)
    have value := header i hi
    unfold Action.Reservation.byte at value
    rw [if_neg (by omega : ¬i < 8), if_neg (by unfold Action.actionHeader; omega)] at value
    exact (published_preserved entry fits out recordOut recordLength idDone dataDone a (notStack loan)
      (.inr (by omega)) (.inr (by omega)) (.inr (by omega))).trans value

theorem published_data {g : Grants} {actual : Nat} {s w z : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} {encoded : ByteArray}
    (entry : Entry g actual s) (out : w.regs.r12 = (actionBytes s).base)
    (source : w.regs.rbx = byteList s)
    (offset : w.mem.readSize .q (offsetField s) = cachedOffset s)
    (lengthReg : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (size : encoded.size = cachedLength s)
    (cache : ∀ i < encoded.size, s.mem.read ((input s).base + BitVec.ofNat 64 i) = encoded[i]!.toBitVec)
    (frame : AuthorityFrame s (recordEntryState s w).mem)
    (done : Copied (recordEntryState s w) z events) :
    ∀ i < encoded.size, z.mem.read ((actionBytes s).base + BitVec.ofNat 64 (56 + i)) = encoded[i]!.toBitVec := by
  intro i hi
  have src : (recordEntryState s w).regs.rsi = (input s).base := by
    change w.mem.readSize .q (w.regs.rbx + 8#64) + w.regs.rbx = _
    rw [source, show byteList s + 8#64 = offsetField s from rfl, offset]
    change cachedOffset s + byteList s = byteList s + cachedOffset s
    exact BitVec.add_comm _ _
  have fit : i < cachedLength s := size ▸ hi
  have bytes := done.bytes
  rw [record_dest out, src, show (recordEntryState s w).regs.rdx.toNat = cachedLength s from congrArg BitVec.toNat lengthReg] at bytes
  have eq := congrArg (fun l : List (BitVec 8) => l[i]?) bytes
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
  have byte := Option.some.inj eq
  rw [read_index _ _ _ _ fit, read_index _ _ _ _ fit] at byte
  rw [show BitVec.ofNat 64 (56+i) = 56#64 + BitVec.ofNat 64 i from BitVec.ofNat_add 56 i, ← BitVec.add_assoc]
  exact byte.trans ((read_out_of_loan entry frame (input s) (by simp [readRegions]) _
    (offset_in (entry.readValid _ (by simp)) fit)).trans (cache i hi))

theorem published_identifier {g : Grants} {actual : Nat} {s v w z : Cpu}
    {idEvents dataEvents : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base) (source : v.regs.r15 = s.regs.rdi)
    (recordOut : w.regs.r12 = (actionBytes s).base)
    (recordLength : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (frame : AuthorityFrame s (idEntryState s v).mem)
    (idDone : Copied (idEntryState s v) w idEvents)
    (dataDone : Copied (recordEntryState s w) z dataEvents) :
    ∀ i < 32, z.mem.read ((actionBytes s).base + 16#64 + BitVec.ofNat 64 i) = idBytes s i := by
  intro i hi
  let dst := (actionBytes s).base
  let a := dst + 16#64 + BitVec.ofNat 64 i
  have addr : a = dst + BitVec.ofNat 64 (16+i) := by
    unfold a
    rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  have valid := action_valid entry fits
  have min := (record_length_bounds (cachedLength s)).1
  have nat : a.toNat = dst.toNat + 16+i := by
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16+i < 2^64 by omega),
      Nat.mod_eq_of_lt (show dst.toNat + (16+i) < 2^64 by change dst.toNat + length (cachedLength s) ≤ 2^64 at valid; omega)]
    omega
  have loan := action_in_loan entry fits a (addr ▸ offset_in valid (by change 16+i < length (cachedLength s); omega))
  have notStack : ¬ (stack s).Contains a := (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a loan
  have skip : ¬ (Discv5.Copy.X86_64.destination (recordEntryState s w)).Contains a := by
    intro h
    unfold Discv5.Copy.X86_64.destination at h
    change ((recordEntryState s w).regs.rdi).toNat ≤ a.toNat ∧
      a.toNat < ((recordEntryState s w).regs.rdi).toNat + w.regs.rbp.toNat at h
    rw [record_dest recordOut, recordLength] at h
    change (dst + 56#64).toNat ≤ a.toNat ∧ a.toNat < (dst + 56#64).toNat + cachedLength s at h
    by_cases empty : cachedLength s = 0
    · omega
    have dnat : (dst + 56#64).toNat = dst.toNat + 56 := by
      rw [BitVec.toNat_add_of_lt (show dst.toNat + 56 < 2^64 by
        change dst.toNat + length (cachedLength s) ≤ 2^64 at valid; omega)]
      rfl
    change (dst + 56#64).toNat ≤ a.toNat ∧ _ at h
    rw [dnat] at h
    omega
  have slot : (recordEntryState s w).mem.read a = w.mem.read a := by
    change (w.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
    apply writeN_outside
    intro j hj same
    exact notStack (same ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) j hj)
  have src : (idEntryState s v).regs.rsi = (idLoan s).base := by
    change v.regs.r15 + 2264#64 = _
    rw [source]
    rfl
  have bytes := idDone.bytes
  rw [id_dest out, src] at bytes
  change readBytes w.mem ((actionBytes s).base + 16#64) 32 = readBytes (idEntryState s v).mem (idLoan s).base 32 at bytes
  have eq := congrArg (fun l : List (BitVec 8) => l[i]?) bytes
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
  have byte := Option.some.inj eq
  rw [read_index _ _ _ _ hi, read_index _ _ _ _ hi] at byte
  exact (dataDone.outside a skip).trans (slot.trans (byte.trans
    (read_out_of_loan entry frame (idLoan s) (by simp [readRegions]) _
      (offset_in (entry.readValid _ (by simp)) hi))))

theorem published_length {g : Grants} {actual : Nat} {s v w z : Cpu}
    {idEvents dataEvents : List Discv5.Copy.X86_64.Observation} {encoded : ByteArray}
    (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base)
    (count : v.regs.rbp = s.mem.readSize .q (lengthField s))
    (recordOut : w.regs.r12 = (actionBytes s).base)
    (recordLength : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (size : encoded.size = cachedLength s)
    (idDone : Copied (idEntryState s v) w idEvents)
    (dataDone : Copied (recordEntryState s w) z dataEvents) :
    z.mem.readSize .q ((actionBytes s).base + 48#64) = BitVec.ofNat 64 encoded.size := by
  let dst := (actionBytes s).base
  have value : s.mem.readSize .q (lengthField s) = BitVec.ofNat 64 encoded.size := by
    rw [size]
    unfold cachedLength
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change z.mem.readSize .q (dst + 48#64) = _
  rw [← value, ← count, ← read_write_word v.mem (dst + 48#64) v.regs.rbp]
  apply read_word_unchanged
  intro i hi
  let a := dst + 48#64 + BitVec.ofNat 64 i
  have addr : a = dst + BitVec.ofNat 64 (48+i) := by
    unfold a
    rw [BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
  have min := (record_length_bounds (cachedLength s)).1
  have valid := action_valid entry fits
  have nat : a.toNat = dst.toNat + (48+i) := by
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 48+i < 2^64 by omega),
      Nat.mod_eq_of_lt (show dst.toNat + (48+i) < 2^64 by change dst.toNat + length (cachedLength s) ≤ 2^64 at valid; omega)]
  have loan := action_in_loan entry fits a (addr ▸ offset_in valid (by change 48+i < length (cachedLength s); omega))
  have notStack : ¬ (stack s).Contains a := (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 a loan
  have dst16 : (dst + 16#64).toNat = dst.toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (show dst.toNat + 16 < 2^64 by change dst.toNat + length (cachedLength s) ≤ 2^64 at valid; omega)]
    rfl
  have skipId : ¬ (Discv5.Copy.X86_64.destination (idEntryState s v)).Contains a := by
    intro h
    unfold Discv5.Copy.X86_64.destination at h
    change ((idEntryState s v).regs.rdi).toNat ≤ a.toNat ∧ a.toNat < ((idEntryState s v).regs.rdi).toNat + 32 at h
    rw [id_dest out] at h
    change (dst + 16#64).toNat ≤ a.toNat ∧ _ at h
    rw [dst16] at h
    omega
  have skipData : ¬ (Discv5.Copy.X86_64.destination (recordEntryState s w)).Contains a := by
    intro h
    unfold Discv5.Copy.X86_64.destination at h
    change ((recordEntryState s w).regs.rdi).toNat ≤ a.toNat ∧ a.toNat < ((recordEntryState s w).regs.rdi).toNat + w.regs.rbp.toNat at h
    rw [record_dest recordOut, recordLength] at h
    change (dst + 56#64).toNat ≤ a.toNat ∧ a.toNat < (dst + 56#64).toNat + cachedLength s at h
    by_cases empty : cachedLength s = 0
    · omega
    have dst56 : (dst + 56#64).toNat = dst.toNat + 56 := by
      rw [BitVec.toNat_add_of_lt (show dst.toNat + 56 < 2^64 by change dst.toNat + length (cachedLength s) ≤ 2^64 at valid; omega)]
      rfl
    rw [dst56] at h
    omega
  have skipSlot (m : Mem) (ret : Address) : (m.writeSize .q (spillAddress s 8) ret).read a = m.read a := by
    apply writeN_outside
    intro j hj same
    exact notStack (same ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) j hj)
  rw [dataDone.outside a skipData]
  change (w.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
  rw [skipSlot, idDone.outside a skipId]
  change ((lengthStore s v).mem.writeSize .q (spillAddress s 8) (idResume s.rip)).read a = _
  rw [skipSlot, stored_memory out]

theorem published_record {g : Grants} {actual : Nat} {s v w z : Cpu}
    {idEvents dataEvents : List Discv5.Copy.X86_64.Observation} {encoded : ByteArray}
    (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base) (idSource : v.regs.r15 = s.regs.rdi)
    (count : v.regs.rbp = s.mem.readSize .q (lengthField s))
    (recordOut : w.regs.r12 = (actionBytes s).base) (source : w.regs.rbx = byteList s)
    (offset : w.mem.readSize .q (offsetField s) = cachedOffset s)
    (recordLength : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (size : encoded.size = cachedLength s)
    (cache : ∀ i < encoded.size, s.mem.read ((input s).base + BitVec.ofNat 64 i) = encoded[i]!.toBitVec)
    (used : v.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.X86_64.used s + length (cachedLength s)))
    (header : ∀ i < length (cachedLength s), v.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) =
      (⟨Action.bufferHeader + Discv5.Action.X86_64.used s, length (cachedLength s),
        Discv5.Action.X86_64.used s + length (cachedLength s), kind⟩ : Action.Reservation).byte i)
    (idFrame : AuthorityFrame s (idEntryState s v).mem)
    (dataFrame : AuthorityFrame s (recordEntryState s w).mem)
    (idDone : Copied (idEntryState s v) w idEvents)
    (dataDone : Copied (recordEntryState s w) z dataEvents) :
    Published s ⟨⟨Action.bufferHeader + Discv5.Action.X86_64.used s, length (cachedLength s),
      Discv5.Action.X86_64.used s + length (cachedLength s), kind⟩, idBytes s, encoded⟩ z := by
  have edges := published_edges entry fits out recordOut recordLength idDone dataDone used header
  refine ⟨edges.1, edges.2.1, published_identifier entry fits out idSource recordOut recordLength idFrame idDone dataDone,
    published_length entry fits out count recordOut recordLength size idDone dataDone, ?_, ?_⟩
  · exact published_data entry recordOut source offset recordLength size cache dataFrame dataDone
  · intro i lower hi
    rw [size] at lower hi
    exact edges.2.2 i lower hi

theorem emitted_intact {g : Grants} {actual : Nat} {s v w z : Cpu}
    {idEvents dataEvents : List Discv5.Copy.X86_64.Observation}
    (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base)
    (recordOut : w.regs.r12 = (actionBytes s).base)
    (recordLength : w.regs.rbp = s.mem.readSize .q (lengthField s))
    (memory : ∀ a, ¬(actionStack s).Contains a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
      v.mem.read a = (actionEntryState s).mem.read a)
    (idDone : Copied (idEntryState s v) w idEvents)
    (dataDone : Copied (recordEntryState s w) z dataEvents) :
    ∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → z.mem.read a = s.mem.read a := by
  intro a noStack noOutput noCount
  have skipSlot (m : Mem) (ret : Address) : (m.writeSize .q (spillAddress s 8) ret).read a = m.read a := by
    apply writeN_outside
    intro j hj same
    exact noStack (.inl (same ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) j hj))
  rw [dataDone.outside a (fun hit => noOutput (record_destination_subset entry fits recordOut recordLength a hit))]
  change (w.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)).read a = _
  rw [skipSlot, idDone.outside a (fun hit => noOutput (id_destination_subset entry fits out a hit))]
  change ((lengthStore s v).mem.writeSize .q (spillAddress s 8) (idResume s.rip)).read a = _
  rw [skipSlot, stored_memory out]
  have storeOut : (v.mem.writeSize .q ((actionBytes s).base + 48#64) v.regs.rbp).read a = v.mem.read a := by
    apply writeN_outside
    intro i hi same
    have inside : (actionBytes s).Contains (((actionBytes s).base + 48#64) + BitVec.ofNat 64 i) :=
      group_span (action_valid entry fits) (off := 48) (n := 8) (by change 48 + 8 ≤ length (cachedLength s); have := (record_length_bounds (cachedLength s)).1; omega) i hi
    exact noOutput (same ▸ inside)
  rw [storeOut]
  exact (memory a (fun hit => noStack (.inr hit)) noOutput noCount).trans
    (action_frame entry a (fun hit => noStack (.inl hit)))

end Discv5.EmitFound.X86_64
