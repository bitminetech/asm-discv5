import ImportedProofs.Discv5MessageDecrypt.X86_64.PrepareCopy

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.X86_64.Linked (LinkedReplay)

theorem write64_outside {m : Mem} {region : Region} {p value : Val} {off : Nat}
    (valid : region.Valid) (fits : off + 8 ≤ region.bytes) (outside : ¬region.Contains p) :
    (m.writeSize .q (region.base + BitVec.ofNat 64 off) value).read p = m.read p := by
  apply MemoryEffect.frame (.write .q (region.base + BitVec.ofNat 64 off) value)
  rintro ⟨j, bound, rfl⟩
  change j < 8 at bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at outside
  exact outside (contains_at valid (off + j) (by omega))

theorem write64_keeps_word (m : Mem) (base value : Val) (source dest : Nat)
    (within : source + 8 ≤ 2 ^ 64) (extent : dest + 8 ≤ 2 ^ 64)
    (disjoint : source + 8 ≤ dest ∨ dest + 8 ≤ source) :
    (m.writeSize .q (base + BitVec.ofNat 64 dest) value).readSize .q (base + BitVec.ofNat 64 source) =
      m.readSize .q (base + BitVec.ofNat 64 source) := by
  apply Mem.readN_congr _ _ _ 8
  intro i finite
  apply MemoryEffect.frame (.write .q (base + BitVec.ofNat 64 dest) value)
  intro overlap
  obtain ⟨j, h, equal⟩ := overlap
  change j < 8 at h
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at equal
  have noBase := (BitVec.add_right_inj base).mp equal
  have indices := congrArg BitVec.toNat noBase
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : source + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : dest + j < 2 ^ 64)] at indices
  omega

theorem sealed_descriptors (s : Cpu) {stage : Cpu} {child : Val} (live : s.ms = none)
    (result : stage = enterChild (executeLinear prepareCopy s) child) :
    stage.mem.readSize .q (s.regs.get .rsp) = 1304#64 ∧
      stage.mem.readSize .q (s.regs.get .rsp + 8#64) = 24#64 ∧
      stage.mem.readSize .q (s.regs.get .rsp + 16#64) = s.regs.get .r15 := by
  obtain ⟨_, _, _, stack, memory, _⟩ := copy_arguments s live
  let sp := s.regs.get .rsp
  have offset : sp - 8#64 = sp + BitVec.ofNat 64 (2 ^ 64 - 8) := by bv_omega
  rw [result]
  change let writes := (executeLinear prepareCopy s).mem.writeSize .q ((executeLinear prepareCopy s).regs.get .rsp - 8#64) ((executeLinear prepareCopy s).rip + 5#64)
    writes.readSize .q sp = 1304#64 ∧ writes.readSize .q (sp + 8#64) = 24#64 ∧
      writes.readSize .q (sp + 16#64) = s.regs.get .r15
  rw [stack, memory]
  change let writes := (sealedHeader s).writeSize .q (sp - 8#64) ((executeLinear prepareCopy s).rip + 5#64)
    writes.readSize .q sp = 1304#64 ∧ writes.readSize .q (sp + 8#64) = 24#64 ∧
      writes.readSize .q (sp + 16#64) = s.regs.get .r15
  simp only
  rw [offset]
  have aside (off : Nat) (h : off ≤ 16) :
      ((sealedHeader s).writeSize .q (sp + BitVec.ofNat 64 (2 ^ 64 - 8)) ((executeLinear prepareCopy s).rip + 5#64)).readSize
        .q (sp + BitVec.ofNat 64 off) =
      (sealedHeader s).readSize .q (sp + BitVec.ofNat 64 off) :=
    write64_keeps_word _ _ _ off (2 ^ 64 - 8) (by omega) (by decide) (Or.inl (by omega))
  have at0 := aside 0 (by decide)
  simp only [BitVec.add_zero] at at0
  rw [at0, aside 8 (by decide), aside 16 (by decide)]
  change let first := s.mem.writeSize .q (sp + 16#64) (s.regs.get .r15)
    let second := first.writeSize .q sp 1304#64
    let last := second.writeSize .q (sp + 8#64) 24#64
    last.readSize .q sp = 1304#64 ∧ last.readSize .q (sp + 8#64) = 24#64 ∧
      last.readSize .q (sp + 16#64) = s.regs.get .r15
  dsimp only
  have stay0 := write64_keeps_word ((s.mem.writeSize .q (sp + 16#64) (s.regs.get .r15)).writeSize .q sp 1304#64)
    sp 24 0 8 (by decide) (by decide) (Or.inl (by decide))
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at stay0
  rw [stay0, read64_write64, read64_write64]
  have stay16a := write64_keeps_word ((s.mem.writeSize .q (sp + 16#64) (s.regs.get .r15)).writeSize .q sp 1304#64)
    sp 24 16 8 (by decide) (by decide) (Or.inr (by decide))
  have stay16b := write64_keeps_word (s.mem.writeSize .q (sp + 16#64) (s.regs.get .r15))
    sp 1304 16 0 (by decide) (by decide) (Or.inr (by decide))
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at stay16a stay16b
  rw [stay16a, stay16b, read64_write64]
  exact ⟨rfl, rfl, rfl⟩

theorem copy_byte_at (m : Mem) (base : Val) (size i : Nat) (inside : i < size) :
    (Discv5.Copy.X86_64.readBytes m base size)[i]? = some (m.read (base + BitVec.ofNat 64 i)) := by
  induction size generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.X86_64.readBytes]
    | succ k =>
      simp only [Discv5.Copy.X86_64.readBytes, List.getElem?_cons_succ]
      rw [ih (base + 1) k (by omega)]
      congr 2
      rw [BitVec.add_assoc, Nat.add_comm k 1, BitVec.ofNat_add]
      rfl

theorem encoded_copy {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s guarded child final : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {events : List Event} (ran : LinkedReplay (wrapperFamily base wc wg) a s events child)
    (after : AfterGuard s guarded base packet header) (staged : CopyPrepared s child base copy packet header)
    (actual : child = enterChild (executeLinear prepareCopy guarded) copy)
    (copied : Discv5.Copy.X86_64.readBytes final.mem child.regs.rdi child.regs.rdx.toNat =
      Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes child.mem child.regs.rsi child.regs.rdx.toNat))
    (frame : ∀ p, ¬(Discv5.Copy.X86_64.destination child).Contains p →
      final.mem.read p = child.mem.read p) :
    EncodedByteList (byteView final.mem) (privateStack s) (sealedList packet.bytes header) := by
  have loc : ∀ p, (Discv5.Copy.X86_64.destination child).Contains p →
      (copyDestination s packet header).Contains p := by
    intro p hit
    change child.regs.rdi.toNat ≤ p.toNat ∧ p.toNat < child.regs.rdi.toNat + child.regs.rdx.toNat at hit
    rw [staged.destination, staged.size] at hit
    exact hit
  have fits := copy_destination_fit h.matching
  have separate (i : Nat) (off : i + 8 ≤ 24) :
      (regionSlice (wrapperStack s) (1544 + i) 8).Disjoint (copyDestination s packet header) :=
    regionSlices_disjoint (wrapperStack s) _ _ _ _ h.stackAccess.valid (by omega) fits
  have same (i : Nat) (off : i + 8 ≤ 24) :
      final.mem.readSize .q (privateStack s + BitVec.ofNat 64 i) =
      child.mem.readSize .q (privateStack s + BitVec.ofNat 64 i) := by
    have atSlice : (regionSlice (wrapperStack s) (1544 + i) 8).base =
        privateStack s + BitVec.ofNat 64 i := by
      rw [private_stack_offset]
      change (wrapperStack s).base + BitVec.ofNat 64 (1544 + i) = _
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [← atSlice]
    apply Mem.readN_congr _ _ _ 8
    intro j room
    apply frame
    intro hit
    have wordFits : (regionSlice (wrapperStack s) (1544 + i) 8).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ _ _ h.stackAccess.valid (show 1544 + i + 8 ≤ 2912 by omega)
    exact separate i off _ ⟨contains_at wordFits j room, loc _ hit⟩
  obtain ⟨size, offset, count⟩ := sealed_descriptors guarded after.live actual
  rw [after.stack] at size offset count
  have countExact : guarded.regs.get .r15 = BitVec.ofNat 64 (sealed packet.bytes header).size := by
    simpa only [BitVec.ofNat_toNat] using congrArg (BitVec.ofNat 64) after.sealedCount
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← byteView_read64]
    have hh := same 0 (by decide)
    rw [BitVec.add_zero] at hh
    rw [hh, size]
    rfl
  · rw [← byteView_read64, same 8 (by decide), offset]
    rfl
  · rw [← byteView_read64, same 16 (by decide), count, countExact]
    rfl
  · intro i
    have bound : i.val < (sealed packet.bytes header).size := i.isLt
    have index : header.associated.size + i.val < packet.bytes.size :=
      ByteArray.getElem_extract_aux bound
    have packetIndex : packet.offset + (header.associated.size + i.val) < packet.size := by
      have available := h.packetLayout.2.2.2
      have padding := h.packetLayout.2.2.1
      omega
    have original := h.packetEncoding.bytes ⟨header.associated.size + i.val, index⟩
    have oldAddress : child.regs.rsi + BitVec.ofNat 64 i.val =
        s.regs.rdx + BitVec.ofNat 64 (packet.offset + (header.associated.size + i.val)) := by
      rw [staged.source]
      unfold copySource regionSlice
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      rfl
    have preserve : child.mem.read (child.regs.rsi + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.rdx + BitVec.ofNat 64 (packet.offset + (header.associated.size + i.val))) := by
      rw [oldAddress]
      exact ran.keeps_unwritable _ (h.packet_readonly (contains_at h.packetAccess.valid _ packetIndex))
    have bytes := congrArg (fun l : List (BitVec 8) => l[i.val]?) copied
    dsimp only [Discv5.Copy.reference] at bytes
    have inside : i.val < child.regs.rdx.toNat := by rw [staged.size]; exact bound
    rw [copy_byte_at _ _ _ _ inside, copy_byte_at _ _ _ _ inside] at bytes
    have newAddress : privateStack s + BitVec.ofNat 64 (24 + i.val) =
        child.regs.rdi + BitVec.ofNat 64 i.val := by
      rw [staged.destination, private_stack_offset]
      unfold copyDestination regionSlice
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      simp [BitVec.add_assoc]
    have extracted : packet.bytes[header.associated.size + i.val]! = (sealed packet.bytes header)[i.val]! := by
      rw [getElem!_pos packet.bytes (header.associated.size + i.val) index,
        getElem!_pos (sealed packet.bytes header) i.val bound]
      exact (ByteArray.getElem_extract i.isLt).symm
    change final.mem.read (privateStack s + BitVec.ofNat 64 (24 + i.val)) = _
    rw [newAddress, Option.some.inj bytes, preserve]
    exact original.trans (congrArg UInt8.toBitVec extracted)

end Discv5.MessageDecrypt.X86_64
