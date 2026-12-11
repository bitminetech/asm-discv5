import ImportedProofs.Discv5ReseedX86_64.Payload

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64
set_option maxHeartbeats 1200000
attribute [local irreducible] Mem.readSize Mem.writeSize

def childStack (s : Cpu) : Val := locals s - 8#64

def child (base destination : Val) (s : Cpu) : Cpu :=
  let before := setup s
  { before with
    regs := before.regs.set .rsp (childStack s)
    mem := (withPayload s).writeSize .q (childStack s) (base + 132#64)
    rip := destination }

theorem enter_child (base destination : Val) (branch : UInt32) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base) (canon : canonical destination = true)
    (relocation : CallRelocation base destination branch) :
    ∃ instruction, decode (image branch) callOffset = some instruction ∧
      X86.step instruction (setup s) = child base destination s := by
  obtain ⟨prepared, atCall, stack, _, _⟩ := setup_regs s live
  rw [pc] at atCall
  obtain ⟨i, insn, exe⟩ := enter_sha base destination branch (setup s) prepared atCall canon relocation
  exact ⟨i, insn, by rw [exe, setup_memory s live, stack]; rfl⟩

theorem child_regs (base destination : Val) (s : Cpu) (live : s.ms = none) :
    let c := child base destination s
    c.ms = none ∧ c.rip = destination ∧ c.regs.get .rsp = childStack s ∧
    c.regs.get .rdi = locals s ∧ c.regs.get .rsi = stateKey s := by
  obtain ⟨running, _, _, arg, out⟩ := setup_regs s live
  simp [child, running, arg, out, locals, stateKey, Regs.get_set_ne]

theorem child_return (base destination : Val) (s : Cpu) :
    (child base destination s).mem.readSize .q (childStack s) = base + 132#64 := by
  exact read64_write64 _ _ _

theorem child_readOutsideReturn (base destination : Val) (s : Cpu) (p : Val)
    (outside : ∀ i : Fin 8, p ≠ childStack s + BitVec.ofNat 64 i.val) :
    (child base destination s).mem.read p = (withPayload s).read p := by
  change ((withPayload s).writeSize .q (childStack s) (base + 132#64)).read p = _
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  exact outside

theorem input_outside_return (s : Cpu) (offset : Nat) (i : Fin 8) (bound : offset < 152) :
    locals s + BitVec.ofNat 64 offset ≠ childStack s + BitVec.ofNat 64 i.val := by
  intro eq
  have result := congrArg (fun p => (p - childStack s).toNat) eq
  have base : locals s = childStack s + 8#64 := by
    exact (BitVec.sub_add_cancel (locals s) 8#64).symm
  nth_rw 1 [base] at result
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.address_delta] at result
  change (BitVec.ofNat 64 (8 + offset)).toNat = (BitVec.ofNat 64 i.val).toNat at result
  have size := i.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8+offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show i.val < 2^64 by omega)] at result
  omega

theorem child_input_byte (base destination : Val) (s : Cpu) (offset : Nat) (bound : offset < 152) :
    (child base destination s).mem.read (locals s + BitVec.ofNat 64 offset) =
      (withPayload s).read (locals s + BitVec.ofNat 64 offset) :=
  child_readOutsideReturn base destination s _ (fun i => input_outside_return s offset i bound)

theorem child_input_word (base destination : Val) (s : Cpu) (offset : Nat) (bound : offset + 8 ≤ 152) :
    (child base destination s).mem.readSize .q (locals s + BitVec.ofNat 64 offset) =
      readWord s offset := by
  apply read_word_congr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact child_input_byte base destination s (offset + j) (by omega)

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64
set_option maxHeartbeats 1200000
attribute [local irreducible] child Mem.readSize Mem.writeSize

def message (s : Cpu) : Crypto.Reference.ByteList :=
  { size := 88, offset := 24,
    bytes := ⟨Array.ofFn (fun index : Fin 64 => UInt8.ofBitVec (sourceByte s index.val))⟩ }

theorem message_size (s : Cpu) : (message s).bytes.size = 64 := by
  simp [message, ByteArray.size]

theorem message_layout (s : Cpu) : (message s).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed
  rw [message_size]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 88 ∧ 64 ≤ 88 - 24
  decide

theorem child_fields (base destination : Val) (s : Cpu) (live : s.ms = none)
    (original : SourceOutside s) :
    let c := child base destination s
    c.mem.readSize .q (c.regs.get .rdi) = BitVec.ofNat 64 (message s).size ∧
    headerOffset c = BitVec.ofNat 64 (message s).offset ∧
    (headerLength c).toNat = (message s).bytes.size := by
  obtain ⟨_, _, _, input, _⟩ := child_regs base destination s live
  obtain ⟨size, offset, count⟩ := byteList_words s original
  simp only [headerOffset, headerLength, input, message_size]
  refine ⟨?_, ?_, ?_⟩
  · rw [← BitVec.add_zero (locals s)]
    exact (child_input_word base destination s 0 (by decide)).trans size
  · exact (child_input_word base destination s 8 (by decide)).trans offset
  · change ((child base destination s).mem.readSize .q (locals s + 16#64)).toNat = 64
    rw [child_input_word base destination s 16 (by decide), count]
    decide

theorem bytesOfFn_get (getter : Fin n → UInt8) (i : Nat) (within : i < n) :
    (ByteArray.mk (Array.ofFn getter)).get! i = getter ⟨i, within⟩ := by
  change (Array.ofFn getter)[i]! = getter ⟨i, within⟩
  have bound : i < (Array.ofFn getter).size := Array.size_ofFn.symm ▸ within
  exact (getElem!_pos (Array.ofFn getter) i bound).trans (Array.getElem_ofFn bound)

theorem message_byte (s : Cpu) (i : Nat) (within : i < 64) :
    ((message s).bytes.get! i).toBitVec = sourceByte s i :=
  congrArg UInt8.toBitVec (bytesOfFn_get (fun j : Fin 64 => UInt8.ofBitVec (sourceByte s j.val)) i within)

theorem child_message_byte (base destination : Val) (s : Cpu) (live : s.ms = none)
    (original : SourceOutside s) (i : Fin (message s).bytes.size) :
    let c := child base destination s
    c.mem.read (c.regs.get .rdi + BitVec.ofNat 64 ((message s).offset + i.val)) =
      ((message s).bytes.get! i.val).toBitVec := by
  obtain ⟨_, _, _, input, _⟩ := child_regs base destination s live
  have within : i.val < 64 := by simpa only [message_size] using i.isLt
  simp only [input]
  change (child base destination s).mem.read (locals s + BitVec.ofNat 64 (24 + i.val)) = _
  exact (child_input_byte base destination s (24 + i.val) (by omega)).trans
    ((payload_byte s original ⟨i.val, within⟩).trans (message_byte s i.val within).symm)

end Discv5.Reseed.X86_64
