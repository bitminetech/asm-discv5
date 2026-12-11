import ImportedProofs.Discv5RandomX86_64.Stage
import ImportedProofs.Discv5ReseedX86_64.Child

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (bytesOfFn_get byte_of_word read_word_congr)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_write64_outside_ne)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
attribute [local irreducible] Mem.readSize Mem.writeSize

def sourceKey (s : Cpu) : Reference.Key :=
  fun i => s.mem.read (key s + BitVec.ofNat 64 i.val)

def message (s : Cpu) : Crypto.Reference.ByteList :=
  { size := 64, offset := 24, bytes := Reference.message (sourceKey s) (counterWord s) }

theorem message_size (s : Cpu) : (message s).bytes.size = 40 := by
  simp [message, Reference.message, Reference.littleEndian, ByteArray.size]

theorem message_layout (s : Cpu) : (message s).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed message
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 64 ∧ (message s).bytes.size ≤ 64 - 24
  rw [message_size]
  decide

theorem message_bytes (s : Cpu) (i : Fin (message s).bytes.size) :
    ((message s).bytes.get! i.val).toBitVec = s.mem.read (key s + BitVec.ofNat 64 i.val) := by
  obtain ⟨i,bound⟩ := i
  rw [message_size] at bound
  unfold message Reference.message Reference.littleEndian
  change ((((List.ofFn (sourceKey s) ++ List.ofFn _).map UInt8.ofBitVec).toArray)[i]!).toBitVec = _
  rw [List.getElem!_toArray, getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_map, UInt8.toBitVec_ofBitVec]
  by_cases small : i < 32
  · rw [List.getElem_append_left (by simpa only [List.length_ofFn]), List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn, counterWord, byte_of_word]
    rw [Fin.val_mk, List.length_ofFn]
    have address : counter s = key s + BitVec.ofNat 64 32 := by
      unfold counter key
      rw [BitVec.add_assoc]
      rfl
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]

theorem digest_reference (s : Cpu) :
    EthLib.Base.packBytes (Crypto.Reference.sha256 (message s)).2 =
      Reference.block (sourceKey s) (counterWord s) := by
  have bound : (message s).bytes.size < 2^61 := by rw [message_size]; decide
  exact (Crypto.X86_64.sha256.equal.referenceAndSafety.1 (message s) bound).1

def childEntry (base target : Val) (s : Cpu) : Cpu :=
  let p := prepared s
  {p with
    regs := p.regs.set .rsp (stack s - 8#64)
    mem := p.mem.writeSize .q (stack s - 8#64) (base + BitVec.ofNat 64 continuation)
    rip := target}

theorem child_taken (base target : Val) (branch : UInt32) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 32#64) (canon : canonical target = true)
    (relocation : DirectCall base target branch) :
    ∃ i, decode (image branch) callOffset = some i ∧
      X86.step i (prepared s) = childEntry base target s := by
  obtain ⟨running, before, sp, _⟩ := prepared_regs s live
  have atCall : (prepared s).rip = base + BitVec.ofNat 64 callOffset := by
    rw [before, pc, BitVec.add_assoc]
    rfl
  obtain ⟨i,decoded,transitioned⟩ := entered_call base target branch _ running atCall canon relocation
  exact ⟨i,decoded,by rw [transitioned,sp]; rfl⟩

theorem child_regs (base target : Val) (s : Cpu) (live : s.ms = none) :
    let c := childEntry base target s
    c.ms = none ∧ c.rip = target ∧ c.regs.get .rsp = stack s - 8#64 ∧
    c.regs.get .rdi = stack s ∧ c.regs.get .rsi = stack s + 64#64 := by
  obtain ⟨running, _, _, input, output, _⟩ := prepared_regs s live
  simp [childEntry, running, input, output, Regs.get_set_ne]

theorem child_return (base target : Val) (s : Cpu) :
    (childEntry base target s).mem.readSize .q (stack s - 8#64) =
      base + BitVec.ofNat 64 continuation := by
  exact read64_write64 _ _ _

theorem read_after_other_word (m : Mem) (source value p : Val)
    (outside : ∀ j : Fin 8, p ≠ source + BitVec.ofNat 64 j.val) :
    (m.writeSize .q source value).read p = m.read p := by
  rw [← byteView_read, byteView_write64]
  exact read8_write64_outside_ne _ _ _ _ outside

theorem child_payload_read (base target : Val) (s : Cpu) (live : s.ms = none)
    (outside : SourcesOutside s) (i : Nat) (bound : i < 64) :
    (childEntry base target s).mem.read (stack s + BitVec.ofNat 64 i) =
      (payload s).read (stack s + BitVec.ofNat 64 i) := by
  change ((prepared s).mem.writeSize .q (stack s - 8#64) _).read _ = _
  rw [prepared_memory s live]
  rw [read_after_other_word, read_after_other_word]
  · intro j eq
    have far := outside (32+j.val) (by have := j.isLt; omega)
    have origin : counter s + BitVec.ofNat 64 j.val = key s + BitVec.ofNat 64 (32+j.val) := by
      rw [BitVec.ofNat_add]
      simp [counter,key,← BitVec.add_assoc]
      rw [BitVec.add_assoc]
      rfl
    rw [← origin, ← eq, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at far
    omega
  · intro j eq
    have eq' := congrArg (fun p : Val => p + 8#64 - stack s) eq
    simp only [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j.val) 8#64,
      ← BitVec.add_assoc (stack s - 8#64), BitVec.sub_add_cancel,
      Crypto.ARM64.Imported.address_delta] at eq'
    have n := congrArg BitVec.toNat eq'
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)] at n
    have jb := j.isLt
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j.val < 2^64 by omega)] at n
    omega

theorem child_input_word (base target : Val) (s : Cpu) (live : s.ms = none)
    (outside : SourcesOutside s) (off : Nat) (bound : off + 8 ≤ 64) :
    (childEntry base target s).mem.readSize .q (stack s + BitVec.ofNat 64 off) =
      (payload s).readSize .q (stack s + BitVec.ofNat 64 off) := by
  apply read_word_congr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact child_payload_read base target s live outside _ (by omega)

end Discv5.Random.X86_64
