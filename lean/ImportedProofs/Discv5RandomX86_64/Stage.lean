import ImportedProofs.Discv5RandomX86_64.Local
import ImportedProofs.Discv5ReseedX86_64.Words
import ImportedProofs.Discv5RandomReference

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64
open Discv5.Reseed.X86_64
  (adr header_step load_step store_step move_step copySlots copy_stage storeSlots
   storeSlots_read local_write_outside byte_of_word read_word_congr)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
attribute [local irreducible] Mem.readSize Mem.writeSize

def stack (s : Cpu) : Val := s.regs.get .rsp
def key (s : Cpu) : Val := s.regs.get .rbx + 112#64
def counter (s : Cpu) : Val := s.regs.get .rbx + 144#64
def counterWord (s : Cpu) : Val := s.mem.readSize .q (counter s)

def headerWords : List (Nat × Val) := [(0,64), (8,24), (16,40)]

def sourceSlots (s : Cpu) : List (Nat × Val) :=
  [(24,key s), (32,key s + 8#64), (40,key s + 16#64), (48,key s + 24#64), (56,counter s)]

def payload (s : Cpu) : Mem :=
  copySlots (stack s) none (storeSlots (stack s) s.mem headerWords) (sourceSlots s)

def prepared (s : Cpu) : Cpu := run stageArgs s

theorem increment_step (s : Cpu) (live : s.ms = none) :
    X86.step advanceCounter s = {s with
      regs := s.regs.set .rax (s.regs.get .rax + 1)
      rip := s.rip + 3#64
      flags := Flags.inc .q (s.regs.get .rax) s.flags} := by
  simp [advanceCounter, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult]

theorem counter_step (s : Cpu) (live : s.ms = none) :
    X86.step writeCounter s = {s with
      mem := s.mem.writeSize .q (counter s) (s.regs.get .rax)
      rip := s.rip + 7#64} := by
  simp [writeCounter, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, counter, adr, Ea.addr, Ea.offset, Cpu.getReg]

theorem digest_pointer_step (s : Cpu) (live : s.ms = none) :
    X86.step digestPointer s = {s with
      regs := s.regs.set .rsi (stack s + 64#64), rip := s.rip + 5#64} := by
  simp [digestPointer, X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, adr, Ea.offset,
    stack, Value.writeView]

theorem prepared_regs (s : Cpu) (live : s.ms = none) :
    let t := prepared s
    t.ms = none ∧ t.rip = s.rip + 98#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rdi = stack s ∧
    t.regs.get .rsi = stack s + 64#64 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15 := by
  simp [prepared, run, stageArgs, live, header_step, load_step, store_step, increment_step,
    counter_step, move_step, digest_pointer_step, stack, Regs.get_set_ne, BitVec.add_assoc]

theorem prepared_memory (s : Cpu) (live : s.ms = none) :
    (prepared s).mem = (payload s).writeSize .q (counter s)
      (((payload s).readSize .q (stack s + 56#64)) + 1#64) := by
  simp [prepared, run, stageArgs, header_step, load_step, store_step, increment_step,
    counter_step, move_step, digest_pointer_step, live, counter, key, stack, payload,
    sourceSlots, headerWords, copySlots, storeSlots, Regs.get_set_ne, read64_write64, BitVec.add_assoc]

def SourcesOutside (s : Cpu) : Prop :=
  ∀ i < 40, 152 ≤ (key s + BitVec.ofNat 64 i - stack s).toNat

def stagedWords (s : Cpu) : List (Nat × Val) :=
  headerWords ++ (sourceSlots s).map (fun (off, src) => (off, s.mem.readSize .q src))

theorem payload_words (s : Cpu) (outside : SourcesOutside s) :
    payload s = storeSlots (stack s) s.mem (stagedWords s) := by
  unfold payload
  have normal : copySlots (stack s) none (storeSlots (stack s) s.mem headerWords) (sourceSlots s) =
      copySlots (stack s) (some s.mem) (storeSlots (stack s) s.mem headerWords) (sourceSlots s) := by
    apply copy_stage
    · intro p outside
      simp only [storeSlots, headerWords]
      repeat' rw [local_write_outside _ _ _ _ _ (by decide) outside]
    · intro loc member
      rcases loc with ⟨off,src⟩
      simp only [sourceSlots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
      have far (k : Nat) (hk : k ≤ 32) (j : Nat) (hj : j < 8) :
          152 ≤ (key s + BitVec.ofNat 64 k + BitVec.ofNat 64 j - stack s).toNat := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact outside _ (by omega)
      rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨by omega, fun j hj => by simpa using far 0 (by decide) j hj⟩
      · exact ⟨by omega, far 8 (by decide)⟩
      · exact ⟨by omega, far 16 (by decide)⟩
      · exact ⟨by omega, far 24 (by decide)⟩
      · exact ⟨by omega, fun j hj => by
          simpa [counter, key, BitVec.add_assoc] using far 32 (by decide) j hj⟩
  rw [normal]
  rfl

theorem staged_read (s : Cpu) (outside : SourcesOutside s) (off : Nat)
    (aligned : off % 8 = 0) (bound : off + 8 ≤ 152) :
    (payload s).readSize .q (stack s + BitVec.ofNat 64 off) =
      (((stagedWords s).reverse.find? (fun slot => slot.1 == off)).map Prod.snd).getD
        (s.mem.readSize .q (stack s + BitVec.ofNat 64 off)) := by
  rw [payload_words s outside]
  apply storeSlots_read _ _ _ _ bound
  intro slot member
  have there : slot.1 ∈ [0,8,16,24,32,40,48,56] :=
    List.mem_map_of_mem (f := Prod.fst) member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with h | h | h | h | h | h | h | h <;> omega

theorem staged_counter (s : Cpu) (outside : SourcesOutside s) :
    (payload s).readSize .q (stack s + 56#64) = counterWord s := by
  rw [staged_read s outside 56 (by decide) (by decide)]
  rfl

theorem counter_updated (s : Cpu) (live : s.ms = none) (outside : SourcesOutside s) :
    (prepared s).mem.readSize .q (counter s) = counterWord s + 1#64 := by
  rw [prepared_memory s live, read64_write64, staged_counter s outside]

theorem staged_input_words (s : Cpu) (outside : SourcesOutside s) :
    (payload s).readSize .q (stack s) = 64#64 ∧
    (payload s).readSize .q (stack s + 8#64) = 24#64 ∧
    (payload s).readSize .q (stack s + 16#64) = 40#64 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← BitVec.add_zero (stack s), staged_read s outside 0 (by decide) (by decide)]
    rfl
  · rw [staged_read s outside 8 (by decide) (by decide)]
    rfl
  · rw [staged_read s outside 16 (by decide) (by decide)]
    rfl

theorem staged_message_word (s : Cpu) (outside : SourcesOutside s) (slot : Fin 5) :
    (payload s).readSize .q (stack s + BitVec.ofNat 64 (24 + 8 * slot.val)) =
      s.mem.readSize .q (key s + BitVec.ofNat 64 (8 * slot.val)) := by
  rw [staged_read s outside _ (by omega) (by have := slot.isLt; omega)]
  obtain ⟨slot, within⟩ := slot
  interval_cases slot <;> simp (config := { decide := true }) [stagedWords, headerWords, sourceSlots,
    key, counter, BitVec.add_assoc]

theorem staged_message_byte (s : Cpu) (outside : SourcesOutside s) (index : Nat) (within : index < 40) :
    (payload s).read (stack s + BitVec.ofNat 64 (24 + index)) =
      s.mem.read (key s + BitVec.ofNat 64 index) := by
  let slot : Fin 5 := ⟨index / 8, by omega⟩
  let byte : Fin 8 := ⟨index % 8, by omega⟩
  have index_eq : 8 * slot.val + byte.val = index := Nat.div_add_mod _ _
  calc
    _ = ((payload s).readSize .q (stack s + BitVec.ofNat 64 (24 + 8 * slot.val))).extractLsb'
        (8 * byte.val) 8 := by
      rw [byte_of_word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, index_eq]
    _ = _ := by
      rw [staged_message_word s outside slot, byte_of_word, BitVec.add_assoc, ← BitVec.ofNat_add, index_eq]

end Discv5.Random.X86_64
