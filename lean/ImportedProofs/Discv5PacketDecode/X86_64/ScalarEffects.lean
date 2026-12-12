import Proofs.HMACSHA256.X86Program
import Proofs.X86_64.PlatformFrame
import ImportedProofs.Discv5PacketDecode.X86_64.MaskPrepare

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (LocalInstruction localAccesses)

def wordLoad : Instr := ⟨.movx .zero .d .w .rcx (.mem (adr .r15 4)), 5⟩

inductive DecoderForm (i : Instr) : Prop where
  | scalar (shape : ScalarLeaf i)
  | branchLink (delta : Val) (shape : i = ⟨.call (.rel delta), 5⟩)
  | select (shape : i = ⟨.cmov .a .q .rcx (.reg .rax), 4⟩)
  | word (shape : i = wordLoad)

set_option maxRecDepth 10000 in
theorem word_load_decodes : decode archiveTemplate 218 = some wordLoad := by
  decide +kernel

private theorem word_effect (s : Cpu) (m : Mem) (accesses : List DataAccess) (live : s.ms = none)
    (seen : localAccesses s wordLoad = some accesses) (reads : ReadsAgree accesses s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte accesses true p) ∧
      (step wordLoad s).mem = effect.apply s.mem ∧
      step wordLoad {s with mem := m} = {step wordLoad s with mem := effect.apply m} := by
  let ea := adr .r15 4
  let address := ea.addr s (s.rip + 5#64)
  change some [⟨false, address, 2⟩] = some accesses at seen
  obtain rfl := Option.some.inj seen
  have observations : ∀ j < 2, m.read (address + BitVec.ofNat 64 j) =
      s.mem.read (address + BitVec.ofNat 64 j) := by
    intro j inside
    exact reads _ ⟨_, List.mem_singleton_self _, rfl, j, inside, rfl⟩
  have contents : m.readSize .w address = s.mem.readSize .w address :=
    Mem.readN_congr _ _ _ _ observations
  refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
  · rw [wordLoad, step_movx_memsrc _ _ _ _ _ live rfl]
    rfl
  · rw [wordLoad, step_movx_memsrc _ _ _ _ _ (s := {s with mem := m}) live rfl,
      step_movx_memsrc _ _ _ _ _ (s := s) live rfl]
    change ({s with
      mem := m
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx) (Value.zext .w (m.readSize .w address)))
      rip := s.rip + 5#64} : Cpu) = _
    rw [contents]
    rfl

theorem DecoderForm.memory_effect {i : Instr} (form : DecoderForm i) (s : Cpu) (m : Mem)
    (accesses : List DataAccess) (live : s.ms = none)
    (seen : localAccesses s i = some accesses) (reads : ReadsAgree accesses s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte accesses true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | scalar shape =>
    exact scalar_memory_effect i s m accesses shape
      (Crypto.HMACSHA256.X86_64.scalar_accesses shape ▸ seen) reads
  | branchLink delta eq =>
    subst i
    by_cases canon : canonical (s.rip + 5#64 + delta) = true
    · rw [step_call_rel (s := s) _ live canon, step_call_rel (s := {s with mem := m}) _ live canon]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some accesses at seen
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [step, Cpu.stopped, live, Cpu.halt, canon, MemoryEffect.apply]
  | select eq =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | word shape =>
    subst i
    exact word_effect s m accesses live seen reads

theorem DecoderForm.platform {i : Instr} (form : DecoderForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar shape => exact scalar_platform_frame _ _ shape
  | branchLink delta eq =>
    subst i
    by_cases canon : canonical (s.rip + 5#64 + delta) = true
    · rw [step_call_rel (s := s) _ live canon]
      rfl
    · simp [step, Cpu.stopped, live, Cpu.halt, canon, platformState]
  | select eq =>
    subst i
    simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]
  | word eq =>
    subst i
    rw [wordLoad, step_movx_memsrc _ _ _ _ _ live rfl]
    rfl

end Discv5.PacketDecode.X86_64
