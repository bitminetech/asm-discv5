import ImportedProofs.Secp256k1Verify.X86_64.PrepareCode
import Proofs.P256ModPow.X86CopyAccess

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect execute_append)
open Crypto.P256.ModMul.X86_64 (writeLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.X25519.Invert.X86_64 (copyPrefix transfer)
open Crypto.P256.ModPow.X86_64 (CopyControl copy_control)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem radix_copy_definition :
    copyRadixSquare = copyPrefix .r15 .rsp 0x48 0x320 (fun _ => 4) (fun _ => 8) 4 := by decide +kernel

theorem coordinates_copy_definition :
    copyGeneratorCoordinates = [globalAddress 0x16ab] ++
      copyPrefix .rdx .rsp 0 0x60 (fun i => if i = 0 then 3 else 4) (fun i => if i < 4 then 5 else 8) 8 :=
  by decide +kernel

theorem height_copy_definition :
    copyGeneratorHeight = [globalAddress 0x1581] ++
      copyPrefix .rdx .rsp 0x28 0xa0 (fun _ => 4) (fun _ => 8) 4 := by decide +kernel

theorem global_address_effect (s : Cpu) (off : Val) (live : s.ms = none) :
    step (globalAddress off) s =
      {s with regs := s.regs.set .rdx (s.rip + 7#64 + off), rip := s.rip + 7#64} := by
  rw [globalAddress, step_lea .q .rdx _ live rfl]
  simp [Ea.offset, Value.writeView_q, BitVec.add_assoc]

theorem initialize_word (s : Cpu) (value off : Val) (live : s.ms = none) :
    step (storeImmediate value off) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp + off) value, rip := s.rip + 12#64} := by
  simp [storeImmediate, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

structure Initialized (s t : Cpu) : Prop where
  memory : t.mem = writeLimbs s.mem (s.regs.get .rsp + 0x300#64) ⟨1#64, 0#64, 0#64, 0#64⟩
  registers : t.regs = s.regs
  flags : t.flags = s.flags
  pc : t.rip = s.rip + 48#64
  live : t.ms = s.ms

theorem initialize_effect (s : Cpu) (live : s.ms = none) :
    Initialized s (execute initializeScalarOne s) := by
  constructor <;> simp [initializeScalarOne, execute, initialize_word, live, writeLimbs, BitVec.add_assoc]

theorem radix_copy_control (s : Cpu) (live : s.ms = none) :
    CopyControl s (execute copyRadixSquare s) 48#64 := by
  rw [radix_copy_definition]
  exact copy_control s .r15 .rsp 0x48 0x320 (fun _ => 4) (fun _ => 8) 4 live (by decide)

theorem generator_copy_control (s : Cpu) (live : s.ms = none) :
    let t := execute copyGeneratorCoordinates s
    t.rip = s.rip + 90#64 ∧ t.ms = none ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.regs.get r = s.regs.get r) := by
  rw [coordinates_copy_definition, execute_append]
  let u := step (globalAddress 0x16ab) s
  have shift := global_address_effect s 0x16ab live
  have ulive : u.ms = none := (congrArg Cpu.ms shift).trans live
  have cop := copy_control u .rdx .rsp 0 0x60 (fun i => if i = 0 then 3 else 4)
    (fun i => if i < 4 then 5 else 8) 8 ulive (by decide)
  rw [show execute [globalAddress 0x16ab] s = u by rfl]
  refine ⟨?_, cop.live, ?_⟩
  · rw [cop.pc]
    change u.rip + 83#64 = s.rip + 90#64
    rw [show u.rip = s.rip + 7#64 from congrArg Cpu.rip shift, BitVec.add_assoc]
    rfl
  · intro r nx nd
    rw [cop.regs r nx]
    exact (congrArg (fun cpu => cpu.regs.get r) shift).trans (Regs.get_set_ne _ _ _ _ (Ne.symm nd))

theorem height_copy_control (s : Cpu) (live : s.ms = none) :
    let t := execute copyGeneratorHeight s
    t.rip = s.rip + 55#64 ∧ t.ms = none ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.regs.get r = s.regs.get r) := by
  rw [height_copy_definition, execute_append]
  let u := step (globalAddress 0x1581) s
  have shift := global_address_effect s 0x1581 live
  have ulive : u.ms = none := (congrArg Cpu.ms shift).trans live
  have cop := copy_control u .rdx .rsp 0x28 0xa0 (fun _ => 4) (fun _ => 8) 4 ulive (by decide)
  rw [show execute [globalAddress 0x1581] s = u by rfl]
  refine ⟨?_, cop.live, ?_⟩
  · rw [cop.pc]
    change u.rip + 48#64 = s.rip + 55#64
    rw [show u.rip = s.rip + 7#64 from congrArg Cpu.rip shift, BitVec.add_assoc]
    rfl
  · intro r nx nd
    rw [cop.regs r nx]
    exact (congrArg (fun cpu => cpu.regs.get r) shift).trans (Regs.get_set_ne _ _ _ _ (Ne.symm nd))

end Discv5.Imported.Secp256k1Verify.X86_64
