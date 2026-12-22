import ImportedProofs.Secp256k1Sign.StepNextX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

def updated (s : Cpu) :=
  s.mem.writeSize .q (s.regs.rsp+8) (eventCount s+1)

def advanced (s : Cpu) :=
  {s with regs := s.regs.set .r15 (position s + sizeWord s),rip := s.rip+3, flags := Flags.add .q (position s) (sizeWord s) s.flags}

theorem advance_effect (s : Cpu) (live : s.ms = none) : step advance s = advanced s := by
  simp [advance,step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Value.writeView,Flags.addResult,Cpu.setFlags,
    Ea.addr,Ea.offset,fromReg,Regs.get,advanced,position,sizeWord,Cpu.readMem,Operand.locked]

theorem increment_effect (s : Cpu) (live : s.ms = none) :
    step increment s = {s with mem := updated s,rip := s.rip+5, flags := Flags.inc .q (eventCount s) s.flags} := by
  simp [increment,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,
    Cpu.setRip,Flags.addResult,Cpu.setFlags,Ea.addr,Ea.offset,fromReg,Regs.get,updated,
    eventCount,Cpu.readMem,Operand.locked]

structure Advanced (s t : Cpu) (base : Val) : Prop where
  pc : t.rip = base+77
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  args : t.regs = s.regs.set .r15 (position s+sizeWord s)
  memory : t.mem = updated s

theorem Advanced.limit_eq {s t : Cpu} {base : Val} (h : Advanced s t base) :
    limit t = limit s := by
  have sp : t.regs.rsp = s.regs.rsp := by rw [h.args]; rfl
  rw [limit,limit,sp,h.memory,updated,read_limit]

theorem Advanced.count_eq {s t : Cpu} {base : Val} (h : Advanced s t base) :
    eventCount t = eventCount s+1 := by
  have sp : t.regs.rsp = s.regs.rsp := by rw [h.args]; rfl
  rw [eventCount,sp,h.memory,updated,read_write_word]

theorem Advanced.outside {s t : Cpu} {base : Val} (h : Advanced s t base) (a : Val)
    (apart : ∀ i < 8, a ≠ s.regs.rsp+8+BitVec.ofNat 64 i) :
    t.mem.read a = s.mem.read a := by
  rw [h.memory,updated]
  exact writeN_outside _ _ _ _ _ apart

theorem next_effect (s : Cpu) (base : Val) (pc : s.rip = base+478)
    (live : s.ms = none) (back : canonical (base+77) = true) :
    Advanced s (execute nextCode s) base := by
  simp only [nextCode,execute,List.foldl_cons,List.foldl_nil]
  rw [advance_effect _ live,increment_effect _ (by exact live),
    step_jmp_rel _ (by exact live)]
  · refine ⟨?_,live,rfl,rfl,rfl⟩
    change s.rip + 3 + 5 + 5 + (-414) = _
    rw [pc]
    simp [BitVec.add_assoc]
  · change canonical (s.rip + 3 + 5 + 5 + (-414)) = true
    rw [pc]
    simpa [BitVec.add_assoc] using back

end Discv5.Step.X86_64
