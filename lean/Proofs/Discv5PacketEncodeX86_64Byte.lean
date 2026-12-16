import Proofs.Discv5PacketEncodeX86_64Resume

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside)

def putByte (s : Cpu) (next addr value : Val) :=
  {s with rip := next, mem := s.mem.writeN addr value 1}

theorem store_byte {i j : Site} (rel : Relocations base p calls) (c : Cursor base calls i s)
    (fit : Region.Valid ⟨base,extent⟩) (op : Instr) (addr value : Val)
    (inst : (instructions base p)[i.val]! = op)
    (effect : step op s = putByte s (sitePC base j) addr value)
    (outside : ¬Region.Contains ⟨base,extent⟩ addr) :
    let t := putByte s (sitePC base j) addr value
    Path base s [(s,op)] t ∧ Cursor base calls j t := by
  refine ⟨c.more rel inst effect (.done _),c.live,rfl,caller_preserved c.image fit ?_⟩
  intro a ha
  apply writeN_outside
  intro k hk
  have zero : k = 0 := by omega
  subst k
  simpa using (show a ≠ addr from fun eq => outside (eq ▸ ha))

theorem immediate_byte (s : Cpu) (ea : Ea) (len : Nat) (value : Val)
    (live : s.ms = none) (unlocked : ea.lock = false) :
    let next := s.rip + BitVec.ofNat 64 len
    step ⟨.mov .b (.mem ea) (.imm value),len⟩ s =
      putByte s next (ea.addr s next) (value &&& 255#64) := by
  simp [step,Cpu.stopped,live,unlocked,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,Value.trunc,Size.mask,putByte,Mem.writeSize,Size.bytes]

theorem register_byte (s : Cpu) (ea : Ea) (len : Nat) (r : GPR)
    (live : s.ms = none) (unlocked : ea.lock = false) :
    let next := s.rip + BitVec.ofNat 64 len
    step ⟨.mov .b (.mem ea) (.reg r),len⟩ s =
      putByte s next (ea.addr s next) (s.regs.get r &&& 255#64) := by
  rw [step_mov_mem_reg _ _ _ live unlocked]
  rfl

theorem store_value (s : Cpu) (next addr value : Val) :
    let t := putByte s next addr value
    t.mem.read addr = value.truncate 8 ∧
    (∀ a, a ≠ addr → t.mem.read a = s.mem.read a) := by
  refine ⟨?_,?_⟩
  · simp [putByte,Mem.writeN,Mem.write,Mem.read]
  · intro a diff
    apply writeN_outside
    intro k hk
    have zero : k = 0 := by omega
    subst k
    simpa using diff

end Discv5.PacketEncode.X86_64
