import ImportedProofs.Discv5ENRDecode.X86Call
import ImportedProofs.Discv5ENRDecode.X86Block

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (move_effect)

def tablePtr (s : Cpu) := s.regs.get .rbp + 480#64
def encodedOffset (s : Cpu) := s.mem.readSize .q (s.regs.get .rbx + 8#64)

def prepareTable (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .r13 (encodedOffset s + s.regs.get .rbx)).set .rsi (tablePtr s)
    flags := Flags.add .q (encodedOffset s) (s.regs.get .rbx) s.flags
    rip := s.rip + 14#64}

def tableHeader (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.get .rsi) 9624#64, rip := s.rip + 7#64}

def parseSetup (s : Cpu) : Cpu :=
  {tableHeader (prepareTable s) with
    regs := (prepareTable s).regs.set .rdi (s.regs.get .rbx)
    rip := s.rip + 24#64}

def prepareOps : List Instr :=
  [⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 8}), 4⟩,
   ⟨.bin .add .q (.reg .r13) (.reg .rbx), 3⟩,
   ⟨.lea .q .rsi {base := some .rbp, disp := 480}, 7⟩]

def writeTable : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.imm 9624), 7⟩

theorem write_table (s : Cpu) (live : s.ms = none) : step writeTable s = tableHeader s := by
  simp [writeTable, tableHeader, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

theorem prepare_table (s : Cpu) (live : s.ms = none) : execute prepareOps s = prepareTable s := by
  simp only [prepareOps, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,
      step_add_reg_reg _ _ _ (by exact live), step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [prepareTable, encodedOffset, tablePtr, Ea.addr, Ea.offset, Cpu.getReg,
    Regs.get_set_same, Regs.get_set_ne, Value.writeView_q, Value.trunc_q, Flags.addResult, BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem parse_setup (s : Cpu) (live : s.ms = none) :
    execute Block.at80.ops s = parseSetup s := by
  change execute (prepareOps ++ [writeTable, Crypto.Poly1305.X86_64.move .rdi .rbx]) s = _
  rw [Crypto.Poly1305.X86_64.execute_append, prepare_table _ live]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [write_table (prepareTable s) live, move_effect (tableHeader (prepareTable s)) .rdi .rbx live]
  simp only [parseSetup, tableHeader, prepareTable, BitVec.add_assoc]
  rfl

theorem parse_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get .rbx + 8#64, 8⟩)
    (write : DataPermitted a ⟨true, tablePtr s, 8⟩) : DataGrants a Block.at80.ops s := by
  change DataGrants a (prepareOps ++ [writeTable, Crypto.Poly1305.X86_64.move .rdi .rbx]) s
  rw [Crypto.Poly1305.X86_64.data_grants_append, prepare_table _ live]
  constructor
  · refine ⟨⟨[⟨false, s.regs.get .rbx + 8#64, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · change some [(⟨false, ({base := some .rbx, disp := 8} : Ea).addr s (s.rip + 4#64), 8⟩ :
        Crypto.ARM64.Imported.DataAccess)] = _
      simp [Ea.addr, Ea.offset]
    · simpa using read
  · refine ⟨⟨[⟨true, tablePtr s, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · change some [(⟨true, ({base := some .rsi} : Ea).addr (prepareTable s)
        ((prepareTable s).rip + 7#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
      simp [Ea.addr, Ea.offset, prepareTable, Regs.get_set_same]
    · simpa using write

end Discv5.ENRDecode.X86_64
