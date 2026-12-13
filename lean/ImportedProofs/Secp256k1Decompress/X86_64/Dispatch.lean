import ImportedProofs.Secp256k1Decompress.X86_64.Entry

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

def testStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def branchReject : Instr := ⟨.jcc .ne 0x96#64, 6⟩
def dispatch : List Instr := [testStatus, branchReject]

structure Dispatched (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if s.regs.get .rax = 0#64 then 0x2b#64 else 0xc1#64)
  regs : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem dispatch_effect {base : Val} {s : Cpu} (atReturn : s.rip = base + 0x22#64)
    (live : s.ms = none) (target : canonical (base + 0xc1#64) = true) :
    Dispatched base s (execute dispatch s) := by
  let t := step testStatus s
  have test : t = {s with
      flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
      oracle := s.oracle.draw.2
      rip := s.rip + 3#64} := by
    simp [t, testStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]
  have ready : t.ms = none := by rw [test]; exact live
  have canonicalBranch : canonical (t.rip + 6#64 + 0x96#64) = true := by
    rw [test, atReturn]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  have zero : t.flags.zf = (s.regs.get .rax == 0#64) := by
    simp [test, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  change Dispatched base s (step branchReject t)
  rw [branchReject, step_jcc _ _ ready (fun _ => canonicalBranch)]
  simp only [Cc.eval, zero]
  by_cases status : s.regs.get .rax = 0#64 <;>
    constructor <;> simp [status, Cpu.setRip, test, atReturn, BitVec.add_assoc, live]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem dispatch_checked : checkPath 0x22 dispatch = true := by decide +kernel

theorem dispatch_replay {base : Val} {s : Cpu} {a : Authority}
    (atReturn : s.rip = base + 0x22#64) (live : s.ms = none)
    (target : canonical (base + 0xc1#64) = true)
    (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a dispatch s) :
    LinkedReplay (family base) a s (parentTrace dispatch s) (execute dispatch s) :=
  path_replay dispatch_checked atReturn image code grants (dispatch_effect atReturn live target).live

end Discv5.Imported.Secp256k1Decompress.X86_64
