import ImportedProofs.Discv5ENRDecode.X86ListScan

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
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

def listGate (t : Cpu) :=
  let u := setImmediate t .rax 1 5
  jumped (compared u (u.regs.get .r9) 55 4) .be 15 2

def addEight (t : Cpu) :=
  {t with
    regs := t.regs.set .rax (t.regs.get .rax + 8)
    flags := Flags.add .q (t.regs.get .rax) 8 t.flags
    rip := t.rip + 4#64}

def shiftThree (t : Cpu) :=
  let x := t.regs.get .rax
  let n := t.oracle.cursor
  {t with
    regs := t.regs.set .rax (x >>> 3)
    flags := Flags.shiftFlags .shr .q x (x >>> 3) 3 (t.oracle.bits n) (t.oracle.bits (n+1))
      (t.oracle.bits (n+2)) t.flags
    oracle := {t.oracle with cursor := n + 3}, rip := t.rip + 4#64}

def incrementWidth (t : Cpu) :=
  {t with
    regs := t.regs.set .rax (t.regs.get .rax + 1)
    flags := Flags.inc .q (t.regs.get .rax) t.flags
    rip := t.rip + 3#64}

def longHeader (t : Cpu) := incrementWidth (shiftThree (addEight t))

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_list_gate (a : Authority) (t : Cpu) (live : t.ms = none)
    (target : canonical (t.rip + 26#64) = true) :
    Run a t Block.at497.ops (listGate t) := by
  have first : Run a t [⟨.mov .d (.reg .rax) (.imm 1), 5⟩] (setImmediate t .rax 1 5) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_reg_imm _ _ _ live]
    rfl
  have cmp := run_cmp_imm a _ .r9 55 4 first.live
  have jump := run_jcc a _ .be 15 2 cmp.live (by
    simp only [compared, setImmediate, BitVec.add_assoc]; exact target)
  exact (first.append cmp).append jump

theorem run_long_header (a : Authority) (t : Cpu) (live : t.ms = none) :
    Run a t Block.at512.ops (longHeader t) := by
  have eight : step ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩ t = addEight t := by
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
      Flags.addResult, Value.writeView_q, Value.trunc_q, addEight]
  have shift (v : Cpu) (running : v.ms = none) :
      step ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩ v = shiftThree v := by
    rw [step_shift_reg_nonzero _ _ _ _ running (by decide)]
    simp only [Cpu.getReg, Value.trunc_q, Value.writeView_q]
    rfl
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [eight, shift _ (by exact live), step_inc_reg _ _ (by exact live)]
  simp only [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult]
  rfl

end Discv5.ENRDecode.X86_64
