import Proofs.Discv5DeriveKeysRISCV64Segments

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

def saves : List Nat := [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96]

def stores (p : Addr) (offsets : List Nat) :=
  offsets.map fun i => Access.write (p + BitVec.ofNat 64 i) .double

def loads (p : Addr) (offsets : List Nat) :=
  offsets.map fun i => Access.read (p + BitVec.ofNat 64 i) .double

theorem entry_data (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace prefixOps s =
      stores (frameSP s) (saves ++ [128, 112, 120]) := by
  simp (config := {decide := true}) [Discv5.Reseed.RISCV64.dataTrace, prefixOps, savedRegs,
    Instruction.step, Op.accesses, CPU.advance, CPU.put, CPU.reg, CPU.write, frameSP,
    BitVec.sub_eq_add_neg, stores, saves, BitVec.add_assoc]

theorem exit_data (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace exitOps s = loads (s.reg 2) saves := by
  simp (config := {decide := true}) [Discv5.Reseed.RISCV64.dataTrace, exitOps, savedRegs,
    Instruction.step, Op.accesses, CPU.advance, CPU.put, CPU.reg, saves, loads]

def Setup.storesAt : Setup → List Nat
  | .salt => [192, 176, 184]
  | .extract => [264, 416, 400, 408]
  | .label => [472, 456, 464]
  | .ids => []
  | .expand => [576, 584, 824, 808, 816]

theorem Setup.data (b : Setup) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace b.code s = stores (s.reg 2) b.storesAt := by
  cases b <;> simp (config := {decide := true}) [Discv5.Reseed.RISCV64.dataTrace, Setup.code,
    saltCode, extractCode, labelCode, idsCode, expandCode, Instruction.step, Op.accesses, CPU.advance,
    CPU.put, CPU.reg, CPU.write, stores, Setup.storesAt, BitVec.add_assoc]

def outputAccesses (sp dst : Addr) : List Access :=
  [.read (sp + 832) .double, .write (dst + 0) .double, .read (sp + 840) .double, .write (dst + 8) .double,
   .read (sp + 848) .double, .write (dst + 16) .double, .read (sp + 856) .double, .write (dst + 24) .double]

theorem publish_data (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace publishCode s = outputAccesses (s.reg 2) (s.reg 21) := by
  simp (config := {decide := true}) [Discv5.Reseed.RISCV64.dataTrace, publishCode, outputAccesses,
    Instruction.step, Op.accesses, CPU.advance, CPU.put, CPU.reg, CPU.write]

end Discv5.DeriveKeys.RISCV64
