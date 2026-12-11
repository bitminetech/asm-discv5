import Proofs.Discv5SetEndpointRISCV64Endpoint

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def regNumber (idx : regidx) : Nat := match idx with | .Regidx n => n.toNat

def numberedReg : Nat → Register
  | 1 => .x1
  | 2 => .x2
  | 3 => .x3
  | 4 => .x4
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 8 => .x8
  | 9 => .x9
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 15 => .x15
  | 16 => .x16
  | 17 => .x17
  | 18 => .x18
  | 19 => .x19
  | 20 => .x20
  | 21 => .x21
  | 22 => .x22
  | 23 => .x23
  | 24 => .x24
  | 25 => .x25
  | 26 => .x26
  | 27 => .x27
  | 28 => .x28
  | 29 => .x29
  | 30 => .x30
  | _ => .x31

def decodeGPR (s : Machine) (idx : regidx) : Option Address :=
  if regNumber idx = 0 then some 0 else
    match numberedReg (regNumber idx) with
    | .x1 => s.regs.get? .x1
    | .x2 => s.regs.get? .x2
    | .x3 => s.regs.get? .x3
    | .x4 => s.regs.get? .x4
    | .x5 => s.regs.get? .x5
    | .x6 => s.regs.get? .x6
    | .x7 => s.regs.get? .x7
    | .x8 => s.regs.get? .x8
    | .x9 => s.regs.get? .x9
    | .x10 => s.regs.get? .x10
    | .x11 => s.regs.get? .x11
    | .x12 => s.regs.get? .x12
    | .x13 => s.regs.get? .x13
    | .x14 => s.regs.get? .x14
    | .x15 => s.regs.get? .x15
    | .x16 => s.regs.get? .x16
    | .x17 => s.regs.get? .x17
    | .x18 => s.regs.get? .x18
    | .x19 => s.regs.get? .x19
    | .x20 => s.regs.get? .x20
    | .x21 => s.regs.get? .x21
    | .x22 => s.regs.get? .x22
    | .x23 => s.regs.get? .x23
    | .x24 => s.regs.get? .x24
    | .x25 => s.regs.get? .x25
    | .x26 => s.regs.get? .x26
    | .x27 => s.regs.get? .x27
    | .x28 => s.regs.get? .x28
    | .x29 => s.regs.get? .x29
    | .x30 => s.regs.get? .x30
    | .x31 => s.regs.get? .x31
    | _ => none

def assignGPR (s : Machine) (idx : regidx) (v : Address) : Machine :=
  if regNumber idx = 0 then s else
    match numberedReg (regNumber idx) with
    | .x1 => put s .x1 v
    | .x2 => put s .x2 v
    | .x3 => put s .x3 v
    | .x4 => put s .x4 v
    | .x5 => put s .x5 v
    | .x6 => put s .x6 v
    | .x7 => put s .x7 v
    | .x8 => put s .x8 v
    | .x9 => put s .x9 v
    | .x10 => put s .x10 v
    | .x11 => put s .x11 v
    | .x12 => put s .x12 v
    | .x13 => put s .x13 v
    | .x14 => put s .x14 v
    | .x15 => put s .x15 v
    | .x16 => put s .x16 v
    | .x17 => put s .x17 v
    | .x18 => put s .x18 v
    | .x19 => put s .x19 v
    | .x20 => put s .x20 v
    | .x21 => put s .x21 v
    | .x22 => put s .x22 v
    | .x23 => put s .x23 v
    | .x24 => put s .x24 v
    | .x25 => put s .x25 v
    | .x26 => put s .x26 v
    | .x27 => put s .x27 v
    | .x28 => put s .x28 v
    | .x29 => put s .x29 v
    | .x30 => put s .x30 v
    | .x31 => put s .x31 v
    | _ => s

theorem number_cases (n : BitVec 5) :
    n = 0#5 ∨
      n = 1#5 ∨
      n = 2#5 ∨
      n = 3#5 ∨
      n = 4#5 ∨
      n = 5#5 ∨
      n = 6#5 ∨
      n = 7#5 ∨
      n = 8#5 ∨
      n = 9#5 ∨
      n = 10#5 ∨
      n = 11#5 ∨
      n = 12#5 ∨
      n = 13#5 ∨
      n = 14#5 ∨
      n = 15#5 ∨
      n = 16#5 ∨
      n = 17#5 ∨
      n = 18#5 ∨
      n = 19#5 ∨
      n = 20#5 ∨
      n = 21#5 ∨
      n = 22#5 ∨
      n = 23#5 ∨
      n = 24#5 ∨
      n = 25#5 ∨
      n = 26#5 ∨
      n = 27#5 ∨
      n = 28#5 ∨
      n = 29#5 ∨
      n = 30#5 ∨
      n = 31#5 := by
  have finite : ∀ i : Fin 32,
    BitVec.ofFin i = 0#5 ∨
      BitVec.ofFin i = 1#5 ∨
      BitVec.ofFin i = 2#5 ∨
      BitVec.ofFin i = 3#5 ∨
      BitVec.ofFin i = 4#5 ∨
      BitVec.ofFin i = 5#5 ∨
      BitVec.ofFin i = 6#5 ∨
      BitVec.ofFin i = 7#5 ∨
      BitVec.ofFin i = 8#5 ∨
      BitVec.ofFin i = 9#5 ∨
      BitVec.ofFin i = 10#5 ∨
      BitVec.ofFin i = 11#5 ∨
      BitVec.ofFin i = 12#5 ∨
      BitVec.ofFin i = 13#5 ∨
      BitVec.ofFin i = 14#5 ∨
      BitVec.ofFin i = 15#5 ∨
      BitVec.ofFin i = 16#5 ∨
      BitVec.ofFin i = 17#5 ∨
      BitVec.ofFin i = 18#5 ∨
      BitVec.ofFin i = 19#5 ∨
      BitVec.ofFin i = 20#5 ∨
      BitVec.ofFin i = 21#5 ∨
      BitVec.ofFin i = 22#5 ∨
      BitVec.ofFin i = 23#5 ∨
      BitVec.ofFin i = 24#5 ∨
      BitVec.ofFin i = 25#5 ∨
      BitVec.ofFin i = 26#5 ∨
      BitVec.ofFin i = 27#5 ∨
      BitVec.ofFin i = 28#5 ∨
      BitVec.ofFin i = 29#5 ∨
      BitVec.ofFin i = 30#5 ∨
      BitVec.ofFin i = 31#5 := by decide +kernel
  exact finite n.toFin

macro "split_gpr " n:ident : tactic =>
  `(tactic| rcases number_cases $n with
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;> subst $n)

theorem decodeGPR_run (s : Machine) (idx : regidx) :
    (rX_bits idx).run s = match decodeGPR s idx with
      | some v => .ok v s
      | none => (throw (.Unreachable) : SailM Address).run s := by
  cases idx with
  | Regidx n =>
    split_gpr n <;>
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_bind,run_pure,decodeGPR,
        regNumber,numberedReg,LeanRV64D.readReg,PreSail.readReg,show
        (get : SailM Machine).run s = .ok s s from rfl] <;> (first | rfl | split <;> split <;> simp_all [run_pure])

theorem assignGPR_run (s : Machine) (idx : regidx) (value : Address) :
    (wX_bits idx value).run s = .ok () (assignGPR s idx value) := by
  cases idx with
  | Regidx n => split_gpr n <;> rfl

theorem assignGPR_patch (s : Machine) (idx : regidx) (v : Address) (peer : Address) (byte : BitVec 8) :
    assignGPR (patchRAM s peer byte) idx v = patchRAM (assignGPR s idx v) peer byte := by
  cases idx with
  | Regidx n => split_gpr n <;> rfl

theorem decodeGPR_patch (s : Machine) (idx : regidx) (peer : Address) (byte : BitVec 8) :
    decodeGPR (patchRAM s peer byte) idx = decodeGPR s idx := by
  cases idx with
  | Regidx n => split_gpr n <;> rfl

theorem assignGPR_stack (s : Machine) (idx : regidx) (value : Address) :
    (assignGPR s idx value).regs.get? .x2 =
      if regNumber idx = 2 then some value else s.regs.get? .x2 := by
  cases idx with
  | Regidx n =>
    split_gpr n <;> simp [assignGPR,regNumber,numberedReg,read_put,read_put_other]

end Discv5.SetEndpoint.RISCV64
