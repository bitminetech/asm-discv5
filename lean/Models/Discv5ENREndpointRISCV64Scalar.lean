import Models.Discv5ENREndpointRISCV64Replay

noncomputable section

namespace Discv5.ENREndpoint.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

inductive GPR where
  | zero | ra | a2 | a3 | a4 | a0 | a1
  deriving DecidableEq

def GPR.number : GPR → BitVec 5
  | .zero => 0 | .ra => 1 | .a2 => 12 | .a3 => 13 | .a4 => 14 | .a0 => 10 | .a1 => 11

def GPR.ofNumber : BitVec 5 → Option GPR
  | 0 => some .zero | 1 => some .ra | 12 => some .a2 | 13 => some .a3
  | 14 => some .a4 | 10 => some .a0 | 11 => some .a1 | _ => none

def GPR.read (s : Machine) : GPR → Option Address
  | .zero => some 0#64
  | .ra => s.regs.get? .x1
  | .a2 => s.regs.get? .x12
  | .a3 => s.regs.get? .x13
  | .a4 => s.regs.get? .x14
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11

def GPR.write (s : Machine) (v : Address) : GPR → Machine
  | .zero => s
  | .ra => put s .x1 v
  | .a2 => put s .x12 v
  | .a3 => put s .x13 v
  | .a4 => put s .x14 v
  | .a0 => put s .x10 v
  | .a1 => put s .x11 v

abbrev Registers := GPR → Address

def agrees (s : Machine) (regs : Registers) : Prop := ∀ r, r.read s = some (regs r)

def setReg (rf : Registers) (r : GPR) (value : Address) : Registers :=
  fun i => if r ≠ .zero ∧ i = r then value else rf i

inductive Local where
  | add (dst src : GPR) (value : BitVec 12)
  | mask (dst src : GPR) (value : BitVec 12)
  | dword (dst src : GPR) (offset : BitVec 12)
  | word (dst src : GPR) (offset : BitVec 12)
  | storeDword (src dst : GPR) (offset : BitVec 12)
  | storeWord (src dst : GPR) (offset : BitVec 12)
  | branch (lhs rhs : GPR) (onEqual : Bool) (displacement : BitVec 13)
  | jump (displacement : BitVec 21)
  | returnToLink
  deriving DecidableEq

def Local.lower (i : Local) : instruction :=
  let r := fun p : GPR => regidx.Regidx p.number
  match i with
  | .add dst src imm => .ITYPE (imm, r src, r dst, .ADDI)
  | .mask dst src imm => .ITYPE (imm, r src, r dst, .ANDI)
  | .dword dst src off => .LOAD (off, r src, r dst, true, 4)
  | .word dst src off => .LOAD (off, r src, r dst, false, 8)
  | .storeDword src dst off => .STORE (off, r src, r dst, 4)
  | .storeWord src dst off => .STORE (off, r src, r dst, 8)
  | .branch lhs rhs sense off => .BTYPE (off, r rhs, r lhs, if sense then .BEQ else .BNE)
  | .jump off => .JAL (off, r .zero)
  | .returnToLink => .JALR (0, r .ra, r .zero)

def lowerToLocal : instruction → Option Local
  | .ITYPE (imm, .Regidx src, .Regidx dst, .ADDI) => do
    return .add (← GPR.ofNumber dst) (← GPR.ofNumber src) imm
  | .ITYPE (imm, .Regidx src, .Regidx dst, .ANDI) => do
    return .mask (← GPR.ofNumber dst) (← GPR.ofNumber src) imm
  | .LOAD (imm, .Regidx src, .Regidx dst, true, 4) => do
    return .dword (← GPR.ofNumber dst) (← GPR.ofNumber src) imm
  | .LOAD (imm, .Regidx src, .Regidx dst, false, 8) => do
    return .word (← GPR.ofNumber dst) (← GPR.ofNumber src) imm
  | .STORE (imm, .Regidx src, .Regidx dst, 4) => do
    return .storeDword (← GPR.ofNumber src) (← GPR.ofNumber dst) imm
  | .STORE (imm, .Regidx src, .Regidx dst, 8) => do
    return .storeWord (← GPR.ofNumber src) (← GPR.ofNumber dst) imm
  | .BTYPE (imm, .Regidx rhs, .Regidx lhs, .BEQ) => do
    return .branch (← GPR.ofNumber lhs) (← GPR.ofNumber rhs) true imm
  | .BTYPE (imm, .Regidx rhs, .Regidx lhs, .BNE) => do
    return .branch (← GPR.ofNumber lhs) (← GPR.ofNumber rhs) false imm
  | .JAL (imm, .Regidx 0) => some (.jump imm)
  | .JALR (0, .Regidx 1, .Regidx 0) => some .returnToLink
  | _ => none

def localAt (i : Slot) : Local := (lowerToLocal (siteAt i).scalar).getD .returnToLink

def Local.read (i : Local) (regs : Registers) : Option (Address × Nat) :=
  match i with
  | .dword _ src off => some (regs src + off.signExtend 64, 4)
  | .word _ src off => some (regs src + off.signExtend 64, 8)
  | _ => none

structure Store where
  virtual : Address
  width : Nat
  bytes : BitVec (8 * width)

def Local.write (i : Local) (regs : Registers) : Option Store :=
  match i with
  | .storeDword src dst off => some ⟨regs dst + off.signExtend 64, 4, (regs src).setWidth 32⟩
  | .storeWord src dst off => some ⟨regs dst + off.signExtend 64, 8, regs src⟩
  | _ => none

def Store.commit (place : Placement) (s : Machine) (w : Store) : Machine :=
  writeRAM s (place.backing w.virtual) w.width w.bytes

def Local.target (i : Local) (regs : Registers) (pc next : Address) : Address :=
  match i with
  | .branch lhs rhs sense off => if (regs lhs == regs rhs) == sense then pc + off.signExtend 64 else next
  | .jump off => pc + off.signExtend 64
  | .returnToLink => regs .ra
  | _ => next

def Local.update (i : Local) (regs : Registers) (mem : LinuxMapping) : Registers :=
  match i with
  | .add dst src imm => setReg regs dst (regs src + imm.signExtend 64)
  | .mask dst src imm => setReg regs dst (regs src &&& imm.signExtend 64)
  | .dword dst src off => setReg regs dst ((mappedBytes mem (regs src + off.signExtend 64) 4).zeroExtend 64)
  | .word dst src off => setReg regs dst (mappedBytes mem (regs src + off.signExtend 64) 8)
  | _ => regs

end Discv5.ENREndpoint.RISCV64
