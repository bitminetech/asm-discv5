import Models.Discv5ShellEndpointLinuxRISCV64Replay

noncomputable section

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

inductive GPR where
  | zero | ra | t0 | t1 | t2 | t3 | t4 | a0 | a1
  deriving DecidableEq

def GPR.number : GPR → BitVec 5
  | .zero => 0 | .ra => 1 | .t0 => 5 | .t1 => 6 | .t2 => 7 | .t3 => 28 | .t4 => 29 | .a0 => 10 | .a1 => 11

def GPR.ofNumber : BitVec 5 → Option GPR
  | 0 => some .zero | 1 => some .ra | 5 => some .t0 | 6 => some .t1
  | 7 => some .t2 | 28 => some .t3 | 29 => some .t4 | 10 => some .a0 | 11 => some .a1 | _ => none

def GPR.read (s : Machine) : GPR → Option Address
  | .zero => some 0#64
  | .ra => s.regs.get? .x1
  | .t0 => s.regs.get? .x5
  | .t1 => s.regs.get? .x6
  | .t3 => s.regs.get? .x28
  | .t4 => s.regs.get? .x29
  | .t2 => s.regs.get? .x7
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11

def GPR.write (s : Machine) (v : Address) : GPR → Machine
  | .zero => s
  | .ra => put s .x1 v
  | .t0 => put s .x5 v
  | .t1 => put s .x6 v
  | .t3 => put s .x28 v
  | .t4 => put s .x29 v
  | .t2 => put s .x7 v
  | .a0 => put s .x10 v
  | .a1 => put s .x11 v

abbrev Registers := GPR → Address

def agrees (s : Machine) (regs : Registers) : Prop := ∀ r, r.read s = some (regs r)

def setReg (rf : Registers) (r : GPR) (value : Address) : Registers :=
  fun i => if r ≠ .zero ∧ i = r then value else rf i

inductive Local where
  | add (dst src : GPR) (value : BitVec 12)
  | mask (dst src : GPR) (value : BitVec 12)
  | half (dst src : GPR) (offset : BitVec 12)
  | shift (dst src : GPR) (amount : BitVec 6) (left : Bool)
  | bitOr (dst lhs rhs : GPR)
  | upper (dst : GPR) (immediate : BitVec 20)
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
  | .half dst src off => .LOAD (off, r src, r dst, true, 2)
  | .shift dst src amount left => .SHIFTIOP (amount, r src, r dst, if left then .SLLI else .SRLI)
  | .bitOr dst lhs rhs => .RTYPE (r rhs, r lhs, r dst, .OR)
  | .upper dst imm => .UTYPE (imm, r dst, .LUI)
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
  | .LOAD (imm, .Regidx src, .Regidx dst, true, 2) => do
    return .half (← GPR.ofNumber dst) (← GPR.ofNumber src) imm
  | .SHIFTIOP (amount, .Regidx src, .Regidx dst, .SLLI) => do
    return .shift (← GPR.ofNumber dst) (← GPR.ofNumber src) amount true
  | .SHIFTIOP (amount, .Regidx src, .Regidx dst, .SRLI) => do
    return .shift (← GPR.ofNumber dst) (← GPR.ofNumber src) amount false
  | .RTYPE (.Regidx rhs, .Regidx lhs, .Regidx dst, .OR) => do
    return .bitOr (← GPR.ofNumber dst) (← GPR.ofNumber lhs) (← GPR.ofNumber rhs)
  | .UTYPE (imm, .Regidx dst, .LUI) => do
    return .upper (← GPR.ofNumber dst) imm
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
  | .half _ src off => some (regs src + off.signExtend 64, 2)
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
  | .half dst src off => setReg regs dst ((mappedBytes mem (regs src + off.signExtend 64) 2).zeroExtend 64)
  | .shift dst src amount left =>
    setReg regs dst (if left then regs src <<< amount.toNat else regs src >>> amount.toNat)
  | .bitOr dst lhs rhs => setReg regs dst (regs lhs ||| regs rhs)
  | .upper dst imm => setReg regs dst ((imm ++ (0#12)).signExtend 64)
  | .dword dst src off => setReg regs dst ((mappedBytes mem (regs src + off.signExtend 64) 4).zeroExtend 64)
  | .word dst src off => setReg regs dst (mappedBytes mem (regs src + off.signExtend 64) 8)
  | _ => regs

end Discv5.ShellEndpoint.LinuxRISCV64
