import Proofs.Discv5ENRTextDecodeRISCV64DecodeRange

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def symbolDashValue (s : Machine) (base : Address) := linear s .x7 62 (base+256#64)
def symbolDashLiteral (s : Machine) (base : Address) := linear (symbolDashValue s base) .x17 45 (base+260#64)

def symbolBranch (s : Machine) (base : Address) (byte : BitVec 8) :=
  afterEqualTest (symbolDashLiteral s base) base 84 byte (45#8) (18#13)

def symbolUnderscoreValue (s : Machine) (base : Address) (byte : BitVec 8) :=
  linear (symbolBranch s base byte) .x7 63 (base+268#64)

def symbolDone (s : Machine) (base : Address) (byte : BitVec 8) :=
  if byte = 45#8 then symbolBranch s base byte else
    let stage := put (symbolUnderscoreValue s base byte) .nextPC (base+270#64)
    put (put stage .nextPC (base+278#64)) .PC (base+278#64)

structure DecodeSymbolGrant (p : Placement) (s : Machine) (base : Address) (byte : BitVec 8) : Prop where
  start : Cursor p base 82 s
  observed : GPR.x6.get s = some (byte.zeroExtend 64)
  literal : ExecutionBoundary p (symbolDashValue s base) base
  branch : ExecutionBoundary p (symbolDashLiteral s base) base
  aligned : Sail.BitVec.access (base+278#64) 0 = 0#1
  compressed : let stage := put (symbolDashLiteral s base) .nextPC (base+264#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage
  underscore : byte ≠ 45#8 → ExecutionBoundary p (symbolBranch s base byte) base
  jump : byte ≠ 45#8 → ExecutionBoundary p (symbolUnderscoreValue s base byte) base
  jumpCompressed : byte ≠ 45#8 → let stage := put (symbolUnderscoreValue s base byte) .nextPC (base+270#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

def decodeSymbolTrace (base : Address) (byte : BitVec 8) : List PublicAccess :=
  pcEvents base [252,256,260] ++ if byte = 45#8 then [] else pcEvents base [264,268]

theorem decode_symbol_observed {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (h : DecodeSymbolGrant p s base byte) :
    ObservedSteps base s (decodeSymbolTrace base byte) (symbolDone s base byte) ∧
      GPR.x7.get (symbolDone s base byte) = some (if byte = 45#8 then 62 else 63) ∧
      (symbolDone s base byte).regs.get? .PC = some (base+278#64) := by
  have p82 : sitePC base 82 + BitVec.ofNat 64 (siteAt 82).encoding.width = base+256#64 := by
    change base + 252#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (symbolDashValue s base) := by
    have step := addi_at 82 .x0 .x7 62 0 h.start rfl rfl
    dsimp only at step
    rw [p82] at step
    exact step
  let a := symbolDashValue s base
  have aPC : a.regs.get? .PC = some (sitePC base 83) := read_put _ _ _
  have p83 : sitePC base 83 + BitVec.ofNat 64 (siteAt 83).encoding.width = base+260#64 := by
    change base + 256#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (symbolDashLiteral s base) := by
    have step := addi_at 83 .x0 .x17 45 0 ⟨h.literal,aPC⟩ rfl rfl
    dsimp only at step
    rw [p83] at step
    exact step
  let b := symbolDashLiteral s base
  have bPC : b.regs.get? .PC = some (sitePC base 84) := read_put _ _ _
  have val : GPR.x6.get b = some (byte.zeroExtend 64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans ((linear_get_other _ _ _ _ _ (by decide)).trans h.observed)
  have dash : GPR.x17.get b = some ((45#8).zeroExtend 64) := linear_get_same _ _ _ _ (by decide)
  have dst : sitePC base 84 + (18#13).signExtend 64 = base+278#64 := by
    change base + 260#64 + 18#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 84 + BitVec.ofNat 64 (siteAt 84).encoding.width = base+264#64 := by
    change base + 260#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 84 + (18#13).signExtend 64) 0 = 0#1 := by
    rw [dst]
    exact h.aligned
  have third : (retireWithin base).run b = .ok true (symbolBranch s base byte) :=
    equal_test 84 .x6 .x17 byte (45#8) (18#13) ⟨h.branch,bPC⟩ val dash rfl aligned (by
      dsimp only; rw [fall]; exact h.compressed)
  have firstThree : ObservedSteps base s (pcEvents base [252,256,260]) (symbolBranch s base byte) :=
    (one_plain 82 h.start.ordinary h.start.pc first rfl).append
      ((one_plain 83 h.literal aPC second rfl).append (one_plain 84 h.branch bPC third rfl))
  have bValue : GPR.x7.get b = some 62 :=
    (linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide))
  have cValue : GPR.x7.get (symbolBranch s base byte) = some 62 :=
    (equal_keeps _ _ _ _ _).trans bValue
  have pc := equal_pc (s:=b) (base:=base) 84 byte (45#8) (18#13)
  rw [fall,dst] at pc
  unfold symbolDone decodeSymbolTrace
  by_cases hit : byte = 45#8
  · simp only [if_pos hit,List.append_nil]
    rw [if_pos hit] at pc
    exact ⟨firstThree,cValue,pc⟩
  have cPC : (symbolBranch s base byte).regs.get? .PC = some (sitePC base 85) := by
    rw [if_neg hit] at pc
    exact pc
  have p85 : sitePC base 85 + BitVec.ofNat 64 (siteAt 85).encoding.width = base+268#64 := by
    change base + 264#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run (symbolBranch s base byte) = .ok true (symbolUnderscoreValue s base byte) := by
    have step := addi_at 85 .x0 .x7 63 0 ⟨h.underscore hit,cPC⟩ rfl rfl
    dsimp only at step
    rw [p85] at step
    exact step
  let c := symbolUnderscoreValue s base byte
  have dPC : c.regs.get? .PC = some (sitePC base 86) := read_put _ _ _
  have jumpDst : sitePC base 86 + (10#21).signExtend 64 = base+278#64 := by
    change base + 268#64 + 10#64 = _
    rw [BitVec.add_assoc]
    rfl
  have jumpFall : sitePC base 86 + BitVec.ofNat 64 (siteAt 86).encoding.width = base+270#64 := by
    change base + 268#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have jumpAligned : Sail.BitVec.access (sitePC base 86 + (10#21).signExtend 64) 0 = 0#1 := by
    rw [jumpDst]
    exact h.aligned
  have fifth := jump_at 86 (10#21) ⟨h.jump hit,dPC⟩ rfl jumpAligned (by
    dsimp only; rw [jumpFall]; exact h.jumpCompressed hit)
  dsimp only at fifth
  rw [jumpDst,jumpFall] at fifth
  simp only [if_neg hit]
  have last : ObservedSteps base c [pcEvent base 268] (put (put (put c .nextPC (base+270#64)) .nextPC
      (base+278#64)) .PC (base+278#64)) := one_plain 86 (h.jump hit) dPC fifth rfl
  have fourthSeen := one_plain 85 (h.underscore hit) cPC fourth rfl
  refine ⟨firstThree.append (fourthSeen.append last),?_,read_put _ _ _⟩
  rw [GPR.get_pc,GPR.get_next,GPR.get_next]
  exact linear_get_same (symbolBranch s base byte) .x7 63 (base+268#64) (by decide)

theorem decode_symbol {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (h : DecodeSymbolGrant p s base byte) :
    (∃ n ≤ 5, RunsFor base n s (symbolDone s base byte)) ∧
      GPR.x7.get (symbolDone s base byte) = some (if byte = 45#8 then 62 else 63) ∧
      (symbolDone s base byte).regs.get? .PC = some (base+278#64) := by
  obtain ⟨trace,value,pc⟩ := decode_symbol_observed h
  have bound : (decodeSymbolTrace base byte).length ≤ 5 := by
    unfold decodeSymbolTrace
    split <;> (first | change 3 ≤ 5 | change 5 ≤ 5) <;> decide
  exact ⟨⟨_,bound,trace.monitored⟩,value,pc⟩

end Discv5.ENRTextDecode.RISCV64
