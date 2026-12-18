import Proofs.Discv5DeriveKeysRISCV64Call

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32768
set_option maxHeartbeats 8500000

def saltCode : List Instruction :=
  [⟨.addi 6 2 (176), 4⟩,
   ⟨.addi 5 0 (63), 4⟩,
   ⟨.store .double 5 6 16, 4⟩,
   ⟨.addi 17 0 (88), 4⟩,
   ⟨.store .double 17 6 0, 4⟩,
   ⟨.addi 17 0 (24), 2⟩,
   ⟨.store .double 17 6 8, 4⟩,
   ⟨.addi 10 2 (200), 2⟩,
   ⟨.add 11 0 19, 2⟩,
   ⟨.addi 12 0 (63), 4⟩]

def extractCode : List Instruction :=
  [⟨.addi 5 0 (136), 4⟩,
   ⟨.store .double 5 2 264, 2⟩,
   ⟨.addi 6 2 (400), 4⟩,
   ⟨.addi 5 0 (32), 4⟩,
   ⟨.store .double 5 6 16, 4⟩,
   ⟨.addi 17 0 (56), 4⟩,
   ⟨.store .double 17 6 0, 4⟩,
   ⟨.addi 17 0 (24), 2⟩,
   ⟨.store .double 17 6 8, 4⟩,
   ⟨.addi 10 2 (176), 2⟩,
   ⟨.addi 11 2 (112), 2⟩,
   ⟨.addi 12 2 (264), 2⟩,
   ⟨.addi 13 2 (424), 2⟩]

def labelCode : List Instruction :=
  [⟨.addi 6 2 (456), 4⟩,
   ⟨.addi 5 0 (90), 4⟩,
   ⟨.store .double 5 6 16, 4⟩,
   ⟨.addi 17 0 (120), 4⟩,
   ⟨.store .double 17 6 0, 4⟩,
   ⟨.addi 17 0 (24), 2⟩,
   ⟨.store .double 17 6 8, 4⟩,
   ⟨.addi 10 2 (480), 2⟩,
   ⟨.auipc 11 0, 4⟩,
   ⟨.addi 11 11 (-252), 4⟩,
   ⟨.addi 12 0 (26), 2⟩]

def idsCode : List Instruction :=
  [⟨.add 11 0 20, 2⟩,
   ⟨.addi 12 0 (64), 4⟩]

def expandCode : List Instruction :=
  [⟨.addi 5 0 (32), 4⟩,
   ⟨.store .double 5 2 576, 4⟩,
   ⟨.addi 5 0 (224), 4⟩,
   ⟨.store .double 5 2 584, 4⟩,
   ⟨.addi 6 2 (808), 4⟩,
   ⟨.store .double 0 6 16, 4⟩,
   ⟨.addi 17 0 (56), 4⟩,
   ⟨.store .double 17 6 0, 4⟩,
   ⟨.addi 17 0 (24), 2⟩,
   ⟨.store .double 17 6 8, 4⟩,
   ⟨.addi 10 2 (400), 2⟩,
   ⟨.addi 11 2 (456), 2⟩,
   ⟨.addi 12 2 (576), 2⟩,
   ⟨.addi 13 2 (584), 2⟩,
   ⟨.addi 14 2 (808), 2⟩]

inductive Setup where
  | salt | extract | label | ids | expand

def Setup.offset : Setup → Nat
  | .salt => 0x4e
  | .extract => 0x74
  | .label => 0xa0
  | .ids => 0xca
  | .expand => 0xd4

def Setup.code : Setup → List Instruction
  | .salt => saltCode
  | .extract => extractCode
  | .label => labelCode
  | .ids => idsCode
  | .expand => expandCode

def Setup.edge : Setup → Edge
  | .salt => .salt
  | .extract => .extract
  | .label => .label
  | .ids => .ids
  | .expand => .expand

def Setup.block (layout : LinkLayout) : Setup → List Site
  | .salt => ((sites layout).drop 31).take 10
  | .extract => ((sites layout).drop 42).take 13
  | .label => ((sites layout).drop 56).take 11
  | .ids => ((sites layout).drop 68).take 2
  | .expand => ((sites layout).drop 71).take 15

theorem Setup.checked (block : Setup) (layout : LinkLayout) :
    (block.block layout).map projectSite = block.code.map some := by
  cases block <;> cases layout <;> decide +kernel

end Discv5.DeriveKeys.RISCV64
