import ImportedProofs.Secp256k1Sign.StepLoopRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def issue : List Instruction :=
  [⟨.add 25 0 22,2⟩,⟨.load .double 5 25 0,4⟩,⟨.add 22 22 5,2⟩,
   ⟨.load .double 5 25 8,4⟩,⟨.add 10 0 20,2⟩,⟨.add 11 0 25,2⟩]

def chooseCode (tag dist : Word) : List Instruction :=
  [⟨.addi 17 0 tag,2⟩,⟨.branch .ne 5 17 dist,4⟩]

def queryCode : List Instruction := [⟨.addi 11 25 16,4⟩]

def changeCode : List Instruction :=
  [⟨.addi 17 0 5,2⟩,⟨.branch .ltu 17 5 (-62),4⟩]

def dispatchSites :=
  [448,450,454,456,460,462,464,466,474,476,478,486,488,490,494,502,504,506,514].zip
    ((issue ++ chooseCode 1 10 ++ ([⟨.jump (-30),2⟩] : List Instruction) ++
      chooseCode 2 10 ++ ([⟨.jump (-42),2⟩] : List Instruction) ++
      chooseCode 3 14 ++ queryCode ++ ([⟨.jump (-58),2⟩] : List Instruction) ++
      changeCode ++ ([⟨.jump (-70),2⟩] : List Instruction)).map (some ∘ ordinary))

theorem dispatch_decoded (l : LinkLayout) :
    (([141,142,143,144,145,146,147,148,150,151,152,154,155,156,157,159,160,161,163] : List Nat).map
      fun i => (sites l)[i]?.map projectSite) = dispatchSites.map some := by
  cases l <;> rfl

end Discv5.Step.RISCV64
