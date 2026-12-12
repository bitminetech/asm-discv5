import ImportedProofs.Discv5MessageDecrypt.RISCV64.VirtualLocal
import ImportedProofs.Discv5HashRISCV64.VirtualImage

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage serialOp projectedOp)
open Discv5.LogDistance.RISCV64 (Site)

def prologue (linked : LinkedImage) : List Site := (sites linked).take 20

def beforeCopy (linked : LinkedImage) : List Site := ((sites linked).drop 26).take 11

def beforeOpen (linked : LinkedImage) : List Site := ((sites linked).drop 38).take 5

def restore (linked : LinkedImage) : List Site := ((sites linked).drop 47).take 14

def shortOffsets : List Nat := [46, 50, 54, 56]
def fullOffsets : List Nat := shortOffsets ++ [60, 64]

def callCopyOffset : Nat := 102
def callOpenOffset : Nat := 120

theorem prologue_projects (linked : LinkedImage) :
    (prologue linked).all serialOp = true := by cases linked <;> decide +kernel

theorem copy_preparation_projects (linked : LinkedImage) :
    (beforeCopy linked).all serialOp = true := by cases linked <;> decide +kernel

theorem open_preparation_projects (linked : LinkedImage) :
    (beforeOpen linked).all serialOp = true := by cases linked <;> decide +kernel

theorem restore_projects (linked : LinkedImage) :
    (restore linked).all serialOp = true := by cases linked <;> decide +kernel

theorem branches_project (linked : LinkedImage) :
    ((sites linked).filter fun row => ([46, 56, 64, 126] : List Nat).contains row.offset).all projectedOp = true := by
  cases linked <;> decide +kernel

end Discv5.MessageDecrypt.RISCV64
