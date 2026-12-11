import ImportedProofs.Discv5HashRISCV64.VirtualLocal

namespace Discv5.Hash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sequential)

set_option maxHeartbeats 15000000
set_option maxRecDepth 1000000

def prefixBlock (linked : LinkedImage) : List Site := (sites linked).take 24
def digestArgsBlock (linked : LinkedImage) : List Site := ((sites linked).drop 25).take 2
def endBlock (linked : LinkedImage) : List Site := (sites linked).drop 31

def serialOp (site : Site) : Bool := (scalarOp site.instr).any (fun op => validOperands op && sequential op)
def projectedOp (site : Site) : Bool := (scalarOp site.instr).any validOperands

theorem prefix_projects (linked : LinkedImage) :
    (prefixBlock linked).all serialOp = true := by cases linked <;> decide +kernel

theorem digest_args_projects (linked : LinkedImage) :
    (digestArgsBlock linked).all serialOp = true := by cases linked <;> decide +kernel

theorem restore_projects (linked : LinkedImage) :
    ((endBlock linked).take 14).all serialOp = true := by cases linked <;> decide +kernel

theorem return_projects (linked : LinkedImage) :
    projectedOp (siteAt linked 45) = true := by cases linked <;> decide +kernel

theorem selector_projects (linked : LinkedImage) :
    projectedOp (siteAt linked 27) = true := by cases linked <;> decide +kernel

theorem resume_projects (linked : LinkedImage) :
    projectedOp (siteAt linked 29) = true := by cases linked <;> decide +kernel

end Discv5.Hash.RISCV64
