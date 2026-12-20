import ImportedProofs.Secp256k1Sign.RecordCodeARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)

def target (layout : LinkLayout) (base : BitVec 64) (e : Edge) :=
  base + BitVec.ofInt 64 (targetOffset layout e)

def branch (layout : LinkLayout) (e : Edge) : Instr :=
  .bl (BitVec.ofInt 64 (targetOffset layout e) - BitVec.ofNat 64 (site e))

def child (layout : LinkLayout) (base : BitVec 64) (e : Edge) (s : State) : State :=
  (s.writeReg64 .lr (s.pc + 4)).setPC (target layout base e)

set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

theorem call_decoded (layout : LinkLayout) (e : Edge) :
    decodeAt (image layout) (site e) = some (branch layout e) := by
  cases layout <;> cases e <;> decide +kernel

theorem call_effect (layout : LinkLayout) (e : Edge) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site e)) :
    runDecoded [branch layout e] s = child layout base e s := by
  have jump : s.pc + (BitVec.ofInt 64 (targetOffset layout e) - BitVec.ofNat 64 (site e)) =
      target layout base e := by
    rw [pc,target]
    bv_omega
  simp only [branch,child,runDecoded,Arm64.execInstWithSvc]
  exact congrArg ((s.writeReg64 .lr (s.pc + 4)).setPC) jump

end Discv5.RecordBuild.ARM64
