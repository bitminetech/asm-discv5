import ImportedProofs.Secp256k1Sign.SetupARM64
import ImportedProofs.Discv5HashARM64.Model

namespace Discv5.IDSign.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)

def copyAddress (base : Address) := base - 0x1270#64
def hashAddress (base : Address) := base - 0x1030#64
def signAddress (base : Address) (layout : LinkLayout) := base + BitVec.ofInt 64 (signOffset layout)

inductive Call where
  | domain | challenge | ephemeral | destination | digest | sign

def Call.offset : Call → Nat
  | .domain => 0x40
  | .challenge => 0x4c
  | .ephemeral => 0x58
  | .destination => 0x64
  | .digest => 0x78
  | .sign => 0x88

def Call.target (layout : LinkLayout) (base : BitVec 64) : Call → BitVec 64
  | .domain | .challenge | .ephemeral | .destination => copyAddress base
  | .digest => hashAddress base
  | .sign => signAddress base layout

def Call.instruction (layout : LinkLayout) (call : Call) : Instr :=
  .bl (call.target layout 0 - BitVec.ofNat 64 call.offset)

def Call.child (layout : LinkLayout) (base : BitVec 64) (call : Call) (s : State) : State :=
  (s.writeReg64 .lr (s.pc + 4)).setPC (call.target layout base)

theorem call_decoded (layout : LinkLayout) (call : Call) :
    decodeAt (image layout) call.offset = some (call.instruction layout) := by
  cases layout <;> cases call <;> decide +kernel

theorem call_effect (layout : LinkLayout) (call : Call) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 call.offset) :
    runDecoded [call.instruction layout] s = call.child layout base s := by
  have target : s.pc + (call.target layout (0#64) - BitVec.ofNat 64 call.offset) =
      call.target layout base := by
    rw [pc]
    cases call <;> cases layout <;>
      simp only [Call.target, Call.offset, copyAddress, hashAddress, signAddress, signOffset] <;>
      bv_omega
  simp only [Call.instruction, Call.child, runDecoded, Arm64.execInstWithSvc]
  exact congrArg ((s.writeReg64 .lr (s.pc + 4)).setPC) target

end Discv5.IDSign.ARM64
