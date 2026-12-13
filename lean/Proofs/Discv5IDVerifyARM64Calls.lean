import Proofs.Discv5IDVerifyARM64Code
import ImportedProofs.Discv5HashARM64.Model

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)

inductive Call where
  | domain | challenge | ephemeral | destination | digest | verify

def Call.offset : Call → Nat
  | .domain => 0x44
  | .challenge => 0x50
  | .ephemeral => 0x5c
  | .destination => 0x68
  | .digest => 0x7c
  | .verify => 0x90

def Call.target (layout : LinkLayout) (base : BitVec 64) : Call → BitVec 64
  | .domain | .challenge | .ephemeral | .destination => copyAddress base
  | .digest => hashAddress base
  | .verify => verifyAddress base layout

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
      simp only [Call.target, Call.offset, copyAddress, hashAddress, verifyAddress, verifyOffset] <;>
      bv_decide
  simp only [Call.instruction, Call.child, runDecoded, Arm64.execInstWithSvc]
  exact congrArg ((s.writeReg64 .lr (s.pc + 4)).setPC) target

def hashShaOffset : LinkLayout → BitVec 64
  | .unixRunner => 19296
  | .linuxNode => 20704
  | .macosNode => 21328
  | .windows => -17840

def hashShaAddress (layout : LinkLayout) (base : BitVec 64) : BitVec 64 :=
  hashAddress base + hashShaOffset layout

def hashKeccakAddress (layout : LinkLayout) (base : BitVec 64) : BitVec 64 :=
  hashShaAddress layout base + 896

def hashCalls : LinkLayout → Discv5.Hash.ARM64.CallWords
  | .unixRunner => ⟨0x97ffff5e, 0x940012c2, 0x940013a0⟩
  | .linuxNode => ⟨0x97ffff5e, 0x94001422, 0x94001500⟩
  | .macosNode => ⟨0x97ffff5e, 0x940014be, 0x9400159c⟩
  | .windows => ⟨0x97ffff5e, 0x97ffee7e, 0x97ffef5c⟩

theorem hash_links (layout : LinkLayout) :
    decode (hashCalls layout).copy = some (.bl (-648)) ∧
    decode (hashCalls layout).sha = some (.bl (hashShaOffset layout - 88)) ∧
    decode (hashCalls layout).keccak = some (.bl (hashShaOffset layout + 896 - 96)) := by
  cases layout <;> decide +kernel

open Crypto.P256.ModPow.ARM64 (SystemFrame)

theorem call_platform (layout : LinkLayout) (base : BitVec 64) (call : Call) (s : State) :
    SystemFrame s (Call.child layout base call s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro reg keep
  have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
  subst reg
  rfl

end Discv5.IDVerify.ARM64
