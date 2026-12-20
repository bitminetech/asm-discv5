import Models.Discv5OnWhoareyou
import Proofs.Discv5IDVerifyARM64Code
import Proofs.Secp256k1PublicKey.ARMEqual

namespace Discv5.OnWhoareyou.ARM64
open Crypto.Secp256k1.PublicKey
open Crypto.Secp256k1.PublicKey.ARM64
open Crypto.Baseline (CallAccess)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage decodeAt)

def test : Instr := .cbz .W64 true .x0 0x1c0

theorem decoded : decodeAt (routineImage [gate]) 0 = some test := by decide +kernel

def checkDraw (s : State) := runDecoded [test] s

theorem effect (s : State) (start : BitVec 64) (pc : s.pc = start + 0x6c#64) :
    (checkDraw s).pc = start + (if s.readReg64 .x0 = 0#64 then 0x70#64 else 0x22c#64) ∧
    (checkDraw s).mem = s.mem := by
  have h : checkDraw s =
      if s.readReg64 .x0 = 0 then s.advancePC else s.setPC (s.pc + 0x1c0) := by
    simp [test,checkDraw,runDecoded,execInstWithSvc,State.readReg64,State.readReg]
  rw [h]
  split <;> simp [State.advancePC,State.setPC,pc,BitVec.add_assoc] <;> assumption

theorem one_draw {base : BitVec 64} (c : Call base) (env : c.Environment)
    (start : BitVec 64) (link : c.cpu.readReg64 .lr = start + 0x6c#64) :
    ∃ out events, specification.scheduled c env events out ∧
      events.length ≤ specification.stepBound c ∧ specification.result c out ∧
      (∀ e ∈ events, ∀ a ∈ specification.accesses e, CallAccess (specification.scope c) a) ∧
      (checkDraw out).pc =
        start + (if (ethlibDerive (inputValue c.cpu)).isSome then 0x70#64 else 0x22c#64) ∧
      (checkDraw out).mem = out.mem := by
  have complete : specification.Complete := secp256k1_public_key.equal.referenceAndSafety
  obtain ⟨out,events,run,bound,post,safe⟩ := complete c env
  have result : Result c out := post
  have done := effect out start (result.returns.trans link)
  refine ⟨out,events,run,bound,post,safe,?_,done.2⟩
  rw [done.1,result.status,← derive_eq_ethlib]
  cases derive (inputValue c.cpu) <;> rfl

end Discv5.OnWhoareyou.ARM64
