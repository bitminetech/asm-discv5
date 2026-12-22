import ImportedProofs.Discv5ENRDecode.ARM64CheckStore

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Secp256k1.Verify (Literal)
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.ModPow.ARM64 (copyWords)

def setupLiteral : Literal → List Instr
  | .square => [addImm .x16 .sp 0]
  | .x => [.adr false .x17 4536]
  | .y => []
  | .z => [.adr false .x17 4276]

def src (j : Literal) : Reg := if j = .square then .x26 else .x17
def dst (j : Literal) : Reg := if j = .square then .x16 else .sp

theorem literal (j : Literal) (s : State)
    (available : availableSpan mark known (literalPtr s j) 32) :
    let tr := decodedEvents (loadLiteral j) s
    ReplayReady mark known (tr.map observationAccesses) ∧
    availableSpan mark (after known tr) (s.sp + j.slot) 32 := by
  let t := runDecoded (setupLiteral j) s
  have source : t.readReg64 (src j) + (BitVec.ofNat 12 j.src).zeroExtend 64 = literalPtr s j := by
    cases j <;> rfl
  have target : t.readReg64 (dst j) + (BitVec.ofNat 12 j.dst).zeroExtend 64 = s.sp + j.slot := by
    cases j <;> try rfl
    have first : t.readReg64 (dst .square) = s.sp := by
      simp [t,dst,setupLiteral,runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,
        State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
        Reg.x16,addWithCarry64_add,State.advancePC]
    rw [first]
    rfl
  have code : loadLiteral j = setupLiteral j ++
      copyWords (dst j) (src j) (BitVec.ofNat 12 j.dst) (BitVec.ofNat 12 j.src) := by cases j <;> rfl
  obtain ⟨path,w⟩ := powCopyReady t (dst j) (src j) (BitVec.ofNat 12 j.dst) (BitVec.ofNat 12 j.src)
    (by cases j <;> decide) mark (after known (decodedEvents (setupLiteral j) s))
    (by rw [source]; exact availableSpan_after available _)
  rw [target] at w
  dsimp only
  unfold after
  rw [code,decodedEvents_append,List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨no_reads _ (by cases j <;> decide +kernel),path⟩,fun i hi _ => w i hi⟩

end Discv5.ENRDecode.ARM64.Check
