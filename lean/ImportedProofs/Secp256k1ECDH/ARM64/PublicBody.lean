import ImportedProofs.Secp256k1ECDH.ARM64.PublicArgs

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Secp256k1PublicKey (validScalar)
open Crypto.ARM64.Imported (InstructionObservation)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] mulEntry affineEntry

theorem AcceptedTrace.public {s t u v l r : State} {left right : List InstructionObservation}
    (h : AcceptedTrace s u l left) (k : AcceptedTrace t v r right)
    (hs : Entry s) (ht : Entry t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (output : s.readReg64 .x2 = t.readReg64 .x2)
    (peerS : (peerPoint s).isSome = true) (peerT : (peerPoint t).isSome = true)
    (keyS : validScalar (scalarWords s).value) (keyT : validScalar (scalarWords t).value)
    (initial : ∀ x y, ValidationTrace s u x → ValidationTrace t v y → x = y) :
    left = right ∧ l.sp = r.sp ∧ l.readReg64 .x20 = r.readReg64 .x20 ∧ (program s.pc).CodeLoaded l.mem ∧ (program t.pc).CodeLoaded r.mem := by
  obtain ⟨_, _, m, _, vs, ms, rs, asCall, finishS, startS, midS, lastS,
    formS, mulS, affS⟩ := h
  obtain ⟨_, _, n, _, vt, mt, rt, atCall, finishT, startT, midT, lastT,
    formT, mulT, affT⟩ := k
  obtain ⟨upc, us⟩ := vs.accepted peerS keyS
  obtain ⟨vpc, vtState⟩ := vt.accepted peerT keyT
  have sp : u.sp = v.sp := by rw [us.sp, vtState.sp, stack]
  have pair : m.sp = n.sp := by rw [rs.sp, rt.sp, ms.stack, mt.stack, sp]
  have mp : m.pc = s.pc + 0xa4#64 := rs.pc.trans ms.link
  have np : n.pc = t.pc + 0xa4#64 := rt.pc.trans mt.link
  have dest : l.readReg64 .x20 = r.readReg64 .x20 := by
    rw [finishS.dest, finishT.dest, asCall.dest, atCall.dest, rs.dest, rt.dest,
      ms.dest, mt.dest, us.dest, vtState.dest, output]
  have endSP : l.sp = r.sp := by
    rw [finishS.sp, finishT.sp, asCall.stack, atCall.stack, pair]
  have front := setup_public (base := t.pc) (by rw [upc, pc]) vpc sp
    (by rw [← pc]; exact startS.keeps_code (hs.code .wrapper))
    (startT.keeps_code (ht.code .wrapper)) (by rw [← pc]; exact ms) mt
  have args := affine_setup_public (base := t.pc) (by rw [mp, pc]) np pair
    (by rw [← pc]; exact midS.keeps_code (hs.code .wrapper))
    (midT.keeps_code (ht.code .wrapper)) (by rw [← pc]; exact asCall) atCall
  rw [pc] at ms asCall mulS
  obtain ⟨invS, bodyS⟩ := mulS
  obtain ⟨invT, bodyT⟩ := mulT
  have body := mul_public sp ms mt invS invT bodyS bodyT
  obtain ⟨c, affLeft⟩ := affS
  obtain ⟨d, affRight⟩ := affT
  have final := affine_public pair asCall atCall c d affLeft affRight
  refine ⟨?_, endSP, dest, lastS.keeps_code (hs.code .wrapper), lastT.keeps_code (ht.code .wrapper)⟩
  rw [formS, formT, initial _ _ vs vt, front, body, args, final]

end Discv5.Imported.Secp256k1ECDH.ARM64
