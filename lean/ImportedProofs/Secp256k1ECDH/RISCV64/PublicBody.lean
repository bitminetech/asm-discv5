import ImportedProofs.Secp256k1ECDH.RISCV64.PublicArgs

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Secp256k1PublicKey (validScalar)
open Crypto.RISCV64 (Access)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] mulEntry affineEntry

theorem AcceptedTrace.public {s t u v l r : CPU} {left right : List (List Access)}
    (h : AcceptedTrace s u l left) (k : AcceptedTrace t v r right)
    (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) (output : s.reg 12 = t.reg 12)
    (peerS : (peerPoint s).isSome = true) (peerT : (peerPoint t).isSome = true)
    (keyS : validScalar (scalarWords s).value) (keyT : validScalar (scalarWords t).value)
    (initial : ∀ x y, ValidationTrace s u x → ValidationTrace t v y → x = y) :
    left = right ∧ l.reg 2 = r.reg 2 ∧ l.reg 18 = r.reg 18 := by
  obtain ⟨_, _, m, _, vs, ms, rs, asCall, finishS, _, _, _, _,
    formS, mulS, affS⟩ := h
  obtain ⟨_, _, n, _, vt, mt, rt, atCall, finishT, _, _, _, _,
    formT, mulT, affT⟩ := k
  obtain ⟨upc, us⟩ := vs.accepted peerS keyS
  obtain ⟨vpc, vtState⟩ := vt.accepted peerT keyT
  have sp : u.reg 2 = v.reg 2 := by rw [us.sp, vtState.sp, stack]
  have pair : m.reg 2 = n.reg 2 := by rw [rs.sp, rt.sp, ms.stack, mt.stack, sp]
  have mp : m.pc = s.pc + 0x1cc#64 := rs.pc.trans ms.link
  have np : n.pc = t.pc + 0x1cc#64 := rt.pc.trans mt.link
  have dest : l.reg 18 = r.reg 18 := by
    rw [finishS.dest, finishT.dest, asCall.dest, atCall.dest, rs.dest, rt.dest,
      ms.dest, mt.dest, us.dest, vtState.dest, output]
  have endSP : l.reg 2 = r.reg 2 := by
    rw [finishS.sp, finishT.sp, asCall.stack, atCall.stack, pair]
  have front := setup_public (show u.pc = v.pc by rw [upc, vpc, pc]) sp
  have args := affine_setup_public (show m.pc = n.pc by rw [mp, np, pc])
  rw [pc] at ms asCall mulS
  obtain ⟨invS, bodyS⟩ := mulS
  obtain ⟨invT, bodyT⟩ := mulT
  have body := mul_public sp ms mt invS invT bodyS bodyT
  obtain ⟨c, affLeft⟩ := affS
  obtain ⟨d, affRight⟩ := affT
  have final := affine_public pair asCall atCall c d affLeft affRight
  refine ⟨?_, endSP, dest⟩
  rw [formS, formT, initial _ _ vs vt, front, body, args, final]

end Discv5.Imported.Secp256k1ECDH.RISCV64
