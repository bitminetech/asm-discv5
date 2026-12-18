import ImportedProofs.Secp256k1ECDH.X86_64.PublicArgs

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Secp256k1PublicKey (validScalar)
open Crypto.X86_64 (Event)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
attribute [local irreducible] mulEntry affineEntry

theorem AcceptedTrace.public {s t u v l r : Cpu} {a b : Authority} {left right : List Event}
    (h : AcceptedTrace s u l a left) (k : AcceptedTrace t v r b right)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (output : s.regs.get .rdx = t.regs.get .rdx)
    (peerS : (peerPoint s).isSome = true) (peerT : (peerPoint t).isSome = true)
    (keyS : validScalar (scalarWords s).value) (keyT : validScalar (scalarWords t).value)
    (initial : ∀ x y, ValidationTrace s a u x → ValidationTrace t b v y → x = y) :
    left = right ∧ l.regs.get .rsp = r.regs.get .rsp ∧ l.regs.get .r12 = r.regs.get .r12 ∧ l.ms = none ∧ r.ms = none := by
  obtain ⟨_, _, m, _, vs, ms, rs, asCall, finishS,
    formS, mulS, affS⟩ := h
  obtain ⟨_, _, n, _, vt, mt, rt, atCall, finishT,
    formT, mulT, affT⟩ := k
  obtain ⟨upc, us⟩ := vs.accepted peerS keyS
  obtain ⟨vpc, vtState⟩ := vt.accepted peerT keyT
  have sp : u.regs.get .rsp = v.regs.get .rsp := by rw [us.sp, vtState.sp, stack]
  have pair : m.regs.get .rsp = n.regs.get .rsp := by rw [rs.sp, rt.sp, ms.stack, mt.stack, sp]
  have mp : m.rip = s.rip + 0xc0#64 := rs.pc.trans ms.link
  have np : n.rip = t.rip + 0xc0#64 := rt.pc.trans mt.link
  have dest : l.regs.get .r12 = r.regs.get .r12 := by
    rw [finishS.dest, finishT.dest, asCall.dest, atCall.dest, rs.dest, rt.dest,
      ms.dest, mt.dest, us.dest, vtState.dest, output]
  have endSP : l.regs.get .rsp = r.regs.get .rsp := by
    rw [finishS.sp, finishT.sp, asCall.stack, atCall.stack, pair]
  have front := setup_public (show u.rip = v.rip by rw [upc, vpc, pc]) sp us.active vtState.active
  have args := affine_setup_public (show m.rip = n.rip by rw [mp, np, pc]) pair rs.live rt.live
  rw [pc] at ms asCall mulS
  obtain ⟨invS, bodyS⟩ := mulS
  obtain ⟨invT, bodyT⟩ := mulT
  have body := mul_public sp ms mt invS invT bodyS bodyT
  obtain ⟨c, affLeft⟩ := affS
  obtain ⟨d, affRight⟩ := affT
  have final := affine_public pair asCall atCall c d affLeft affRight
  refine ⟨?_, endSP, dest, finishS.live, finishT.live⟩
  rw [formS, formT, initial _ _ vs vt, front, body, args, final]

end Discv5.Imported.Secp256k1ECDH.X86_64
