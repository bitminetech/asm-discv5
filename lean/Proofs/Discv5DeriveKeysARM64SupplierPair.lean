import Proofs.Discv5DeriveKeysARM64SupplierSerial

/- Retain both final return PCs in the path construction of asm-crypto
   Secp256k1ECDH.ARMPublicTrace and ARMPair. This permits a first-return
   comparison with the independently derived result of each invocation. -/
namespace Crypto.Secp256k1.ECDH.ARM64.Discv5Peer

open Crypto.Secp256k1.PublicKey (valid)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (callerLeave)

set_option maxRecDepth 21000
set_option maxHeartbeats 3200000

open Crypto.P256.ModPow.ARM64 (fixedRegisters)
attribute [local irreducible] LiftX.lift initialKey

private theorem tested_stack {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    (tested s).sp = s.sp - 384#64 := (native_gate c).stack.trans (enter_native c).stack

private theorem tested_pc {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    (tested s).pc = base + 84#64 + (if valid (inputValue s) then 52#64 else 152#64) := by
  rw [(native_gate c).pc, (enter_native c).value, (enter_native c).pc]

private theorem child_events_public (child : Child) {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : child.events s = child.events t := by
  have addr : decodedEvents child.arguments s = decodedEvents child.arguments t := by
    cases child <;>
      simp (config := {decide := true}) [Child.arguments, decodedEvents, instructionObservation, dataAccesses,
        execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.writeReg64,
        State.advancePC, BitVec.add_assoc, pc, sp]
  have linkPC : (runDecoded child.arguments s).pc = (runDecoded child.arguments t).pc := by
    cases child <;>
      simp (config := {decide := true}) [Child.arguments, runDecoded, execInstWithSvc, execAddSubImm,
        evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC,
        BitVec.add_assoc, pc]
  have linkSP : (runDecoded child.arguments s).sp = (runDecoded child.arguments t).sp := by
    cases child <;>
      simp (config := {decide := true}) [Child.arguments, runDecoded, execInstWithSvc, execAddSubImm,
        evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC, sp]
  have link : instructionObservation child.jump (runDecoded child.arguments s) =
      instructionObservation child.jump (runDecoded child.arguments t) :=
    call_observation_public _ linkPC linkSP
  simp only [Child.events, addr, link]

theorem accepted_returns {base : BitVec 64} {s t : State}
    [Prefix s] [Prefix t] (c : Entry base s) (d : Entry base t) (litS : TableValues base s) (litT : TableValues base t)
    (placeS : Placement base s) (placeT : Placement base t)
    (same : SamePublic s t) (yes : valid (inputValue s) = true) :
    ∃ a b events, LinkedExecution (imagesAt base) s events a ∧ LinkedExecution (imagesAt base) t events b ∧
      a.pc = s.readReg64 .lr ∧ b.pc = t.readReg64 .lr := by
  have also := same.acceptance.symm.trans yes
  have ps := prepare_mul c yes
  have pt := prepare_mul d also
  have ms := enter_mul c yes
  have mt := enter_mul d also
  have prepSP := ps.stack.trans ((congrArg (· - 384#64) same.stack).trans pt.stack.symm)
  have childPublic : PointMul.ARM64.SameEntry (mulEntered s) (mulEntered t) :=
    ⟨ms.pc.trans mt.pc.symm, ms.stack.trans (prepSP.trans mt.stack.symm),
      ms.first.trans ((congrArg (· + 0#64) prepSP).trans mt.first.symm),
      (ms.generator rfl).trans ((congrArg (· + 32#64) prepSP).trans (mt.generator rfl).symm),
      ms.output.trans ((congrArg (· + 128#64) prepSP).trans mt.output.symm), ms.link.trans mt.link.symm⟩
  obtain ⟨ks, gs⟩ := mul_uses_arguments c litS yes
  obtain ⟨kt, gt⟩ := mul_uses_arguments d litT also
  obtain ⟨mS, mT, me, mrunS, mrunT, mrS, mrT⟩ :=
    (mul_child_invocation c litS yes).execute_pair (mul_child_invocation d litT also) childPublic (peerPoint s) (peerPoint t) gs gt
  rw [ks] at mrS
  rw [kt] at mrT
  have initialS := (mul_call_replay c yes).append (embed_mul mrunS)
  have initialT := (mul_call_replay d also).append (embed_mul mrunT)
  have beforeAffineS := mul_return_pc c yes mrS
  have beforeAffineT := mul_return_pc d also mrT
  have mulStack := (mul_return_stack c yes mrS).trans
    ((congrArg (· - 384#64) same.stack).trans (mul_return_stack d also mrT).symm)
  have affineTrace := child_events_public .affine (beforeAffineS.trans beforeAffineT.symm) mulStack
  have as0 := Child.affine.prepared beforeAffineS
  have at0 := Child.affine.prepared beforeAffineT
  have affinePublic : PointAffine.ARM64.SameEntry (affineEntered mS) (affineEntered mT) :=
    ⟨as0.pc.trans at0.pc.symm, as0.stack.trans (mulStack.trans at0.stack.symm),
      as0.first.trans ((congrArg (· + 128#64) mulStack).trans at0.first.symm),
      as0.output.trans ((congrArg (· + 224#64) mulStack).trans at0.output.symm), as0.link.trans at0.link.symm⟩
  let invS := affine_child_invocation c litS placeS yes initialS mrS
  let invT := affine_child_invocation d litT placeT also initialT mrT
  obtain ⟨aS, aT, ae, arunS, arunT, arS, arT⟩ := invS.execute_pair invT affinePublic
  have throughAffineS := (initialS.append (affine_call_replay c yes initialS mrS)).append (embed_affine arunS)
  have throughAffineT := (initialT.append (affine_call_replay d also initialT mrT)).append (embed_affine arunT)
  have readyS := affine_ready c yes mrS invS arS
  have readyT := affine_ready d also mrT invT arT
  obtain ⟨serS, srS⟩ := serialize_result c throughAffineS readyS
  obtain ⟨serT, srT⟩ := serialize_result d throughAffineT readyT
  have untilReturnS := throughAffineS.append serS
  have untilReturnT := throughAffineT.append serT
  obtain ⟨retS, rs⟩ := accept_returns c untilReturnS srS
  obtain ⟨retT, rt⟩ := accept_returns d untilReturnT srT
  have serPublic : PublicRegisters [20] aS aT := by
    refine ⟨readyS.pc.trans readyT.pc.symm, readyS.sp.trans
      ((congrArg (· - 384#64) same.stack).trans readyT.sp.symm), ?_⟩
    intro r member
    obtain rfl := List.mem_singleton.mp member
    exact readyS.pointer.trans (same.output.trans readyT.pointer.symm)
  have serializer := serializer_flow serPublic
    (by rw [serialize_shape]; exact srS.live) (by rw [serialize_shape]; exact srT.live)
  have epilogue := return_pair c.toInitial d.toInitial untilReturnS untilReturnT (srS.pc.trans srT.pc.symm)
    same.stack same.ret srS.sp srT.sp rs.pc rt.pc
  have setupPublic : PublicRegisters [] (tested s) (tested t) :=
    ⟨by rw [tested_pc c, tested_pc d, same.acceptance], (tested_stack c).trans
      ((congrArg (· - 384#64) same.stack).trans (tested_stack d).symm), by simp⟩
  have setupTrace := setup_flow setupPublic
    (by rw [setup_native_shape]; exact ps.live) (by rw [setup_native_shape]; exact pt.live)
  have mulTrace := child_events_public .multiply (ps.pc.trans pt.pc.symm) prepSP
  have left := untilReturnS.append retS
  have right := untilReturnT.append retT
  rw [← same.start, ← gate_pair c d same.stack same.acceptance, ← setupTrace, ← mulTrace,
    ← affineTrace, ← serializer, ← epilogue] at right
  exact ⟨_, _, _, left, right, rs.pc, rt.pc⟩

theorem key_events_same {base : BitVec 64} {s t x y : State} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t) {events}
    (left : LinkedExecution (imagesAt base) s events x) (right : LinkedExecution (imagesAt base) t events y)
    (rx : PeerResult base s x) (ry : PeerResult base t y) (pc : x.pc = y.pc) :
    decodedEvents loadKey x = decodedEvents loadKey y := by
  have pub : PublicRegisters [19] x y := by
    refine ⟨pc,by rw [rx.stack,ry.stack,same.stack],?_⟩
    intro i hi
    simp at hi
    subst i
    exact rx.input.trans (same.input.trans ry.input.symm)
  exact flow_trace (fixedRegisters [19] loadKey) (by decide +kernel) pub
    ((load_stage x (peer_reads cs left rx)).live.trans rx.live)
    ((load_stage y (peer_reads ct right ry)).live.trans ry.live)

end Crypto.Secp256k1.ECDH.ARM64.Discv5Peer
