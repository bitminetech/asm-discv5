import ImportedProofs.Secp256k1PublicKey.RISCV64.PeerSuccess
import ImportedProofs.Secp256k1PublicKey.RISCV64.Prepare

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Secp256k1PointAffine.RISCV64 (xAddress yAddress)

def prepareSite (s : CPU) : CPU := execute prepareOps (dispatched s)
def multiplySite (s : CPU) : CPU := execute mulArguments (prepareSite s)

theorem execute_dispatch (s : CPU) : executeWrapper dispatchOps s = dispatched s := by
  simp only [dispatchOps, executeWrapper, List.foldl_append]
  change executeWrapper ((compareCode ++ gateCode).map (fun op => .core (.core (.core op))))
    (executeWrapper (readOrderAddress.map Op.core)
      (executeWrapper ((readScalar 0).map (fun op => .core (.core op)))
        (executeWrapper (openFrame.map Op.core) s))) = _
  rw [comparison_execution, core_execution, byte_execution, core_execution]
  rfl

theorem throughMultiply_state (s : CPU) : executeWrapper throughMultiply s = mulJump.step (multiplySite s) := by
  simp only [throughMultiply, show ∀ a b s, executeWrapper (a ++ b) s = executeWrapper b (executeWrapper a s)
    from fun _ _ _ => List.foldl_append, execute_dispatch, core_execution]
  rfl

set_option linter.unusedSimpArgs false in
theorem multiply_args_effect (s : CPU) :
    (execute mulArguments s).pc = s.pc + 6#64 ∧ (execute mulArguments s).reg 2 = s.reg 2 ∧
    (execute mulArguments s).reg 10 = s.reg 2 + 128#64 ∧
    (execute mulArguments s).reg 11 = s.reg 2 ∧
    (execute mulArguments s).reg 12 = s.reg 2 + 32#64 ∧ (execute mulArguments s).mem = s.mem := by
  simp (config := {decide := true}) [mulArguments, execute, Crypto.P256.ModPow.RISCV64.move,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
structure SuccessCallers (base : Addr) (s : CPU) where
  prefixCertified : WrapperCertified base s throughMultiply
  comparison : Dispatched base s (dispatched s)
  multiply : MulInvocation (mulBase base)
  atMultiply : multiply.cpu = mulJump.step (multiplySite s)
  scalar : Secp256k1PointMul.RISCV64.scalarAt multiply.cpu = (digestWords s.mem (s.reg 10)).value
  generatorValue : Secp256k1PointMul.RISCV64.pointAt multiply.cpu.mem (multiply.cpu.reg 12) = generator
  affine : ∀ t, MulReturned multiply t → AffineEntry (enterAffine t)
  affineCertified : ∀ t events, Replay (mulFamily base) (mulJump.step (multiplySite s)) events t →
    WrapperCertified base t throughAffine ∧ Loaded (affineFamily base) (enterAffine t).mem
  publish : ∀ t out mEvents aEvents,
    Replay (mulFamily base) (mulJump.step (multiplySite s)) mEvents t →
    Replay (affineFamily base) (enterAffine t) aEvents out →
    AffineResult (enterAffine t) out →
    WrapperCertified base out successExitOps ∧
    out.reg 18 = s.reg 11 ∧
    (⟨out.reg 2 + 224#64, 32⟩ : Region).Valid ∧
    ¬ (⟨out.reg 2 + 224#64, 32⟩ : Region).Contains (out.reg 18) ∧
    (∀ slot ∈ frameSlots,
      (published out).mem.read64 (out.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) = s.reg slot.register)
  mulCode : Loaded (mulFamily base) multiply.cpu.mem

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem SuccessCallers.serial {base : Addr} {s : CPU} (h : SuccessCallers base s)
    (valid : validScalar (digestWords s.mem (s.reg 10)).value) (link : (s.reg 1).toNat % 2 = 0) :
    ∃ mulOut affineOut mulEvents affineEvents,
      SuccessReplay base s mulOut affineOut mulEvents affineEvents (digestWords s.mem (s.reg 10)).value := by
  have prepare := prepare_control (dispatched s)
  have args := multiply_args_effect (prepareSite s)
  have sitePC : (multiplySite s).pc = base + BitVec.ofNat 64 mulCall := by
    rw [show (multiplySite s).pc = _ from args.1, show (prepareSite s).pc = _ from prepare.1,
      h.comparison.pc, if_pos valid]
    simp [mulCall, BitVec.add_assoc]
  have dst : (multiplySite s).reg 10 = (multiplySite s).reg 2 + 128#64 := by
    rw [show (multiplySite s).reg 2 = _ from args.2.1]
    exact args.2.2.1
  have siteStack : (multiplySite s).reg 2 = s.reg 2 - 400#64 :=
    args.2.1.trans (prepare.2.trans h.comparison.stack)
  obtain ⟨mulEvents, mulOut, affineEvents, affineOut, ranMul, mulReturned, _, ranAffine, returned, _, output⟩ :=
    child_calls sitePC dst h.multiply h.atMultiply h.scalar valid h.generatorValue h.affine
  have argsCert := h.affineCertified _ _ ranMul
  obtain ⟨suffixCert, outputAddress, extent, apart, saved⟩ := h.publish _ _ _ _ ranMul ranAffine returned
  have chosen := mul_branch base (multiplySite s) sitePC
  have mpc : mulOut.pc = base + 0x218#64 := mulReturned.pc.trans
    ((congrArg (fun q : CPU => q.reg 1) h.atMultiply).trans chosen.link)
  have msp : mulOut.reg 2 = s.reg 2 - 400#64 := mulReturned.sp.trans
    ((congrArg (fun q : CPU => q.reg 2) h.atMultiply).trans (chosen.stack.trans siteStack))
  obtain ⟨_, _, sp, xyBase, _, _⟩ := affine_entry_effect mpc
  have stack : affineOut.reg 2 = s.reg 2 - 400#64 := returned.sp.trans (sp.trans msp)
  have atOut : (enterAffine mulOut).reg 10 = affineOut.reg 2 + 224#64 := by
    rw [returned.sp, sp, xyBase]
  have xy : Matches (digestWords s.mem (s.reg 10)).value (.valid (encodeCoordinates
      (readLimbs affineOut.mem (affineOut.reg 2 + 224#64)).value
      (readLimbs affineOut.mem (affineOut.reg 2 + 256#64)).value)) := by
    have x : xAddress (enterAffine mulOut) = (enterAffine mulOut).reg 10 := by
      change (enterAffine mulOut).reg 10 + 0#64 = _
      exact BitVec.add_zero _
    have y : yAddress (enterAffine mulOut) = (enterAffine mulOut).reg 10 + 32#64 := rfl
    rw [x, y, atOut, BitVec.add_assoc, show 224#64 + 32#64 = 256#64 by decide] at output
    exact output
  refine ⟨mulOut, affineOut, mulEvents, affineEvents, ?_⟩
  refine ⟨h.prefixCertified, ?_, ?_, argsCert.1, ?_, ?_, suffixCert,
    successful_exit_effect stack outputAddress link extent apart xy saved⟩
  · rw [throughMultiply_state, ← h.atMultiply]; exact h.mulCode
  · rw [throughMultiply_state]; exact ranMul
  · rw [throughAffine_state]; exact argsCert.2
  · rw [throughAffine_state]; exact ranAffine

end Discv5.Imported.Secp256k1PublicKey.RISCV64
