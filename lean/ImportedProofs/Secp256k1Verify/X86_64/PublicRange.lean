import ImportedProofs.Secp256k1Verify.X86_64.RGate
import ImportedProofs.Secp256k1Verify.X86_64.PublicIO
import ImportedProofs.Secp256k1Verify.X86_64.PublicFailures

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length modulusWordsAt compareModulus compareWord copy_input copyInput Image)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

set_option linter.unusedSimpArgs false in
private theorem r_bound_public {s t : Cpu} (pc : s.rip = t.rip)
    (ptr : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace rBoundGate s = parentTrace rBoundGate t := by
  simp (config := {decide := true}) [rBoundGate, compareModulus, compareWord, parentTrace, Image.observes,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    copy_input, copyInput, step_sub_operand, step_sbb_operand, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Cpu.getReg, fromReg, Ea.addr, Ea.offset, liveS, liveT, Regs.get_set_same, Regs.get_set_ne, pc, ptr,
    branchCarry]

theorem SamePublic.r_gate {s t u v : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    {x y : List Event} (left : RGateTrace s u a x) (right : RGateTrace t v b y) : x = y := by
  obtain ⟨e, retA, liftA, keyA, dataA, pcA, ptrA, liveA, rfl⟩ := left
  obtain ⟨f, retB, liftB, keyB, dataB, pcB, ptrB, liveB, rfl⟩ := right
  have lifted := same.lift_trace h k hs ht retA retB liftA liftB
  have readers := same.read_r h k retA retB keyA keyB
  have test := zero_gate_public 0x3eb#64
    (dataA.pc.trans ((congrArg (· + 0x56#64) same.pc).trans dataB.pc.symm)) dataA.live dataB.live
  change parentTrace rZeroGate (loadedR u) = parentTrace rZeroGate (loadedR v) at test
  have checked := r_bound_public (pcA.trans ((congrArg (· + 0x68#64) same.pc).trans pcB.symm))
    (ptrA.trans ((congrArg (· + 0x1830#64) same.pc).trans ptrB.symm)) liveA liveB
  rw [lifted,readers,test,checked]

end Discv5.Imported.Secp256k1Verify.X86_64
