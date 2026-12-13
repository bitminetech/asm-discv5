import ImportedProofs.Secp256k1PublicKey.RISCV64.Calls
import ImportedProofs.Secp256k1PublicKey.Coordinates
import ImportedProofs.Secp256k1PointMul.RISCV64.Callable
import ImportedProofs.Secp256k1PointAffine.RISCV64.Functional

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

abbrev MulInvocation := Secp256k1PointMul.RISCV64.Invocation
abbrev MulReturned {base : Addr} := @Secp256k1PointMul.RISCV64.Returned base
abbrev AffineEntry := Secp256k1PointAffine.RISCV64.WrapperEntry
abbrev AffineResult := Secp256k1PointAffine.RISCV64.AffineResult

def affineSite (s : CPU) : CPU := execute affineArguments s
def enterAffine (s : CPU) : CPU := affineJump.step (affineSite s)

set_option linter.unusedSimpArgs false in
theorem affine_args_effect (s : CPU) :
    (affineSite s).pc = s.pc + 4#64 ∧ (affineSite s).reg 2 = s.reg 2 ∧
    (affineSite s).reg 10 = s.reg 2 + 224#64 ∧ (affineSite s).reg 11 = s.reg 2 + 128#64 ∧
    (affineSite s).mem = s.mem := by
  simp (config := {decide := true}) [affineSite, affineArguments, execute,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem affine_entry_effect {base : Addr} {s : CPU} (pc : s.pc = base + 0x218#64) :
    (enterAffine s).pc = affineBase base ∧ (enterAffine s).reg 1 = base + 0x220#64 ∧
    (enterAffine s).reg 2 = s.reg 2 ∧ (enterAffine s).reg 10 = s.reg 2 + 224#64 ∧
    (enterAffine s).reg 11 = s.reg 2 + 128#64 ∧ (enterAffine s).mem = s.mem := by
  obtain ⟨sitePC, sp, output, input, mem⟩ := affine_args_effect s
  have atCall : (affineSite s).pc = base + BitVec.ofNat 64 affineCall := by
    rw [sitePC, pc]
    simp [affineCall, BitVec.add_assoc]
  have call := affine_branch base (affineSite s) atCall
  exact ⟨call.pc, call.link, call.stack.trans sp, call.result.trans output,
    call.input.trans input, call.memory.trans mem⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
private theorem arithmetic {base : Addr} {inv : MulInvocation (mulBase base)} {p t : CPU} {d : Nat}
    (valid : validScalar d)
    (key : Secp256k1PointMul.RISCV64.scalarAt inv.cpu = d)
    (source : Secp256k1PointMul.RISCV64.pointAt inv.cpu.mem (inv.cpu.reg 12) = generator)
    (destination : inv.cpu.reg 10 = p.reg 11)
    (unchanged : p.mem = t.mem)
    (result : MulReturned inv t) :
    Matches d (.valid (encodeCoordinates
      (Secp256k1PointAffine.affine (Secp256k1PointAffine.RISCV64.xValue p)
        (Secp256k1PointAffine.RISCV64.yValue p) (Secp256k1PointAffine.RISCV64.zValue p)).1
      (Secp256k1PointAffine.affine (Secp256k1PointAffine.RISCV64.xValue p)
        (Secp256k1PointAffine.RISCV64.yValue p) (Secp256k1PointAffine.RISCV64.zValue p)).2)) := by
  have mul := result.result
  change Secp256k1PointMul.Accumulates (Secp256k1PointMul.RISCV64.pointAt inv.cpu.mem (inv.cpu.reg 12))
    (Secp256k1PointMul.RISCV64.scalarAt inv.cpu) (Secp256k1PointMul.RISCV64.pointAt t.mem (inv.cpu.reg 10)) at mul
  rw [source, key, destination, ← unchanged] at mul
  open Secp256k1PointAffine.RISCV64 in
  refine affine_matches (x := xValue p) (y := yValue p) (z := zValue p) valid ?_
  have x : xValue p = Secp256k1PointDouble.RISCV64.ValueAt p.mem (p.reg 11) := by
    change (readLimbs p.mem (p.reg 11 + 0#64)).value = _
    rw [BitVec.add_zero]
    rfl
  have y : yValue p = Secp256k1PointDouble.RISCV64.ValueAt p.mem (p.reg 11 + 32#64) := rfl
  have z : zValue p = Secp256k1PointDouble.RISCV64.ValueAt p.mem (p.reg 11 + 64#64) := rfl
  rw [x, y, z]
  exact mul


theorem child_calls {base : Addr} {site : CPU} {d : Nat}
    (pc : site.pc = base + BitVec.ofNat 64 mulCall)
    (destination : site.reg 10 = site.reg 2 + 128#64)
    (inv : MulInvocation (mulBase base)) (called : inv.cpu = mulJump.step site)
    (scalar : Secp256k1PointMul.RISCV64.scalarAt inv.cpu = d)
    (valid : validScalar d)
    (source : Secp256k1PointMul.RISCV64.pointAt inv.cpu.mem (inv.cpu.reg 12) = generator)
    (admitAffine : ∀ t, MulReturned inv t → AffineEntry (enterAffine t)) :
    ∃ mulEvents : List (List Access), ∃ mulOut : CPU, ∃ affineEvents : List (List Access), ∃ out : CPU,
      Replay (Secp256k1PointMul.RISCV64.familyAt (mulBase base)) (mulJump.step site) mulEvents mulOut ∧
      MulReturned inv mulOut ∧ (enterAffine mulOut).pc = affineBase base ∧
      Replay (Secp256k1PointAffine.RISCV64.familyAt (affineBase base)) (enterAffine mulOut) affineEvents out ∧
      AffineResult (enterAffine mulOut) out ∧ out.pc = base + 0x220#64 ∧
      Matches d (.valid (encodeCoordinates
        (readLimbs out.mem (Secp256k1PointAffine.RISCV64.xAddress (enterAffine mulOut))).value
        (readLimbs out.mem (Secp256k1PointAffine.RISCV64.yAddress (enterAffine mulOut))).value)) := by
  have call := mul_branch base site pc
  obtain ⟨mulEvents, mulOut, runMul, _, result, _⟩ := Secp256k1PointMul.RISCV64.callable inv
  have ret : mulOut.pc = base + 0x218#64 := result.pc.trans ((congrArg (fun s : CPU => s.reg 1) called).trans call.link)
  obtain ⟨affinePC, affineLink, _, _, affineInput, affineMem⟩ := affine_entry_effect ret
  have mulStack : mulOut.reg 2 = site.reg 2 :=
    result.sp.trans ((congrArg (fun s : CPU => s.reg 2) called).trans call.stack)
  have inputs : inv.cpu.reg 10 = (enterAffine mulOut).reg 11 := by
    rw [called, call.result, destination, affineInput, mulStack]
  obtain ⟨states, _, affineRun, affineResult⟩ :=
    Secp256k1PointAffine.RISCV64.functional (admitAffine mulOut result)
  rw [affinePC] at affineRun
  rw [called] at runMul
  refine ⟨mulEvents, mulOut, _, _, runMul, result, affinePC, affineRun, affineResult,
    affineResult.pc.trans affineLink, ?_⟩
  have x := congrArg Prod.fst affineResult.coordinates
  have y := congrArg Prod.snd affineResult.coordinates
  dsimp only at x y
  rw [x, y]
  exact arithmetic valid scalar source inputs affineMem result

end Discv5.Imported.Secp256k1PublicKey.RISCV64
