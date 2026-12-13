import ImportedProofs.Secp256k1PublicKey.RISCV64.MultiplyView
import ImportedProofs.Secp256k1PublicKey.RISCV64.PeerSuccess
import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled
import ImportedProofs.Secp256k1PointAffine.RISCV64.Public
import ImportedProofs.Secp256k1PointMul.RISCV64.Public

set_option maxRecDepth 12000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PointMul.RISCV64 (scalarAt pointAt source destination CallableTrace)
open Secp256k1PointAffine.RISCV64 (WrapperEntry Sequence wrapperView xValue yValue zValue xAddress yAddress)

structure LinkedChildren (base : Addr) (entry : CPU) (mul : RawMultiply (mulBase base) entry) (d : Nat) where
  mulEvents : List (List Access)
  mulOut : CPU
  mulRun : Replay (mulFamily base) entry mulEvents mulOut
  mulLength : mulEvents.length = Secp256k1PointMul.RISCV64.instructionCount
  mulTrace : CallableTrace mul.invocation mulEvents
  mulResult : ActualMulReturned entry mulOut
  affineEntry : WrapperEntry (enterAffine mulOut)
  affinePC : (enterAffine mulOut).pc = affineBase base
  affineStates : Sequence (wrapperView (enterAffine mulOut))
  affinePointers : affineStates.Pointers
  affineOut : CPU
  affineRun : Replay (affineFamily base) (enterAffine mulOut) (affineStates.trace affineEntry.scoped) affineOut
  affineResult : AffineResult (enterAffine mulOut) affineOut
  output : Matches d (.valid (encodeCoordinates
    (readLimbs affineOut.mem (xAddress (enterAffine mulOut))).value
    (readLimbs affineOut.mem (yAddress (enterAffine mulOut))).value))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem linked_children {base : Addr} {s : CPU} {d : Nat}
    (mul : RawMultiply (mulBase base) s)
    (ret : s.reg 1 = base + 0x218#64)
    (dst : s.reg 10 = s.reg 2 + 128#64)
    (scalar : scalarAt s = d) (valid : validScalar d)
    (point : pointAt s.mem (source s).base = generator)
    (next : ∀ t events, Replay (mulFamily base) s events t → ActualMulReturned s t → WrapperEntry (enterAffine t)) :
    Nonempty (LinkedChildren base s mul d) := by
  obtain ⟨mulEvents, t, mulRun, ticks, result, trace⟩ := mul.serial
  have pc := result.pc.trans ret
  obtain ⟨target, _, _, _, inputs, unchanged⟩ := affine_entry_effect pc
  let entry := next t mulEvents mulRun result
  obtain ⟨states, pointers, u, affineRun, affineResult, _⟩ := Secp256k1PointAffine.RISCV64.serial_actual entry
  rw [target] at affineRun
  refine ⟨⟨mulEvents,t,mulRun,ticks,trace,result,entry,target,states,pointers,u,affineRun,affineResult,?_⟩⟩
  have sourceAddress : (enterAffine t).reg 11 = (destination s).base := by
    rw [inputs, result.sp]
    exact dst.symm
  have accumulates := result.result
  rw [point, scalar, ← sourceAddress, ← unchanged] at accumulates
  have wanted : Secp256k1PointMul.Accumulates generator d
      (Secp256k1PointDouble.montgomeryPoint (xValue (enterAffine t)) (yValue (enterAffine t))
        (zValue (enterAffine t))) := by
    have x : xValue (enterAffine t) = (readLimbs (enterAffine t).mem ((enterAffine t).reg 11)).value := by
      change (readLimbs (enterAffine t).mem ((enterAffine t).reg 11 + 0#64)).value = _
      rw [BitVec.add_zero]
    rw [x]
    exact accumulates
  have math := affine_matches valid wanted
  have x := congrArg Prod.fst affineResult.coordinates
  have y := congrArg Prod.snd affineResult.coordinates
  dsimp only at x y
  rw [x, y]
  exact math

end Discv5.Imported.Secp256k1PublicKey.RISCV64
