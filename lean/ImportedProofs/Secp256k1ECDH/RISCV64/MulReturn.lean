import ImportedProofs.Secp256k1ECDH.RISCV64.MulAdmission

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.RISCV64 (pointAt scalarAt Reduced instructionCount)
open Crypto.RISCV64.Linked (Replay)
open Secp256k1PublicKey.RISCV64 (RawMultiply)
open Secp256k1PointMul.RISCV64 (CallableTrace)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure MulReturned (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  dest : t.reg 18 = s.reg 18
  frame : ∀ p, ¬ (Secp256k1PointMul.RISCV64.stack s).Contains p →
    ¬ (Secp256k1PointMul.RISCV64.destination s).Contains p → t.mem.cells p = s.mem.cells p
  reduced : Reduced t.mem (Secp256k1PointMul.RISCV64.destination s).base
  computed : Accumulates (pointAt s.mem (Secp256k1PointMul.RISCV64.source s).base)
    (scalarAt s) (pointAt t.mem (Secp256k1PointMul.RISCV64.destination s).base)

theorem multiply {base : Addr} {s : CPU}
    (admission : RawMultiply (mulBase base) s) :
    ∃ events t, Replay (images base) s events t ∧
      events.length = instructionCount ∧ MulReturned s t ∧
      CallableTrace admission.invocation events := by
  obtain ⟨events, out, run, ticks, done, trace⟩ := admission.serial
  have dest : out.reg 18 = s.reg 18 := done.saved ⟨3, 18⟩ (by
    simp [Crypto.HMACSHA256.RISCV64.frameSlots])
  exact ⟨events, out, mul_replay run, ticks,
    ⟨done.pc, done.sp, dest, done.frame, done.reduced, done.result⟩, trace⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
