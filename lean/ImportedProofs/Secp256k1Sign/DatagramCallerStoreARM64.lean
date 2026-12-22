import Proofs.Discv5BucketARM64Memory
import Models.Discv5OnMessagePacketARM64Replay
import Models.Discv5OnHandshakeARM64Replay

namespace Discv5.OnDatagram.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

attribute [local irreducible] Memory.write64

theorem paired_store (s : State) (a b : Reg) (mode : AddrMode) (q : Address)
    (away : ¬Within (evalAddrMode s mode).1 16 q) :
    (execStp .W64 a b mode s).mem.cells q = s.mem.cells q := by
  have first : ¬Within (evalAddrMode s mode).1 8 q := by
    rintro ⟨k,h,eq⟩
    exact away ⟨k,by omega,eq⟩
  have last : ¬Within ((evalAddrMode s mode).1 + 8#64) 8 q := by
    rintro ⟨k,h,eq⟩
    exact away ⟨8+k,by omega,by rw [eq,BitVec.ofNat_add,BitVec.add_assoc]⟩
  have saved := (write64_outside
    (s.mem.write64 (evalAddrMode s mode).1 (s.readReg64 a)) _ _ (s.readReg64 b) last).trans
      (write64_outside s.mem _ _ _ first)
  cases h : evalAddrMode s mode with
  | mk dst wb =>
    rw [h] at saved
    simp only [execStp,h,Memory.writeSized]
    cases wb with
    | none => split <;> first | rfl | split <;> first | rfl | exact saved
    | some p => cases p; split <;> first | rfl | split <;> first | rfl | exact saved

theorem scalar_store (s : State) (a : Reg) (mode : AddrMode) (q : Address)
    (away : ¬Within (evalAddrMode s mode).1 8 q) :
    (execStr .X64 a mode s).mem.cells q = s.mem.cells q := by
  have saved := write64_outside s.mem _ _ (s.readReg64 a) away
  cases h : evalAddrMode s mode with
  | mk dst wb =>
    rw [h] at saved
    simp only [execStr,h,Memory.writeSized]
    cases wb with
    | none => split <;> first | rfl | split <;> first | rfl | exact saved
    | some p => cases p; split <;> first | rfl | split <;> first | rfl | exact saved

end Discv5.OnDatagram.ARM64
