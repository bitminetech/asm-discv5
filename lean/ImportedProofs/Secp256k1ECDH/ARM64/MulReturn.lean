import ImportedProofs.Secp256k1ECDH.ARM64.MulAdmission
import ImportedProofs.Secp256k1PointMul.ARM64.Functional

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Secp256k1PointMul (Accumulates)
open Secp256k1PointMul.ARM64 (pointAt scalarAt Reduced instructionCount)
open Crypto.ARM64.Linked (LinkedExecution)
open Secp256k1PublicKey.ARM64 (MulResources)
open Secp256k1PointMul.ARM64 (view scopeAt view_reg view_pc view_live view_sp point_view value_view
  execute_serial restore_linked_path inputPoint outputPoint PublicStages)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure MulReturned (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  dest : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = .Running
  frame : ∀ p, ¬ (Secp256k1PointMul.ARM64.stack s).Contains p →
    ¬ (Secp256k1PointMul.ARM64.destination s).Contains p → t.mem.cells p = s.mem.cells p
  reduced : Reduced t.mem (Secp256k1PointMul.ARM64.destination s).base
  computed : Accumulates (pointAt s.mem (Secp256k1PointMul.ARM64.source s).base)
    (scalarAt s) (pointAt t.mem (Secp256k1PointMul.ARM64.destination s).base)

theorem multiply {base : Word} {s : State}
    (admission : MulResources (mulBase base) s) :
    ∃ events t, LinkedExecution (images base) s events t ∧
      events.length = instructionCount ∧ MulReturned s t ∧
      PublicStages admission.invocation events (view (scopeAt (mulBase base) s) t) := by
  let sc := scopeAt (mulBase base) s
  let inv := admission.invocation
  have cpu : inv.cpu = view sc s := rfl
  obtain ⟨events, restricted, done⟩ := execute_serial inv
  obtain ⟨out, run, seen, outside⟩ := restore_linked_path done.run s cpu
  have ret := done.returned
  have dest : restricted.readReg64 .x20 = inv.cpu.readReg64 .x20 := ret.registers ⟨3, by decide⟩
  refine ⟨events, out, embed_mul run, done.steps, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [seen, cpu, view_pc, view_reg] using ret.pc
  · simpa only [seen, cpu, view_sp] using ret.sp
  · simpa only [seen, cpu, view_reg] using dest
  · simpa only [seen, view_live] using ret.live
  · exact fun p away other => outside p (fun hit => hit.elim away other)
  · have reduced := done.output.reduced
    rw [seen, cpu] at reduced
    constructor
    · simpa only [value_view, Secp256k1PointMul.ARM64.destination, view_reg] using reduced.x
    · simpa only [value_view, Secp256k1PointMul.ARM64.destination, view_reg] using reduced.y
    · simpa only [value_view, Secp256k1PointMul.ARM64.destination, view_reg] using reduced.z
  · constructor
    · simpa only [outputPoint, seen, cpu, point_view, Secp256k1PointMul.ARM64.destination,
        view_reg] using done.output.valid
    · simpa only [outputPoint, inputPoint, seen, cpu, point_view, scalarAt, value_view,
        Secp256k1PointMul.ARM64.source, Secp256k1PointMul.ARM64.destination,
        Secp256k1PointMul.ARM64.scalar, view_reg] using done.output.value
  · exact seen ▸ done.traces

end Discv5.Imported.Secp256k1ECDH.ARM64
