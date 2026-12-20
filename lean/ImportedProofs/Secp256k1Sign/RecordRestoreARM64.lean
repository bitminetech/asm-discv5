import ImportedProofs.Secp256k1Sign.RecordFinishARM64
import ImportedProofs.Secp256k1Sign.RecordExitARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells frameMem writeWords_word)
variable {s v : State}

structure Returned (s out : State) : Prop where
  stack : out.sp = s.sp
  pc : out.pc = s.readReg64 .lr
  live : out.status = .Running
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def Saved (s v : State) :=
  ∀ i < 96, v.mem.cells (s.sp - 96 + BitVec.ofNat 64 i) =
    (frameMem s 96).cells (s.sp - 96 + BitVec.ofNat 64 i)

theorem Saved.slots (h : Saved s v) (top : v.sp = workPtr s) (i : Fin 12) :
    v.mem.read64 (v.sp + 2112 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  rw [show v.sp + 2112 = s.sp - 96 by rw [top,workPtr];bv_omega]
  refine (read64_eq_of_cells (n := frameMem s 96) _ ?_).trans ?_
  · intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h _ (by have := i.isLt; have := j.isLt;omega)
  · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem ExitPoint.restore (endpt : ExitPoint s.pc (statePtr s) (workPtr s) x sk s.mem v)
    (access : ExitAccess v) (kept : Saved s v) :
    let out := runDecoded leave v
    Returned s out ∧ EndResult s.mem out.mem (statePtr s) (out.readReg64 .x0) x sk := by
  have ran := exit_effect v access
  have link := kept.slots endpt.stack 1
  change v.mem.read64 (v.sp + 2112 + 8) = s.readReg64 .lr at link
  rw [BitVec.add_assoc] at link
  refine ⟨⟨?_,ran.pc.trans link,ran.live.trans endpt.live,fun i =>
    (ran.saved i).trans (kept.slots endpt.stack i)⟩,?_⟩
  · rw [ran.stack,endpt.stack,workPtr,BitVec.sub_add_cancel]
  · rw [ran.memory,ran.status];exact endpt.result

end Discv5.RecordBuild.ARM64
