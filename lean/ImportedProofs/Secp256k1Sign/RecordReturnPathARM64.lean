import ImportedProofs.Secp256k1Sign.RecordEpilogueARM64
import ImportedProofs.Secp256k1Sign.RecordTailRunARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

variable {initial : State} {signer : State}

variable {sk' : Vector UInt8 32}

open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

structure RestoreGrant (s : State) : Prop where
  aligned : (s.sp - 96) &&& 15 = 0
  readable : ∀ i : Fin 12, (frameMem s 96).canRead (s.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem Saved.exit_access (h : Saved s v) (top : v.sp = workPtr s) (grant : RestoreGrant s) :
    ExitAccess v := by
  have address : v.sp + 2112#64 = s.sp - 96 := by rw [top,workPtr];bv_omega
  refine ⟨by rw [address];exact grant.aligned,?_⟩
  intro i
  have same : CellsOnRange v.mem (frameMem s 96) (s.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 := by
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h _ (by have := i.isLt;omega)
  rw [address,canRead_cells_eq _ _ _ _ same]
  exact grant.readable i

structure ReturnPath (s : State) (x : Input) (sk : Vector UInt8 32) (v : State) : Prop where
  point : ExitPoint s.pc (statePtr s) (workPtr s) x sk s.mem v
  saved : Saved s v
  access : ExitAccess v
  abi : Returned s (runDecoded leave v)
  result : EndResult s.mem (runDecoded leave v).mem (statePtr s) ((runDecoded leave v).readReg64 .x0) x sk

theorem ExitPoint.return_path (h : ExitPoint s.pc (statePtr s) (workPtr s) x sk s.mem v)
    (saved : Saved s v) (grant : RestoreGrant s) : ReturnPath s x sk v := by
  have access := saved.exit_access h.stack grant
  obtain ⟨abi,result⟩ := h.restore access saved
  exact ⟨h,saved,access,abi,result⟩

theorem ReturnPath.public {s' v' : State} (a : ReturnPath s x sk v) (b : ReturnPath s' x sk' v')
    (base : s.pc = s'.pc) (sp : s.sp = s'.sp) (back : s.readReg64 .lr = s'.readReg64 .lr) :
    decodedEvents leave v = decodedEvents leave v' := by
  apply exit_public a.access b.access
  · rw [a.point.pc,b.point.pc,base]
  · rw [a.point.stack,b.point.stack,workPtr,workPtr,sp]
  · exact (exit_effect v a.access).pc.symm.trans (a.abi.pc.trans
      (back.trans (b.abi.pc.symm.trans (exit_effect v' b.access).pc)))

end Discv5.RecordBuild.ARM64
