import ImportedProofs.Secp256k1Sign.StepSuccessARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Crypto.HMACSHA256.ARM64 (return_code restoreState restoreRegs)
open Discv5.RecordBuild.ARM64 (Returned)

def restored (s : State) := runDecoded leaveOps s

def HeldStack (P : Word → Prop) (s : State) :=
  RecordBuild.Change.covers P (s.sp - 96) 96

theorem restore_abi (beginning : Begin l base s)
    (span : HeldStack P s) (save : Stable P (opened s) t)
    (top : t.sp = s.sp - 96)
    (active : t.status = .Running)
    (aligned : t.sp &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Returned s (restored t) ∧ (restored t).mem = t.mem ∧
      (restored t).readReg64 .x0 = t.readReg64 .x0 := by
  have stack : RecordChange.ARM64.StackSaved s t := by
    intro j hj
    refine (save _ (span j hj)).trans ?_
    exact congrArg (fun m => m.read8 (s.sp-96 + BitVec.ofNat 64 j)) (open_frame s beginning.frame).memory
  obtain ⟨abi,mem⟩ := RecordChange.ARM64.finish_frame stack top active aligned readable
  refine ⟨abi,mem,?_⟩
  rw [restored,leaveOps,RecordChange.ARM64.leave,return_code t 96 (beq_iff_eq.mpr aligned) readable]
  simp (config := {decide := true}) [restoreState,restoreRegs,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.setPC]

end Discv5.Step.ARM64
