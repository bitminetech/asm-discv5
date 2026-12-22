import ImportedProofs.Secp256k1Sign.WhoKdfARM64
import ImportedProofs.Secp256k1Sign.WhoInvalidARM64
import ImportedProofs.Secp256k1Sign.WhoStop

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Secp256k1.PublicKey.ARM64 (frame)
open Discv5.SendMessage (Within)
open Discv5.Init.ARM64.KeyCall (Return budget)
open Discv5.Random.ARM64 (BranchWords callerStackRegion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 42000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : State} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha copy : BitVec 64} {calls : BranchWords} {tr xs : List InstructionObservation}



variable {ts : List RequestFind.ARM64.Access}


open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents)
open Discv5.RecordBuild.ARM64 (Returned RestoreGrant)
open Discv5.RecordChange.ARM64 (finish_frame leave_events frame_slots)

open Discv5.RecordBuild.ARM64 (observation)

theorem derived_events (l : LinkLayout) (s : State) :
    decodedEvents (block l (.test .derived)) s =
      [observation s.pc (runDecoded (block l (.test .derived)) s).pc s.sp
        (runDecoded (block l (.test .derived)) s).sp] := rfl

theorem signed_events (l : LinkLayout) (s : State) :
    decodedEvents (block l (.test .signed)) s =
      [observation s.pc (runDecoded (block l (.test .signed)) s).pc s.sp
        (runDecoded (block l (.test .signed)) s).sp] := rfl


attribute [local irreducible] DeriveKeys.reference IDSign.reference
variable {pt : Vector UInt8 33} {path : Route}

structure Stopped (l : LinkLayout) (s : State) (i : Input) (path : Route) (t : State) : Prop where
  position : t.pc = s.pc + 556
  branch : route i = path
  correct : ∀ code, Correct i code (runDecoded (block l .exit) t).mem
  abi : Returned s (runDecoded (block l .exit) t)
  trace : decodedEvents (block l .exit) t =
    frameReturnEvents (s.pc + 556) (s.sp - 96) 96 (s.readReg64 .lr)

theorem Intact.reject (h : Intact s i t) (active : Active s i j t)
    (ip : t.pc = s.pc + 556) (used : Consumed i t.mem)
    (wait : waiting i = some j) (bad : Rejected i ⟨j,waiting_bound wait⟩ path)
    (ret : RestoreGrant s) :
    Stopped l s i path t := by
  obtain ⟨branch,ref⟩ := bad.effects wait
  obtain ⟨saved,restore⟩ := h.saved.restore active.stack ret
  obtain ⟨abi,mem⟩ := finish_frame saved active.stack active.live
    (by simpa [State.spAligned] using restore.1) restore.2
  refine ⟨ip,branch,?_,abi,?_⟩
  · intro code
    rw [exit_decoded,mem]
    exact used.correct (j := ⟨j,waiting_bound wait⟩) h.valid wait h.queue ref
  · have link : t.mem.read64 (t.sp + 8) = s.readReg64 .lr := frame_slots saved active.stack 1
    rw [exit_decoded,leave_events _ restore.1 restore.2,link,ip,active.stack]

theorem AfterDerive.reject (h : AfterDerive s i j pt t)
    (bad : DeriveKeys.reference (derivation i j) = none)
    (ret : RestoreGrant s) :
    Stopped l s i .badDerivation t := by
  have ip := h.pc
  rw [bad] at ip
  exact h.kept.reject h.active ip h.used h.wait (.derivationFailed h.key bad) ret

end Discv5.OnWhoareyou.ARM64
