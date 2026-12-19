import ImportedProofs.Discv5OnHandshake.ARM64Verdict

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


variable {q : Pointers} {j : Nat} {src : Source} {value : Word}

theorem complete_status {result : Imported.Secp256k1Verify.Result}
    (env : Boundary c i)
    (outcome : IDVerify.reference (identity i j src) = result)
    (x : Progress c i (.native (plan l initial).invalid :: signatureStep (plan l initial) i j src result) t)
    (pos : Positioned initial l q (resumeSite .verify) t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = sourceFlag src)
    (prior : Pending l i initial.mem s.mem)
    (selected : Selected l d i j c.offset src s.mem)
    (actual : t.readReg64 (.gpr 0) = value)
    (answer : VerifyResult l i j src s.mem t.mem value) :
    Done c i (.native (plan l initial).invalid :: signatureStep (plan l initial) i j src result) t (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory⟩ := pos.badIdentity
    env.host.platform.entry actual
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  have pending := prior.advance env.valid (answer.preserved env.valid).toBeforeOpen.toUnchanged
  rw [← same] at pending
  refine Block.prepend (more := signatureStep (plan l initial) i j src result) (native_segment path) ?_
  have status := answer.status
  rw [outcome] at status
  cases result with
  | invalidKey =>
    have bad : value ≠ 0 := by rw [status]; decide
    have failed := selected.refused dec answer (.inl bad)
    have target : badIdentityTarget value = resumeSite .dispatch := by rw [status]; rfl
    rw [target] at pc
    refine reject env after pc pending ?_
    intro j src k clear
    rw [failed]
    exact nofun
  | checked valid =>
    have target : badIdentityTarget value = 51 := by rw [status]; rfl
    rw [target] at pc
    have zero : value = 0 := status
    have checked := answer
    rw [zero,← same] at checked
    exact complete_verdict (valid := valid) (j := j) (src := src)
      env after pc work state slot flag pending selected outcome checked

end Discv5.OnHandshake.ARM64
