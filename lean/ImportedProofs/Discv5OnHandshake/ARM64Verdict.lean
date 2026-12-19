import ImportedProofs.Discv5OnHandshake.ARM64Derivation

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


variable {q : Pointers} {j : Nat} {src : Source} {a : Arm64.Memory}

def signatureStep (r : Plan Access) (i : Input) (j : Nat) (src : Source)
    (result : Imported.Secp256k1Verify.Result) :=
  match result with
  | .invalidKey => r.exit
  | .checked valid => .native r.verdict :: if valid then r.derive i j src else r.exit

theorem signature_plan (r : Plan Access) (i : Input) (j : Nat) (src : Source) :
    r.verify i j src = r.invoke .verify ++ (.native r.invalid ::
      signatureStep r i j src (IDVerify.reference (identity i j src))) := by
  unfold Plan.verify
  cases IDVerify.reference (identity i j src) <;> rfl

theorem complete_verdict {valid : Bool}
    (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).verdict ::
      (if valid then (plan l initial).derive i j src else (plan l initial).exit)) s)
    (pos : Positioned initial l q 51 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = sourceFlag src)
    (pending : Pending l i initial.mem s.mem)
    (selected : Selected l d i j c.offset src a)
    (outcome : IDVerify.reference (identity i j src) = .checked valid)
    (answer : VerifyResult l i j src a s.mem 0) :
    Done c i (.native (plan l initial).verdict ::
      (if valid then (plan l initial).derive i j src else (plan l initial).exit)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  have published := answer.checked _ outcome
  have read : s.mem.read64 (q.work + 11016) = if valid then 1#64 else 0#64 := by
    rw [work]
    exact published
  obtain ⟨path,pc,memory⟩ := pos.checkVerdict
    env.host.platform.entry read
    (by rw [work]; exact (env.host.reads _ x.visit).2)
  rw [show q.work + 11016 = l.scratch.base + 11016 by rw [work]] at path
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  refine Block.prepend (more := if valid then (plan l initial).derive i j src else (plan l initial).exit)
    (native_segment path) ?_
  cases valid with
  | false =>
    rw [if_neg (by decide)] at after ⊢
    have failed := selected.refused dec answer (.inr (by rw [published]; decide))
    refine reject env after pc (same.symm ▸ pending) ?_
    intro j src k clear
    rw [failed]
    exact nofun
  | true =>
    rw [if_pos rfl] at after ⊢
    have signed := selected.authenticate env.valid dec env.reply answer rfl published
    rw [← same] at pending signed
    have dest : badSignatureTarget (if true then 1#64 else 0#64) = entrySite .sender := rfl
    rw [dest] at pc
    exact complete_copies (j := j) (src := src) env after pc work state slot flag pending signed

end Discv5.OnHandshake.ARM64
