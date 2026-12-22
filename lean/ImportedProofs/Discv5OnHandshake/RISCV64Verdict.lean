import ImportedProofs.Discv5OnHandshake.RISCV64Derivation

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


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
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).verdict ::
      (if valid then (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derive i j src else (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q 64 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = sourceFlag src)
    (pending : Pending l i (ramView p initial) (ramView p s))
    (selected : Selected l d i j c.offset src a)
    (outcome : IDVerify.reference (identity i j src) = .checked valid)
    (answer : VerifyResult l i j src a (ramView p s) 0) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).verdict ::
      (if valid then (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derive i j src else (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  have published := answer.checked _ outcome
  have read : (ramView p s).read64 (q.work + 11016) = if valid then 1#64 else 0#64 := by
    rw [work]
    exact published
  obtain ⟨path,pc,memory,kept⟩ := pos.checkVerdict
    (env.host.platform.region _ x.visit) read
    (by rw [work]; exact fun t h e => (env.host.reads _ x.visit t h e).2)
  rw [show q.work + 11016 = l.scratch.base + 11016 by rw [work]] at path
  obtain ⟨after,same⟩ := x.localStep path memory kept
  refine Block.prepend (more := if valid then (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derive i j src else (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)
    (native_segment path (.same memory kept)) ?_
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

end Discv5.OnHandshake.RISCV64
