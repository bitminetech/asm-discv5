import ImportedProofs.Discv5OnHandshake.RISCV64Verdict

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


variable {q : Pointers} {j : Nat} {src : Source} {value : Word}

theorem complete_status {result : Imported.Secp256k1Verify.Result}
    (env : Boundary c i)
    (outcome : IDVerify.reference (identity i j src) = result)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invalid :: signatureStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src result) t)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .verify) t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (selected : Selected l d i j c.offset src (ramView p s))
    (actual : t.regs.get? .x10 = some value)
    (answer : VerifyResult l i j src (ramView p s) (ramView p t) value) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invalid :: signatureStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src result) t (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory,kept⟩ := pos.badIdentity
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  have pending := prior.advance env.valid (answer.preserved env.valid).toBeforeOpen.toUnchanged
  rw [← same] at pending
  refine Block.prepend (more := signatureStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src result) (native_segment path (.same memory kept)) ?_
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
    have target : badIdentityTarget value = 64 := by rw [status]; rfl
    rw [target] at pc
    have zero : value = 0 := status
    have checked := answer
    rw [zero,← same] at checked
    exact complete_verdict (valid := valid) (j := j) (src := src)
      env after pc work state slot flag pending selected outcome checked

end Discv5.OnHandshake.RISCV64
