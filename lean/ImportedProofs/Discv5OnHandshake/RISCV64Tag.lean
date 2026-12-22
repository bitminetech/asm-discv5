import ImportedProofs.Discv5OnHandshake.RISCV64OpenCall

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


open OnMessagePacket (OpenKeep)
variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}
  {a : Arm64.Memory} {value : Word}

theorem complete_tag (env : Boundary c i)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).opened ::
      (match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) t)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .openMessage) t)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (signed : Signed l d i j c.offset src (ramView p s))
    (key : DeriveKeys.reference (derivation i j) = some k)
    (material : KeyBytes l i k a) (setup : Intact l a (ramView p s))
    (frame : OpenKeep l (ramView p s) (ramView p t))
    (actual : t.regs.get? .x10 = some value)
    (answer : Outcome l i k value (ramView p t)) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).opened ::
      (match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) t (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory,kept⟩ := pos.badTag
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  have pending := prior.advance env.valid (Unchanged.after_open env.valid frame)
  refine Block.prepend (more := (match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) (native_segment path (.same memory kept)) ?_
  by_cases ok : value = 0
  · have success := answer.ok.mp ok
    rw [opened dec success] at after ⊢
    rw [(tag_branch answer).mpr success] at pc
    have waiting : Awaiting c i (.child .put :: .native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).consume j) :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src) q .put _ :=
      ⟨after,pc.pc,pc.sp,pc.ctx⟩
    obtain ⟨m,launch,entered,call,stable⟩ := waiting.invoke env.valid env.arch env.host.platform
    rw [same] at stable
    have authz := signed.authorize env.valid dec env.reply key material setup frame answer ok stable
    have done := complete_put env entered call work slot flag
      (pending.advance env.valid (intact_before env.valid stable).toUnchanged) authz
    have full := Block.prepend launch done
    exact full
  · have failed := (signed.rejected dec key answer ok).1
    have bad := mt answer.ok.mpr ok
    rw [rejected dec bad] at after ⊢
    have exit : badTagTarget value = resumeSite .dispatch := by
      rw [(signed.rejected dec key answer ok).2]
      rfl
    rw [exit] at pc
    refine reject env after pc (same.symm ▸ pending) ?_
    intro j src k clear
    rw [failed]
    exact nofun

end Discv5.OnHandshake.RISCV64
