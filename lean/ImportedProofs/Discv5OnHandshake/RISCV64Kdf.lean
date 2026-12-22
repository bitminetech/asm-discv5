import ImportedProofs.Discv5OnHandshake.RISCV64Decrypt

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


open PacketEncode.RISCV64 (fixedRegs)

variable {q : Pointers} {j : Nat} {src : Source} {value : Word}

def keyStep (r : Plan Access) (i : Input) (j : Nat) (src : Source)
    (result : Option SessionKeys) :=
  match result with
  | some k => r.decrypt i j src k
  | none => r.exit

theorem copies_plan (r : Plan Access) (i : Input) (j : Nat) (src : Source) :
    r.derive i j src =
      r.invoke .sender ++ (r.invoke .recipient ++ (r.invoke .derive ++
        (.native r.derived :: keyStep r i j src (DeriveKeys.reference (derivation i j))))) := by
  unfold Plan.derive
  cases DeriveKeys.reference (derivation i j) <;> rfl

theorem run_derive (env : Boundary c i)
    (visit : Visited c i s) (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (proof : Signed l d i j c.offset src (ramView p s))
    (data : (keyBuffers l j).input (ramView p s) = derivation i j) :
    ∃ t value, Segment c i [.child .derive] s t ∧
      Resume (MessageDecrypt.RISCV64.handshakeAddress linked) l q .derive t ∧ fixedRegs t = fixedRegs s ∧
      t.regs.get? .x10 = some value ∧
      KeyResult l i j (ramView p s) (ramView p t) value := by
  have dec := Classical.choice env.decoded
  have authn : Authenticator i j src :=
    ⟨⟨proof.found,proof.origin.resolve_peer dec⟩,proof.signature⟩
  obtain ⟨w,place,eq,host⟩ := env.host.keys s q visit call
  subst s
  obtain ⟨t,events,derived⟩ := DeriveKeys.RISCV64.derive env.valid env.arch (matching proof.found).1
    call work state slot host env.host.deriveEven data
  have block := derive_segment (c := c) call work state slot authn data derived
  obtain ⟨value,reg,result⟩ := derived.result
  exact ⟨t,value,block,⟨derived.pc,derived.sp,derived.context⟩,
    derived.fixed,reg,result⟩

theorem complete_key {result : Option SessionKeys} (env : Boundary c i)
    (outcome : DeriveKeys.reference (derivation i j) = result)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derived :: (keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src result)) t)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .derive) t)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (signed : Signed l d i j c.offset src (ramView p s))
    (actual : t.regs.get? .x10 = some value)
    (answer : KeyResult l i j (ramView p s) (ramView p t) value) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).derived :: (keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src result)) t (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory,kept⟩ := pos.badKey
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  have pending := prior.advance env.valid (answer.preserved env.valid).toBeforeOpen.toUnchanged
  refine Block.prepend (more := (keyStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j src result)) (native_segment path (.same memory kept)) ?_
  have target := derivation_branch answer
  rw [outcome] at target
  rw [target] at pc
  cases result with
  | none =>
    have key := outcome
    have failure := answer.code_bad key
    have bad : value ≠ 0 := by rw [failure.1]; decide
    have failed := (signed.invalid dec answer bad).1
    refine reject env after pc (same.symm ▸ pending) ?_
    intro j src k clear
    rw [failed]
    exact nofun
  | some k =>
    have key := outcome
    have good : value = 0 := answer.code_ok.mpr (by rw [key]; rfl)
    have waiting : Awaiting c i (.child .openMessage :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).opened ::
      match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit) q .openMessage _ :=
      ⟨after,pc.pc,pc.sp,pc.ctx⟩
    obtain ⟨m,launch,entered,call,stable⟩ := waiting.invoke env.valid env.arch env.host.platform
    rw [same] at stable
    obtain ⟨keys,hit,ready,cipher,material⟩ :=
      signed.derive env.valid dec env.reply answer good stable
    cases Option.some.inj (key.symm.trans hit)
    have done := complete_decrypt env entered call work slot flag
      (pending.advance env.valid (intact_before env.valid stable).toUnchanged) ready key material stable cipher
    have full := Block.prepend launch done
    exact full

end Discv5.OnHandshake.RISCV64
