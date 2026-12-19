import ImportedProofs.Discv5OnHandshake.X86_64Decrypt

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


open PacketEncode.X86_64 (fixedRegs)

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
    (visit : Visited c i s) (call : AtChild initial.rip l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (proof : Signed l d i j c.offset src (byteView s.mem))
    (data : (keyBuffers l j).input (byteView s.mem) = derivation i j) :
    ∃ t value, Segment c i [.child .derive] s t ∧
      Resume initial.rip l q .derive t ∧ fixedRegs t = fixedRegs s ∧
      t.regs.rax = value ∧
      KeyResult l i j (byteView s.mem) (byteView t.mem) value := by
  have dec := Classical.choice env.decoded
  have authn : Authenticator i j src :=
    ⟨⟨proof.found,proof.origin.resolve_peer dec⟩,proof.signature⟩
  obtain ⟨_,host⟩ := env.host.keys s q visit call
  obtain ⟨t,events,derived⟩ := DeriveKeys.X86_64.derive env.valid env.arch (matching proof.found).1
    call work state slot host (env.host.platform.valid _) data
  have block := derive_segment (c := c) call work state slot authn derived
  exact ⟨t,t.regs.rax,block,⟨derived.pc,derived.sp,derived.live,derived.context⟩,
    derived.platform,rfl,derived.answer⟩

theorem complete_key {result : Option SessionKeys} (env : Boundary c i)
    (outcome : DeriveKeys.reference (derivation i j) = result)
    (x : Progress c i (.native (plan l initial).derived :: (keyStep (plan l initial) i j src result)) t)
    (pos : Positioned initial l q (resumeSite .derive) t)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (signed : Signed l d i j c.offset src (byteView s.mem))
    (actual : t.regs.rax = value)
    (answer : KeyResult l i j (byteView s.mem) (byteView t.mem) value) :
    Done c i (.native (plan l initial).derived :: (keyStep (plan l initial) i j src result)) t (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory⟩ := pos.badKey
    env.host.platform.entry actual (env.host.platform.valid _)
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  have pending := prior.advance env.valid (answer.preserved env.valid).toBeforeOpen.toUnchanged
  refine Block.prepend (more := (keyStep (plan l initial) i j src result)) (native_segment path) ?_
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
    have waiting : Awaiting c i (.child .openMessage :: .native (plan l initial).opened ::
      match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit) q .openMessage _ :=
      ⟨after,pc.cursor,pc.sp,pc.ctx⟩
    obtain ⟨m,launch,entered,call,stable⟩ := waiting.invoke env.valid env.arch env.host.platform
    rw [same] at stable
    obtain ⟨keys,hit,ready,cipher,material⟩ :=
      signed.derive env.valid dec env.reply answer good stable
    cases Option.some.inj (key.symm.trans hit)
    have done := complete_decrypt env entered call work slot flag
      (pending.advance env.valid (intact_before env.valid stable).toUnchanged) ready key material stable cipher
    have full := Block.prepend launch done
    exact full

end Discv5.OnHandshake.X86_64
