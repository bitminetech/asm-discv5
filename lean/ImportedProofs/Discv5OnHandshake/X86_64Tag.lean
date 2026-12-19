import ImportedProofs.Discv5OnHandshake.X86_64OpenCall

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


open OnMessagePacket (OpenKeep)
variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}
  {a : Arm64.Memory} {value : Word}

theorem complete_tag (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).opened ::
      (match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit)) t)
    (pos : Positioned initial l q (resumeSite .openMessage) t)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (signed : Signed l d i j c.offset src (byteView s.mem))
    (key : DeriveKeys.reference (derivation i j) = some k)
    (material : KeyBytes l i k a) (setup : Intact l a (byteView s.mem))
    (frame : OpenKeep l (byteView s.mem) (byteView t.mem))
    (actual : t.regs.rax = value)
    (answer : Outcome l i k value (byteView t.mem)) :
    Done c i (.native (plan l initial).opened ::
      (match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit)) t (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory⟩ := pos.badTag
    env.host.platform.entry actual (env.host.platform.valid _)
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  have pending := prior.advance env.valid (Unchanged.after_open env.valid frame)
  refine Block.prepend (more := (match (attempt i k).2 with | some _ => (plan l initial).install j src | none => (plan l initial).exit)) (native_segment path) ?_
  by_cases ok : value = 0
  · have success := answer.ok.mp ok
    rw [opened dec success] at after ⊢
    rw [(tag_branch answer).mpr success] at pc
    have waiting : Awaiting c i (.child .put :: .native ((plan l initial).consume j) :: .native (plan l initial).route :: (plan l initial).deliver src) q .put _ :=
      ⟨after,pc.cursor,pc.sp,pc.ctx⟩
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

end Discv5.OnHandshake.X86_64
