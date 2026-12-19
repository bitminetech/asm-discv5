import ImportedProofs.Discv5OnHandshake.ARM64ReadRecord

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



variable {q : Pointers} {j : Nat}

theorem complete_record (env : Boundary c i)
    (x : Progress c i ((plan l initial).record i j) s)
    (pos : Positioned initial l q 19 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i initial.mem s.mem)
    (matched : Matched l d i j c.offset s.mem)
    (present : i.record.size ≠ 0) :
    Done c i ((plan l initial).record i j) s (Result c i) := by
  rw [record_plan] at x ⊢
  obtain ⟨path,pc,ready,store⟩ := pos.reserve env.valid work
    env.host.platform.entry (env.host.reserve _ _ x.visit pos) env.host.arenaSep
  obtain ⟨size,frame,saves⟩ := store.initialize env.valid
  let rest := .native (plan l initial).decoded :: decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record)
  have block := native_segment (c := c) (i := i) path
  have y := Progress.advance (more := (plan l initial).invoke .decode ++ rest)
    x block saves rfl
  have head : Awaiting c i (.child .decode :: rest) q .decode _ :=
    ⟨y,pc.cursor,pc.sp,ready⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have header : m.mem.read64 (arena l).base = 10240 :=
    (((stable.scratch env.valid).inside (record_areas env.valid 0 (by decide)).scratch).first
      (by change 8 ≤ 10240; decide)).trans size
  have keep := frame.trans (intact_before env.valid stable)
  have done := complete_decode env entered call work state slot
    (prior.advance env.valid keep.toUnchanged)
    (matched.advance env.valid (Classical.choice env.decoded) env.reply keep) present header
  have full := Block.prepend block (Block.prepend launch done)
  exact full

end Discv5.OnHandshake.ARM64
