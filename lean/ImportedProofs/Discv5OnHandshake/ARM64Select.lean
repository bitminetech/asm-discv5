import ImportedProofs.Discv5OnHandshake.ARM64Lookup
import ImportedProofs.Discv5OnHandshake.ARM64Reserve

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

theorem complete_length (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).count :: (if i.record.size = 0 then (plan l initial).table i j else (plan l initial).record i j)) s)
    (pos : Positioned initial l q 17 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i initial.mem s.mem)
    (matched : Matched l d i j c.offset s.mem)
    (search : Searchable l i s.mem) :
    Done c i (.native (plan l initial).count :: (if i.record.size = 0 then (plan l initial).table i j else (plan l initial).record i j)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  have read : s.mem.read64 (q.work + 352) =
      s.mem.read64 (l.scratch.base + 352) := by rw [work]
  obtain ⟨path,pc,memory⟩ := pos.checkLength
    env.host.platform.entry read
    (by rw [work]; exact (env.host.reads _ x.visit).1)
  rw [work] at path
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  refine Block.prepend (more := (if i.record.size = 0 then (plan l initial).table i j else (plan l initial).record i j)) (native_segment path) ?_
  rw [record_branch matched dec] at pc
  rw [← same] at prior matched search
  by_cases empty : i.record.size = 0
  · rw [if_pos empty] at pc after ⊢
    exact complete_table env after pc work state slot flag prior matched search empty
  · rw [if_neg empty] at pc after ⊢
    exact complete_record env after pc work state slot prior matched empty

theorem complete_select (env : Boundary c i)
    (x : Progress c i ((plan l initial).select i j) s)
    (pos : Positioned initial l q 15 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (prior : Pending l i initial.mem s.mem)
    (matched : Matched l d i j c.offset s.mem)
    (search : Searchable l i s.mem)
    (actual : s.readReg64 (.gpr 0) = (challengeSlot l j).base) :
    Done c i ((plan l initial).select i j) s (Result c i) := by
  unfold Plan.select at x ⊢
  obtain ⟨path,pc,memory⟩ := pos.keepSlot
    env.host.platform.entry actual
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  rw [← same] at prior matched search
  have done := complete_length env after pc work state rfl rfl prior matched search
  exact Block.prepend (native_segment path) done

end Discv5.OnHandshake.ARM64
