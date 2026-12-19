import ImportedProofs.Discv5OnHandshake.X86_64Lookup
import ImportedProofs.Discv5OnHandshake.X86_64Reserve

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


variable {q : Pointers} {j : Nat}

theorem complete_length (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).count :: (if i.record.size = 0 then (plan l initial).table i j else (plan l initial).record i j)) s)
    (pos : Positioned initial l q 18 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (matched : Matched l d i j c.offset (byteView s.mem))
    (search : Searchable l i (byteView s.mem)) :
    Done c i (.native (plan l initial).count :: (if i.record.size = 0 then (plan l initial).table i j else (plan l initial).record i j)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  have read : (byteView s.mem).read64 (q.work + 352) =
      (byteView s.mem).read64 (l.scratch.base + 352) := by rw [work]
  obtain ⟨path,pc,memory⟩ := pos.checkLength
    env.host.platform.entry read
    (env.host.platform.valid _)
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
    (pos : Positioned initial l q 16 s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (matched : Matched l d i j c.offset (byteView s.mem))
    (search : Searchable l i (byteView s.mem))
    (actual : s.regs.rax = (challengeSlot l j).base) :
    Done c i ((plan l initial).select i j) s (Result c i) := by
  unfold Plan.select at x ⊢
  obtain ⟨path,pc,memory⟩ := pos.keepSlot
    env.host.platform.entry actual
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  rw [← same] at prior matched search
  have done := complete_length env after pc work state rfl rfl prior matched search
  exact Block.prepend (native_segment path) done

end Discv5.OnHandshake.X86_64
