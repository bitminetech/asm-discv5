import ImportedProofs.Discv5OnHandshake.X86_64Match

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


variable {q : Pointers} {j : Nat} {value : Word}

def decodeStep (r : Plan Access) (i : Input) (j : Nat) : ENRDecode.Outcome → List (Part Access)
  | .checked _ => r.compareId i j
  | _ => r.exit

theorem record_plan (r : Plan Access) (i : Input) (j : Nat) :
    r.record i j = .native r.reserve :: (r.invoke .decode ++
      (.native r.decoded :: decodeStep r i j (ENRDecode.reference 10240 i.record))) := by
  unfold Plan.record
  cases ENRDecode.reference 10240 i.record <;> rfl

theorem complete_decoded (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).decoded :: decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record)) s)
    (pos : Positioned initial l q (resumeSite .decode) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (matched : Matched l d i j c.offset (byteView s.mem))
    (present : i.record.size ≠ 0)
    (actual : s.regs.rax = value)
    (result : RecordResult l i value (byteView s.mem)) :
    Done c i (.native (plan l initial).decoded :: decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory⟩ := pos.decodeFailed
    env.host.platform.entry actual (env.host.platform.valid _)
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  refine Block.prepend (more := decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record)) (native_segment path) ?_
  rw [decode_branch] at pc
  by_cases ok : value = 0
  · obtain ⟨r,good,pub,_⟩ := matched.decoded dec result ok
    rw [good] at after ⊢
    rw [if_pos ok] at pc
    rw [← same] at prior matched pub
    exact complete_compare env after pc work state slot prior matched good pub
  · have failed := matched.decode_error dec present result ok
    have miss : decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record) = (plan l initial).exit := by
      have skip := OnAddNode.Decoded.skip result ok
      cases test : ENRDecode.reference 10240 i.record with
      | checked r =>
        have sel : OnAddNode.accepted i.record = some r := selected_record dec test
        rw [sel] at skip
        contradiction
      | _ => rfl
    rw [miss] at after ⊢
    rw [if_neg ok] at pc
    refine reject env after pc (same.symm ▸ prior) ?_
    intro j src k clear
    rw [failed]
    exact nofun

theorem complete_decode (env : Boundary c i)
    (x : Progress c i (.child .decode :: .native (plan l initial).decoded :: decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record)) s)
    (call : AtChild initial.rip l q .decode s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (byteView initial.mem) (byteView s.mem))
    (matched : Matched l d i j c.offset (byteView s.mem))
    (present : i.record.size ≠ 0)
    (size : (byteView s.mem).read64 (arena l).base = 10240) :
    Done c i (.child .decode :: .native (plan l initial).decoded :: decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨host⟩ := env.host.decode s q x.visit call
  obtain ⟨u,t,events,start,off,wire,_,path,safe,back,fixed,result,frame⟩ :=
    record_run call env.valid work dec matched.data.record size env.arch host
  have seg := decode_segment (c := c) (i := i) u call work off wire start path safe
  have next := Progress.advance (more := .native (plan l initial).decoded :: decodeStep (plan l initial) i j (ENRDecode.reference 10240 i.record))
    x seg (frame.saved env.valid) fixed
  have pos := back.position (env.host.platform.image _ next.visit)
  have keep := frame.preserved env.valid
  have tail := complete_decoded env next pos work state slot
    (prior.advance env.valid keep.toUnchanged) (matched.advance env.valid dec env.reply keep)
    present rfl result
  exact Block.prepend seg tail

end Discv5.OnHandshake.X86_64
