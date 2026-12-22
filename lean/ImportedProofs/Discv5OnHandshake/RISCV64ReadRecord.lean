import ImportedProofs.Discv5OnHandshake.RISCV64Match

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
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).decoded :: decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record)) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .decode) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (present : i.record.size ≠ 0)
    (actual : s.regs.get? .x10 = some value)
    (result : RecordResult l i value (ramView p s)) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).decoded :: decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory,kept⟩ := pos.decodeFailed
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  refine Block.prepend (more := decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record)) (native_segment path (.same memory kept)) ?_
  rw [decode_branch] at pc
  by_cases ok : value = 0
  · obtain ⟨r,good,pub,_⟩ := matched.decoded dec result ok
    rw [good] at after ⊢
    rw [if_pos ok] at pc
    rw [← same] at prior matched pub
    exact complete_compare env after pc work state slot prior matched good pub
  · have failed := matched.decode_error dec present result ok
    have miss : decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record) = (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit := by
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
    (x : Progress c i (.child .decode :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).decoded :: decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record)) s)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .decode s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (present : i.record.size ≠ 0)
    (size : (ramView p s).read64 (arena l).base = 10240) :
    Done c i (.child .decode :: .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).decoded :: decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨host⟩ := env.host.decode s q x.visit call
  obtain ⟨u,t,events,cpu,start,entry,zero,ram,idle,path,done,retired,limit,back,fixed,reg,result,frame⟩ :=
    record_run call env.valid work dec matched.data.record size env.arch host env.host.decodeEven env.host.decoderMap
  have seg := decode_segment (c := c) (i := i) u call work start entry zero ram idle path done retired limit
  have next := Progress.advance (more := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).decoded :: decodeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (ENRDecode.reference 10240 i.record))
    x seg (frame.saved env.valid) fixed
  have pos := back.position
  have keep := frame.preserved env.valid
  have tail := complete_decoded env next pos work state slot
    (prior.advance env.valid keep.toUnchanged) (matched.advance env.valid dec env.reply keep)
    present reg result
  exact Block.prepend seg tail

end Discv5.OnHandshake.RISCV64
