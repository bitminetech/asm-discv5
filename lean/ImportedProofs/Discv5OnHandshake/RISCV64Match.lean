import ImportedProofs.Discv5OnHandshake.RISCV64CheckSig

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


variable {q : Pointers} {j : Nat} {r : ENRDecode.CheckedRecord}

def compareStep (p : Plan Access) (i : Input) (j : Nat) : Option Source → List (Part Access)
  | none => p.exit
  | some src => .native p.supplied :: p.verify i j src

theorem compare_plan (p : Plan Access) (i : Input) (j : Nat) :
    p.compareId i j = p.invoke .equal ++ (.native p.compare :: compareStep p i j (resolve i)) := by
  unfold Plan.compareId
  cases resolve i <;> rfl

theorem complete_match (env : Boundary c i)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).compare :: compareStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (resolve i)) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .equal) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (good : ENRDecode.reference 10240 i.record = .checked r)
    (pub : OnAddNode.Published (field (ramView p s) (publication l).base) r)
    (actual : s.regs.get? .x10 = some (identityBit i r)) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).compare :: compareStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (resolve i)) s (Result c i) := by
  have dec := Classical.choice env.decoded
  obtain ⟨path,pc,memory,kept⟩ := pos.idMismatch
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  refine Block.prepend (more := compareStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (resolve i)) (native_segment path (.same memory kept)) ?_
  rw [sender_branch] at pc
  by_cases id : r.nodeId = i.sender
  · have valid : identityBit i r ≠ 0 := mt identity_zero.mp (not_not.mpr id)
    obtain ⟨size,selected⟩ := matched.supplied dec good pub valid
    have found := selected.origin.resolve_peer dec
    rw [found] at after ⊢
    rw [if_pos id] at pc
    obtain ⟨prep,site,mem,held⟩ := pc.fromRecord
      (env.host.platform.region _ after.visit)
    have atRecord : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).supplied ::
        (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).verify i j (.supplied (OnAddNode.routed i.record r size))) _ := after
    obtain ⟨entered,eq⟩ := atRecord.localStep prep mem held
    have next := eq.trans same
    rw [← next] at prior selected
    have done := complete_verify (j := j) (src := .supplied (OnAddNode.routed i.record r size))
      env entered site work state slot (congrArg (· + 2296) work) rfl prior selected
    have full := Block.prepend (native_segment (c := c) (i := i) prep (.same mem held)) done
    exact full
  · have failed := matched.mismatch dec good (identity_zero.mpr id)
    have missing := OnHandshake.mismatch dec good (mt (compared r i).mp id)
    rw [missing] at after ⊢
    rw [if_neg id] at pc
    refine reject env after pc (same.symm ▸ prior) ?_
    intro j src k clear
    rw [failed]
    exact nofun

theorem complete_compare (env : Boundary c i)
    (x : Progress c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).compareId i j) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (entrySite .equal) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (good : ENRDecode.reference 10240 i.record = .checked r)
    (pub : OnAddNode.Published (field (ramView p s) (publication l).base) r) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).compareId i j) s (Result c i) := by
  rw [compare_plan] at x ⊢
  let rest := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).compare :: compareStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (resolve i)
  have head : Awaiting c i (.child .equal :: rest) q .equal s :=
    ⟨x,pos.pc,pos.sp,pos.ctx⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have dec := Classical.choice env.decoded
  have same := ResolvedFrame.intact env.valid stable
  have before := matched.advance env.valid dec env.reply same.toBeforeOpen
  have size := (OnAddNode.authentication (OnAddNode.selection.mp (selected_record dec good)).2.2).keySize
  have publicationAt : OnAddNode.Published (field (ramView p m) (publication l).base) r :=
    pub.preserve size (fun k hk => same.record.octet k (by change k < 3208; omega))
  have pair := IdPair.published publicationAt before.data.cache
  have host := env.host.compare m q entered.visit call
  obtain ⟨entry,t,events,path,limit,back,fixed,mem,actual⟩ :=
    id_run env.valid env.arch call work pair host
  have seg := equal_segment (c := c) (i := i) call work entry path limit
  have eq : (ramView p t) = (ramView p m) := by simp only [ramView,view,mem]
  have y := Progress.advance (more := rest) entered seg
    (by rw [eq]; exact PacketEncode.SameBytes.refl _ (OnMessagePacket.saves_inside env.valid).1) fixed
  have pc := back.position
  have pending := prior.advance env.valid same.toBeforeOpen.toUnchanged
  rw [← eq] at pending before publicationAt
  have done := complete_match env y pc work state slot pending before good publicationAt actual
  exact Block.prepend (Block.append launch seg) done

end Discv5.OnHandshake.RISCV64
