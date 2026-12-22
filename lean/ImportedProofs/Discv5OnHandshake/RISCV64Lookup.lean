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


variable {q : Pointers} {j : Nat}

def peerStep (r : Plan Access) (i : Input) (j : Nat) : Option Nat → List (Part Access)
  | none => r.exit
  | some k => .native r.cached :: r.verify i j (.cached k)

theorem table_plan (r : Plan Access) (i : Input) (j : Nat) :
    r.table i j = r.invoke .node ++ (.native r.lookup :: peerStep r i j (lookup i)) := by
  unfold Plan.table
  cases lookup i <;> rfl

theorem complete_peer {result : Option Nat}
    (env : Boundary c i) (choice : lookup i = result)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).lookup :: peerStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j result) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .node) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (empty : i.record.size = 0) (actual : s.regs.get? .x10 = some (located l i)) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).lookup :: peerStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j result) s (Result c i) := by
  obtain ⟨path,pc,memory,kept⟩ := pos.noPeer
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  refine Block.prepend (more := peerStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j result) (native_segment path (.same memory kept)) ?_
  have target := cached_branch (i := i) env.valid
  rw [choice] at target
  rw [target] at pc
  cases result with
  | none =>
    have bad := matched.no_peer env.valid empty ((located_zero env.valid).mpr choice)
    refine reject env after pc (same.symm ▸ prior) ?_
    intro j src k clear
    rw [bad]
    exact nofun
  | some k =>
    have selected : Selected l d i j c.offset (.cached k) (ramView p s) :=
      ⟨matched.found,matched.data,⟨empty,choice⟩,matched.peers,matched.ready⟩
    have member : located l i = member l k := by simp [located,choice]
    have arg : (noPeerState (MessageDecrypt.RISCV64.handshakeAddress linked) (located l i) s).regs.get? .x10 = some (located l i) := by
      simp (disch := decide) only [noPeerState,branchState,read_put_other]
      exact actual
    obtain ⟨prep,site,mem,held⟩ := pc.fromCache
      (env.host.platform.region _ after.visit) arg
    have looked : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).cached :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).verify i j (.cached k)) _ := after
    obtain ⟨entered,eq⟩ := looked.localStep prep mem held
    have next := eq.trans same
    rw [← next] at prior selected
    have done := complete_verify (j := j) (src := .cached k) env entered site
      work state slot (congrArg (· + 32) member) flag prior selected
    have full := Block.prepend (native_segment (c := c) (i := i) prep (.same mem held)) done
    exact full

theorem complete_table (env : Boundary c i)
    (x : Progress c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).table i j) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (entrySite .node) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (flag : q.flag = 0)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (matched : Matched l d i j c.offset (ramView p s))
    (search : Searchable l i (ramView p s)) (empty : i.record.size = 0) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).table i j) s (Result c i) := by
  rw [table_plan] at x ⊢
  let rest := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).lookup :: peerStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i j (lookup i)
  have head : Awaiting c i (.child .node :: rest) q .node s :=
    ⟨x,pos.pc,pos.sp,pos.ctx⟩
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have data := search.after_probe env.valid stable.scan
  obtain ⟨_,host,text⟩ := env.host.node _ _ entered.visit call
  obtain ⟨entry,t,events,path,limit,back,fixed,actual,grants,keep,saved⟩ :=
    node_run env.valid env.arch call work data host text
      (env.host.nodeSaved _ _ entered.visit call)
      (fun a b ha hb => env.host.platform.unique a ha b (.inl hb))
  have seg := node_segment (c := c) call work data entry path limit grants
  have y := Progress.advance (more := rest) entered seg saved fixed
  have pc := back.position
  have frame := intact_before env.valid (stable.trans keep)
  have done := complete_peer env rfl y pc work state slot flag
    (prior.advance env.valid frame.toUnchanged)
    (matched.advance env.valid (Classical.choice env.decoded) env.reply frame) empty actual
  exact Block.prepend (Block.append launch seg) done

end Discv5.OnHandshake.RISCV64
