import ImportedProofs.Discv5OnMessagePacket.RISCV64Ledger

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

theorem session_segment {ys}
      (entry : SessionFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)))
      (path : SessionFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)) s t ys)
      (limit : ys.length ≤ 153382)
      (safe : ∀ e ∈ ys, SessionFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild .session)) e) :
    Segment c i [.session] s t := by
  refine Block.single (.session path) (.session entry path limit safe) ?_
  intro e v other
  cases other with
  | session alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      RISCV64.discv5_session_find.equal.termination _ _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem decrypt_segment {ys k}
      (call : AtChild (MessageDecrypt.RISCV64.callerAddress linked) l (located l i) .decrypt s)
      (proj : Projection p l c.openLayout s (c.openCPU s))
      (entry : MessageDecrypt.RISCV64.NativeEntry c.openLayout c.openRAM c.openCopy linked (c.openCPU s) s
        (packetList i c.offset) i.header (i.readKey k) 1304)
      (path : MessageDecrypt.RISCV64.WholeRun c.openLayout c.openRAM linked (c.openCPU s)
        (packetList i c.offset) i.header (i.readKey k) 1304 s (fun _ => none) 0 ys t)
      (limit : ∃ n ≤ MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header,
        MessageDecrypt.RISCV64.RetirementPath c.openLayout c.openRAM s
          (MessageDecrypt.RISCV64.peerSpan (fun _ => none) 0 n) t)
      (safe : MessageDecrypt.RISCV64.BoundedAccess
        (MessageDecrypt.RISCV64.parentScope linked (c.openCPU s) (packetList i c.offset) 1304) ys) :
    Segment c i [(.decrypt k)] s t := by
  refine Block.single (.decrypt path) (.decrypt call proj entry path limit safe) ?_
  intro e v other
  cases other with
  | decrypt alt =>
    obtain ⟨rfl,rfl⟩ := alt.unique entry.caller path
    exact ⟨rfl,rfl⟩

theorem scan_segment {ys} {pass : Pass}
      (entry : ChallengeFind.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)))
      (path : ChallengeFind.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)) s t ys)
      (limit : ys.length ≤ 20000)
      (safe : ∀ e ∈ ys, ChallengeFind.RISCV64.Granted p s (childPC (MessageDecrypt.RISCV64.callerAddress linked) (targetChild pass.port)) e) :
    Segment c i [(.scan pass)] s t := by
  refine Block.single (.scan path) (.scan entry path limit safe) ?_
  intro e v other
  cases other with
  | scan alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      RISCV64.discv5_challenge_find.equal.termination _ _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem create_segment {ys j}
      (entry : ChallengeNew.RISCV64.Context c.mintLayout c.mintRAM p c.mintCopy c.mintStore linked (c.mintCPU s) s)
      (path : ChallengeNew.RISCV64.CompletedCall (layout := c.mintLayout) (ordinary := c.mintRAM)
        (fun _ => none) (c.mintCPU s) s t ys)
      (limit : ys.length ≤ ChallengeNew.RISCV64.budget)
      (safe : ∀ v (r : ChallengeNew.RISCV64.Recording (layout := c.mintLayout) (ordinary := c.mintRAM)
        (fun _ => none) p c.mintCopy c.mintStore linked (c.mintCPU s) s t ys v), ChallengeNew.RISCV64.Safe r) :
    Segment c i [(.create j)] s t := by
  refine Block.single (.create path) (.create entry path limit safe) ?_
  intro e v other
  cases other with
  | create alt =>
    obtain ⟨_,_,_,_,unique⟩ :=
      (RISCV64.discv5_challenge_new.equal.termination _ _ _ _ _ _ _ _ (fun _ => none) entry).1
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem send_segment {ys j issue}
      (entry : SendWhoareyou.RISCV64.Entry c.sender (c.sendCPU s) s i.capacity (outgoing i j issue))
      (path : SendWhoareyou.RISCV64.Execution (SendWhoareyou.RISCV64.serial c.sender)
        (c.sendCPU s) i.capacity (outgoing i j issue) s t ys)
      (limit : ys.length ≤ SendWhoareyou.RISCV64.stepBound)
      (safe : SendWhoareyou.RISCV64.Safe c.sender (c.sendCPU s) i.capacity ys) :
    Segment c i [(.send j issue)] s t := by
  refine Block.single (.send path) (.send entry path limit safe) ?_
  intro e v other
  cases other with
  | send alt =>
    obtain ⟨rfl,rfl⟩ := alt.unique path
    exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket.RISCV64
