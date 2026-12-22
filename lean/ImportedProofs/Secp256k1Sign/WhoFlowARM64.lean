import ImportedProofs.Secp256k1Sign.WhoCounterARM64
import ImportedProofs.Secp256k1Sign.WhoFlow

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


theorem SenderCopy.same (a : SenderCopy l s i j u) (b : SenderCopy l t k j v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) : PublicEq u v := by
  have dst : i.layout.outgoingId = k.layout.outgoingId := by
    unfold SendMessage.Layout.outgoingId SendMessage.Layout.atOffset
    rw [pub.context]
  have src : i.layout.sourceId = k.layout.sourceId := by
    unfold SendMessage.Layout.sourceId SendMessage.Layout.atOffset SendMessage.Layout.stateArea
    rw [pub.state]
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,src],
    by rw [a.len,b.len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩variable {pt : Vector UInt8 33} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
  {sig : ByteArray}

theorem HeaderActive.start_iv {pre : _root_.Arm64.Memory}
    (h : HeaderActive s i j v) (ip : v.pc = s.pc + 276)
    (selected : v.readReg64 .x0 = (chosenSlot i).base)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (offer : Offer i j pt keys sig pre) (run : Stored i keys pre v.mem)
    (first : v.mem.canWrite ((chosenSlot i).base + 104) 8 = true)
    (second : (withCounter i v.mem).canWrite (i.layout.header.base + 32) 8 = true)
    (l : LinkLayout)
    : SampleCall l s i j .iv 312 (invokeSite l .drawIV v) ∧
      ReadyIV i pt keys sig (invokeSite l .drawIV v).mem := by
  obtain ⟨call,keep⟩ := h.iv ip selected first second l
  exact ⟨call,offer.begin_iv valid input run (fun q _ => congrArg (fun m : Memory => m.read8 q) keep)⟩

theorem SampleCall.to_sender {sha copy calls tr}
    (h : SampleCall l s i j .iv 312 u) (run : SampleRun .iv l s i sha copy calls u v tr)
    : SenderCopy l s i j (invokeSite l .copyId v) ∧
      ∀ p, held i p → (invokeSite l .copyId v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨active,ip⟩ := h.after run.2.2.2
  exact active.copy_id ip l

theorem SampleCall.to_counter {sha copy calls tr xs}
    (h : SampleCall l s i j .iv 312 u) (start : ReadyIV i pt keys sig u.mem)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (sub : SendMessage.Within (Random.ARM64.callerStackRegion u) i.layout.stack)
    (run : SampleRun .iv l s i sha copy calls u v tr)
    (entry : Entry (invokeSite l .copyId v))
    (moved : Completed (invokeSite l .copyId v) t xs) :
    CounterCall l s i j (invokeSite l .storeCounter t) ∧
    ReadyCounter i pt keys sig (invokeSite l .storeCounter t).mem := by
  obtain ⟨copySite,pre⟩ := h.to_sender run
  obtain ⟨active,ip,data⟩ := copySite.leave entry moved
  obtain ⟨call,post⟩ := active.store_counter ip l
  exact ⟨call,start.sender valid input sub run.2.1 data (fun _ _ _ _ eq => eq) pre post⟩

theorem CounterCall.to_suffix {tr} (h : CounterCall l s i j u)
    (start : ReadyCounter i pt keys sig u.mem) (valid : i.layout.Valid i.send)
    (run : SendMessage.ARM64.PrefixEffect (target l s.pc .storeCounter) u v tr)
    (data : CounterBytes i v.mem) :
    SampleCall l s i j .suffix 360 (invokeSite l .drawTail v) ∧
    ReadySuffix i pt keys sig (invokeSite l .drawTail v).mem := by
  obtain ⟨active,ip,frame⟩ := h.leave run
  obtain ⟨call,keep⟩ := active.suffix ip l
  exact ⟨call,start.store valid data frame (fun q _ => congrArg (fun m : Memory => m.read8 q) keep)⟩

theorem SampleCall.to_attach {sha copy calls tr}
    (h : SampleCall l s i j .suffix 360 u) (start : ReadySuffix i pt keys sig u.mem)
    (valid : i.layout.Valid i.send) (sub : SendMessage.Within (Random.ARM64.callerStackRegion u) i.layout.stack)
    (run : SampleRun .suffix l s i sha copy calls u v tr) :
    Sending s i j v ∧ v.pc = s.pc + 360 ∧ ReadyAttach i pt keys sig v.mem := by
  obtain ⟨active,ip⟩ := h.after run.2.2.2
  exact ⟨active,ip,start.finish valid sub run.2.1⟩

end Discv5.OnWhoareyou.ARM64
