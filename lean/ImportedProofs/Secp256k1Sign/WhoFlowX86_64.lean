import ImportedProofs.Secp256k1Sign.WhoCounterX86_64
import ImportedProofs.Secp256k1Sign.WhoFlow

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


theorem SenderCopy.same (a : SenderCopy l s i j u) (b : SenderCopy l t k j v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) : PublicEq u v := by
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
    (h : HeaderActive s i j v) (ip : v.rip = s.rip + 282)
    (selected : v.regs.rax = (chosenSlot i).base)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (offer : Offer i j pt keys sig pre) (run : Stored i keys pre (byteView v.mem))
    (ok : canonical (target l s.rip .drawIV) = true) (apart : PushClear s i)
    : SampleCall l s i j .iv 319 (invokeSite l .drawIV v) ∧
      ReadyIV i pt keys sig (byteView (invokeSite l .drawIV v).mem) := by
  obtain ⟨call,keep⟩ := h.iv ip selected ok apart
  exact ⟨call,offer.begin_iv valid input run keep⟩

theorem SampleCall.to_sender {sha d auth tr}
    (h : SampleCall l s i j .iv 319 u) (run : SampleRun .iv l s i sha d auth u v tr)
    (ok : canonical (target l s.rip .copyId) = true) (apart : PushClear s i)
    : SenderCopy l s i j (invokeSite l .copyId v) ∧
      ∀ p, held i p → (byteView (invokeSite l .copyId v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨active,ip⟩ := h.after run.2.2.2
  exact active.copy_id ip ok apart

theorem SampleCall.to_counter {sha d auth g tr xs}
    (h : SampleCall l s i j .iv 319 u) (start : ReadyIV i pt keys sig (byteView u.mem))
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (sub : SendMessage.Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (run : SampleRun .iv l s i sha d auth u v tr)
    (sender : canonical (target l s.rip .copyId) = true)
    (ok : canonical (target l s.rip .storeCounter) = true) (apart : PushClear s i)
    (entry : Entry g (invokeSite l .copyId v))
    (moved : Completed (invokeSite l .copyId v) t xs) :
    CounterCall l s i j (invokeSite l .storeCounter t) ∧
    ReadyCounter i pt keys sig (byteView (invokeSite l .storeCounter t).mem) := by
  obtain ⟨copySite,pre⟩ := h.to_sender run sender apart
  obtain ⟨active,ip,data⟩ := copySite.leave entry moved
  obtain ⟨call,post⟩ := active.store_counter ip ok apart
  exact ⟨call,start.sender valid input sub run.2.1 data (fun _ _ _ _ eq => eq) pre post⟩

theorem CounterCall.to_suffix {tr} (h : CounterCall l s i j u)
    (start : ReadyCounter i pt keys sig (byteView u.mem)) (valid : i.layout.Valid i.send)
    (run : SendMessage.X86_64.PrefixEffect (target l s.rip .storeCounter) u v tr)
    (ok : canonical (target l s.rip .drawTail) = true) (apart : PushClear s i)
    (data : CounterBytes i (byteView v.mem)) :
    SampleCall l s i j .suffix 376 (invokeSite l .drawTail v) ∧
    ReadySuffix i pt keys sig (byteView (invokeSite l .drawTail v).mem) := by
  obtain ⟨active,ip,frame⟩ := h.leave run
  obtain ⟨call,keep⟩ := active.suffix ip ok apart
  exact ⟨call,start.store valid data frame keep⟩

theorem SampleCall.to_attach {sha d auth tr}
    (h : SampleCall l s i j .suffix 376 u) (start : ReadySuffix i pt keys sig (byteView u.mem))
    (valid : i.layout.Valid i.send) (sub : SendMessage.Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (run : SampleRun .suffix l s i sha d auth u v tr) :
    Sending s i j v ∧ v.rip = s.rip + 376 ∧ ReadyAttach i pt keys sig (byteView v.mem) := by
  obtain ⟨active,ip⟩ := h.after run.2.2.2
  exact ⟨active,ip,start.finish valid sub run.2.1⟩

end Discv5.OnWhoareyou.X86_64
