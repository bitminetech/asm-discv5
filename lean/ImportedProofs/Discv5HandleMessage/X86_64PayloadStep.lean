import ImportedProofs.Discv5HandleMessage.X86_64CopyPorts

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open OnPong.X86_64 (CopyMapping)
open PacketEncode (SameBytes)

structure PayloadHost (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop) (initial s : Cpu)
    (body : ByteArray) (offset : Nat) (tag : UInt8) : Prop where
  mapping : CopyMapping (copyGrants auth) (payloadCall initial.rip l s body offset tag) code

theorem Station.payload (here : Station l code initial s) (o : Origin auth l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (pc : Cursor initial 7 s)
    (arg : s.regs.rdi = l.scratch.base)
    (input : Incoming l (byteView s.mem) plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (host : PayloadHost auth l code initial s body offset tag) :
    ∃ t xs, Replay initial.rip (continuation initial) s (toBody initial l offset) (payloadCall initial.rip l s body offset tag) ∧
      Transferred (copyGrants auth) l code ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall initial.rip l s body offset tag) t xs ∧
      SameBytes (copied l (byteView s.mem) body) (byteView t.mem) l.scratch ∧
      Station l code initial t ∧ Cursor initial 23 t ∧
      Tagged l tag t ∧ t.regs.r12 = (encodedArea l).base := by
  have space := here.payloadSpace o arg host.mapping
  obtain ⟨_,_,sep,outside,_⟩ := here.slot o
  have eq := begin_stack initial.rip body.size offset tag s
  rw [← eq] at sep outside
  obtain ⟨trace,t,xs,run,_,schedule,path,dataOut,kept,loc,live,label,ptr,sp⟩ :=
    start_body o.valid o.entry pc arg input o.exitPC size split
      (o.codeFree (encoded_base o.valid)) (o.codeFree (encoded_slot o.valid (k := 8) (by decide)))
      (o.codeFree (encoded_slot o.valid (k := 16) (by decide))) o.copyPC sep outside space
  have frame := body_framed (base := initial.rip) o.valid o.free (here.link o)
    input split size.1 kept sp path
  have post := here.next frame
  rw [here.stack] at schedule
  rw [schedule] at run
  exact ⟨t,xs,run,path,dataOut,post,post.cursor o loc live,label,ptr⟩

end Discv5.HandleMessage.X86_64
