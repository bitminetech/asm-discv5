import ImportedProofs.Discv5HandleMessage.ARM64CopyPorts

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open OnPong.ARM64 (CopyMapping)
open PacketEncode (SameBytes)

structure PayloadHost (l : Layout) (code : Word → Prop) (initial s : State)
    (body : ByteArray) (offset : Nat) (tag : UInt8) : Prop where
  canRead : s.mem.canRead (l.plaintext.base + 16#64) 8 = true
  read : s.mem.canRead (l.plaintext.base + 8#64) 8 = true
  byte : s.mem.canRead (inputStart l offset) 1 = true
  lengthWrite : (beginState initial.pc (body.size+1) offset tag s).mem.canWrite ((encodedArea l).base + 16#64) 8 = true
  sizeWrite : ((beginState initial.pc (body.size+1) offset tag s).mem.write64 ((encodedArea l).base + 16#64) (BitVec.ofNat 64 body.size)).canWrite (encodedArea l).base 8 = true
  offsetWrite : (((beginState initial.pc (body.size+1) offset tag s).mem.write64 ((encodedArea l).base + 16#64) (BitVec.ofNat 64 body.size)).write64 (encodedArea l).base 1304).canWrite ((encodedArea l).base + 8#64) 8 = true
  mapping : CopyMapping (payloadCall initial.pc l s body offset tag) code
  exec : ∀ t xs, Copy.ARM64.Completed (payloadCall initial.pc l s body offset tag) t xs →
    ∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true

theorem Station.payload (here : Station l code initial s) (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (pc : Cursor initial 7 s)
    (arg : s.readReg64 (.gpr 0) = l.scratch.base)
    (input : Incoming l s.mem plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (host : PayloadHost l code initial s body offset tag) :
    ∃ t xs, Replay initial.pc (continuation initial) s (toBody initial l offset) (payloadCall initial.pc l s body offset tag) ∧
      Transferred l code ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall initial.pc l s body offset tag) t xs ∧
      SameBytes (copied l s.mem body) t.mem l.scratch ∧
      Station l code initial t ∧ Cursor initial 28 t ∧
      Tagged l tag t ∧ t.readReg64 (.gpr 21) = (encodedArea l).base := by
  have space := here.payloadSpace o host.mapping
  obtain ⟨trace,t,xs,run,_,schedule,path,dataOut,kept,loc,live,label,ptr,sp⟩ :=
    start_body o.valid o.entry pc arg input host.canRead size split
      host.read host.byte host.lengthWrite host.sizeWrite host.offsetWrite
      (o.codeFree (encoded_base o.valid)) (o.codeFree (encoded_slot o.valid (k := 8) (by decide)))
      (o.codeFree (encoded_slot o.valid (k := 16) (by decide))) space
  have frame := body_framed (base := initial.pc) o.valid o.free
    input split size.1 kept sp path
  have post := here.next frame
  rw [schedule] at run
  exact ⟨t,xs,run,path,dataOut,post,post.cursor o loc live (host.exec _ _ path.2.1),label,ptr⟩

end Discv5.HandleMessage.ARM64
