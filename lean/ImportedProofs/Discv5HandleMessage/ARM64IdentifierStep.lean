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
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {rest : List Item} {q : Word} {id : ByteArray}

structure IdentifierHost (l : Layout) (code : Word → Prop) (initial s : State)
    (q : Word) (id : ByteArray) : Prop where
  length : s.mem.canWrite (l.scratch.base+72#64) 8 = true
  blank : (s.mem.write64 (l.scratch.base+72#64) (BitVec.ofNat 64 id.size)).canWrite (l.scratch.base+64#64) 8 = true
  read : (blankState initial.pc l.scratch.base (BitVec.ofNat 64 id.size) s).mem.canRead (q+8#64) 8 = true
  mapping : CopyMapping (identifierCall initial.pc l s q id) code
  exec : ∀ t xs, Copy.ARM64.Completed (identifierCall initial.pc l s q id) t xs →
    ∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true

theorem Station.identifier (here : Station l code initial s) (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (pc : Cursor initial 53 s)
    (held : Tagged l tag s)
    (input : Identifier l s.mem q body id) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l s.mem rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.readReg64 (.gpr 23) = q) (len : s.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)
    (host : IdentifierHost l code initial s q id) :
    ∃ t xs, Replay initial.pc (continuation initial) s (toIdentifier initial l) (identifierCall initial.pc l s q id) ∧
      Transferred l code (l.scratch.base+64) (OnPong.addr l s.mem q) id.size (identifierCall initial.pc l s q id) t xs ∧
      Stored l t.mem body id rest ∧
      Station l code initial t ∧ Cursor initial 62 t ∧
      Tagged l tag t := by
  have space := here.identifierSpace o host.mapping
  obtain ⟨trace,t,xs,run,_,schedule,path,dataOut,kept,loc,live,label,sp⟩ :=
    write_id o.valid held input small parsed data root field ptr len o.entry pc
      host.length host.blank (o.codeFree (id_count o.valid)) (o.codeFree (id_base o.valid)) host.read space
  have frame := id_framed (base := initial.pc) o.valid o.free
    input size.2 small kept sp path
  have post := here.next frame
  have atRow := field.trans (data.first o.valid root).2.1
  rw [atRow] at schedule
  rw [schedule] at run
  exact ⟨t,xs,run,path,dataOut,post,post.cursor o loc live (host.exec _ _ path.2.1),label⟩

end Discv5.HandleMessage.ARM64
