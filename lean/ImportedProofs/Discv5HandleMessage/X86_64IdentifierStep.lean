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
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {rest : List Item} {q : Word} {id : ByteArray}

structure IdentifierHost (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop) (initial s : Cpu)
    (q : Word) (id : ByteArray) : Prop where
  mapping : CopyMapping (copyGrants auth) (identifierCall initial.rip l s q id) code

theorem Station.identifier (here : Station l code initial s) (o : Origin auth l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (pc : Cursor initial 44 s)
    (held : Tagged l tag s)
    (input : Identifier l (byteView s.mem) q body id) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l (byteView s.mem) rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.regs.r14 = q) (len : s.regs.rbp = BitVec.ofNat 64 id.size)
    (host : IdentifierHost auth l code initial s q id) :
    ∃ t xs, Replay initial.rip (continuation initial) s (toIdentifier initial l) (identifierCall initial.rip l s q id) ∧
      Transferred (copyGrants auth) l code (l.scratch.base+64) (OnPong.addr l (byteView s.mem) q) id.size (identifierCall initial.rip l s q id) t xs ∧
      Stored l (byteView t.mem) body id rest ∧
      Station l code initial t ∧ Cursor initial 51 t ∧
      Tagged l tag t := by
  have space := here.identifierSpace o host.mapping
  obtain ⟨_,_,sep,outside,_⟩ := here.slot o
  obtain ⟨trace,t,xs,run,_,schedule,path,dataOut,kept,loc,live,label,sp⟩ :=
    write_id o.valid held input small parsed data root field ptr len o.entry pc
      (o.codeFree (id_count o.valid)) (o.codeFree (id_base o.valid)) o.copyPC sep outside space
  have frame := id_framed (base := initial.rip) o.valid o.free (here.link o)
    input size.2 small kept sp path
  have post := here.next frame
  have atRow := field.trans (data.first o.valid root).2.1
  rw [atRow] at schedule
  rw [here.stack] at schedule
  rw [schedule] at run
  exact ⟨t,xs,run,path,dataOut,post,post.cursor o loc live,label⟩

end Discv5.HandleMessage.X86_64
