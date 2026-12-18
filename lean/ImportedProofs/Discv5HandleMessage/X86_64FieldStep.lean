import ImportedProofs.Discv5HandleMessage.X86_64IdentifierStep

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

open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {fields : List Item} {outcome : Decision}

structure LookupHost (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop) (initial s : Cpu)
    (fields : List Item) : Prop where
  mapping : OnPong.X86_64.FieldMapping auth (lookupState initial.rip s) (table fields) code

theorem Station.field (here : Station l code initial s) (o : Origin auth l code d initial plaintext offset)
    (pc : Cursor initial 33 s) (held : Tagged l tag s)
    (h : Table l (byteView s.mem) rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l (byteView s.mem) body tag fields outcome)
    (host : LookupHost auth l code initial s fields) :
    Replay initial.rip (continuation initial) s (lookupTrace initial.rip (Discv5.HandleMessage.X86_64.stack initial).base) (lookupState initial.rip s) ∧
    Discv5.Requirements.MsgField.X86_64.Entry (OnPong.X86_64.fieldAuthority auth) (lookupState initial.rip s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.X86_64.Completed (lookupState initial.rip s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.X86_64.bound ∧
      OnPong.X86_64.Returned (lookupState initial.rip s) t ∧
      t.rip = sitePC initial.rip 36 ∧
      t.regs.rax = (firstField l fields) ∧
      ∃ u, Replay initial.rip (continuation initial) t (afterField initial l outcome) u ∧
        Station l code initial u ∧ Tagged l tag u ∧ Table l (byteView u.mem) rs body ∧
        ((Cursor initial 71 u ∧
           (outcome = .missing ∨ outcome = .nested ∨ outcome = .oversized)) ∨
         (Cursor initial 44 u ∧
          ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l (byteView u.mem) (firstField l fields) body id ∧ id.size ≤ 8 ∧
          u.regs.r14 = (firstField l fields) ∧
          u.regs.rbp = BitVec.ofNat 64 id.size)) := by
  obtain ⟨align,valid,sep,outside,free⟩ := here.slot o
  have image : ImageLoaded initial.rip (lookupState initial.rip s).mem :=
    link_image (s := s) o.entry pc.image (sitePC initial.rip 36) free
  obtain ⟨setup,entry,t,trace,child,bound,ret,back,value,u,xs,check,_,same,keep,regs,label,data,branch⟩ :=
    read_field o.entry pc o.valid h root path align (here.direction o)
      valid sep held o.fieldPC host.mapping outside image o.exitPC
  have frame := field_framed (base := initial.rip) (code := code) (here.link o) same keep regs
  rw [here.stack] at setup
  have addr (nonempty : fields ≠ []) : firstField l fields = row l 1 := by
    cases fields with
    | nil => contradiction
    | cons f fs => exact (h.first o.valid root).2.1
  have middle : Replay initial.rip (continuation initial) t (afterField initial l outcome) u := by
    have eq : xs = afterField initial l outcome := by
      rcases branch with ⟨_,⟨e,r⟩ | ⟨e,r⟩ | ⟨e,r⟩⟩ | ⟨_,r,id,rest,shape,e,_⟩
      · rw [e,r]; rfl
      · rw [e,r,addr (by intro h; subst fields; cases path; contradiction)]
        rfl
      · rw [e,r,addr (by intro h; subst fields; cases path; contradiction)]
        rfl
      · rw [e,r,addr (by rw [shape]; simp)]
        rfl
    rw [← eq]
    exact check
  refine ⟨setup,entry,t,trace,child,bound,ret,back,value,u,middle,here.next frame,label,data,?_⟩
  rcases branch with ⟨done,⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩⟩ | ⟨ok,_,more⟩
  · exact .inl ⟨done,.inl e⟩
  · exact .inl ⟨done,.inr (.inl e)⟩
  · exact .inl ⟨done,.inr (.inr e)⟩
  · exact .inr ⟨ok,more⟩

end Discv5.HandleMessage.X86_64
