import ImportedProofs.Discv5HandleMessage.ARM64IdentifierStep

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

open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {fields : List Item} {outcome : Decision}

structure LookupHost (l : Layout) (code : Word → Prop) (initial s : State)
    (fields : List Item) : Prop where
  mapping : OnPong.ARM64.FieldMapping (lookupState initial.pc s) (table fields) code
  read : firstField l fields ≠ 0#64 → s.mem.canRead (firstField l fields) 8 = true
  size : firstField l fields ≠ 0#64 → s.mem.canRead (firstField l fields + 16#64) 8 = true

theorem Station.field (here : Station l code initial s) (o : Origin l code d initial plaintext offset)
    (pc : Cursor initial 42 s) (held : Tagged l tag s)
    (h : Table l s.mem rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l s.mem body tag fields outcome)
    (host : LookupHost l code initial s fields) :
    Replay initial.pc (continuation initial) s (lookupTrace initial.pc) (lookupState initial.pc s) ∧
    Discv5.Requirements.MsgField.ARM64.Entry (lookupState initial.pc s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.ARM64.Completed (lookupState initial.pc s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.ARM64.bound ∧
      OnPong.ARM64.Returned (lookupState initial.pc s) t ∧
      t.pc = sitePC initial.pc 45 ∧
      t.readReg64 (.gpr 0) = (firstField l fields) ∧
      ∃ u, Replay initial.pc (continuation initial) t (afterField initial l outcome) u ∧
        Station l code initial u ∧ Tagged l tag u ∧ Table l u.mem rs body ∧
        ((Cursor initial 82 u ∧
           (outcome = .missing ∨ outcome = .nested ∨ outcome = .oversized)) ∨
         (Cursor initial 53 u ∧
          ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l u.mem (firstField l fields) body id ∧ id.size ≤ 8 ∧
          u.readReg64 (.gpr 23) = (firstField l fields) ∧
          u.readReg64 (.gpr 20) = BitVec.ofNat 64 id.size)) := by
  have align : s.sp.toNat % 16 = 0 := by rw [here.stack]; exact o.aligned
  obtain ⟨setup,entry,t,trace,child,bound,ret,back,value,u,xs,check,_,same,keep,regs,label,data,branch⟩ :=
    read_field o.entry pc o.valid h root path align held host.mapping host.read host.size
  have frame := field_framed (base := initial.pc) (code := code) same keep regs
  have addr (nonempty : fields ≠ []) : firstField l fields = row l 1 := by
    cases fields with
    | nil => contradiction
    | cons f fs => exact (h.first o.valid root).2.1
  have middle : Replay initial.pc (continuation initial) t (afterField initial l outcome) u := by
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

end Discv5.HandleMessage.ARM64
