import ImportedProofs.Discv5HandleMessage.RISCV64IdentifierStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {fields : List Item} {outcome : Decision}

structure LookupHost (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (initial s : Machine)
    (fields : List Item) : Prop where
  region : RegionReady p s base (link initial)
  dest : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1
  mapping : OnPong.RISCV64.FieldMapping p (lookupState base l s) (table fields) code
  post : ∀ t, OnPong.RISCV64.Returned (lookupState base l s) t → t.mem = (lookupState base l s).mem →
      RegionReady p t base (link initial) ∧
       (firstField l fields ≠ 0#64 → ∀ z, Kept t z → z.mem = t.mem →
         WordRead p z (firstField l fields) ∧ WordRead p z (firstField l fields+16#64))

theorem Station.field (here : Station p base l code initial s) (o : Origin p base l code d initial plaintext offset)
    (pc : s.regs.get? .PC = some (sitePC base 54)) (held : Tagged l tag s)
    (h : Table l (ramView p s) rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l (ramView p s) body tag fields outcome)
    (host : LookupHost p base l code initial s fields) :
    BodyReplay base (link initial) s (lookupTrace base) (lookupState base l s) ∧
    Discv5.Requirements.MsgField.RISCV64.Entry (view p (lookupState base l s)) (lookupState base l s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.RISCV64.Completed (lookupState base l s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.RISCV64.bound ∧
      OnPong.RISCV64.Returned (lookupState base l s) t ∧
      t.regs.get? .PC = some (sitePC base 57) ∧
      t.regs.get? .x10 = some (firstField l fields) ∧
      ∃ u, BodyReplay base (link initial) t (afterField base l outcome) u ∧
        Station p base l code initial u ∧ Tagged l tag u ∧ Table l (ramView p u) rs body ∧
        ((u.regs.get? .PC = some (sitePC base 95) ∧
           (outcome = .missing ∨ outcome = .nested ∨ outcome = .oversized)) ∨
         (u.regs.get? .PC = some (sitePC base 65) ∧
          ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l (ramView p u) (firstField l fields) body id ∧ id.size ≤ 8 ∧
          u.regs.get? .x21 = some (firstField l fields) ∧
          u.regs.get? .x18 = some (BitVec.ofNat 64 id.size))) := by
  obtain ⟨setup,entry,t,trace,child,bound,ret,back,value,u,xs,check,_,same,keep,regs,label,data,branch⟩ :=
    read_field host.region pc o.valid h root path here.stack o.aligned held host.dest host.mapping host.post
  have frame := field_framed (base := base) (code := code) same keep regs
  have addr (nonempty : fields ≠ []) : firstField l fields = row l 1 := by
    cases fields with
    | nil => contradiction
    | cons f fs => exact (h.first o.valid root).2.1
  have middle : BodyReplay base (link initial) t (afterField base l outcome) u := by
    have eq : xs = afterField base l outcome := by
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
  refine ⟨setup,entry,t,trace,child,bound,ret,back,value,u,middle,here.next frame (regs.regs here.resident),label,data,?_⟩
  rcases branch with ⟨done,⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩⟩ | ⟨ok,_,more⟩
  · exact .inl ⟨done,.inl e⟩
  · exact .inl ⟨done,.inr (.inl e)⟩
  · exact .inl ⟨done,.inr (.inr e)⟩
  · exact .inr ⟨ok,more⟩

end Discv5.HandleMessage.RISCV64
