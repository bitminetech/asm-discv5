import ImportedProofs.Discv5HandleMessage.RISCV64Carried

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 530000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {rs : Array Record} {fields : List Item} {d : SendMessage.Input} {outcome : Decision}
  {code : Address → Prop}

theorem read_field (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 54))
    (v : l.Valid d)
    (h : Table l (ramView p s) rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l (ramView p s) body tag fields outcome)
    {sp : Address} (stack : s.regs.get? .x2 = some sp) (aligned : sp.toNat % 16 = 0)
    (held : Tagged l tag s)
    (dest : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1)
    (mapping : OnPong.RISCV64.FieldMapping p (lookupState base l s) (table fields) code)
    (post : ∀ t, OnPong.RISCV64.Returned (lookupState base l s) t → t.mem = (lookupState base l s).mem →
      RegionReady p t base stop ∧
       (firstField l fields ≠ 0#64 → ∀ z, Kept t z → z.mem = t.mem →
         WordRead p z (firstField l fields) ∧ WordRead p z (firstField l fields+16#64))) :
    BodyReplay base stop s (lookupTrace base) (lookupState base l s) ∧
    Discv5.Requirements.MsgField.RISCV64.Entry (view p (lookupState base l s)) (lookupState base l s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.RISCV64.Completed (lookupState base l s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.RISCV64.bound ∧
      OnPong.RISCV64.Returned (lookupState base l s) t ∧
      t.regs.get? .PC = some (sitePC base 57) ∧
      t.regs.get? .x10 = some (firstField l fields) ∧
      ∃ u xs, BodyReplay base stop t xs u ∧ xs.length ≤ 8 ∧
        u.mem = (lookupState base l s).mem ∧
        Retained l (ramView p s) (ramView p u) ∧ Carried s u ∧ Tagged l tag u ∧
        Table l (ramView p u) rs body ∧
        ((u.regs.get? .PC = some (sitePC base 95) ∧
        ((outcome = .missing ∧ xs = missingIdTrace base) ∨
         (outcome = .nested ∧ xs = kindTrace base (firstField l fields)) ∨
         (outcome = .oversized ∧ xs = fieldTrace base (firstField l fields)))) ∨
       (u.regs.get? .PC = some (sitePC base 65) ∧ xs = fieldTrace base (firstField l fields) ∧
        ∃ id rest, fields = .bytes id :: rest ∧ outcome = .identified id rest (handler tag) ∧
          Identifier l (ramView p u) (firstField l fields) body id ∧ id.size ≤ 8 ∧
          u.regs.get? .x21 = some (firstField l fields) ∧
          u.regs.get? .x18 = some (BitVec.ofNat 64 id.size))) := by
  obtain ⟨call,pre,t,events,run,bound,ret,pc,value,mem,data,choice⟩ :=
    lookup_post region cur v h root path stack aligned held.work dest mapping
  have first := lookup_carried ret
  obtain ⟨reg,rd⟩ := post t ret mem
  obtain ⟨u,xs,steps,ticks,_,same,branch,decision⟩ :=
    decide_field reg pc value choice (fun hit z k e => (rd hit z k e).1)
      (fun hit z k e => (rd hit z k e).2)
  have frame := first.trans (field_carried branch)
  have tableAt : Table l (ramView p u) rs body := by
    simp only [ramView,view,same]
    exact data
  have stable : Retained l (ramView p s) (ramView p u) := by
    have e : u.mem = s.mem := same.trans mem
    simp only [ramView,view,e]
    exact retained_of_bytes v (fun _ _ => rfl)
  exact ⟨call,pre,t,events,run,bound,ret,pc,value,u,xs,steps,ticks,same.trans mem,stable,
    frame,frame.tagged held,tableAt,decision⟩

end Discv5.HandleMessage.RISCV64
