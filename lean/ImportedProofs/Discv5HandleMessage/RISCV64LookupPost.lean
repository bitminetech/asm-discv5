import ImportedProofs.Discv5HandleMessage.Recheck
import ImportedProofs.Discv5OnPong.RISCV64Leaf
import ImportedProofs.Discv5HandleMessage.RISCV64DecideField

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

theorem lookup_post (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 54))
    (v : l.Valid d)
    (h : Table l (ramView p s) rs body) (root : itemAt rs body 0 = .list fields)
    (path : FieldPath l (ramView p s) body tag fields outcome)
    {sp : Address} (stack : s.regs.get? .x2 = some sp) (aligned : sp.toNat % 16 = 0)
    (work : s.regs.get? .x26 = some l.scratch.base)
    (dest : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1)
    (mapping : OnPong.RISCV64.FieldMapping p (lookupState base l s) (table fields) code) :
    BodyReplay base stop s (lookupTrace base) (lookupState base l s) ∧
    Discv5.Requirements.MsgField.RISCV64.Entry (view p (lookupState base l s)) (lookupState base l s) (OnPong.shape (table fields)) ∧
    ∃ t trace, Discv5.Requirements.MsgField.RISCV64.Completed (lookupState base l s) t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.RISCV64.bound ∧
      OnPong.RISCV64.Returned (lookupState base l s) t ∧
      t.regs.get? .PC = some (sitePC base 57) ∧
      t.regs.get? .x10 = some (firstField l fields) ∧
      t.mem = (lookupState base l s).mem ∧
      Table l (ramView p t) rs body ∧ FieldPath l (ramView p t) body tag fields outcome := by
  have called := lookup_run region cur work dest
  have args := lookup_args base stack aligned h root
  have pre := args.enter v mapping
  obtain ⟨t,trace,run,limit,result⟩ := args.progress v mapping
  obtain ⟨ret,frame⟩ := OnPong.RISCV64.field_abi links.field pre run
  have data : Table l (ramView p t) rs body := by
    have eq : ramView p t = ramView p s := by
      simp only [ramView,view,frame]
      rfl
    rw [eq]; exact h
  refine ⟨called,pre,t,trace,run,limit,ret,?_,result,frame,data,path.at_return v data root⟩
  rw [ret.pc]
  have lr : (lookupState base l s).regs.get? .x1 = some (sitePC base 57) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  rw [link,lr]; rfl

end Discv5.HandleMessage.RISCV64
