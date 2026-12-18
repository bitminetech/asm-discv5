import ImportedProofs.Discv5HandleMessage.RISCV64Field

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

variable {rs : Array Rlp.Reference.Record} {xs : List EthLib.Serialization.Rlp.Item}
  {d : SendMessage.Input}

def lookupState (base : Address) (l : Layout) (s : Machine) :=
  let t := fieldArgsState base l.scratch.base s
  called t (childPC base .msg_field) (sitePC base 57)

def lookupTrace (base : Address) :=
  fieldArgsTrace base ++ [mark base 56]

theorem lookup_run (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s (lookupTrace base) (lookupState base l s) := by
  obtain ⟨a,k⟩ := fieldArgs_run region pc work
  let t := fieldArgsState base l.scratch.base s
  have regT : RegionReady p t base stop := fun z kz e => region z (k.trans kz) e
  exact a.append (msg_field_jump regT (read_put _ _ _) aligned)

theorem lookup_args {sp : Address} (base : Address)
    (stack : s.regs.get? .x2 = some sp) (aligned : sp.toNat % 16 = 0)
    (h : Table l (ramView p s) rs body) (root : Rlp.Reference.itemAt rs body 0 = .list xs) :
    FieldArgs p l (table xs) 0 (lookupState base l s) := by
  let t := lookupState base l s
  have stk : t.regs.get? .x2 = some sp := by
    simp (disch := decide) only [t,lookupState,called,read_put_other,fieldArgsState,advance_other,stack]
  have work : t.regs.get? .x10 = some l.scratch.base := by
    simp (disch := decide) only [t,lookupState,called,read_put_other,fieldArgsState,advance_other,advance_here]
  have ix : t.regs.get? .x11 = some 0 := by
    simp (disch := decide) only [t,lookupState,called,read_put_other,fieldArgsState,advance_here]
  have pc : t.regs.get? .PC = some (childPC base .msg_field) := read_put _ _ _
  have ret : t.regs.get? .x1 = some (sitePC base 57) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  change FieldArgs p l (table xs) 0 t
  refine ⟨⟨sp,stk,aligned⟩,?_,?_,h.pong root,?_,?_,?_,?_⟩
  all_goals simp only [Model.MsgField.RISCV64.scratch,Model.MsgField.RISCV64.argument,
    Model.MsgField.RISCV64.pc,Model.MsgField.RISCV64.link,pc,work,ix,ret,Option.getD_some]

end Discv5.HandleMessage.RISCV64
