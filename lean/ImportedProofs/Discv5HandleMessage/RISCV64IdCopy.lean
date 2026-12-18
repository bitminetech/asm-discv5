import ImportedProofs.Discv5HandleMessage.RISCV64ClearSlot

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 430000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

private theorem id_keeps (base n off : Address) (held : Tagged l tag s) :
    let t := addressState base l.scratch.base n off s
    Tagged l tag t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;>
    simp (disch := decide) only [addressState,idDestState,idOffsetState,copyIdArgsState,
      advance_other,held.work,held.label]

private theorem finish_id (v : l.Valid d) (h : Identifier l m q body id)
    (small : id.size ≤ 8) (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (held : Tagged l tag s)
    (inputs : OnPong.RISCV64.CopyArgs (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 75 s))
    (same : SameBytes (clear l m id.size) (ramView p s) l.scratch)
    (env : CopySpace p base l code (moveCall base 75 s)) :
    ∃ t xs, Transferred p base l code (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 75 s) t xs ∧
      Stored l (ramView p t) body id rest ∧
      Retained l (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 75) ∧
      Tagged l tag t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨t,xs,path,after,retain⟩ :=
    transfer_id v h data.small small parsed data root inputs same env
  have ret := path.2.2.2.1
  obtain ⟨loc,sp,saved⟩ := move_back ret
  have work : t.regs.get? .x26 = s.regs.get? .x26 := saved 11 (by decide) (by decide)
  have label : t.regs.get? .x20 = s.regs.get? .x20 := saved 5 (by decide) (by decide)
  exact ⟨t,xs,path,after,retain,loc,⟨work.trans held.work,label.trans held.label⟩,sp⟩

theorem copy_id (v : l.Valid d) (h : Identifier l m q body id)
    (small : id.size ≤ 8) (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (held : Tagged l tag s) (ptr : s.regs.get? .x21 = some (q)) (len : s.regs.get? .x18 = some (BitVec.ofNat 64 id.size))
    (same : SameBytes (clear l m id.size) (ramView p s) l.scratch)
    (off : (ramView p s).read64 (q+8#64) = OnPong.start m q)
    (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 67))
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (q+8#64))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (env : CopySpace p base l code (moveCall base 75 (addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start m q) s))) :
    let u := addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start m q) s
    ∃ trace t xs, BodyReplay base stop s trace (moveCall base 75 u) ∧ trace.length ≤ 8 ∧
      trace = addressTrace base q ++ [mark base 74] ∧
      Transferred p base l code (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 75 u) t xs ∧
      Stored l (ramView p t) body id rest ∧
      Retained l (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 75) ∧
      Tagged l tag t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let u := addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start m q) s
  obtain ⟨ready,sp⟩ := id_keeps base (BitVec.ofNat 64 id.size) (OnPong.start m q) held
  have frame : u.mem = s.mem :=
    (address_args base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start m q) s).2.2.2
  have prior : SameBytes (clear l m id.size) (ramView p u) l.scratch := by
    simp only [ramView,view,frame]
    exact same
  obtain ⟨run,k,pc⟩ := address_run region cur held.work len ptr read off
  have placed : RegionReady p u base stop := fun t e eq => region t (k.trans e) (eq.trans frame)
  have jump := copy_id_jump placed pc aligned
  have inputs := id_args base l s id.size small (OnPong.start m q)
  obtain ⟨t,xs,path,after,retain,loc,label,back⟩ := finish_id (s := u)
    v h small parsed data root ready inputs prior env
  refine ⟨_,t,xs,run.append jump,?_,rfl,path,after,retain,loc,label,back.trans sp⟩
  change 8 ≤ 8
  decide

end Discv5.HandleMessage.RISCV64
