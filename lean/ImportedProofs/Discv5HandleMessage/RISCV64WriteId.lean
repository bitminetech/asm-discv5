import ImportedProofs.Discv5HandleMessage.RISCV64ReadRoot

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode (SameBytes)
open Rlp.Reference (Record itemAt)
open EthLib.Serialization.Rlp (Item)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}
  {id : ByteArray} {rest : List Item} {rs : Array Record} {q : Word}

theorem write_id (v : l.Valid d) (held : Tagged l tag s)
    (h : Identifier l (ramView p s) q body id) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l (ramView p s) rs body)
    (root : itemAt rs body 0 = .list (.bytes id :: rest))
    (field : q = firstField l (.bytes id :: rest))
    (ptr : s.regs.get? .x21 = some (q)) (len : s.regs.get? .x18 = some (BitVec.ofNat 64 id.size))
    (region : RegionReady p s base stop) (cur : s.regs.get? .PC = some (sitePC base 65))
    (length : CanStore p s base 65 (l.scratch.base+72#64))
    (after : RegionReady p (setLengthState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base stop)
    (blank : CanStore p (setLengthState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base 66 (l.scratch.base+64#64))
    (unique : Reply.RISCV64.Unique p l code)
    (high : OnPong.RISCV64.Contiguous p (l.scratch.base+72#64))
    (low : OnPong.RISCV64.Contiguous p (l.scratch.base+64#64))
    (staged : RegionReady p (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s) base stop)
    (read : ∀ t, Kept (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s) t → t.mem = (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s).mem → WordRead p t (q+8#64))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (env : CopySpace p base l code (moveCall base 75 (addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start (ramView p s) q) (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s)))) :
    let b := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
    let u := addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start (ramView p s) q) b
    ∃ trace t xs, BodyReplay base stop s trace (moveCall base 75 u) ∧ trace.length ≤ 10 ∧
      trace = blankTrace base l.scratch.base ++
        (addressTrace base q ++ [mark base 74]) ∧
      Transferred p base l code (l.scratch.base+64) (OnPong.addr l (ramView p s) q) id.size (moveCall base 75 u) t xs ∧
      Stored l (ramView p t) body id rest ∧
      Retained l (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 75) ∧
      Tagged l tag t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let b := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
  obtain ⟨run,atAddress,same,keep,off,ready,ptr',len',sp⟩ :=
    clear_slot v held data root field ptr len region cur length after blank unique high low
  obtain ⟨trace,t,xs,call,bound,exactTrace,path,stored,retain,loc,tagged,back⟩ :=
    copy_id (s := b) v h small parsed data root ready ptr' len' same off
      staged atAddress read aligned env
  refine ⟨_,t,xs,run.append call,?_,?_,path,stored,keep.trans retain,loc,tagged,back.trans sp⟩
  · rw [List.length_append]
    change 2 + trace.length ≤ 10
    omega
  · rw [exactTrace]

end Discv5.HandleMessage.RISCV64
