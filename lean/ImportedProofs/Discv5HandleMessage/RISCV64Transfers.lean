import ImportedProofs.Discv5HandleMessage.RISCV64DecodeCall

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

open OnPong.RISCV64 (CopyArgs CopyMapping Returned copyPlacement)
open RequestDispatch (Copied)
variable {u t : Machine} {dst src : Word} {n : Nat} {code : Address → Prop}
  {k : SiteIndex}


open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {q : Word} {id : ByteArray}

structure CopySpace (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (u : Machine) : Prop where
  free : ∀ a, code a → ¬l.scratch.Contains a
  sp : ∃ v, u.regs.get? .x2 = some v ∧ v.toNat % 16 = 0
  map : CopyMapping p (childPC base .copy) u code
  distinct : Reply.RISCV64.Unique p l code

def Transferred (p : Placement) (base : Address) (l : Layout) (code : Address → Prop) (dst src : Word)
    (n : Nat) (u t : Machine) (xs : List Copy.RISCV64.Access) :=
  Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u ∧
    Copy.RISCV64.Call (childPC base .copy) u t xs ∧ xs.length ≤ 7 * n + 4 ∧
      Returned u t ∧ Copied l code dst src n (ramView p u) (ramView p t) ∧
      (∀ event ∈ xs, ∀ g ∈ event.granules,
        Span (Copy.RISCV64.codeRegion (childPC base .copy)) g.1 g.2 ∧
        ∀ j, j < g.2 → (copyPlacement p).executable (g.1 + BitVec.ofNat 64 j)) ∧
      (∀ addr ∈ xs.filterMap Copy.RISCV64.Access.read,
        (Copy.RISCV64.input u).Contains addr ∧ (copyPlacement p).readable addr) ∧
      (∀ addr ∈ xs.filterMap Copy.RISCV64.Access.write,
        (Copy.RISCV64.output u).Contains addr ∧ (copyPlacement p).writable addr) ∧
      RAMFrame (copyPlacement p).ordinary u t

theorem transferred (args : CopyArgs dst src n (moveCall base k s))
    (ranges : Ranges l dst src n)
    (env : CopySpace p base l code (moveCall base k s)) :
    ∃ t xs, Transferred p base l code dst src n (moveCall base k s) t xs := by
  have back : (moveCall base k s).regs.get? .x1 = some (sitePC base k) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have lr : (moveCall base k s).regs.get? .x1 = some (Copy.RISCV64.link (moveCall base k s)) := by
    rw [Copy.RISCV64.link,back]; rfl
  obtain ⟨entry,t,xs,path⟩ := move_progress args ranges env.free
    (read_put _ _ _) lr env.sp env.map env.distinct
  exact ⟨t,xs,entry,path⟩

theorem transfer_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (args : CopyArgs ((encodedArea l).base+24) (inputStart l offset+1) body.size (moveCall base 37 s))
    (prior : SameBytes (stage l m body.size) (ramView p (moveCall base 37 s)) l.scratch)
    (env : CopySpace p base l code (moveCall base 37 s)) :
    ∃ t xs, Transferred p base l code ((encodedArea l).base+24) (inputStart l offset+1)
        body.size (moveCall base 37 s) t xs ∧
      SameBytes (copied l m body) (ramView p t) l.scratch ∧
      Retained l (ramView p (moveCall base 37 s)) (ramView p t) := by
  obtain ⟨t,xs,path⟩ := transferred args (body_ranges v h split size.1) env
  have bytes := path.2.2.2.2.1
  exact ⟨t,xs,path,body_agrees v h split size.1 prior bytes,body_retains v size bytes⟩

theorem transfer_id {rs : Array Rlp.Reference.Record} {rest : List EthLib.Serialization.Rlp.Item}
    (v : l.Valid d) (h : Identifier l m q body id) (bound : body.size ≤ 1279) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : Rlp.Reference.itemAt rs body 0 = .list (.bytes id :: rest))
    (args : CopyArgs (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 75 s))
    (prior : SameBytes (clear l m id.size) (ramView p (moveCall base 75 s)) l.scratch)
    (env : CopySpace p base l code (moveCall base 75 s)) :
    ∃ t xs, Transferred p base l code (l.scratch.base+64) (OnPong.addr l m q)
        id.size (moveCall base 75 s) t xs ∧
      Stored l (ramView p t) body id rest ∧
      Retained l (ramView p (moveCall base 75 s)) (ramView p t) := by
  obtain ⟨t,xs,path⟩ := transferred args (id_ranges v h bound small) env
  have bytes := path.2.2.2.2.1
  have liveID := id_agrees v h bound small prior bytes
  exact ⟨t,xs,path,stored v small parsed data root liveID,id_retains v small bytes⟩

end Discv5.HandleMessage.RISCV64
