import ImportedProofs.Discv5OnPing.RISCV64EncodeSafe

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {y : Machine} {g : Probe}

def ItemSafe (l : Layout) (code : Address → Prop) (ev : ItemUInt.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧ Covers (privateByte l) ev.read

theorem safe_item (h : Interface base r d c initial) (path : ProbedPath p base l d initial g s t y) :
    ∀ ev ∈ g.item, ItemUInt.RISCV64.Granted (ReqidOut.RISCV64.layout p) (childPC base .uint) (uintCall s base (d.field l) l.scratch.base) ev ∧ ItemSafe l code ev := by
  have o := h.front.origin
  have v := o.space.inner.valid
  obtain ⟨_,_,args,entry⟩ := h.front.next path.field
  have mapping := h.front.item _ _ path.field
  intro ev listed
  have ok := (links.uint.memorySafety (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (childPC base .uint) t g.item entry path.item).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ ((ok.2.1 f hf).1 n hn)
  intro q n eq j hj
  have descr (present : ItemUInt.RISCV64.item (uintCall s base (d.field l) l.scratch.base) ≠ 0#64)
      (idx : Nat) (small : idx < 24) :
      privateByte l (ItemUInt.RISCV64.item (uintCall s base (d.field l) l.scratch.base)+BitVec.ofNat 64 idx) := by
    rw [args.field] at present ⊢
    have sub := args.incoming.toDecoded.field_in v present
    exact private_scratch (sub.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 _ small))
  cases (ok.2.2 q n eq).1 with
  | kind live => exact descr live j (by omega)
  | length live _ =>
    change privateByte l (_ + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact descr live _ (by omega)
  | offset parsed =>
    change privateByte l (_ + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact descr parsed.1 _ (by omega)
  | payload parsed idx within =>
    rw [ItemUInt.RISCV64.parsedBytes,args.field,args.kind,args.size] at parsed
    rw [args.size] at within
    have sub := args.incoming.bytes_in v parsed.1 parsed.2.1 parsed.2.2 (by omega)
    rw [show j = 0 by omega,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,ItemUInt.RISCV64.payloadAddress,args.work,args.offset]
    exact private_scratch (sub.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ sub.1 _ within))

end Discv5.OnPing.RISCV64
