import ImportedProofs.Discv5OnPing.ARM64EncodeSafe

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {y : State} {g : Probe}

def ItemSafe (l : Layout) (code : Address → Prop) (ev : ItemUInt.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧ Covers (privateByte l) ev.read

theorem safe_item (h : Interface r d c initial) (path : ProbedPath l d initial g s t y) :
    ∀ ev ∈ g.item, ItemUInt.ARM64.Granted (uintCall initial.pc s) ev ∧ ItemSafe l code ev := by
  have o := h.front.origin
  have v := o.space.inner.valid
  obtain ⟨_,_,args,entry⟩ := h.front.next path.field
  have mapping := h.front.item _ _ path.field
  intro ev listed
  have ok := (links.uint.memorySafety (uintCall initial.pc s) t g.item entry path.item).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.1 n hn)
  intro q n eq j hj
  rcases (ok.2.2 q n eq).2 j hj with ⟨present,hit⟩|⟨parsed,hit⟩
  · rw [args.field] at present
    rw [ItemUInt.ARM64.itemRegion,args.field] at hit
    exact private_scratch ((args.incoming.toDecoded.field_in v present).2 _ hit)
  · rw [ItemUInt.ARM64.parsedBytes,args.field,args.kind,args.size] at parsed
    rw [ItemUInt.ARM64.dataRegion,ItemUInt.ARM64.payloadAddress,args.work,args.offset,args.size] at hit
    have lo := hit.1
    have hi := hit.2
    have pos : 0 < (Table.size (uintCall initial.pc s).mem l d).toNat := by
      simp only at lo hi
      omega
    exact private_scratch ((args.incoming.bytes_in v parsed.1 parsed.2.1 parsed.2.2 pos).2 _ hit)

end Discv5.OnPing.ARM64
