import ImportedProofs.Discv5OnPing.X86_64EncodeSafe

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {y : Cpu} {g : Probe}

def ItemSafe (l : Layout) (code : Address → Prop) (ev : ItemUInt.X86_64.Access) :=
  (∀ n < ev.width, code (ev.ip + BitVec.ofNat 64 n)) ∧ Covers (privateByte l) ev.read

theorem safe_item (h : Interface auth r d c initial) (path : ProbedPath l d initial g s t y) :
    ∀ ev ∈ g.item, ItemUInt.X86_64.Granted (itemAuthority auth) (uintCall initial.rip s) ev ∧ ItemSafe l code ev := by
  have o := h.front.origin
  have v := o.space.inner.valid
  obtain ⟨_,_,args,entry⟩ := h.front.next path.field
  have mapping := h.front.item _ _ path.field
  intro ev listed
  have ok := (links.uint.memorySafety (itemAuthority auth) (uintCall initial.rip s) t g.item entry path.item).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.2.1 n hn).1
  intro q n eq j hj
  rcases (ok.2.2 q n eq j hj).2 with (⟨present,hit⟩|⟨parsed,hit⟩)|hit
  · rw [args.field] at present
    rw [ItemUInt.X86_64.descriptor,args.field] at hit
    exact private_scratch ((args.incoming.toDecoded.field_in v present).2 _ hit)
  · rw [ItemUInt.X86_64.parsedBytes,args.field,args.kind,args.size] at parsed
    rw [ItemUInt.X86_64.dataRegion,ItemUInt.X86_64.payloadAddress,args.work,args.offset,args.size] at hit
    have lo := hit.1
    have hi := hit.2
    have pos : 0 < (Table.size (byteView (uintCall initial.rip s).mem) l d).toNat := by
      simp only at lo hi
      omega
    exact private_scratch ((args.incoming.bytes_in v parsed.1 parsed.2.1 parsed.2.2 pos).2 _ hit)
  · rw [ItemUInt.X86_64.returnSlot,args.sp] at hit
    exact private_stack (.inl (return_in o.space o.arch hit))

end Discv5.OnPing.X86_64
