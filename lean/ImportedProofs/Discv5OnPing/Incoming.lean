import ImportedProofs.Discv5OnPing.Table
import Reference.Discv5ItemUIntEthLib

namespace Discv5.OnPing
open SendMessage (Layout Input Word Within offset_within)
open Crypto.Baseline (Address Region)
open Copy.ARM64 (readBytes readBytes_length)
open PacketEncode (SameBytes)
open Arm64 (Memory)

namespace Table
variable {m n : Memory} {d : Table} {l : Layout} {i : Input}

def kind (m : Memory) (l : Layout) (d : Table) := m.read64 (d.field l)
def size (m : Memory) (l : Layout) (d : Table) := m.read64 (d.field l+16#64)
def start (m : Memory) (l : Layout) (d : Table) := m.read64 (d.field l+8#64)
def addr (m : Memory) (l : Layout) (d : Table) := l.scratch.base+9408#64+start m l d
def payload (m : Memory) (l : Layout) (d : Table) := readBytes m (addr m l d) (size m l d).toNat

def scalar (m : Memory) (l : Layout) (d : Table) : Option Word :=
  ItemUInt.ethlibReference (if d.field l = 0#64 then none
    else some ⟨kind m l d,size m l d,payload m l d⟩)

def status (m : Memory) (l : Layout) (d : Table) : Word :=
  if (scalar m l d).isSome then 1 else 0

/-- The RLP decoder supplies locations only for present byte strings.
    Missing fields, nested lists, long strings and noncanonical numbers
    remain inputs to the PING handler. Empty strings need no payload. -/
structure Incoming (m : Memory) (l : Layout) (d : Table) : Prop extends Decoded m l d where
  extent : d.field l ≠ 0#64 → kind m l d = 1#64 → (size m l d).toNat ≤ 8 →
    0 < (size m l d).toNat → (start m l d).toNat + (size m l d).toNat ≤ 1280

theorem Incoming.bytes_in (h : Incoming m l d) (v : l.Valid i)
    (present : d.field l ≠ 0#64) (byte : kind m l d = 1#64)
    (small : (size m l d).toNat ≤ 8) (pos : 0 < (size m l d).toNat) :
    Within ⟨addr m l d,(size m l d).toNat⟩ l.scratch := by
  have fit := h.extent present byte small pos
  have eq : addr m l d = l.scratch.base + BitVec.ofNat 64 (9408+(start m l d).toNat) := by
    rw [addr,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
  rw [eq]
  exact offset_within v.scratch.1 (off := 9408+(start m l d).toNat) (by have := v.room; omega) pos

theorem Incoming.descriptor (h : Incoming m l d) (v : l.Valid i) (same : SameBytes m n l.scratch)
    (present : d.field l ≠ 0#64) :
    kind n l d = kind m l d ∧ size n l d = size m l d ∧ start n l d = start m l d := by
  have field := same.inside (h.toDecoded.field_in v present)
  exact ⟨field.first (show 8 ≤ 24 by decide),field.word 16 (show 16+8 ≤ 24 by decide),
    field.word 8 (show 8+8 ≤ 24 by decide)⟩

theorem Incoming.keep (h : Incoming m l d) (v : l.Valid i) (same : SameBytes m n l.scratch) :
    Incoming n l d := by
  refine ⟨h.toDecoded.keep v same,?_⟩
  intro present
  obtain ⟨k,s,o⟩ := h.descriptor v same present
  rw [k,s,o]
  exact h.extent present

theorem Incoming.scalar_kept (h : Incoming m l d) (v : l.Valid i) (same : SameBytes m n l.scratch) :
    scalar n l d = scalar m l d := by
  unfold scalar
  by_cases present : d.field l = 0#64
  · rw [if_pos present,if_pos present]
  rw [if_neg present,if_neg present]
  obtain ⟨k,s,o⟩ := h.descriptor v same present
  rw [k,s]
  by_cases bad : kind m l d ≠ 1#64 ∨ 8 < (size m l d).toNat
  · simp [ItemUInt.ethlibReference,bind,Option.bind,bad]
  have ok : kind m l d = 1#64 := by by_contra ne; exact bad (.inl ne)
  have small : (size m l d).toNat ≤ 8 := Nat.le_of_not_lt (fun big => bad (.inr big))
  have eq : payload n l d = payload m l d := by
    unfold payload addr
    rw [s,o]
    apply List.ext_getElem
    · rw [readBytes_length,readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
    have data := same.inside (h.bytes_in v present ok small (by omega))
    exact data.octet j hj
  rw [eq]

theorem Incoming.field_aligned (h : Incoming m l d) (v : l.Valid i) :
    (d.field l).toNat % 8 = 0 := by
  have hdr := (SendMessage.offset_aligned v.scratch (off := 23776) (n := 24)
    (by have := v.room; omega) (by decide) (by decide)).2
  change (header l).base.toNat % 8 = 0 at hdr
  have off := h.aligned
  rw [field,Reference.MsgField.ethlibAddress]
  cases d.children[BitVec.toNat (1 : BitVec 64)]? with
  | none => rfl
  | some child =>
    simp only [Option.map_some,Option.getD_some,Reference.MsgField.recordAddress,
      Reference.MsgField.recordSize,records,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem Incoming.no_wrap (h : Incoming m l d) (v : l.Valid i)
    (present : d.field l ≠ 0#64) (byte : kind m l d = 1#64)
    (small : (size m l d).toNat ≤ 8) (pos : 0 < (size m l d).toNat) :
    l.scratch.base.toNat + 9408 + (start m l d).toNat + (size m l d).toNat ≤ 2^64 := by
  have := h.extent present byte small pos
  have := scratch_size v
  omega

end Table
end Discv5.OnPing
