import ImportedProofs.Discv5OnPing.Incoming

namespace Discv5.OnPing.Table
open SendMessage (Layout Input)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open Copy.ARM64 (readBytes_length)

variable {l : Layout} {i k : Input} {m n u v : Memory} {d : Table}

/-- Only the public incoming descriptor and its inspected bytes are compared. -/
structure Visible (m n : Memory) (l : Layout) (d : Table) : Prop where
  descriptor : d.field l ≠ 0#64 →
    kind m l d = kind n l d ∧ size m l d = size n l d ∧ start m l d = start n l d
  bytes : d.field l ≠ 0#64 → kind m l d = 1#64 → (size m l d).toNat ≤ 8 →
    payload m l d = payload n l d

theorem Incoming.data_kept (h : Incoming m l d) (v : l.Valid i) (same : SameBytes m n l.scratch)
    (present : d.field l ≠ 0#64) (ok : kind m l d = 1#64) (small : (size m l d).toNat ≤ 8) :
    payload n l d = payload m l d := by
  obtain ⟨_,s,o⟩ := h.descriptor v same present
  unfold payload addr
  rw [s,o]
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro j hj _
  rw [readBytes_length] at hj
  rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
  have data := same.inside (h.bytes_in v present ok small (by omega))
  exact data.octet j hj

theorem Visible.keep (same : Visible m n l d)
    (a : Incoming m l d) (b : Incoming n l d) (x : l.Valid i) (y : l.Valid k)
    (f : SameBytes m u l.scratch) (g : SameBytes n v l.scratch) :
    Visible u v l d := by
  constructor
  · intro pos
    obtain ⟨ca,sa,oa⟩ := a.descriptor x f pos
    obtain ⟨cb,sb,ob⟩ := b.descriptor y g pos
    rw [ca,sa,oa,cb,sb,ob]
    exact same.descriptor pos
  intro pos ok small
  obtain ⟨ca,sa,_⟩ := a.descriptor x f pos
  obtain ⟨c,s,_⟩ := same.descriptor pos
  rw [ca] at ok
  rw [sa] at small
  rw [a.data_kept x f pos ok small,b.data_kept y g pos (c.symm.trans ok) (by rwa [← s])]
  exact same.bytes pos ok small

theorem Visible.status_eq (same : Visible m n l d) : status m l d = status n l d := by
  unfold status scalar
  by_cases present : d.field l = 0#64
  · rw [if_pos present,if_pos present]
  obtain ⟨c,s,_⟩ := same.descriptor present
  rw [if_neg present,if_neg present,← c,← s]
  by_cases bad : kind m l d ≠ 1#64 ∨ 8 < (size m l d).toNat
  · simp [ItemUInt.ethlibReference,bind,Option.bind,bad]
  rw [same.bytes present (by by_contra ne; exact bad (.inl ne)) (Nat.le_of_not_lt fun hi => bad (.inr hi))]

end Discv5.OnPing.Table
