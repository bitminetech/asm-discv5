import ImportedProofs.Secp256k1Sign.WhoWire
import ImportedProofs.Secp256k1Sign.WhoFind

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open RequestDispatch (wireAt tableAt)

variable {i k : Input} {j : Nat} {m n : Memory}

structure MessagePublic (i k : Input) (j : Nat) : Prop where
  search : SearchPublic i k
  kind : (wireAt i.mem i.layout j).kind = (wireAt k.mem k.layout j).kind
  sequence : (wireAt i.mem i.layout j).sequence = (wireAt k.mem k.layout j).sequence
  distances : (wireAt i.mem i.layout j).kind ≠ 1 →
    (wireAt i.mem i.layout j).distances = (wireAt k.mem k.layout j).distances

theorem MessagePublic.address (h : MessagePublic i k j) : request i j = request k j :=
  congrArg (· + BitVec.ofNat 64 (233136 + 152*j)) h.search.state

theorem MessageSource.kind (a : MessageSource i j m) :
    m.read8 (request i j + 125) = (wireAt i.mem i.layout j).kind :=
  a.slot.octet 125 (by change 125 < 152; decide)

theorem MessageSource.sequence (a : MessageSource i j m) :
    m.read64 (i.layout.state + 104) = (wireAt i.mem i.layout j).sequence :=
  a.seq.first (Nat.le_refl 8)

theorem MessageSource.distances (a : MessageSource i j m) (v : i.Valid)
    (w : waiting i = some j) (other : (wireAt i.mem i.layout j).kind ≠ 1) :
    tableAt m (request i j) = (wireAt i.mem i.layout j).distances := by
  have count := v.message j (waiting_bound w) other
  simp only [wireAt,RequestDispatch.readSlot,tableAt,List.length_map,List.length_range] at count
  exact congrArg RequestDispatch.Wire.distances (RequestDispatch.wire_same a.slot a.seq count)

theorem MessagePublic.table (h : MessagePublic i k j)
    (a : MessageSource i j m) (b : MessageSource k j n)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (other : m.read8 (request i j + 125) ≠ 1) :
    tableAt m (request i j) = tableAt n (request k j) := by
  rw [a.kind] at other
  rw [a.distances vi wi other,b.distances vk wk (h.kind ▸ other),h.distances other]

end Discv5.OnWhoareyou
