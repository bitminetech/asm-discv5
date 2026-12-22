import ImportedProofs.Secp256k1Sign.WhoControl

namespace Discv5.OnWhoareyou

open Discv5.RequestFind (Slot qualifies search slotSize requestsOffset nonceSize slotCount)
open Discv5.SendMessage (Word)
open Discv5.Reference (byteEqual_eq_one_iff)

set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

def needleByte (i : Input) (j : Nat) :=
  i.mem.read8 (i.layout.scratch.base + 152 + BitVec.ofNat 64 j)

def pointer (i : Input) : Word := ((find i).map (request i)).getD 0

theorem slot_offset (i : Input) (j : Nat) :
    i.layout.state + BitVec.ofNat 64 requestsOffset + BitVec.ofNat 64 (j * slotSize) = request i j := by
  change i.layout.state + BitVec.ofNat 64 233136 + BitVec.ofNat 64 (j * 152) =
    i.layout.state + BitVec.ofNat 64 (233136+152*j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_comm j]

/-- Exactly the fields that RequestFind can observe. No equality is required
outside the in-bounds table and the 12-byte challenge nonce. -/
structure SearchView (i : Input) (table : Nat → Slot) (nonce : Nat → BitVec 8) : Prop where
  marker : ∀ j < slotCount, (table j).marker = (slots i j).marker
  bytes : ∀ j < slotCount, ∀ k < nonceSize, (table j).nonce k = (slots i j).nonce k
  needle : ∀ k < nonceSize, nonce k = needleByte i k

structure SearchPublic (i j : Input) : Prop where
  context : i.layout.scratch.base = j.layout.scratch.base
  state : i.layout.state = j.layout.state
  occupied : ∀ k < slotCount, ((slots i k).marker != 0#8) = ((slots j k).marker != 0#8)
  hit : find i = find j
  pending : ∀ k, find i = some k → ((slots i k).marker = 1 ↔ (slots j k).marker = 1)

variable {i j : Input} {table : Nat → Slot} {nonce : Nat → BitVec 8}

theorem SearchView.hit (v : SearchView i table nonce) (k : Nat) (hk : k < slotCount) :
    qualifies nonce (table k) = qualifies (needleByte i) (slots i k) := by
  unfold qualifies
  rw [v.marker k hk]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  erw [byteEqual_eq_one_iff,byteEqual_eq_one_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [v.bytes k hk n hn,v.needle n hn]

theorem SearchView.scan (v : SearchView i table nonce) (start n : Nat) (bound : start+n ≤ slotCount) :
    search table nonce start n = search (slots i) (needleByte i) start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [search,search,v.hit start (by omega),ih (start+1) (by omega)]

theorem SearchView.find_eq (v : SearchView i table nonce) :
    RequestFind.reference table nonce = find i := v.scan 0 slotCount (by omega)

theorem SearchPublic.pointer_eq (h : SearchPublic i j) : pointer i = pointer j := by
  have same : request i = request j := funext fun k => by rw [← slot_offset,← slot_offset,h.state]
  rw [pointer,pointer,h.hit,same]

theorem SearchPublic.waiting_eq (h : SearchPublic i j) : waiting i = waiting j := by
  unfold waiting
  cases f : find i with
  | none => rw [← h.hit,f];rfl
  | some k =>
    rw [← h.hit,f]
    simp only [Option.bind_eq_bind,Option.bind,h.pending k f]

theorem pointer_zero (h : find i = none) : pointer i = 0 := by rw [pointer,h];rfl

theorem pointer_slot {k : Nat} (h : find i = some k) : pointer i = request i k := by
  rw [pointer,h];rfl

theorem pointer_active {k : Nat} (h : find i = some k)
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) : pointer i ≠ 0 := by
  have hk : k < 32 := (hits h).2.1
  rw [pointer_slot h]
  change i.layout.state + BitVec.ofNat 64 (233136+152*k) ≠ 0
  intro eq
  have val : (i.layout.state + BitVec.ofNat 64 (233136+152*k)).toNat = 0 := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 233136+152*k < 2^64 by omega),
    Nat.mod_eq_of_lt (show i.layout.state.toNat + (233136+152*k) < 2^64 by omega)] at val
  omega

end Discv5.OnWhoareyou
