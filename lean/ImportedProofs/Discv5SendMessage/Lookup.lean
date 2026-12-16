import ImportedProofs.Discv5SendMessage.Arguments

namespace Discv5.SendMessage
open Crypto.Baseline (Address)
open SessionFind (Slot search qualifies)
open Reference (byteEqual byteEqual_eq_one_iff)

variable {l : Layout} {i : Input} {j : Nat}

def SameField (a b : Nat → BitVec 8) : Prop := ∀ k < 32, a k = b k

structure SameSlot (a b : Slot) : Prop where
  marker : a.marker = b.marker
  id : SameField a.identifier b.identifier
  endpoint : SameField a.endpoint b.endpoint

theorem field_match {a b c d : Nat → BitVec 8} (one : SameField a c) (two : SameField b d) :
    (byteEqual a b 32 == 1#64) = (byteEqual c d 32 == 1#64) := by
  have iff : byteEqual a b 32 = 1 ↔ byteEqual c d 32 = 1 := by
    rw [byteEqual_eq_one_iff,byteEqual_eq_one_iff]
    constructor
    · intro h k hk
      rw [← one k hk,← two k hk,h k hk]
    · intro h k hk
      rw [one k hk,two k hk,h k hk]
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using iff

theorem lookup_exact {slots : Nat → Slot} {id ep : Nat → BitVec 8}
    (table : ∀ k < 256, SameSlot (slots k) (i.sessions k).slot)
    (identifier : SameField id i.idByte) (endpoint : SameField ep i.endpointByte) :
    SessionFind.reference slots id ep = selected i := by
  suffices walk : ∀ start count, start + count ≤ 256 →
      search slots id ep start count =
      search (fun k => (i.sessions k).slot) i.idByte i.endpointByte start count from
    walk 0 256 (by decide)
  intro start count
  induction count generalizing start with
  | zero => intro _; rfl
  | succ n ih =>
    intro bound
    have slot := table start (by omega)
    have choice : qualifies id ep (slots start) =
        qualifies i.idByte i.endpointByte (i.sessions start).slot := by
      unfold qualifies SessionFind.identifierSize SessionFind.endpointSize
      rw [slot.marker,field_match slot.id identifier,field_match slot.endpoint endpoint]
    rw [search,search,choice,ih _ (by omega)]

def chosen (l : Layout) (i : Input) : Address :=
  ((selected i).map fun k => (l.slot k).base).getD 0

theorem slot_address (l : Layout) (j : Nat) :
    l.state + BitVec.ofNat 64 SessionFind.sessionsOffset +
      BitVec.ofNat 64 (j * SessionFind.slotSize) = (l.slot j).base := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_comm]
  rfl

theorem slot_nonzero (v : l.Valid i) (bound : j < 256) : (l.slot j).base ≠ 0 := by
  have room : 200112 + 112*j + 112 ≤ l.stateArea.bytes := by
    change _ ≤ 245392
    omega
  have loc := offset_nat v.state.1 room (by decide)
  intro zero
  change (l.slot j).base.toNat = _ at loc
  rw [zero] at loc
  change 0 = _ at loc
  omega

theorem session_branch (v : l.Valid i) : chosen l i = 0 ↔ selected i = none := by
  unfold chosen
  cases hit : selected i with
  | none => exact iff_of_true rfl rfl
  | some j => exact iff_of_false (slot_nonzero v (selected_bound hit)) (by simp)

theorem lookup_result {slots : Nat → Slot} {id ep : Nat → BitVec 8}
    (table : ∀ k < 256, SameSlot (slots k) (i.sessions k).slot)
    (identifier : SameField id i.idByte) (endpoint : SameField ep i.endpointByte) (l : Layout) :
    ((SessionFind.reference slots id ep).map fun k =>
        l.state + BitVec.ofNat 64 SessionFind.sessionsOffset +
          BitVec.ofNat 64 (k * SessionFind.slotSize)).getD 0 = chosen l i := by
  rw [lookup_exact table identifier endpoint]
  simp only [slot_address,chosen]

end Discv5.SendMessage
