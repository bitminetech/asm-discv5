import ImportedProofs.Discv5OnHandshake.Cache

namespace Discv5.OnHandshake
open SendMessage (Layout SameField SameSlot tableSlot)
open Arm64 (Memory)

/-- The lookup observes live session identities and endpoints. Neither key half,
    session counters nor bytes in unused entries have to agree. -/
structure CachePublic (i j : Input) : Prop where
  id : SameField (bytes i.sender) (bytes j.sender)
  endpoint : SameField (bytes i.endpoint) (bytes j.endpoint)
  markers : ∀ n < 256, (i.sessions n).marker = (j.sessions n).marker
  live : ∀ n < 256, (i.sessions n).marker ≠ 0#64 → SameSlot (i.sessions n) (j.sessions n)

structure ScanPublic (id ep : Nat → Byte) (slots : Nat → SessionFind.Slot) (i : Input) : Prop where
  sender : SameField id (bytes i.sender)
  endpoint : SameField ep (bytes i.endpoint)
  slotsAgree : ∀ n < 256, SameSlot (slots n) (i.sessions n)

theorem ScanPublic.compare {i j : Input} {id ep id' ep' : Nat → Byte}
    {a b : Nat → SessionFind.Slot} (h : ScanPublic id ep a i)
    (g : ScanPublic id' ep' b j) (pub : CachePublic i j) :
    SameField id id' ∧ SameField ep ep' ∧
    (∀ n < 256, (a n).marker = (b n).marker) ∧
    (∀ n < 256, (a n).marker ≠ 0#64 → SameField (a n).identifier (b n).identifier) ∧
    (∀ n < 256, (a n).marker ≠ 0#64 → SameField (a n).endpoint (b n).endpoint) := by
  refine ⟨fun k hk => (h.sender k hk).trans ((pub.id k hk).trans (g.sender k hk).symm),
    fun k hk => (h.endpoint k hk).trans ((pub.endpoint k hk).trans (g.endpoint k hk).symm),
    fun n hn => (h.slotsAgree n hn).marker.trans
      ((pub.markers n hn).trans (g.slotsAgree n hn).marker.symm),?_,?_⟩
  · intro n hn live k hk
    rw [(h.slotsAgree n hn).marker] at live
    exact ((h.slotsAgree n hn).id k hk).trans
      (((pub.live n hn live).id k hk).trans ((g.slotsAgree n hn).id k hk).symm)
  · intro n hn live k hk
    rw [(h.slotsAgree n hn).marker] at live
    exact ((h.slotsAgree n hn).endpoint k hk).trans
      (((pub.live n hn live).endpoint k hk).trans ((g.slotsAgree n hn).endpoint k hk).symm)

end Discv5.OnHandshake
