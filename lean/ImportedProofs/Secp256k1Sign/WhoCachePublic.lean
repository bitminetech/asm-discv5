import ImportedProofs.Secp256k1Sign.WhoCache

namespace Discv5.OnWhoareyou
open SendMessage (Layout SameField SameSlot tableSlot)
open Arm64 (Memory)

/-- The lookup observes live session identities and endpoints. Neither key half,
    session counters nor bytes in unused entries have to agree. -/
structure CachePublic (i j : Input) : Prop where
  work : i.layout.scratch.base = j.layout.scratch.base
  state : i.layout.state = j.layout.state
  id : SameField i.send.idByte j.send.idByte
  endpoint : SameField i.send.endpointByte j.send.endpointByte
  markers : ∀ n < 256, (i.send.sessions n).slot.marker = (j.send.sessions n).slot.marker
  live : ∀ n < 256, (i.send.sessions n).slot.marker ≠ 0#64 → SameSlot (i.send.sessions n).slot (j.send.sessions n).slot

structure ScanPublic (id ep : Nat → BitVec 8) (slots : Nat → SessionFind.Slot) (i : Input) : Prop where
  sender : SameField id i.send.idByte
  endpoint : SameField ep i.send.endpointByte
  slotsAgree : ∀ n < 256, SameSlot (slots n) (i.send.sessions n).slot

theorem ScanPublic.compare {i j : Input} {id ep id' ep' : Nat → BitVec 8}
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

theorem CachePublic.slot {i k : Input} (h : CachePublic i k) (j : Nat) :
    request i j = request k j := by
  change i.layout.state + BitVec.ofNat 64 (233136 + 152*j) =
    k.layout.state + BitVec.ofNat 64 (233136 + 152*j)
  rw [h.state]

end Discv5.OnWhoareyou
