import Models.Discv5NodeAddRISCV64Contract

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access savedGpr view)

def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p s base t enr events, Entry p s base enr → Completed base s t events →
    let table := tableView p s
    let record := decodedRecord p s enr
    let decision := reference table record
    t.regs.get? .x10 = some (decisionPointer p s decision) ∧
    (∀ i marker bucket ep, decision = .install i marker bucket ep →
      (∀ j < 448, slotByte p t (slotAddress table i) j = installSlot table record marker bucket ep j) ∧
      mappedBytes (view p t) (stateBase p s + 168#64) 8 = refreshTime table ∧
      (∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
        ¬RegionOwns p (refreshLoan p s) physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?)) ∧
    (∀ i ep, decision = .refresh i ep →
      (∀ j < 448, slotByte p t (slotAddress table i) j =
        setPayload record ep (slotByte p s (slotAddress table i)) j) ∧
      mappedBytes (view p t) (stateBase p s + 168#64) 8 = nextRefresh p s ∧
      (∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
        t.mem[physical.toNat]? = s.mem[physical.toNat]?)) ∧
    ((decision = .omit ∨ ∃ i, decision = .retain i) →
      ∀ physical, ¬RegionOwns p (stack s) physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?)
  abi := ∀ p s base t enr events, Entry p s base enr → Completed base s t events →
    t.regs.get? .PC = some (continuation s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t
  memorySafety := ∀ p s base u enr pre, Entry p s base enr → Replay base (continuation s) s pre u →
    stackSafe s u ∧ (∀ e ∈ pre, EventGranted p s base e) ∧ Frame p s u ∧
    (u.regs.get? .PC ≠ some (continuation s) →
      ∃ e v, NativeStep base u e v ∧ EventGranted p s base e)
  termination := ∀ p s base enr, Entry p s base enr → ∃ t events,
    Completed base s t events ∧ events.length ≤ 250000 ∧
    ∀ u pre, Replay base (continuation s) s pre u → ∃ post,
      events = pre ++ post ∧ Replay base (continuation s) u post t
  concurrency := ∀ p s base t u enr pre post, Entry p s base enr →
    Replay base (continuation s) s pre u → Replay base (continuation s) u post t →
    ∀ a b, PeerOutside p s base a →
      Replay base (continuation s) (patch u a b) post (patch t a b)
  publicTrace := ∀ p q a b base left right ua ub ea eb, Entry p a base left → Entry q b base right →
    PublicEq p q a b left right → Replay base (continuation a) a ea ua → Replay base (continuation b) b eb ub →
    ea.length = eb.length → ea = eb
  disclosure := ∀ p q a b base left right ta tb ea eb, Entry p a base left → Entry q b base right →
    PublicEq p q a b left right → Completed base a ta ea → Completed base b tb eb →
    ta.regs.get? .x10 = tb.regs.get? .x10
  timing := ∀ charge p q a b base left right ta tb ea eb, Entry p a base left → Entry q b base right →
    PublicEq p q a b left right → Completed base a ta ea → Completed base b tb eb → time charge ea = time charge eb
  effects := ∀ p s base u enr pre, Entry p s base enr → Replay base (continuation s) s pre u → Kept s u

end Discv5.NodeAdd.RISCV64
