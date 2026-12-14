import ImportedProofs.Discv5ChallengeNew.RISCV64.Copy
import Equal.Discv5RandomRISCV64

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite NativeEffects
  SamePermission projectedMemory projected_read projected_permissions_rwx)
open Discv5.Random.RISCV64 (Boundary ExactRun initialKey initialCounter ticks nativeByte)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def restrictOwnership (layout : TranslatedMemory) (owns : Addr → Prop) : TranslatedMemory :=
  { layout with owned := fun a => layout.owned a ∧ owns a }

def restrictPeer {layout : TranslatedMemory} {owns ordinary : Addr → Prop}
    (peer : PeerWrite layout ordinary) : PeerWrite (restrictOwnership layout owns) ordinary :=
  ⟨peer.physical, peer.byte, peer.writable, peer.apart, fun hit => peer.outsideOwned hit.1⟩

@[simp] theorem restrictedPeer_same {layout : TranslatedMemory} {owns ordinary : Addr → Prop}
    (m : RegisterMachine) (peer : Option (PeerWrite layout ordinary)) :
    Discv5.Reseed.RISCV64.applyPeer m (peer.map (restrictPeer (owns := owns))) =
      Discv5.Reseed.RISCV64.applyPeer m peer := by
  cases peer <;> rfl

structure RandomGrant (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (m : RegisterMachine) : Prop where
  boundary : Boundary (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked s))
    ordinary p linked s m

theorem random_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {m : RegisterMachine} {s : CPU}
    (grant : RandomGrant layout ordinary p linked s m)
    (peers : List (Option (PeerWrite layout ordinary))) (length : peers.length = ticks linked s) :
    let owned := Discv5.Random.RISCV64.callerBacking layout linked s
    let child := restrictOwnership layout owned
    let history := peers.map (Option.map (restrictPeer (owns := owned)))
    ∃ final events out,
      ExactRun child ordinary p linked s m history events final ∧
      VirtualState layout final out ∧ Discv5.Random.RISCV64.WrapperEffect linked s out ∧
      Discv5.Random.RISCV64.NativeResult child s final ∧
      Discv5.Reseed.RISCV64.NativeABI m final ∧
      RAMFrame (Discv5.Random.RISCV64.scheduledBacking linked s history) m final ∧
      SystemRegistersAgree m final ∧ NativeEffects m final ∧
      Discv5.Random.RISCV64.ScheduledSegment child ordinary linked m history final := by
  dsimp only
  let owned := Discv5.Random.RISCV64.callerBacking layout linked s
  let history := peers.map (Option.map (restrictPeer (owns := owned)))
  have amount : history.length = ticks linked s := by simpa [history] using length
  obtain ⟨final, out, events, path, effect, projection, system, _, effects, segment⟩ :=
    Discv5.Random.RISCV64.run_wrapper_traced grant.boundary.entry history amount
  have ran : ExactRun (restrictOwnership layout owned) ordinary p linked s m history events final :=
    ⟨path, out, effect, projection⟩
  have result := _root_.RISCV64.discv5_random.equal.reference _ _ _ linked s m history events final grant.boundary ran
  have abi := _root_.RISCV64.discv5_random.equal.abi _ _ _ linked s m history events final grant.boundary ran
  have frame := (_root_.RISCV64.discv5_random.equal.memorySafety _ _ _ linked s m history events final grant.boundary ran).1
  exact ⟨final, events, out, ran, ⟨projection.regs, projection.ram⟩, effect, result, abi, frame, system, effects, segment⟩

end Discv5.ChallengeNew.RISCV64
