import ImportedProofs.Secp256k1Sign.EnterChildRISCV64
import ImportedProofs.Secp256k1Sign.LinkedGeometryRISCV64
import ImportedProofs.Secp256k1Sign.CopyPayloadRISCV64

namespace Discv5.IDSign.RISCV64

open Discv5.IDVerify.RISCV64 (native_copy_within)
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Entry Call output input codeRegion pointer publicTrace)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform
  PeerLocalPath SamePermission ScheduledCopyPath applyHistory WrapperFetchPermission KeepsEager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem CopyEdge.run_from_parent (copy : CopyEdge) (linked : LinkLayout)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m : RegisterMachine} {initial s : CPU} {backing : Addr}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (sys : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (ram : RAMFrame ordinary entered m)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 copy.edge.setupOffset)
    (code : ∀ site ∈ copy.edge.site linked :: copy.edge.arguments linked,
      let addr := linkedAddress linked + BitVec.ofNat 64 site.offset
      addr.toNat % 2 = 0 ∧ WrapperFetchPermission { s with pc := addr } ∧
        instructionBits s.mem addr = site.encoding.fetchResult)
    (openEntry : ∀ native, VirtualState layout native
      (copy.edge.entryState linked (linkedAddress linked) (copy.edge.prepare s)) →
      SystemRegistersAgree entered native → RAMFrame ordinary entered native →
      Entry p (copy.address linked (linkedAddress linked)) native)
    (owned : layout.StoreSpan (copy.edge.argumentValues s).1 backing copy.size)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (codeObserved : ∀ a, (codeRegion (copy.address linked (linkedAddress linked))).Contains a → layout.observed a)
    (sourceObserved : ∀ native,
      VirtualState layout native (copy.edge.entryState linked (linkedAddress linked) (copy.edge.prepare s)) →
      ∀ a, (input native).Contains a → layout.observed a)
    (readObserved : ∀ i < copy.size,
      layout.observed ((copy.edge.argumentValues s).2.1 + BitVec.ofNat 64 i))
    (argumentPeers : List (Option (PeerWrite layout ordinary)))
    (argumentTicks : argumentPeers.length = (copy.edge.arguments linked).length)
    (callPeer : Option (PeerWrite layout ordinary))
    (peers : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = 7 * copy.size + 2) :
    let base := linkedAddress linked
    ∃ ready child serial events after,
      ScheduledLocal layout ordinary linked base m argumentPeers (copy.edge.arguments linked)
        (wrapperObservations s (copy.edge.arguments linked)) ready ∧
      PeerLocalPath layout ordinary ready [callPeer] [(copy.edge.site linked).instr] child ∧
      Discv5.Reseed.RISCV64.NativeEffects ready child ∧
      Call (copy.address linked base) child serial events ∧
      ScheduledCopyPath layout ordinary (copy.address linked base) child peers events
        (applyHistory peers.reverse serial) ∧
      VirtualState layout (applyHistory peers.reverse serial) after ∧
      SamePermission initial after ∧ KeepsEager s.mem after.mem ∧ SystemRegistersAgree entered (applyHistory peers.reverse serial) ∧
      RAMFrame ordinary entered (applyHistory peers.reverse serial) ∧
      after.pc = base + copy.resume ∧ after.reg 2 = s.reg 2 ∧ CopySaved s after ∧
      after.reg 10 = (copy.edge.argumentValues s).1 + BitVec.ofNat 64 copy.size ∧
      events = publicTrace (copy.address linked base) copy.size
        (copy.edge.argumentValues s).1 (copy.edge.argumentValues s).2.1 ∧
      PayloadWrite s after layout.observed (copy.edge.argumentValues s).1
        (copy.edge.argumentValues s).2.1 copy.size ∧
      (∀ a ∈ copy.edge.fetches linked base ++ events.flatMap Discv5.Reseed.RISCV64.nativeCopyObservation,
        a.Within layout.observed) := by
  let base := linkedAddress linked
  obtain ⟨ready, child, setup, call, initialView, stable, callFrame, branchEffects, branchSeen⟩ :=
    copy.edge.enter_child linked base platform view sys rights ram pc code
      (linked_call_alignment copy.edge linked) argumentPeers argumentTicks callPeer
  have copyEntry := openEntry child initialView (sys.trans stable) (ram.trans callFrame)
  obtain ⟨dst, _, count, _⟩ := copy.entered_arguments initialView
  have destinationObserved : ∀ i < (output child).size,
      layout.observed (pointer child + BitVec.ofNat 64 i) := by
    rw [count, dst]
    exact owned.observedBytes
  have permits := copy_peer_authority mapping ordinaryRAM codeObserved (sourceObserved child initialView)
    destinationObserved
  have copyOwns : ∀ a, Discv5.Copy.RISCV64.outputBacking p child a.toNat → ordinary a := by
    intro a hit
    obtain ⟨i, within, equal⟩ := hit
    rw [count] at within
    rw [mapping, dst, owned.consecutive i within] at equal
    rw [BitVec.eq_of_toNat_eq equal]
    exact platform.ownsOrdinary _ (owned.ownedBytes i within)
  obtain ⟨serial, events, after, finished, scheduled, projected, resume, stack, kept, cursor, trace,
    copied, stableBytes, perm, eager, endSys, endFrame, _, _⟩ :=
      copy.run_stage copyEntry initialView (copy.edge.prepared_pc linked base s pc) mapping
        owned.observedBytes readObserved copyOwns peers permits ticks
  have bodySeen := native_copy_within copyEntry finished codeObserved (sourceObserved child initialView)
    (fun a hit => by
      obtain ⟨i, fit, rfl⟩ := Discv5.RISCV64.LinkedFetch.region_offset_exists copyEntry.outputFit hit
      exact destinationObserved i fit)
  have write := copy.payload_write initialView mapping owned copied stableBytes
  exact ⟨ready, child, serial, events, after, setup, call, (Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans branchEffects, finished, scheduled, projected, (fun a => (rights a).trans (perm a)), eager,
    sys.trans (stable.trans endSys), ram.trans (callFrame.trans endFrame), resume, stack, kept, cursor, trace, write,
    fun a member => (List.mem_append.mp member).elim (branchSeen a) (bodySeen a)⟩

end Discv5.IDSign.RISCV64
