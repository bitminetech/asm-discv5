import ImportedProofs.Discv5PacketDecode.RISCV64.VirtualLocal
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view
  ObservationGranted fetchGranules grantFetches)

set_option maxHeartbeats 6000000
set_option maxRecDepth 1000000

def callPC (linked : LinkedImage) (offset : Nat) : Addr :=
  linkedAddress linked + BitVec.ofNat 64 offset

def resumePC (linked : LinkedImage) (offset : Nat) : Addr := callPC linked offset + 4

def enteredState (linked : LinkedImage) (offset : Nat) (s : CPU) : CPU :=
  { (s.put 1 (resumePC linked offset)) with pc := callDestination linked offset }

private theorem call_aligned (linked : LinkedImage) (offset : Nat)
    (member : offset ∈ externalCallSites) : Sail.BitVec.access (callDestination linked offset) 0 = 0#1 := by
  have checked : externalCallSites.all (fun offset =>
      Sail.BitVec.access (callDestination linked offset) 0 == 0#1) = true := by
    cases linked <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp checked offset member)

theorem enter_actual_child {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {linked : LinkedImage} {offset : Nat} {site : Site}
    (edge : siteAt linked offset = some site) (member : offset ∈ externalCallSites)
    (atSite : s.pc = callPC linked offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem) (view : VirtualState layout m s)
    (profile : UserDecodeProfile m) (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out (enteredState linked offset s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out ∧
      ∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout m s 4 a := by
  obtain ⟨found, foundEdge, width, delta, form, dest⟩ := linked_calls linked member
  obtain rfl := Option.some.inj (foundEdge.symm.trans edge)
  have inside := siteAt_member edge
  have word := fetchWord inside loaded
  rw [siteAt_offset edge, ← show s.pc = linkedAddress linked + BitVec.ofNat 64 offset from atSite] at word
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetched := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have parsed : decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok (.JAL (delta, .Regidx 1)) m) := by
    rw [word]
    have fromImage := decoded m compressed profile.landing inside
    cases shape : found.encoding with
    | compressed low => simp [shape, Encoding.width] at width
    | base full =>
      simpa [shape, Encoding.width, Encoding.decode, decodeFetched, form] using fromImage
  have target : s.pc + delta.signExtend 64 = callDestination linked offset := atSite ▸ dest
  have aligned : Sail.BitVec.access (s.pc + delta.signExtend 64) 0 = 0#1 :=
    target.symm ▸ call_aligned linked offset member
  have link : (s.advance 4).pc = resumePC linked offset := by
    change s.pc + 4#64 = _
    rw [atSite]
    rfl
  obtain ⟨out, retired, regs, mem, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs delta _ profile.misa (by decide) aligned
  rw [link, target] at regs
  refine ⟨out, ?_, ⟨?_, ?_⟩, stable, mem, RAMFrame.same mem, effects, ?_⟩
  · rw [form]
    exact stepScalar_of_fetch fetched parsed compressed retired
  · exact ⟨regs.pc, regs.gprs⟩
  · intro a seen
    rw [mem]
    exact view.ram a seen
  · apply grantFetches authority executable even
    intro _
    cases shape : found.encoding with
    | compressed low => simp [shape, Encoding.width] at width
    | base full =>
      rw [shape] at word
      cases tag : isRVC (s.mem.read16 s.pc)
      · rfl
      · rw [instructionBits, tag, if_pos rfl] at word
        cases word

theorem enter_scheduled_child {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} {linked : LinkedImage} {offset : Nat} {site : Site}
    (platform : PeerPlatform layout ordinary entered initial)
    (edge : siteAt linked offset = some site) (member : offset ∈ externalCallSites)
    (atSite : s.pc = callPC linked offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0) (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [site.instr] out ∧
      VirtualState layout out (enteredState linked offset s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      ∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout (applyPeer m peer) s 4 a := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out, ran, mapped, kept, _, storage, effects, grants⟩ := enter_actual_child edge member atSite loaded
    projected (platform.native _ (system.trans stable)) fetch executable even
  exact ⟨out, .cons ran storage (.nil out), mapped, stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary), effects, grants⟩

end Discv5.PacketDecode.RISCV64
