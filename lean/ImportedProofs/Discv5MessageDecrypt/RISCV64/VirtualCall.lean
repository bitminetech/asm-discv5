import ImportedProofs.Discv5MessageDecrypt.RISCV64.VirtualWord
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

set_option maxHeartbeats 6000000
set_option maxRecDepth 1000000

inductive Target where
  | copy
  | gcm

def wrappedAddress : LinkedImage → Addr
  | .runner => 0x45f60
  | .node => 0x41d20

def edge (linked : LinkedImage) : Target → Site
  | .copy => copyEdge
  | .gcm => gcmEdge linked

def destination : LinkedImage → Target → Addr
  | .runner, .copy => 0x45380
  | .runner, .gcm => 0x4aab0
  | .node, .copy => 0x41140
  | .node, .gcm => 0x46d10

def delta : LinkedImage → Target → BitVec 21
  | _, .copy => -3142
  | .runner, .gcm => 19160
  | .node, .gcm => 20344

def callPC (linked : LinkedImage) (kind : Target) : Addr :=
  wrappedAddress linked + BitVec.ofNat 64 (edge linked kind).offset

def resumePC (linked : LinkedImage) (kind : Target) : Addr := callPC linked kind + 4

theorem serialized_link (linked : LinkedImage) (kind : Target) :
    (edge linked kind).offset % 2 = 0 ∧ (edge linked kind).encoding.width = 4 ∧
    callPC linked kind + (delta linked kind).signExtend 64 = destination linked kind ∧
    Sail.BitVec.access (destination linked kind) 0 = 0#1 := by
  cases linked <;> cases kind <;> decide +kernel

theorem member (linked : LinkedImage) (kind : Target) : edge linked kind ∈ sites linked := by
  cases kind with
  | copy =>
    have h : 37 < (sites linked).length := by cases linked <;> decide +kernel
    have atIndex : (sites linked)[37] = edge linked .copy := by cases linked <;> rfl
    rw [← atIndex]
    exact List.getElem_mem h
  | gcm =>
    have h : 43 < (sites linked).length := by cases linked <;> decide +kernel
    have atIndex : (sites linked)[43] = edge linked .gcm := by cases linked <;> rfl
    rw [← atIndex]
    exact List.getElem_mem h

def enteredState (linked : LinkedImage) (kind : Target) (s : CPU) : CPU :=
  { (s.put 1 (resumePC linked kind)) with pc := destination linked kind }

theorem enter_actual_child {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (linked : LinkedImage) (kind : Target) (atSite : s.pc = callPC linked kind)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem) (view : VirtualState layout m s)
    (profile : UserDecodeProfile m) (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0) :
    ∃ out, stepScalar.run m = .ok (some (edge linked kind).instr) out ∧
      VirtualState layout out (enteredState linked kind s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨_,width,dest,evenDest⟩ := serialized_link linked kind
  have member := member linked kind
  have form : (edge linked kind).instr = .JAL (delta linked kind, .Regidx 1) := by
    cases linked <;> cases kind <;> rfl
  have word := fetchWord member loaded
  change instructionBits s.mem (callPC linked kind) = _ at word
  rw [← atSite] at word
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetched := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (delta linked kind, .Regidx 1)) m) := by
    rw [word]
    have fromImage := decoded m compressed profile.landing member
    cases shape : (edge linked kind).encoding with
    | compressed low => simp [shape, Encoding.width] at width
    | base full =>
      simpa [shape, Encoding.width, Encoding.decode, decodeFetched, form] using fromImage
  have target : s.pc + (delta linked kind).signExtend 64 = destination linked kind := atSite ▸ dest
  have aligned : Sail.BitVec.access (s.pc + (delta linked kind).signExtend 64) 0 = 0#1 :=
    target.symm ▸ evenDest
  have link : (s.advance 4).pc = resumePC linked kind := by
    change s.pc + 4#64 = _
    rw [atSite]
    rfl
  obtain ⟨out,retired,regs,mem,stable,effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (delta linked kind) _ profile.misa (by decide) aligned
  rw [link,target] at regs
  refine ⟨out,?_,⟨?_,?_⟩,stable,mem,RAMFrame.same mem,effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetched parsed compressed retired
  · exact ⟨regs.pc,regs.gprs⟩
  · intro a seen
    rw [mem]
    exact view.ram a seen

theorem enter_scheduled_child {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (platform : PeerPlatform layout ordinary entered initial)
    (linked : LinkedImage) (kind : Target) (atSite : s.pc = callPC linked kind)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0) (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(edge linked kind).instr] out ∧
      VirtualState layout out (enteredState linked kind s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch,_⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out,ran,mapped,kept,_,storage,effects⟩ := enter_actual_child linked kind atSite loaded projected
    (platform.native _ (system.trans stable)) fetch executable even
  exact ⟨out,.cons ran storage (.nil out),mapped,stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary),effects⟩

end Discv5.MessageDecrypt.RISCV64
