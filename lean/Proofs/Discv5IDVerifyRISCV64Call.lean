import Proofs.Discv5IDVerifyRISCV64LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.IDVerify.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

inductive Edge where
  | domain | challenge | ephemeral | destination | digest | verify

def Edge.site (layout : LinkLayout) : Edge → Site
  | .domain => scalarSite 0x36 0xefbfe0ef (.JAL (-0x1106, .Regidx 1))
  | .challenge => scalarSite 0x40 0xef1fe0ef (.JAL (-0x1110, .Regidx 1))
  | .ephemeral => scalarSite 0x4a 0xee7fe0ef (.JAL (-0x111a, .Regidx 1))
  | .destination => scalarSite 0x54 0xeddfe0ef (.JAL (-0x1124, .Regidx 1))
  | .digest => scalarSite 0x62 0x8beff0ef (.JAL (-0xf42, .Regidx 1))
  | .verify => verifyEdge layout

def Edge.delta (layout : LinkLayout) : Edge → BitVec 21
  | .domain => -0x1106
  | .challenge => -0x1110
  | .ephemeral => -0x111a
  | .destination => -0x1124
  | .digest => -0xf42
  | .verify => match layout with
    | .linuxNode => 0x7580
    | .linuxRunner => 0x70e0

def Edge.targetOffset (layout : LinkLayout) : Edge → Addr
  | .digest => -0xee0
  | .verify => match layout with
    | .linuxNode => 0x75f0
    | .linuxRunner => 0x7150
  | _ => -0x10d0

set_option maxRecDepth 15000 in
theorem Edge.member (edge : Edge) (layout : LinkLayout) :
    edge.site layout ∈ sites layout := by
  cases layout <;> cases edge <;> simp [sites, Edge.site]

theorem Edge.shape (edge : Edge) (layout : LinkLayout) :
    (edge.site layout).instr = .JAL (edge.delta layout, .Regidx 1) ∧
      (edge.site layout).encoding.width = 4 ∧
      BitVec.ofNat 64 (edge.site layout).offset + (edge.delta layout).signExtend 64 =
        edge.targetOffset layout := by
  cases layout <;> cases edge <;> exact ⟨rfl, rfl, rfl⟩

def Edge.entryState (edge : Edge) (layout : LinkLayout) (base : Addr) (s : CPU) : CPU :=
  { (s.put 1 (s.advance 4).pc) with pc := base + edge.targetOffset layout }

theorem Edge.retired {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (edge : Edge) (linked : LinkLayout) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (edge.site linked).offset)
    (bits : instructionBits s.mem s.pc = (edge.site linked).encoding.fetchResult)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + edge.targetOffset linked) 0 = 0#1) :
    ∃ out, stepScalar.run m = .ok (some (edge.site linked).instr) out ∧
      VirtualState layout out (edge.entryState linked base s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨form, width, exactOffset⟩ := edge.shape linked
  have fetch := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (edge.delta linked, .Regidx 1)) m) := by
    rw [bits]
    have fromImage := decoded m compressed profile.landing (edge.member linked)
    cases enc : (edge.site linked).encoding with
    | compressed low => simp [enc, Encoding.width] at width
    | base full => simpa [enc, Encoding.decode, Encoding.fetchResult, decodeFetched, form] using fromImage
  have target : s.pc + (edge.delta linked).signExtend 64 = base + edge.targetOffset linked := by
    rw [atSite, BitVec.add_assoc, exactOffset]
  obtain ⟨out, ran, registers, memory, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (edge.delta linked) _
      profile.misa (by decide) (target.symm ▸ aligned)
  rw [target] at registers
  refine ⟨out, ?_, ⟨⟨registers.pc, registers.gprs⟩, ?_⟩, stable, memory, RAMFrame.same memory, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetch parsed compressed ran
  · intro a seen
    rw [memory]
    exact view.ram a seen

def Edge.fetches (edge : Edge) (linked : LinkLayout) (base : Addr) : List Access :=
  Discv5.Reseed.RISCV64.fetchGranules
    (base + BitVec.ofNat 64 (edge.site linked).offset) (edge.site linked).encoding.width

theorem Edge.scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (edge : Edge) (linked : LinkLayout) (base : Addr) (platform : PeerPlatform layout ordinary entered initial)
    (atSite : s.pc = base + BitVec.ofNat 64 (edge.site linked).offset)
    (bits : instructionBits s.mem s.pc = (edge.site linked).encoding.fetchResult)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + edge.targetOffset linked) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(edge.site linked).instr] out ∧
      VirtualState layout out (edge.entryState linked base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ edge.fetches linked base, a.Within layout.observed) := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out, ran, mapped, kept, _, storage, effects⟩ :=
    edge.retired linked base atSite bits projected (platform.native _ (system.trans stable))
      fetch executable even aligned
  refine ⟨out, .cons ran storage (.nil out), mapped, stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary), effects, ?_⟩
  intro a member
  unfold Edge.fetches at member
  rw [← atSite] at member
  exact observation_within (Discv5.Reseed.RISCV64.grantFetches fetch executable even
    (long_instruction_scalar bits) a member)

end Discv5.IDVerify.RISCV64
