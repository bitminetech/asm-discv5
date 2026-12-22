import Proofs.Discv5DeriveKeysRISCV64Replay
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

inductive Edge where
  | ecdh | salt | extract | label | ids | expand

def Edge.offset : Edge → Nat
  | .ecdh => 0x48
  | .salt => 0x70
  | .extract => 0x9c
  | .label => 0xc6
  | .ids => 0xd0
  | .expand => 0x104

def Edge.destinationOffset (layout : LinkLayout) : Edge → Int
  | .ecdh => ecdhOffset layout
  | .extract => extractOffset layout
  | .expand => expandOffset layout
  | .salt | .label | .ids => copyOffset

def Edge.site (layout : LinkLayout) : Edge → Site
  | .ecdh => ecdhEdge layout
  | .salt => scalarSite 0x70 0x8a0ff0ef (.JAL (-3936, .Regidx 1))
  | .extract => extractEdge layout
  | .label => scalarSite 0xc6 0x84aff0ef (.JAL (-4022, .Regidx 1))
  | .ids => scalarSite 0xd0 0x840ff0ef (.JAL (-4032, .Regidx 1))
  | .expand => expandEdge layout

def Edge.delta (layout : LinkLayout) (edge : Edge) : BitVec 21 :=
  BitVec.ofInt 21 (edge.destinationOffset layout - edge.offset)

def Edge.targetOffset (layout : LinkLayout) (edge : Edge) : Addr :=
  BitVec.ofInt 64 (edge.destinationOffset layout)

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

end Discv5.DeriveKeys.RISCV64
