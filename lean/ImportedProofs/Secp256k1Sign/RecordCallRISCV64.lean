import ImportedProofs.Secp256k1Sign.RecordCodeRISCV64
import ImportedProofs.Secp256k1Sign.SetupRISCV64
import Proofs.Discv5IDVerifyRISCV64LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.RecordBuild.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

def callSite (layout : LinkLayout) : Edge → Site
  | .sequence => scalarSite 0x24 0xf0dfe0ef (.JAL (-0x10f4,.Regidx 1))
  | .key => scalarSite 0x4a 0xe77fe0ef (.JAL (-0x118a,.Regidx 1))
  | .value => scalarSite 0x56 0xe6bfe0ef (.JAL (-0x1196,.Regidx 1))
  | .contentHeader => scalarSite 0x7a 0xdf7fe0ef (.JAL (-0x120a,.Regidx 1))
  | .contentCopy => scalarSite 0x82 0xd0ffe0ef (.JAL (-0x12f2,.Regidx 1))
  | .digest => scalarSite 0x98 0xee9fe0ef (.JAL (-0x1118,.Regidx 1))
  | .sign => signEdge layout
  | .recordHeader => scalarSite 0xc0 0xdb1fe0ef (.JAL (-0x1250,.Regidx 1))
  | .signature => scalarSite 0xcc 0xdf5fe0ef (.JAL (-0x120c,.Regidx 1))
  | .payload => scalarSite 0xd4 0xcbdfe0ef (.JAL (-0x1344,.Regidx 1))
  | .publish => scalarSite 0xf4 0xc9dfe0ef (.JAL (-0x1364,.Regidx 1))

def delta (layout : LinkLayout) (e : Edge) : BitVec 21 :=
  BitVec.ofInt 21 (targetOffset layout e - site e)

def relative (layout : LinkLayout) (e : Edge) : Addr :=
  BitVec.ofInt 64 (targetOffset layout e)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem member (edge : Edge) (layout : LinkLayout) :
    callSite layout edge ∈ sites layout := by
  rw [List.mem_iff_getElem]
  cases edge with
  | sequence => exact ⟨17,by change 17 < 94; decide +kernel,rfl⟩
  | key => exact ⟨27,by change 27 < 94; decide +kernel,rfl⟩
  | value => exact ⟨30,by change 30 < 94; decide +kernel,rfl⟩
  | contentHeader => exact ⟨41,by change 41 < 94; decide +kernel,rfl⟩
  | contentCopy => exact ⟨44,by change 44 < 94; decide +kernel,rfl⟩
  | digest => exact ⟨50,by change 50 < 94; decide +kernel,rfl⟩
  | sign => exact ⟨54,by change 54 < 94; decide +kernel,rfl⟩
  | recordHeader => exact ⟨62,by change 62 < 94; decide +kernel,rfl⟩
  | signature => exact ⟨65,by change 65 < 94; decide +kernel,rfl⟩
  | payload => exact ⟨68,by change 68 < 94; decide +kernel,rfl⟩
  | publish => exact ⟨77,by change 77 < 94; decide +kernel,rfl⟩

theorem shape (edge : Edge) (layout : LinkLayout) :
    (callSite layout edge).instr = .JAL (delta layout edge, .Regidx 1) ∧
      (callSite layout edge).encoding.width = 4 ∧
      BitVec.ofNat 64 (callSite layout edge).offset + (delta layout edge).signExtend 64 =
        relative layout edge := by
  cases layout <;> cases edge <;> exact ⟨rfl, rfl, rfl⟩

def entryState (edge : Edge) (layout : LinkLayout) (base : Addr) (s : CPU) : CPU :=
  { (s.put 1 (s.advance 4).pc) with pc := base + relative layout edge }

theorem retired {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (edge : Edge) (linked : LinkLayout) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite linked edge).offset)
    (bits : instructionBits s.mem s.pc = (callSite linked edge).encoding.fetchResult)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + relative linked edge) 0 = 0#1) :
    ∃ out, stepScalar.run m = .ok (some (callSite linked edge).instr) out ∧
      VirtualState layout out (entryState edge linked base s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨form, width, exactOffset⟩ := shape edge linked
  have fetch := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (delta linked edge, .Regidx 1)) m) := by
    rw [bits]
    have fromImage := decoded m compressed (run_currentlyEnabled_mul m profile.misa)
      ⟨true,run_currentlyEnabled_zmmul m profile.misa⟩ profile.landing (member edge linked)
    cases enc : (callSite linked edge).encoding with
    | compressed low => simp [enc, Encoding.width] at width
    | base full => simpa [enc, Encoding.decode, Encoding.fetchResult, decodeFetched, form] using fromImage
  have target : s.pc + (delta linked edge).signExtend 64 = base + relative linked edge := by
    rw [atSite, BitVec.add_assoc, exactOffset]
  obtain ⟨out, ran, registers, memory, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (delta linked edge) _
      profile.misa (by decide) (target.symm ▸ aligned)
  rw [target] at registers
  refine ⟨out, ?_, ⟨⟨registers.pc, registers.gprs⟩, ?_⟩, stable, memory, RAMFrame.same memory, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetch parsed compressed ran
  · intro a seen
    rw [memory]
    exact view.ram a seen

def fetches (edge : Edge) (linked : LinkLayout) (base : Addr) : List Access :=
  Discv5.Reseed.RISCV64.fetchGranules
    (base + BitVec.ofNat 64 (callSite linked edge).offset) (callSite linked edge).encoding.width

theorem scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (edge : Edge) (linked : LinkLayout) (base : Addr) (platform : PeerPlatform layout ordinary entered initial)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite linked edge).offset)
    (bits : instructionBits s.mem s.pc = (callSite linked edge).encoding.fetchResult)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + relative linked edge) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(callSite linked edge).instr] out ∧
      VirtualState layout out (entryState edge linked base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ fetches edge linked base, a.Within layout.observed) := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out, ran, mapped, kept, _, storage, effects⟩ :=
    retired edge linked base atSite bits projected (platform.native _ (system.trans stable))
      fetch executable even aligned
  refine ⟨out, .cons ran storage (.nil out), mapped, stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary), effects, ?_⟩
  intro a member
  unfold fetches at member
  rw [← atSite] at member
  exact observation_within (Discv5.Reseed.RISCV64.grantFetches fetch executable even
    (long_instruction_scalar bits) a member)

end Discv5.RecordBuild.RISCV64
