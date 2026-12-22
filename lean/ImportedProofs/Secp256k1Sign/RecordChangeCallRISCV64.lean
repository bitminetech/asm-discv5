import ImportedProofs.Secp256k1Sign.RecordChangeCodeRISCV64
import ImportedProofs.Secp256k1Sign.SetupRISCV64
import Proofs.Discv5IDVerifyRISCV64LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.RecordChange.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

def callSite : Call → Site
  | .save => scalarSite 56 0xae8fc0ef (.JAL (-0x3d18, .Regidx 1))
  | .endpoint => scalarSite 76 0xe64fd0ef (.JAL (-0x299c, .Regidx 1))
  | .entry => scalarSite 96 0xc30fd0ef (.JAL (-0x2bd0, .Regidx 1))
  | .build => scalarSite 114 0xd1efd0ef (.JAL (-0x2ae2, .Regidx 1))
  | .emit => scalarSite 122 0xe16fe0ef (.JAL (-0x19ea, .Regidx 1))
  | .restore => scalarSite 148 0xa8cfc0ef (.JAL (-0x3d74, .Regidx 1))

def delta (e : Call) : BitVec 21 := -BitVec.ofNat 21 (distance e + site e)
def relative (e : Call) : Addr := -BitVec.ofNat 64 (distance e)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

theorem member (edge : Call) : callSite edge ∈ sites := by
  rw [List.mem_iff_getElem]
  cases edge with
  | save => exact ⟨23,by change 23 < 69; decide +kernel,rfl⟩
  | endpoint => exact ⟨29,by change 29 < 69; decide +kernel,rfl⟩
  | entry => exact ⟨36,by change 36 < 69; decide +kernel,rfl⟩
  | build => exact ⟨42,by change 42 < 69; decide +kernel,rfl⟩
  | emit => exact ⟨45,by change 45 < 69; decide +kernel,rfl⟩
  | restore => exact ⟨53,by change 53 < 69; decide +kernel,rfl⟩

theorem location (e : Call) : (callSite e).offset = site e := by cases e <;> rfl

theorem shape (edge : Call) :
    (callSite edge).instr = .JAL (delta edge, .Regidx 1) ∧
      (callSite edge).encoding.width = 4 ∧
      BitVec.ofNat 64 (callSite edge).offset + (delta edge).signExtend 64 =
        relative edge := by
  cases edge <;> exact ⟨rfl, rfl, rfl⟩

def entryState (edge : Call) (base : Addr) (s : CPU) : CPU :=
  { (s.put 1 (s.advance 4).pc) with pc := base + relative edge }

theorem retired {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (edge : Call) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite edge).offset)
    (bits : instructionBits s.mem s.pc = (callSite edge).encoding.fetchResult)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + relative edge) 0 = 0#1) :
    ∃ out, stepScalar.run m = .ok (some (callSite edge).instr) out ∧
      VirtualState layout out (entryState edge base s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨form, width, exactOffset⟩ := shape edge
  have fetch := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (delta edge, .Regidx 1)) m) := by
    rw [bits]
    have fromImage := decoded m compressed profile.landing (member edge)
    cases enc : (callSite edge).encoding with
    | compressed low => simp [enc, Encoding.width] at width
    | base full => simpa [enc, Encoding.decode, Encoding.fetchResult, decodeFetched, form] using fromImage
  have target : s.pc + (delta edge).signExtend 64 = base + relative edge := by
    rw [atSite, BitVec.add_assoc, exactOffset]
  obtain ⟨out, ran, registers, memory, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (delta edge) _
      profile.misa (by decide) (target.symm ▸ aligned)
  rw [target] at registers
  refine ⟨out, ?_, ⟨⟨registers.pc, registers.gprs⟩, ?_⟩, stable, memory, RAMFrame.same memory, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetch parsed compressed ran
  · intro a seen
    rw [memory]
    exact view.ram a seen

def fetches (edge : Call) (base : Addr) : List Access :=
  Discv5.Reseed.RISCV64.fetchGranules
    (base + BitVec.ofNat 64 (callSite edge).offset) (callSite edge).encoding.width

theorem scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (edge : Call) (base : Addr) (platform : PeerPlatform layout ordinary entered initial)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite edge).offset)
    (bits : instructionBits s.mem s.pc = (callSite edge).encoding.fetchResult)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + relative edge) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(callSite edge).instr] out ∧
      VirtualState layout out (entryState edge base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ fetches edge base, a.Within layout.observed) := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out, ran, mapped, kept, _, storage, effects⟩ :=
    retired edge base atSite bits projected (platform.native _ (system.trans stable))
      fetch executable even aligned
  refine ⟨out, .cons ran storage (.nil out), mapped, stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary), effects, ?_⟩
  intro a member
  unfold fetches at member
  rw [← atSite] at member
  exact observation_within (Discv5.Reseed.RISCV64.grantFetches fetch executable even
    (long_instruction_scalar bits) a member)

end Discv5.RecordChange.RISCV64
