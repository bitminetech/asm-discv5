import ImportedProofs.Secp256k1Sign.InitCodeRISCV64
import ImportedProofs.Secp256k1Sign.SetupRISCV64
import Proofs.Discv5IDVerifyRISCV64LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.Init.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

def callSite (l : LinkLayout) : Edge → Site
  | .stage => scalarSite 50 0xb8ffe0ef (.JAL (-5234, .Regidx 1))
  | .publicKey => publicKeyEdge l
  | .secret => scalarSite 80 0xb51fe0ef (.JAL (-5296, .Regidx 1))
  | .decompress => decompressEdge l
  | .hash => scalarSite 102 0xd2bfe0ef (.JAL (-4822, .Regidx 1))
  | .reseed => scalarSite 194 0xddffe0ef (.JAL (-4642, .Regidx 1))
  | .identity => scalarSite 236 0xc25ff0ef (.JAL (-988, .Regidx 1))
  | .publicEntry => scalarSite 260 0xc0dff0ef (.JAL (-1012, .Regidx 1))
  | .endpoint => scalarSite 270 0xe23ff0ef (.JAL (-478, .Regidx 1))
  | .build => scalarSite 276 0xcfdff0ef (.JAL (-772, .Regidx 1))
  | .publish => scalarSite 292 0xa7dfe0ef (.JAL (-5508, .Regidx 1))
  | .clear => scalarSite 304 0xa91fe0ef (.JAL (-5488, .Regidx 1))

def delta (l : LinkLayout) (e : Edge) : BitVec 21 := BitVec.ofInt 21 (targetOffset l e - site e)
def relative (l : LinkLayout) (e : Edge) : Addr := BitVec.ofInt 64 (targetOffset l e)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable (l : LinkLayout)

theorem member (edge : Edge) : callSite l edge ∈ sites l := by
  rw [List.mem_iff_getElem]
  cases edge with
  | stage => exact ⟨22,by change 22 < 116; decide +kernel,rfl⟩
  | publicKey => exact ⟨25,by change 25 < 116; decide +kernel,rfl⟩
  | secret => exact ⟨32,by change 32 < 116; decide +kernel,rfl⟩
  | decompress => exact ⟨34,by change 34 < 116; decide +kernel,rfl⟩
  | hash => exact ⟨39,by change 39 < 116; decide +kernel,rfl⟩
  | reseed => exact ⟨64,by change 64 < 116; decide +kernel,rfl⟩
  | identity => exact ⟨76,by change 76 < 116; decide +kernel,rfl⟩
  | publicEntry => exact ⟨83,by change 83 < 116; decide +kernel,rfl⟩
  | endpoint => exact ⟨86,by change 86 < 116; decide +kernel,rfl⟩
  | build => exact ⟨88,by change 88 < 116; decide +kernel,rfl⟩
  | publish => exact ⟨94,by change 94 < 116; decide +kernel,rfl⟩
  | clear => exact ⟨97,by change 97 < 116; decide +kernel,rfl⟩

theorem location (e : Edge) : (callSite l e).offset = site e := by cases e <;> cases l <;> rfl

theorem shape (edge : Edge) :
    (callSite l edge).instr = .JAL (delta l edge, .Regidx 1) ∧
      (callSite l edge).encoding.width = 4 ∧
      BitVec.ofNat 64 (callSite l edge).offset + (delta l edge).signExtend 64 =
        relative l edge := by
  cases edge <;> cases l <;> exact ⟨rfl, rfl, rfl⟩

def entryState (edge : Edge) (base : Addr) (s : CPU) : CPU :=
  { (s.put 1 (s.advance 4).pc) with pc := base + relative l edge }

theorem retired {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (edge : Edge) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite l edge).offset)
    (bits : instructionBits s.mem s.pc = (callSite l edge).encoding.fetchResult)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + relative l edge) 0 = 0#1) :
    ∃ out, stepScalar.run m = .ok (some (callSite l edge).instr) out ∧
      VirtualState layout out (entryState l edge base s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨form, width, exactOffset⟩ := shape l edge
  have fetch := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (delta l edge, .Regidx 1)) m) := by
    rw [bits]
    have fromImage := decoded m compressed profile.landing (member l edge)
    cases enc : (callSite l edge).encoding with
    | compressed low => simp [enc, Encoding.width] at width
    | base full => simpa [enc, Encoding.decode, Encoding.fetchResult, decodeFetched, form] using fromImage
  have target : s.pc + (delta l edge).signExtend 64 = base + relative l edge := by
    rw [atSite, BitVec.add_assoc, exactOffset]
  obtain ⟨out, ran, registers, memory, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (delta l edge) _
      profile.misa (by decide) (target.symm ▸ aligned)
  rw [target] at registers
  refine ⟨out, ?_, ⟨⟨registers.pc, registers.gprs⟩, ?_⟩, stable, memory, RAMFrame.same memory, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetch parsed compressed ran
  · intro a seen
    rw [memory]
    exact view.ram a seen

def fetches (edge : Edge) (base : Addr) : List Access :=
  Discv5.Reseed.RISCV64.fetchGranules
    (base + BitVec.ofNat 64 (callSite l edge).offset) (callSite l edge).encoding.width

theorem scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (edge : Edge) (base : Addr) (platform : PeerPlatform layout ordinary entered initial)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite l edge).offset)
    (bits : instructionBits s.mem s.pc = (callSite l edge).encoding.fetchResult)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + relative l edge) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(callSite l edge).instr] out ∧
      VirtualState layout out (entryState l edge base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ fetches l edge base, a.Within layout.observed) := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out, ran, mapped, kept, _, storage, effects⟩ :=
    retired l edge base atSite bits projected (platform.native _ (system.trans stable))
      fetch executable even aligned
  refine ⟨out, .cons ran storage (.nil out), mapped, stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary), effects, ?_⟩
  intro a member
  unfold fetches at member
  rw [← atSite] at member
  exact observation_within (Discv5.Reseed.RISCV64.grantFetches fetch executable even
    (long_instruction_scalar bits) a member)

end Discv5.Init.RISCV64
