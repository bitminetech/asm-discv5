import ImportedProofs.Secp256k1Sign.StepCodeRISCV64
import ImportedProofs.Secp256k1Sign.SetupRISCV64
import Proofs.Discv5IDVerifyRISCV64LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.Step.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.IDVerify.RISCV64 (observation_within long_instruction_scalar)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

def callSite (_l : LinkLayout) : Edge → Site
  | .ownedKey => scalarSite 300 0xc75ff0ef (.JAL (-908,.Regidx 1))
  | .reseed => scalarSite 422 0x95afc0ef (.JAL (-16038,.Regidx 1))
  | .datagram => scalarSite 470 0x97bff0ef (.JAL (-1670,.Regidx 1))
  | .addNode => scalarSite 482 0xa4fff0ef (.JAL (-1458,.Regidx 1))
  | .lookup => scalarSite 498 0x8affe0ef (.JAL (-5970,.Regidx 1))
  | .change => scalarSite 510 0xae3ff0ef (.JAL (-1310,.Regidx 1))
  | .timers => scalarSite 518 0xc2bff0ef (.JAL (-982,.Regidx 1))
  | .wakeup => scalarSite 524 0xd65ff0ef (.JAL (-668,.Regidx 1))

def delta (l : LinkLayout) (e : Edge) : BitVec 21 := BitVec.ofInt 21 (targetOffset l e - site e)
def relative (l : LinkLayout) (e : Edge) : Addr := BitVec.ofInt 64 (targetOffset l e)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable (l : LinkLayout)

theorem member (edge : Edge) : callSite l edge ∈ sites l := by
  rw [List.mem_iff_getElem]
  cases edge with
  | ownedKey => exact ⟨96,by change 96 < 186; decide +kernel,rfl⟩
  | reseed => exact ⟨136,by change 136 < 186; decide +kernel,rfl⟩
  | datagram => exact ⟨151,by change 151 < 186; decide +kernel,rfl⟩
  | addNode => exact ⟨155,by change 155 < 186; decide +kernel,rfl⟩
  | lookup => exact ⟨160,by change 160 < 186; decide +kernel,rfl⟩
  | change => exact ⟨164,by change 164 < 186; decide +kernel,rfl⟩
  | timers => exact ⟨167,by change 167 < 186; decide +kernel,rfl⟩
  | wakeup => exact ⟨169,by change 169 < 186; decide +kernel,rfl⟩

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
    have fromImage := decoded m compressed (run_currentlyEnabled_mul m profile.misa)
      (run_currentlyEnabled_zmmul m profile.misa) profile.landing (member l edge)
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

end Discv5.Step.RISCV64
