import ImportedProofs.Secp256k1Sign.WhoCodeRISCV64
import ImportedProofs.Secp256k1Sign.SetupRISCV64
import Proofs.Discv5IDVerifyRISCV64LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.PeerBranch

namespace Discv5.OnWhoareyou.RISCV64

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
  | .findRequest => scalarSite 34 0xa6efe0ef (.JAL (-7570,.Regidx 1))
  | .drawKey => scalarSite 78 0xb43fc0ef (.JAL (-13502,.Regidx 1))
  | .publicKey => publicKeyEdge l
  | .copyLocal => scalarSite 128 0x8b1fc0ef (.JAL (-14160,.Regidx 1))
  | .copyRemote => scalarSite 138 0x8a7fc0ef (.JAL (-14170,.Regidx 1))
  | .derive => scalarSite 178 0xf6efd0ef (.JAL (-10386,.Regidx 1))
  | .sign => scalarSite 210 0x89ffd0ef (.JAL (-10082,.Regidx 1))
  | .copyPoint => scalarSite 236 0x845fc0ef (.JAL (-14268,.Regidx 1))
  | .install => scalarSite 268 0xfe5fd0ef (.JAL (-8220,.Regidx 1))
  | .drawIV => scalarSite 292 0xa6dfc0ef (.JAL (-13716,.Regidx 1))
  | .copyId => scalarSite 308 0xffcfc0ef (.JAL (-14340,.Regidx 1))
  | .storeCounter => scalarSite 320 0x8b1fc0ef (.JAL (-14160,.Regidx 1))
  | .drawTail => scalarSite 332 0xa45fc0ef (.JAL (-13756,.Regidx 1))
  | .copyRecord => scalarSite 386 0xfaefc0ef (.JAL (-14418,.Regidx 1))
  | .message => scalarSite 394 0xc77fe0ef (.JAL (-5002,.Regidx 1))
  | .encode => scalarSite 454 0xbfafd0ef (.JAL (-11270,.Regidx 1))
  | .send => scalarSite 466 0xd9ffd0ef (.JAL (-8802,.Regidx 1))
  | .copyNonce => scalarSite 480 0xf50fc0ef (.JAL (-14512,.Regidx 1))
  | .resend => scalarSite 506 0x026000ef (.JAL (38,.Regidx 1))

def delta (l : LinkLayout) (e : Edge) : BitVec 21 := BitVec.ofInt 21 (targetOffset l e - callOffset e)
def relative (l : LinkLayout) (e : Edge) : Addr := BitVec.ofInt 64 (targetOffset l e)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable (l : LinkLayout)

theorem member (edge : Edge) : callSite l edge ∈ sites l := by
  rw [List.mem_iff_getElem]
  cases edge with
  | findRequest => exact ⟨16,by change 16 < 173; decide +kernel,rfl⟩
  | drawKey => exact ⟨29,by change 29 < 173; decide +kernel,rfl⟩
  | publicKey => exact ⟨36,by change 36 < 173; decide +kernel,rfl⟩
  | copyLocal => exact ⟨43,by change 43 < 173; decide +kernel,rfl⟩
  | copyRemote => exact ⟨46,by change 46 < 173; decide +kernel,rfl⟩
  | derive => exact ⟨58,by change 58 < 173; decide +kernel,rfl⟩
  | sign => exact ⟨68,by change 68 < 173; decide +kernel,rfl⟩
  | copyPoint => exact ⟨75,by change 75 < 173; decide +kernel,rfl⟩
  | install => exact ⟨85,by change 85 < 173; decide +kernel,rfl⟩
  | drawIV => exact ⟨94,by change 94 < 173; decide +kernel,rfl⟩
  | copyId => exact ⟨98,by change 98 < 173; decide +kernel,rfl⟩
  | storeCounter => exact ⟨102,by change 102 < 173; decide +kernel,rfl⟩
  | drawTail => exact ⟨106,by change 106 < 173; decide +kernel,rfl⟩
  | copyRecord => exact ⟨120,by change 120 < 173; decide +kernel,rfl⟩
  | message => exact ⟨123,by change 123 < 173; decide +kernel,rfl⟩
  | encode => exact ⟨141,by change 141 < 173; decide +kernel,rfl⟩
  | send => exact ⟨145,by change 145 < 173; decide +kernel,rfl⟩
  | copyNonce => exact ⟨149,by change 149 < 173; decide +kernel,rfl⟩
  | resend => exact ⟨157,by change 157 < 173; decide +kernel,rfl⟩

theorem location (e : Edge) : (callSite l e).offset = callOffset e := by cases e <;> cases l <;> rfl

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
    have fromImage := wrapperDecoded m compressed profile.landing (member l edge)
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

end Discv5.OnWhoareyou.RISCV64
