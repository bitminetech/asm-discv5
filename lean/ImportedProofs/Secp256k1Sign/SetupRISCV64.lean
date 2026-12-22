import ImportedProofs.Secp256k1Sign.HashRISCV64

namespace Discv5.IDSign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.MsgFinish.RISCV64 (scalarSite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission NativeEffects PeerPlatform PeerWrite PeerLocalPath SamePermission
  applyPeer frame_widen applyPeer_sys applyPeer_frame applyPeer_view)

def delta (layout : LinkLayout) := BitVec.ofInt 21 (signOffset layout - 0x64)
def targetOffset (layout : LinkLayout) := BitVec.ofInt 64 (signOffset layout)

theorem jump_member (layout : LinkLayout) : signEdge layout ∈ sites layout := by
  simp [sites]

theorem jump_shape (layout : LinkLayout) :
    (signEdge layout).instr = .JAL (delta layout, .Regidx 1) ∧
      (signEdge layout).encoding.width = 4 ∧
      BitVec.ofNat 64 (signEdge layout).offset + (delta layout).signExtend 64 =
        targetOffset layout := by
  cases layout <;> exact ⟨rfl,rfl,rfl⟩

def entryStateAt (layout : LinkLayout) (base : Addr) (s : CPU) : CPU :=
  { (s.put 1 (s.advance 4).pc) with pc := base + targetOffset layout }

theorem retired {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (linked : LinkLayout) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (signEdge linked).offset)
    (bits : instructionBits s.mem s.pc = (signEdge linked).encoding.fetchResult)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + targetOffset linked) 0 = 0#1) :
    ∃ out, stepScalar.run m = .ok (some (signEdge linked).instr) out ∧
      VirtualState layout out (entryStateAt linked base s) ∧
      SystemRegistersAgree m out ∧ out.mem = m.mem ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨form, width, exactOffset⟩ := jump_shape linked
  have fetch := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok (.JAL (delta linked, .Regidx 1)) m) := by
    rw [bits]
    have fromImage := decoded m compressed profile.landing (jump_member linked)
    cases enc : (signEdge linked).encoding with
    | compressed low => simp [enc, Encoding.width] at width
    | base full => simpa [enc, Encoding.decode, Encoding.fetchResult, decodeFetched, form] using fromImage
  have target : s.pc + (delta linked).signExtend 64 = base + targetOffset linked := by
    rw [atSite, BitVec.add_assoc, exactOffset]
  obtain ⟨out, ran, registers, memory, stable, effects⟩ :=
    Discv5.Reseed.RISCV64.retireDirectCall m s view.regs (delta linked) _
      profile.misa (by decide) (target.symm ▸ aligned)
  rw [target] at registers
  refine ⟨out, ?_, ⟨⟨registers.pc, registers.gprs⟩, ?_⟩, stable, memory, RAMFrame.same memory, effects⟩
  · rw [form]
    exact stepScalar_of_fetch fetch parsed compressed ran
  · intro a seen
    rw [memory]
    exact view.ram a seen

def fetches (linked : LinkLayout) (base : Addr) : List Access :=
  Discv5.Reseed.RISCV64.fetchGranules
    (base + BitVec.ofNat 64 (signEdge linked).offset) (signEdge linked).encoding.width

theorem scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (linked : LinkLayout) (base : Addr) (platform : PeerPlatform layout ordinary entered initial)
    (atSite : s.pc = base + BitVec.ofNat 64 (signEdge linked).offset)
    (bits : instructionBits s.mem s.pc = (signEdge linked).encoding.fetchResult)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0)
    (aligned : Sail.BitVec.access (base + targetOffset linked) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(signEdge linked).instr] out ∧
      VirtualState layout out (entryStateAt linked base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ fetches linked base, a.Within layout.observed) := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) projected
  obtain ⟨out, ran, mapped, kept, _, storage, effects⟩ :=
    retired linked base atSite bits projected (platform.native _ (system.trans stable))
      fetch executable even aligned
  refine ⟨out, .cons ran storage (.nil out), mapped, stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary), effects, ?_⟩
  intro a member
  unfold fetches at member
  rw [← atSite] at member
  exact Discv5.IDVerify.RISCV64.observation_within (Discv5.Reseed.RISCV64.grantFetches fetch executable even
    (Discv5.IDVerify.RISCV64.long_instruction_scalar bits) a member)


def setup : List Instruction := [⟨.add 10 0 9,2⟩,⟨.addi 11 2 272,2⟩,⟨.add 12 0 22,2⟩]
def prepared (s : CPU) := setup.foldl (fun t op => op.step t) s

theorem setup_decoded (layout : LinkLayout) :
    (((sites layout).drop 36).take 3).map project = setup.map some := by
  cases layout <;> decide +kernel

theorem dispatch (layout : LinkLayout) (base : Addr) (s : CPU) (pc : s.pc = base + 0x5e#64) :
    let t := entryStateAt layout base (prepared s)
    (prepared s).pc = base + BitVec.ofNat 64 (signEdge layout).offset ∧
    t.pc = base + targetOffset layout ∧ t.reg 1 = base + 0x68#64 ∧ t.reg 2 = s.reg 2 ∧
    t.reg 10 = s.reg 9 ∧ t.reg 11 = s.reg 2 + 272#64 ∧ t.reg 12 = s.reg 22 ∧ t.mem = s.mem := by
  cases layout <;> simp [prepared,setup,entryStateAt,signEdge,scalarSite,Instruction.step,
    CPU.put,CPU.reg,CPU.advance,BitVec.add_assoc,pc]

theorem arguments_ready (layout : LinkLayout) (base : Addr) (s : CPU)
    (pc : s.pc = base + 0x5e#64) {x}
    (input : AtSigner s.mem (s.reg 9) (s.reg 2 + 272#64) x) :
    let t := entryStateAt layout base (prepared s)
    AtSigner t.mem (t.reg 10) (t.reg 11) x := by
  obtain ⟨_,_,_,_,key,hash,_,mem⟩ := dispatch layout base s pc
  dsimp only
  rw [mem,key,hash]
  exact input

end Discv5.IDSign.RISCV64
