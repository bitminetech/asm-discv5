import ImportedProofs.Secp256k1Sign.RecordChangeBlocksRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  NativeEffects SamePermission applyPeer)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

def part : Block → Segment ⊕ Call
  | .enter => .inl .enter
  | .select => .inl .select
  | .endpoint => .inl .endpoint
  | .join => .inl .join
  | .entry => .inl .entry
  | .check => .inl .check
  | .increment => .inl .increment
  | .build => .inl .build
  | .status => .inl .status
  | .emit => .inl .emit
  | .done => .inl .done
  | .decrement => .inl .decrement
  | .restore => .inl .restore
  | .exit => .inl .exit
  | .call e => .inr e

def observation (base : Addr) (s : CPU) (b : Block) :=
  match part b with
  | .inl seg => wrapperObservations s seg.code
  | .inr c => fetches c base

def SameInputs (s t : CPU) (b : Block) :=
  match part b with
  | .inl seg => seg.SameInputs s t
  | .inr _ => True

theorem block_public {s t : CPU} (base : Addr) (b : Block)
    (pc : s.pc = t.pc) (same : SameInputs s t b) :
    observation base s b = observation base t b := by
  unfold observation
  unfold SameInputs at same
  cases h : part b with
  | inl seg => rw [h] at same; exact seg.public pc same
  | inr => rfl

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} {base : Addr}

theorem Segment.run (seg : Segment) (loader : CallerCode base s)
    (atSite : s.pc = base + BitVec.ofNat 64 seg.offset)
    (allowed : ∀ a ∈ seg.operands s, a.permitted s.mem = true)
    (platform : PeerPlatform layout ordinary entered initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = seg.code.length) :
    ∃ out, ScheduledLocal layout ordinary base m peers seg.code (wrapperObservations s seg.code) out ∧
      VirtualState layout out (applyArgs seg.ops s) ∧ SystemRegistersAgree m out ∧
      RAMFrame ordinary m out ∧ NativeEffects m out := by
  obtain ⟨out,steps,post,sys,keep⟩ :=
    (seg.execution loader atSite allowed).scheduled platform view system permissions ram peers ticks
  exact ⟨out,steps,post,sys,keep,steps.nativeEffects⟩

theorem call_run (c : Call) (loader : CallerCode base s)
    (atSite : s.pc = base + BitVec.ofNat 64 (site c))
    (platform : PeerPlatform layout ordinary entered initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m)
    (aligned : Sail.BitVec.access (base + relative c) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(callSite c).instr] out ∧
      VirtualState layout out (entryState c base s) ∧ SystemRegistersAgree m out ∧
      RAMFrame ordinary m out ∧ NativeEffects m out ∧
      (∀ a ∈ observation base s (.call c), a.Within layout.observed) := by
  obtain ⟨even,fetch,bits⟩ := loader.instructions _ (member c)
  have pc : s.pc = base + BitVec.ofNat 64 (callSite c).offset := by rw [location,atSite]
  have same : ({s with pc := base + BitVec.ofNat 64 (callSite c).offset} : CPU) = s := by rw [← pc]
  obtain ⟨out,steps,post,sys,keep,effects,reads⟩ :=
    scheduled c base platform pc (by rw [pc];exact bits) view system permissions ram
      (same ▸ fetch) (pc ▸ even) aligned peer
  exact ⟨out,steps,post,sys,keep,(Reseed.RISCV64.applyPeer_effects _ _).trans effects,reads⟩

end Discv5.RecordChange.RISCV64
