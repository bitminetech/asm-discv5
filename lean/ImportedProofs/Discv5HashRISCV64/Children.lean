import ImportedProofs.Discv5HashRISCV64.ExitStage

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 1000000

structure ChildFootprint where
  stack : Crypto.Baseline.Region
  output : Crypto.Baseline.Region

def shaFootprint (s : CPU) : ChildFootprint :=
  ⟨callerStack s,callerOutput s⟩

def keccakFootprint {base : Addr} (call : KeccakVirtualCall base) : ChildFootprint :=
  ⟨call.memory.frame,call.memory.digest⟩

structure ChildResult (before out : CPU) (footprint : ChildFootprint)
    (expected : Nat × Crypto.Reference.Digest) : Prop where
  returns : out.pc = before.reg 1
  stack : out.reg 2 = before.reg 2
  status : out.reg 10 = BitVec.ofNat 64 expected.1
  digest : memoryBytes32 out.mem (before.reg 11) = expected.2.map UInt8.toBitVec
  keeps : ∀ a, ¬footprint.stack.Contains a → ¬footprint.output.Contains a →
    out.mem.cells a = before.mem.cells a
  permissions : SamePermission before out

theorem sha_child_run {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} {base : Addr}
    {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent)
    (tail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (sys : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (view : VirtualState layout m s)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = callSteps message.bytes.size) :
    ∃ final out asts, ObservedPeerSHAPath layout ordinary base m peers asts
      (publicSHAObserve s message.bytes.size) final ∧ asts.length = peers.length ∧
      VirtualState layout final out ∧ ChildResult s out (shaFootprint s) (Crypto.Reference.sha256 message) ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final := by
  obtain ⟨final,out,asts,run,cost,mapped,answer,effects,stable,frame,retained⟩ :=
    observedSHA_call entry tail platform sys permissions metadata view peers ticks
  exact ⟨final,out,asts,run,cost,mapped,⟨answer.pc,answer.sp,answer.status,answer.digest,effects,retained⟩,
    sys.trans stable,metadata.trans frame⟩

theorem keccak_child_run {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    {base : Addr} (call : KeccakVirtualCall base)
    (platform : PeerPlatform layout ordinary m call.view)
    (peers : Nat → Option (PeerWrite layout ordinary))
    (view : VirtualState layout m call.cpu) :
    ∃ final out events,
      VirtualKeccakTrace layout (identitySchedule call.memory.scope.protected) peers 0 call.code.length m call.view events final out ∧
      events.length ≤ 2 * call.code.length ∧
      events = Crypto.Keccak256.RISCV64.observations call.code call.view ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess call.memory.scope (memoryEvent e)) ∧
      (∀ r ∈ Crypto.Keccak256.RISCV64.savedRegisters, out.reg r = call.cpu.reg r) ∧
      VirtualState layout final (restorePermissions call out) ∧
      ChildResult call.cpu (restorePermissions call out) (keccakFootprint call)
        (Crypto.Reference.keccak256 call.message) ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  obtain ⟨out,final,events,trace,cost,answer,granted,equal,mapped,stable,frame,_,outside⟩ :=
    actual_keccak_physical call platform peers (logical_keccak_view call view)
  refine ⟨final,out,events,trace,cost,equal,granted,answer.abi,restored_keccak_view mapped outside,?_,stable,frame⟩
  exact ⟨answer.returns,answer.sp,answer.status,restored_keccak_digest answer outside,
    fun a offFrame offDigest => restored_keccak_cells call out a offFrame offDigest,
    restored_keccak_permissions call out⟩

end Discv5.Hash.RISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 1800000
set_option maxRecDepth 1000000

structure OuterLive (linked : LinkedImage) (start child : CPU) (footprint : ChildFootprint) : Prop where
  code : WrapperLoaded linked (wrappedAddress linked) child.mem
  codeApart : ∀ j < (image linked).length,
    ¬footprint.stack.Contains (wrappedAddress linked + BitVec.ofNat 64 j) ∧
    ¬footprint.output.Contains (wrappedAddress linked + BitVec.ofNat 64 j)
  slots : ∀ u ∈ saveLocations, child.mem.read64 (wrapperFrame start + BitVec.ofNat 64 u.2) = start.reg u.1
  slotsRead : ∀ u ∈ saveLocations, child.mem.canRead (wrapperFrame start + BitVec.ofNat 64 u.2) 8 = true
  slotsApart : ∀ u ∈ saveLocations, ∀ j < 8,
    ¬footprint.stack.Contains (wrapperFrame start + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 j) ∧
    ¬footprint.output.Contains (wrapperFrame start + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 j)

theorem ChildResult.preserves_live {linked : LinkedImage} {start child out : CPU} {footprint : ChildFootprint}
    {expected : Nat × Crypto.Reference.Digest}
    (live : OuterLive linked start child footprint) (result : ChildResult child out footprint expected) :
    WrapperLoaded linked (wrappedAddress linked) out.mem ∧
    (∀ u ∈ saveLocations, out.mem.read64 (wrapperFrame start + BitVec.ofNat 64 u.2) = start.reg u.1) ∧
    (∀ u ∈ saveLocations, out.mem.canRead (wrapperFrame start + BitVec.ofNat 64 u.2) 8 = true) := by
  have slotCells (u : Reg × Nat) (hu : u ∈ saveLocations) (j : Nat) (hj : j < 8) :
      out.mem.cells (wrapperFrame start + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 j) =
        child.mem.cells (wrapperFrame start + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 j) :=
    result.keeps _ (live.slotsApart u hu j hj).1 (live.slotsApart u hu j hj).2
  refine ⟨?_,?_,?_⟩
  · intro j taken
    have apart := live.codeApart j taken
    rw [Crypto.ARM64.Imported.read8_of_cell _ (result.keeps _ apart.1 apart.2)]
    exact live.code j taken
  · intro u hu
    rw [read64_of_bytes _ _ _ (fun j => Crypto.ARM64.Imported.read8_of_cell _ (slotCells u hu j.val j.isLt))]
    exact live.slots u hu
  · intro u hu
    rw [Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ (slotCells u hu)]
    exact live.slotsRead u hu

end Discv5.Hash.RISCV64
