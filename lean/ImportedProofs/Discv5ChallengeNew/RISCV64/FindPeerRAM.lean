import Proofs.Discv5NodeAddRISCV64PeerRAM
import ImportedProofs.Discv5ChallengeNew.RISCV64.FindLoans
import Proofs.Discv5SetEndpointRISCV64DataStep

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeFind.RISCV64 (Kept Stable Protected ProtectedPhysical Frame InputData)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)

theorem find_patch_stable {p : Placement} {initial m : RegisterMachine} {phys : Addr}
    (stable : Stable p initial m) (ram : p.ordinary phys) (byte : BitVec 8) :
    Stable p initial (patchRAM m phys byte) := by
  have kept : Kept m (patchRAM m phys byte) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨stable.1.trans kept, stable.2.trans (RAMFrame.insert ram byte)⟩

theorem find_patch_byte {p : Placement} {initial m : RegisterMachine} {base phys : Addr}
    (away : ¬ProtectedPhysical p initial base phys) (byte : BitVec 8) {a : Addr}
    (loan : Protected p initial base a) :
    (view p (patchRAM m phys byte)).byteAt a = (view p m).byteAt a := by
  have distinct : p.physical a ≠ phys := fun h => away ⟨a, loan, h⟩
  have same := Discv5.StoreBE.RISCV64.patchRAM_outside m phys byte (p.physical a).toNat
    (fun h => distinct (BitVec.eq_of_toNat_eq h))
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) same

theorem find_patch_read_word {p : Placement} {initial m : RegisterMachine} {base phys atAddress : Addr}
    (away : ¬ProtectedPhysical p initial base phys) (byte : BitVec 8)
    (loan : ∀ i < 8, Protected p initial base (atAddress + BitVec.ofNat 64 i)) :
    mappedBytes (view p (patchRAM m phys byte)) atAddress 8 = mappedBytes (view p m) atAddress 8 :=
  Discv5.NodeFind.RISCV64.mappedBytes_equal _ _ _ _ (fun i inside => find_patch_byte away byte (loan i inside))

open Discv5.NodeFind.RISCV64 (OwnsPhysical context statePointer context_span callerCode calleeCode)

theorem find_frame_patch_both {p : Placement} {initial m : RegisterMachine} {phys : Addr}
    (frame : Frame p initial m) (ram : p.ordinary phys) (byte : BitVec 8) :
    Frame p (patchRAM initial phys byte) (patchRAM m phys byte) := by
  have same := (find_patch_stable frame.stable ram byte).1
  have kept : Kept (patchRAM initial phys byte) (patchRAM m phys byte) :=
    ⟨same.registers, same.tags, same.effects, same.cycles, same.nondeterminism⟩
  have exterior : RAMFrame p.ordinary (patchRAM initial phys byte) (patchRAM m phys byte) := by
    constructor
    case present =>
      intro a h
      by_cases sameAddr : a = phys
      · subst a
        rw [Discv5.StoreBE.RISCV64.patchRAM_at]
        rfl
      · have ne := fun h => sameAddr (BitVec.eq_of_toNat_eq h)
        rw [Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ ne] at h ⊢
        exact frame.stable.2.present a h
    intro a notRAM
    exact ((find_patch_stable frame.stable ram byte).2 a notRAM).trans
      ((RAMFrame.insert (s := initial) ram byte) a notRAM).symm
  refine ⟨⟨kept, exterior⟩, ?_⟩
  intro a outside
  by_cases same : a = phys
  · subst a
    rw [Discv5.StoreBE.RISCV64.patchRAM_at, Discv5.StoreBE.RISCV64.patchRAM_at]
  · have addressNe := fun h => same (BitVec.eq_of_toNat_eq h)
    rw [Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ addressNe,
      Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ addressNe]
    exact frame.outside a outside

theorem find_patch_state_pointer {p : Placement} {m : RegisterMachine} {base phys : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p m base)
    (away : ¬ProtectedPhysical p m base phys) (byte : BitVec 8) :
    statePointer p (patchRAM m phys byte) = statePointer p m := by
  change mappedBytes (view p (patchRAM m phys byte)) (context m) 8 = _
  exact find_patch_read_word away byte
    (fun i within => Or.inr (Or.inl (Or.inl (context_span entry i within))))

open LeanRV64D.Functions
open Discv5.NodeFind.RISCV64 (Boundary DataBytes tableLoan table target)

theorem find_boundary_patch {p : Placement} {m : RegisterMachine} {base phys : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p m base)
    (ram : p.ordinary phys) (away : ¬ProtectedPhysical p m base phys) (byte : BitVec 8) :
    Boundary p (patchRAM m phys byte) base := by
  have root := find_patch_state_pointer entry away byte
  have tableEq : tableLoan p (patchRAM m phys byte) = tableLoan p m := by
    unfold tableLoan table
    rw [root]
  have bytesEq (a : Addr) : DataBytes p (patchRAM m phys byte) a ↔ DataBytes p m a := by
    unfold DataBytes
    rw [tableEq]
    rfl
  have inputEq (a : Addr) : InputData p (patchRAM m phys byte) a ↔ InputData p m a := by
    unfold InputData
    rw [bytesEq]
    rfl
  have stable (s : RegisterMachine) (running : Stable p (patchRAM m phys byte) s) : Stable p m s := by
    have regs : Kept m s :=
      ⟨running.1.registers, running.1.tags, running.1.effects, running.1.cycles, running.1.nondeterminism⟩
    exact ⟨regs, (RAMFrame.insert (s := m) ram byte).trans running.2⟩
  refine
    { user := entry.platform.user
      profile := fun s h => entry.platform.profile s (stable s h)
      fetchRam := fun s h => entry.platform.fetchRam s (stable s h)
      bytesRam := fun s h a loan => entry.platform.bytesRam s (stable s h) a ((bytesEq a).mp loan)
      contextRam := fun s h => entry.platform.contextRam s (stable s h)
      stackReadRam := fun s h => entry.platform.stackReadRam s (stable s h)
      stackWriteRam := fun s h => entry.platform.stackWriteRam s (stable s h)
      readAddress := fun s h a loan => entry.platform.readAddress s (stable s h) a
        (loan.imp (inputEq a).mp id)
      dataProfile := fun s h => entry.platform.dataProfile s (stable s h)
      execGrant := entry.platform.execGrant
      readGrant := fun a loan => entry.platform.readGrant a (loan.imp (inputEq a).mp id)
      writeGrant := entry.platform.writeGrant
      normal := entry.platform.normal
      contiguous := entry.platform.contiguous
      disjoint := fun a b loan => entry.platform.disjoint a b (loan.imp id (inputEq a).mp)
      distinct := entry.platform.distinct }

theorem find_entry_patch {p : Placement} {m : RegisterMachine} {base phys : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p m base)
    (ram : p.ordinary phys) (away : ¬ProtectedPhysical p m base phys) (byte : BitVec 8) :
    Discv5.NodeFind.RISCV64.Entry p (patchRAM m phys byte) base := by
  have root := find_patch_state_pointer entry away byte
  have inputEq (a : Addr) : InputData p (patchRAM m phys byte) a ↔ InputData p m a := by
    unfold InputData DataBytes tableLoan table
    rw [root]
    rfl
  refine
    { pc := entry.pc
      alignment := entry.alignment
      callerValid := entry.callerValid
      calleeValid := entry.calleeValid
      calleeBelow := entry.calleeBelow
      callerLoaded := ?_
      calleeLoaded := ?_
      codeApart := entry.codeApart
      stackReg := entry.stackReg
      stackAligned := entry.stackAligned
      stackLower := entry.stackLower
      stackApart := fun a held => ⟨(entry.stackApart a held).1,
        fun loan => (entry.stackApart a held).2 ((inputEq a).mp loan)⟩
      contextReg := entry.contextReg
      rightReg := entry.rightReg
      contextValid := entry.contextValid
      tableValid := by rw [root]; exact entry.tableValid
      needleValid := entry.needleValid
      contextAligned := entry.contextAligned
      linkReg := entry.linkReg
      linkAligned := entry.linkAligned
      linkExecutable := entry.linkExecutable
      linkApart := entry.linkApart
      saved := entry.saved
      platform := find_boundary_patch entry ram away byte }
  · intro i inside
    have extent : i < 120 := by
      change i < 118 at inside
      omega
    have cell := Discv5.Model.ByteEqual.RISCV64.region_contains_offset (callerCode base)
      entry.callerValid i extent
    exact (find_patch_byte away byte (.inl (.inl cell))).trans (entry.callerLoaded i inside)
  · intro i inside
    have extent : i < 36 := by
      change i < 34 at inside
      omega
    have cell := Discv5.Model.ByteEqual.RISCV64.region_contains_offset (calleeCode base)
      entry.calleeValid i extent
    exact (find_patch_byte away byte (.inl (.inr cell))).trans (entry.calleeLoaded i inside)

open Sail.ConcurrencyInterfaceV1 PreSail
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_patch read_gpr_known assignGPR_patch
  load_word_result load_byte_result store_word_result word_vmem_from_RAM)
open Discv5.RISCV64.LinuxRAM (byte_vmem_from_RAM)
open Discv5.NodeAdd.RISCV64 (writeRAM_patch)

theorem find_word_read {p : Placement} {initial m : RegisterMachine} {base : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) (stable : Stable p initial m)
    (src : regidx) (origin : Addr) (imm : BitVec 12) (known : decodeGPR m src = some origin)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (grant : (origin + imm.signExtend 64 = context initial) ∨
      Discv5.RISCV64.LinuxRAM.Span (Discv5.NodeFind.RISCV64.stack initial) (origin + imm.signExtend 64) 8) :
    (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run m =
      .ok (.Ok (mappedBytes (view p m) (origin + imm.signExtend 64) 8)) m := by
  let addr := origin + imm.signExtend 64
  have ram : Discv5.RISCV64.LinuxRAM.ReadAt (view p m) m addr (p.physical addr) 8 (.Load .Data) := by
    rcases grant with atContext | atStack
    · change addr = context initial at atContext
      rw [atContext]
      exact entry.platform.contextRam m stable
    · exact entry.platform.stackReadRam m stable addr atStack aligned
  have readable : InputData p initial addr ∨ (Discv5.NodeFind.RISCV64.stack initial).Contains addr := by
    rcases grant with atContext | atStack
    · left
      left
      change addr = context initial at atContext
      rw [atContext]
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using context_span entry 0 (by decide)
    · right
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using atStack 0 (by decide)
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile m stable
  have user := (stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram.ordinary aligned
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) m := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      read_gpr_known _ _ _ known, entry.platform.readAddress m stable addr readable, addr]
  simp only [EStateM.run] at address low
  simp only [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, address, low, addr]

theorem find_word_load_commutes {p : Placement} {initial m out : RegisterMachine} {base phys : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) (stable : Stable p initial m)
    (ram : p.ordinary phys) (away : ¬ProtectedPhysical p initial base phys) (byte : BitVec 8)
    (src dst : regidx) (origin : Addr) (imm : BitVec 12) (known : decodeGPR m src = some origin)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (grant : (origin + imm.signExtend 64 = context initial) ∨
      Discv5.RISCV64.LinuxRAM.Span (Discv5.NodeFind.RISCV64.stack initial) (origin + imm.signExtend 64) 8)
    (effect : (execute_LOAD imm src dst false 8).run m = .ok (.Retire_Success ()) out) :
    (execute_LOAD imm src dst false 8).run (patchRAM m phys byte) =
      .ok (.Retire_Success ()) (patchRAM out phys byte) := by
  let addr := origin + imm.signExtend 64
  have contents : mappedBytes (view p (patchRAM m phys byte)) addr 8 = mappedBytes (view p m) addr 8 := by
    apply find_patch_read_word away byte
    intro i inside
    rcases grant with here | here
    · change addr = context initial at here
      rw [here]
      exact .inr (.inl (.inl (context_span entry i inside)))
    · exact .inr (.inr (here i inside))
  have old := find_word_read entry stable src origin imm known aligned grant
  have new := find_word_read entry (find_patch_stable stable ram byte) src origin imm
    ((decodeGPR_patch m src phys byte).trans known) aligned grant
  change (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run (patchRAM m phys byte) =
    .ok (.Ok (mappedBytes (view p (patchRAM m phys byte)) addr 8)) (patchRAM m phys byte) at new
  rw [contents] at new
  have oldResult := load_word_result imm src dst _ old
  have patchedResult := load_word_result imm src dst _ new
  rw [(EStateM.Result.ok.inj (effect.symm.trans oldResult)).2]
  exact patchedResult.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (assignGPR_patch _ _ _ _ _))

theorem find_byte_read {p : Placement} {initial m : RegisterMachine} {base : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) (stable : Stable p initial m)
    (src : regidx) (origin : Addr) (imm : BitVec 12) (known : decodeGPR m src = some origin)
    (grant : DataBytes p initial (origin + imm.signExtend 64)) :
    (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run m =
      .ok (.Ok ((view p m).byteAt (origin + imm.signExtend 64))) m := by
  let addr := origin + imm.signExtend 64
  have ram := (entry.platform.bytesRam m stable addr grant).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile m stable
  have user := (stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 1).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) m := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      read_gpr_known _ _ _ known, entry.platform.readAddress m stable addr (.inl (.inr grant)), addr]
  simp only [EStateM.run] at address low
  simp only [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, address, low, addr]

theorem find_byte_load_commutes {p : Placement} {initial m out : RegisterMachine} {base phys : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) (stable : Stable p initial m)
    (ram : p.ordinary phys) (away : ¬ProtectedPhysical p initial base phys) (byte : BitVec 8)
    (src dst : regidx) (origin : Addr) (imm : BitVec 12) (known : decodeGPR m src = some origin)
    (grant : DataBytes p initial (origin + imm.signExtend 64))
    (effect : (execute_LOAD imm src dst true 1).run m = .ok (.Retire_Success ()) out) :
    (execute_LOAD imm src dst true 1).run (patchRAM m phys byte) =
      .ok (.Retire_Success ()) (patchRAM out phys byte) := by
  have contents : (view p (patchRAM m phys byte)).byteAt (origin + imm.signExtend 64) =
      (view p m).byteAt (origin + imm.signExtend 64) :=
    find_patch_byte away byte (.inr (.inl (.inr grant)))
  have old := find_byte_read entry stable src origin imm known grant
  have new := find_byte_read entry (find_patch_stable stable ram byte) src origin imm
    ((decodeGPR_patch m src phys byte).trans known) grant
  rw [contents] at new
  have oldResult := load_byte_result imm src dst _ old
  have patchedResult := load_byte_result imm src dst _ new
  rw [(EStateM.Result.ok.inj (effect.symm.trans oldResult)).2]
  exact patchedResult.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
    (assignGPR_patch _ _ _ _ _))

theorem find_word_store_commutes {p : Placement} {initial m out : RegisterMachine} {base phys : Addr}
    (entry : Discv5.NodeFind.RISCV64.Entry p initial base) (stable : Stable p initial m)
    (ram : p.ordinary phys) (away : ¬ProtectedPhysical p initial base phys) (byte : BitVec 8)
    (src dst : regidx) (origin value : Addr) (imm : BitVec 12)
    (pointer : decodeGPR m dst = some origin) (word : decodeGPR m src = some value)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (grant : Discv5.RISCV64.LinuxRAM.Span (Discv5.NodeFind.RISCV64.stack initial) (origin + imm.signExtend 64) 8)
    (effect : (execute_STORE imm src dst 8).run m = .ok (.Retire_Success ()) out) :
    (execute_STORE imm src dst 8).run (patchRAM m phys byte) =
      .ok (.Retire_Success ()) (patchRAM out phys byte) := by
  let addr := origin + imm.signExtend 64
  have old := store_word_result src dst imm (entry.platform.stackWriteRam m stable addr grant aligned)
    aligned pointer word rfl
  have new := store_word_result src dst imm
    (entry.platform.stackWriteRam _ (find_patch_stable stable ram byte) addr grant aligned)
    aligned ((decodeGPR_patch m dst phys byte).trans pointer) ((decodeGPR_patch m src phys byte).trans word) rfl
  have distinct (i : Nat) (inside : i < 8) : p.physical addr + BitVec.ofNat 64 i ≠ phys := by
    rw [← entry.platform.contiguous addr grant aligned i inside]
    exact fun eq => away ⟨_, .inr (.inr (grant i inside)), eq⟩
  rw [(EStateM.Result.ok.inj (effect.symm.trans old)).2]
  exact new.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
    (writeRAM_patch m (p.physical addr) phys byte 8 value distinct))

end Discv5.ChallengeNew.RISCV64
