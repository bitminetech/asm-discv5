import Proofs.Discv5IDVerifyRISCV64HashInput
import Proofs.Discv5IDVerifyRISCV64HashRegisters

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission physicalDigest physicalDigest_view
  KeepsEager publicSHAObserve)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (NativeEntry HashNativeRun HashSchedule HashReturn hashReference
  complete_hash_run hashObservations wrapperStack wrapperFrame shaFootprint hash_setup
  hash_tail_run digestKind restoreEntrance restored hashMessage destination SHAAccess ChildResult DigestTrace)

theorem hash_return_view {linked : Discv5.Hash.RISCV64.LinkedImage} {s : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {m final : RegisterMachine} {events : List Access}
    (entry : NativeEntry layout ordinary placement linked s m)
    (schedule : HashSchedule layout ordinary linked s)
    (ran : HashNativeRun layout ordinary linked s schedule m events final) :
    ∃ out, VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ HashReturn s out (hashReference s) := by
  obtain ⟨before, after, replayed, child, raw, footprint, events, setup, digest, ready,
    returned, mapped, stable, ram, result, frame⟩ :=
      complete_hash_run entry.geometry entry.code entry.executable entry.pc entry.count entry.returnEven
        entry.platform entry.view entry.copy (entry.digest.admit entry.geometry) schedule
  have replay : HashNativeRun layout ordinary linked s schedule m
      (hashObservations linked s events) replayed :=
    .performed setup digest ready returned
  rw [ran.deterministic replay]
  exact ⟨_, mapped, stable, ram, result⟩

theorem sha_hash_return_frame {linked : Discv5.Hash.RISCV64.LinkedImage} {s : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {m final : RegisterMachine} {events : List Access}
    (entry : NativeEntry layout ordinary placement linked s m)
    (schedule : HashSchedule layout ordinary linked s)
    (ran : HashNativeRun layout ordinary linked s schedule m events final)
    (sha : s.reg 13 = 0) :
    let child := s
    ∃ out, VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission child out ∧ HashReturn child out (hashReference child) ∧
      out.reg 3 = child.reg 3 ∧ out.reg 4 = child.reg 4 ∧
      (∀ a, ¬(wrapperStack child).Contains a →
        ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
        ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
        out.mem.read8 a = child.mem.read8 a) ∧
      KeepsEager child.mem out.mem := by
  obtain ⟨before, digestChild, setup, inputView, stableInput, frameInput, ready⟩ :=
    hash_setup entry.geometry entry.code entry.executable entry.pc entry.platform entry.view entry.copy schedule.setup
  obtain ⟨access, persistent⟩ := (entry.digest.admit entry.geometry).sha sha digestChild ready
  have digestEntry := SHAAccess.caller access entry.count ready.message
  obtain ⟨after, raw, asts, actual, cost, projected, childResult, childFrame, stableRaw, ramRaw, rawPerm, noLazy, _, _⟩ :=
    sha_eager_projection digestEntry access.fetchTail entry.platform stableInput ready.permissions
      frameInput inputView schedule.shaLength
  let footprint := shaFootprint digestChild
  let observed := publicSHAObserve digestChild (hashMessage s).bytes.size
  have trace : DigestTrace layout ordinary linked s schedule digestChild footprint before raw observed after :=
    .sha sha digestEntry actual cost
  have answer : ChildResult digestChild raw footprint (hashReference s) := by
    rw [hashReference, if_pos sha]
    exact ⟨childResult.pc, childResult.sp, childResult.status, childResult.digest, childFrame, rawPerm⟩
  have branch : digestKind (s.reg 13) = .sha := if_pos sha
  obtain ⟨readyNative, mid, replayed, jump, path, ret, mapped, stable, ram, result, outputMemory⟩ :=
    hash_tail_run (Or.inl branch) entry.platform projected (stableInput.trans stableRaw) (frameInput.trans ramRaw) ready.permissions entry.executable
      entry.geometry entry.returnEven ready.link ready.stack ready.output persistent answer schedule.finish.resume
      schedule.finish.restore schedule.finish.restoreLength schedule.finish.ret
  have replay : HashNativeRun layout ordinary linked s schedule m
      (hashObservations linked s observed) replayed :=
    .performed setup trace ready (.complete jump path ret)
  rw [ran.deterministic replay]
  have footprintExact :
      footprint.stack = ⟨wrapperFrame s - 480#64, 480⟩ ∧
      footprint.output = ⟨s.reg 12, 32⟩ := by
    simp only [footprint, shaFootprint, callerStack, callerOutput, entryStack, ready.stack, ready.output]
    exact ⟨rfl, trivial⟩
  obtain ⟨entryGP, entryTP⟩ := hash_setup_registers entry.geometry entry.code entry.executable entry.pc
    entry.platform entry.view entry.copy schedule.setup setup inputView
  obtain ⟨endGP, endTP⟩ := hash_sha_registers_on_return entry.platform ready stableInput frameInput
    (entry.digest.admit entry.geometry) inputView projected trace sha
  refine ⟨_, mapped, stable, ram, ?_, result, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [outputMemory]
    exact (ready.permissions a).trans (answer.permissions a)
  · exact endGP.trans entryGP
  · exact endTP.trans entryTP
  · intro a outside offStack offOutput
    rw [outputMemory]
    exact (Crypto.ARM64.Imported.read8_of_cell a
      (answer.keeps a (footprintExact.1 ▸ offStack) (footprintExact.2 ▸ offOutput))).trans
      (ready.frame a outside)
  · intro a eager
    rw [outputMemory]
    exact noLazy a (ready.eager a eager)

theorem hash_return_digest_octets {layout : TranslatedMemory} {initial out : CPU}
    {m : RegisterMachine} {input : Input}
    (view : VirtualState layout m out)
    (observed : ∀ i : Fin 32, layout.observed (initial.reg 12 + BitVec.ofNat 64 i.val))
    (digest : physicalDigest layout (initial.reg 12) m = input.digest.map UInt8.toBitVec) :
    octets out.mem (initial.reg 12) 32 = input.digest.toList := by
  have read := (physicalDigest_view view observed).symm.trans digest
  apply List.ext_getElem
  · simp [octets]
  · intro i _ within
    have fit : i < 32 := by simpa using within
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) read
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at byte
    simp [octets]
    exact (congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)

end Discv5.IDVerify.RISCV64
