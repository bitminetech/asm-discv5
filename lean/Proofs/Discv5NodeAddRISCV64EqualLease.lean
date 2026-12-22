import Proofs.Discv5NodeAddRISCV64EndpointLease
import Equal.Discv5ByteEqualRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private theorem equal_code {base a : Address}
    (within : (childCode base .equal).Contains a) : Text base a :=
  ⟨childCode base .equal, by simp [codeRegions], within⟩

theorem equal_frame {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (preserves : Discv5.Model.ByteEqual.RISCV64.Preserves t u) :
    Frame p s u := by
  refine ⟨⟨⟨?_, preserves.tags.trans frame.1.1.tags, preserves.output.trans frame.1.1.effects,
    preserves.counter.trans frame.1.1.cycles, preserves.choice.trans frame.1.1.choices⟩,
    frame.1.2.trans (.same preserves.memory)⟩, ?_⟩
  · intro r kept
    have fixed : Discv5.Model.ByteEqual.RISCV64.writable r = false := by
      cases r <;> first | rfl | contradiction
    exact (preserves.registers r fixed).trans (frame.1.1.registers r kept)
  · intro physical outside
    rw [preserves.memory]
    exact frame.2 physical outside

theorem equal_child_environment {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (left right : Region) (inputs : ∀ a, left.Contains a ∨ right.Contains a → Readable p s a) :
    Discv5.Model.ByteEqual.RISCV64.ReplayEnvironment (view p t) t (childPC base .equal) left right := by
  have codeValid := entry.textValid (childCode base .equal) (by simp [codeRegions])
  have low := entry.codeBelow
  have alignment := entry.alignment
  have below : (7616#64).toNat ≤ base.toNat := by change 7616 ≤ base.toNat; omega
  have childNat : (childPC base .equal).toNat = base.toNat - 7616 := BitVec.toNat_sub_of_le below
  refine ⟨?_, ?_, codeValid, by rw [childNat]; omega⟩
  · refine {
      user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun u proof => entry.platform.profile u (equal_frame frame proof).1.1
      fetchRAM := ?_
      dataRAM := ?_
      addressUnmasked := fun u proof a allowed =>
        entry.platform.addressUnmasked u (equal_frame frame proof).1 a (inputs a allowed)
      status := ?_
      translation := ?_
      executeGrant := fun a within => (entry.platform.execGrant a (equal_code within)).1
      readGrant := fun a within => (entry.platform.readGrant a (inputs a within)).1
    }
    · intro u proof a w width granule _aligned
      have grant := entry.platform.fetchRAM u (equal_frame frame proof).1 a w width
        (fun i hi => equal_code (granule i hi))
      have mapping : view p u = view p t := by unfold view; rw [proof.memory]
      rw [mapping] at grant
      exact grant.ordinary
    · intro u proof a within
      have span : SpanOf (Readable p s) a 1 := by
        intro i hi
        have eq : i = 0 := by omega
        subst i
        simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using inputs a within
      have grant := entry.platform.readRAM u (equal_frame frame proof).1 a 1 (.inl rfl) span (Nat.mod_one _)
      have mapping : view p u = view p t := by unfold view; rw [proof.memory]
      rw [mapping] at grant
      exact grant.ordinary
    · obtain ⟨status, _, inReg, noMPRV, _⟩ := entry.platform.dataProfile t frame.1
      exact ⟨status, inReg, noMPRV⟩
    · intro u proof
      obtain ⟨_, mode, _, _, translate⟩ := entry.platform.dataProfile u (equal_frame frame proof).1
      exact ⟨mode, translate⟩
  · intro i hi
    have fit : i < Discv5.Model.ByteEqual.RISCV64.executableExtent := by
      have len : (Discv5.Model.ByteEqual.RISCV64.linkedBytes).length ≤
          Discv5.Model.ByteEqual.RISCV64.executableExtent := by decide +kernel
      omega
    have inside : (childCode base .equal).Contains (childPC base .equal + BitVec.ofNat 64 i) :=
      Discv5.RISCV64.LinkedFetch.offset_in_region codeValid fit
    exact (code_unchanged entry frame (equal_code inside)).trans (entry.childLoaded .equal i hi)

end Discv5.NodeAdd.RISCV64
