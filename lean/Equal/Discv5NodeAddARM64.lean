import Requirements.Discv5NodeAddARM64
import Proofs.Discv5NodeAddARM64StackClosure
import Proofs.Discv5NodeAddARM64Timer
import Proofs.Discv5NodeAddARM64Ambient
import Proofs.Discv5NodeAddARM64X18
import Equal.Discv5ENREndpointARM64
import Equal.Discv5ByteEqualARM64
import Equal.Discv5NodeFindARM64
import Equal.Discv5IPFitsARM64
import Equal.Discv5BucketARM64
import Equal.Discv5NodeCountARM64
import Equal.Discv5ZeroARM64
import Equal.Discv5CopyARM64

namespace ARM64.discv5_node_add
open Arm64 Discv5.Baseline Discv5.NodeAdd Discv5.NodeAdd.ARM64

private theorem children : CheckedChildren :=
  ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
    ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
    ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
    ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩

theorem equal : Equal requirements where
  reference := by
    intro s u enr entry run returned
    obtain ⟨_, executed⟩ := native_first_return_spec entry children run returned
    refine ⟨executed.value, ?_, ?_, ?_, ?_, ?_⟩
    · intro i marker bucket ep decision
      simpa [incomingSequence,recordLengthWord,recordLength] using
        native_install_fields entry children run returned decision
    · intro i ep decision
      simpa [incomingSequence,recordLengthWord,recordLength] using
        native_refresh_fields entry children run returned decision
    · intro i marker bucket ep decision
      exact ⟨completed_install_timer entry children executed.completed decision,
        completed_selected_table_frame entry children executed.completed (.inr ⟨marker,bucket,ep,decision⟩)⟩
    · intro i ep decision
      exact ⟨completed_refresh_timer entry children executed.completed decision,
        completed_selected_table_frame entry children executed.completed (.inl ⟨ep,decision⟩)⟩
    · exact native_rollback entry children run returned
  abi := by
    intro s u enr entry run returned
    obtain ⟨_, executed⟩ := native_first_return_spec entry children run returned
    exact ⟨executed.sp, native_first_return_ambient entry children run returned,
      native_first_return_x18 entry children run returned, executed.nonvolatile⟩
  memorySafety := by
    intro s u enr n entry segment
    exact ⟨(native_prefix_stack_bounds entry children segment).1,
      (native_prefix_stack_bounds entry children segment).2,
      fun inside => native_prefix_loan_grants entry children segment inside⟩
  termination := by
    intro s enr entry
    obtain ⟨t,events,executed,finished,bound,progress⟩ := native_bounded_return_and_progress entry children
    exact ⟨t,events.length,finished,executed.completed.2.1,bound,progress⟩
  concurrency := by
    intro s t u enr events n entry complete segment peer byte code read write
    exact native_peer_patch_at_prefix entry children complete segment peer byte code read write
  publicTrace := by
    intro a b left right ua ub n entryA entryB same first second
    exact public_native_prefix_access_agrees entryA entryB children same first second
  disclosure := by
    intro a b left right ta tb ea eb entryA entryB same doneA doneB
    have exA := native_first_return_spec entryA children (completed_native_until entryA children doneA) doneA.2.1
    have exB := native_first_return_spec entryB children (completed_native_until entryB children doneB) doneB.2.1
    obtain ⟨_,exA⟩ := exA
    obtain ⟨_,exB⟩ := exB
    rw [exA.value,exB.value,public_reference_agrees entryA entryB same]
    cases reference (view b) (decodedRecord b right) <;> simp [resultFor,slotAddress, same.tableAddress]
  timing := by
    intro latency a b left right ta tb ea eb entryA entryB same doneA doneB
    rw [public_completed_trace_agrees entryA entryB children same doneA doneB]
  effects := by
    exact ⟨linked_images_local_effects, fun _ _ _ entry run returned => native_memory_frame entry children run returned⟩

end ARM64.discv5_node_add
