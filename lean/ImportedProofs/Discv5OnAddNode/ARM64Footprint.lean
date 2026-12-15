import ImportedProofs.Discv5OnAddNode.Footprint
import ImportedProofs.Discv5OnAddNode.ARM64History

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)
open Discv5.Bucket.ARM64 (stack)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {s : State} {images : Binding}

def savedSlots (s : State) : List (Address × Nat) :=
  [((stack s).base,16),
      ((stack s).base + BitVec.ofNat 64 16,16),
      ((stack s).base + BitVec.ofNat 64 32,16),
      ((stack s).base + BitVec.ofNat 64 48,16),
      ((stack s).base + BitVec.ofNat 64 64,16),
      ((stack s).base + BitVec.ofNat 64 80,16)]

def reads (l : Layout) (s : State) : List (Address × Nat) :=
  [(l.event.base+16#64,8),
      ((stack s).base + BitVec.ofNat 64 80,16),
      ((stack s).base + BitVec.ofNat 64 64,16),
      ((stack s).base + BitVec.ofNat 64 48,16),
      ((stack s).base + BitVec.ofNat 64 32,16),
      ((stack s).base + BitVec.ofNat 64 16,16),
      ((stack s).base,16)]

def extraWrites (l : Layout) : List (Address × Nat) :=
  [(l.record.base+BitVec.ofNat 64 16,8),
      (l.record.base+BitVec.ofNat 64 0,8),
      (l.record.base+BitVec.ofNat 64 8,8),
      (l.decoder.base,8)]

def writes (l : Layout) (s : State) : History → List (Address × Nat)
  | .oversized => savedSlots s
  | .rejected _ _ => savedSlots s ++ extraWrites l
  | .routed _ _ _ => savedSlots s ++ extraWrites l

theorem wrapper_addresses (history : History) :
    (history.wrapper l s).filterMap Access.read = reads l s ∧
    (history.wrapper l s).filterMap Access.write = writes l s history := by
  cases history <;> constructor <;> rfl

private theorem saved_inside (e : Entry l s images) :
    ∀ item ∈ savedSlots s, SpanIn l.stack item := by
  have outer := (Layout.stack_partition e.valid).1
  rw [← saved_region e.header] at outer
  have saved := outer
  simp only [savedSlots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact (SpanIn.start saved.1 (by decide : 16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 16) saved.1 (by decide : 16+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 32) saved.1 (by decide : 32+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 48) saved.1 (by decide : 48+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 64) saved.1 (by decide : 64+16 ≤ 96)).includeIn outer
  · exact (SpanIn.offset (i := 80) saved.1 (by decide : 80+16 ≤ 96)).includeIn outer

private theorem safe_reads (e : Entry l s images) : ∀ item ∈ reads l s, CanRead l item := by
  have ok := saved_inside e
  simp only [reads,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact event_read e.valid
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))

private theorem additional (e : Entry l s images) : ∀ item ∈ extraWrites l, CanWrite l item := by
  simp only [extraWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact record_write e.valid 16 (by decide)
  · exact record_write e.valid 0 (by decide)
  · exact record_write e.valid 8 (by decide)
  · exact capacity_write e.valid

theorem wrapper_data (e : Entry l s images) (history : History) :
    (∀ item ∈ (history.wrapper l s).filterMap Access.read, CanRead l item) ∧
    (∀ item ∈ (history.wrapper l s).filterMap Access.write, CanWrite l item) := by
  rw [(wrapper_addresses history).1,(wrapper_addresses history).2]
  refine ⟨safe_reads e,?_⟩
  have save : ∀ item ∈ savedSlots s, CanWrite l item :=
    fun item hit => .inl (saved_inside e item hit)
  cases history <;> simp only [writes,List.forall_mem_append] <;>
    first | exact save | exact ⟨save,additional e⟩

end Discv5.OnAddNode.ARM64
