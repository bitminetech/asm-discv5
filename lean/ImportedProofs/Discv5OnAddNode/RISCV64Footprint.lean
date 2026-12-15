import ImportedProofs.Discv5OnAddNode.Footprint
import ImportedProofs.Discv5OnAddNode.RISCV64History

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)
open Discv5.Bucket.RISCV64 (stack slotAddress)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage}

def savedSlots (s : Machine) : List (Address × Nat) :=
  [(slotAddress s 0,8),
      (slotAddress s 1,8),
      (slotAddress s 2,8),
      (slotAddress s 3,8),
      (slotAddress s 4,8),
      (slotAddress s 5,8),
      (slotAddress s 6,8),
      (slotAddress s 7,8),
      (slotAddress s 8,8),
      (slotAddress s 9,8),
      (slotAddress s 10,8),
      (slotAddress s 11,8),
      (slotAddress s 12,8)]

def reads (l : Layout) (s : Machine) : List (Address × Nat) :=
  [(l.event.base+16#64,8),
      (slotAddress s 0,8),
      (slotAddress s 1,8),
      (slotAddress s 2,8),
      (slotAddress s 3,8),
      (slotAddress s 4,8),
      (slotAddress s 5,8),
      (slotAddress s 6,8),
      (slotAddress s 7,8),
      (slotAddress s 8,8),
      (slotAddress s 9,8),
      (slotAddress s 10,8),
      (slotAddress s 11,8),
      (slotAddress s 12,8)]

def extraWrites (l : Layout) : List (Address × Nat) :=
  [(l.record.base+BitVec.ofNat 64 16,8),
      (l.record.base+BitVec.ofNat 64 0,8),
      (l.record.base+BitVec.ofNat 64 8,8),
      (l.decoder.base,8)]

def writes (l : Layout) (s : Machine) : History → List (Address × Nat)
  | .oversized => savedSlots s
  | .rejected _ _ => savedSlots s ++ extraWrites l
  | .routed _ _ _ => savedSlots s ++ extraWrites l

theorem wrapper_addresses (history : History) :
    (history.wrapper l s base).filterMap Access.read = reads l s ∧
    (history.wrapper l s base).filterMap Access.write = writes l s history := by
  cases history <;> constructor <;> rfl

private theorem saved_inside (e : Entry l p base s linked) :
    ∀ item ∈ savedSlots s, SpanIn l.stack item := by
  have outer := (Layout.stack_partition e.valid).1
  have region : stack s = l.saved := by
    rw [stack,e.header.sp,Layout.saved,e.header.target]; rfl
  rw [← region] at outer
  have saved := outer
  simp only [savedSlots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact (SpanIn.offset (i := 0) saved.1 (by decide : 0+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 8) saved.1 (by decide : 8+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 16) saved.1 (by decide : 16+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 24) saved.1 (by decide : 24+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 32) saved.1 (by decide : 32+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 40) saved.1 (by decide : 40+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 48) saved.1 (by decide : 48+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 56) saved.1 (by decide : 56+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 64) saved.1 (by decide : 64+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 72) saved.1 (by decide : 72+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 80) saved.1 (by decide : 80+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 88) saved.1 (by decide : 88+8 ≤ 112)).includeIn outer
  · exact (SpanIn.offset (i := 96) saved.1 (by decide : 96+8 ≤ 112)).includeIn outer

private theorem safe_reads (e : Entry l p base s linked) : ∀ item ∈ reads l s, CanRead l item := by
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
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))
  · exact .inl (ok _ (by simp [savedSlots]))

private theorem additional (e : Entry l p base s linked) : ∀ item ∈ extraWrites l, CanWrite l item := by
  simp only [extraWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact record_write e.valid 16 (by decide)
  · exact record_write e.valid 0 (by decide)
  · exact record_write e.valid 8 (by decide)
  · exact capacity_write e.valid

theorem wrapper_data (e : Entry l p base s linked) (history : History) :
    (∀ item ∈ (history.wrapper l s base).filterMap Access.read, CanRead l item) ∧
    (∀ item ∈ (history.wrapper l s base).filterMap Access.write, CanWrite l item) := by
  rw [(wrapper_addresses history).1,(wrapper_addresses history).2]
  refine ⟨safe_reads e,?_⟩
  have save : ∀ item ∈ savedSlots s, CanWrite l item :=
    fun item hit => .inl (saved_inside e item hit)
  cases history <;> simp only [writes,List.forall_mem_append] <;>
    first | exact save | exact ⟨save,additional e⟩

end Discv5.OnAddNode.RISCV64
