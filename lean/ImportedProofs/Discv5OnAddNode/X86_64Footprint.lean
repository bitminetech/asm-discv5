import ImportedProofs.Discv5OnAddNode.Footprint
import ImportedProofs.Discv5OnAddNode.X86_64History

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)
open Discv5.NodeAdd.X86_64 (stack spillAddress)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {s : Cpu} {mode : LinkLayout}

def savedSlots (s : Cpu) : List (Address × Nat) :=
  [(spillAddress s 1,8),
      (spillAddress s 2,8),
      (spillAddress s 3,8),
      (spillAddress s 4,8),
      (spillAddress s 5,8),
      (spillAddress s 6,8)]

def reads (l : Layout) (s : Cpu) : List (Address × Nat) :=
  [(l.event.base+16#64,8),
      (spillAddress s 6,8),
      (spillAddress s 5,8),
      (spillAddress s 4,8),
      (spillAddress s 3,8),
      (spillAddress s 2,8),
      (spillAddress s 1,8),
      (s.regs.rsp,8)]

def extraWrites (l : Layout) : List (Address × Nat) :=
  [(l.record.base+BitVec.ofNat 64 16,8),
      (l.record.base+BitVec.ofNat 64 0,8),
      (l.record.base+BitVec.ofNat 64 8,8),
      (l.saved.base-8#64,8),
      (l.decoder.base,8),
      (l.childSP,8)]

def writes (l : Layout) (s : Cpu) : History → List (Address × Nat)
  | .oversized => savedSlots s
  | .rejected _ _ => savedSlots s ++ extraWrites l
  | .routed _ _ _ => savedSlots s ++ extraWrites l ++ [(l.childSP,8)]

theorem wrapper_addresses (history : History) :
    (history.wrapper l s).filterMap Access.read = reads l s ∧
    (history.wrapper l s).filterMap Access.write = writes l s history := by
  cases history <;> constructor <;> rfl

private theorem saved_inside (e : Entry l s mode) :
    ∀ item ∈ savedSlots s, SpanIn l.stack item := by
  have outer := (Layout.stack_partition e.valid).1
  rw [← saved_region e.header] at outer

  simp only [savedSlots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 1) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 2) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 3) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 4) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 5) (by decide) (by decide) hi)
  · exact fun _ hi => outer.2 _ (slot_inside e.header.save (n := 6) (by decide) (by decide) hi)

private theorem safe_reads (e : Entry l s mode) : ∀ item ∈ reads l s, CanRead l item := by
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
  · refine .inr (.inr ⟨e.header.target,?_⟩)
    rw [← e.header.sp]
    exact SpanIn.start e.header.linkExtent (by decide : 8 ≤ 8)

private theorem link_write (e : Entry l s mode) : CanWrite l (l.childSP,8) := by
  have link := (Layout.stack_partition e.valid).2.1
  have len : 8 ≤ l.link.size := by rw [Layout.link,e.header.target]; exact Nat.le_refl 8
  exact .inl ((SpanIn.start link.1 len).includeIn link)

private theorem additional (e : Entry l s mode) : ∀ item ∈ extraWrites l, CanWrite l item := by
  simp only [extraWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  · exact record_write e.valid 16 (by decide)
  · exact record_write e.valid 0 (by decide)
  · exact record_write e.valid 8 (by decide)
  · have slot := Layout.savedSP l
    rw [e.header.target] at slot
    change l.saved.base-8#64 = l.childSP at slot
    rw [slot]
    exact link_write e
  · exact capacity_write e.valid
  · exact link_write e

theorem wrapper_data (e : Entry l s mode) (history : History) :
    (∀ item ∈ (history.wrapper l s).filterMap Access.read, CanRead l item) ∧
    (∀ item ∈ (history.wrapper l s).filterMap Access.write, CanWrite l item) := by
  rw [(wrapper_addresses history).1,(wrapper_addresses history).2]
  refine ⟨safe_reads e,?_⟩
  have save : ∀ item ∈ savedSlots s, CanWrite l item :=
    fun item hit => .inl (saved_inside e item hit)
  cases history <;> simp only [writes,List.forall_mem_append,List.forall_mem_singleton] <;>
    first | exact save | exact ⟨save,additional e⟩ | exact ⟨⟨save,additional e⟩,link_write e⟩

end Discv5.OnAddNode.X86_64
