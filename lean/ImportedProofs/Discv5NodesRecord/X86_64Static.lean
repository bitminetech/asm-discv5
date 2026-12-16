import ImportedProofs.Discv5NodesRecord.X86_64Segment

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.NodeAdd.X86_64 (spillAddress)
open Discv5.OnAddNode (SpanIn)
set_option maxHeartbeats 3500000

theorem local_word (e : Entry l s mode) : WrapperWrite l ((stack s).base,8) := by
  have outer := (Layout.stack_partition e.valid).1
  rw [← saved_region e.header] at outer
  exact .inl ((SpanIn.start outer.1 (by change 8 ≤ 72; decide)).includeIn outer)

theorem child_word (e : Entry l s mode) : WrapperWrite l ((stack s).base-8#64,8) := by
  have eq : (stack s).base-8#64 = l.childSP := by
    rw [stack,Layout.childSP,e.header.sp,e.header.target,BitVec.sub_sub]; rfl
  rw [eq]
  exact link_write e.valid e.header.target

theorem return_word (e : Entry l s mode) : WrapperRead l (s.regs.rsp,8) := by
  rw [e.header.sp]
  have room : (⟨l.sp,8⟩ : Region).Valid := by rw [← e.header.sp]; exact e.header.linkExtent
  exact .inr (.inr ⟨e.header.target,SpanIn.start room (Nat.le_refl 8)⟩)

theorem safe_prefix (e : Entry l s mode) :
    Safe l s (prefixTrace l s) := by
  refine Safe.block e [0,1,2,3,4,5,6,7,8,9,10,11,12]
    [(l.item.base,8)] [(spillAddress s 1,8),(spillAddress s 2,8),(spillAddress s 3,8),(spillAddress s 4,8),(spillAddress s 5,8),(spillAddress s 6,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact tag_read e.valid
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots]))⟩

theorem safe_length (e : Entry l s mode) :
    Safe l s (lengthTrace s.rip l.item.base) := by
  refine Safe.block e [13,14,15,16]
    [(l.item.base+16#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact item_read e.valid 16 (by decide)
  · simp

theorem safe_long (e : Entry l s mode) :
    Safe l s (longTrace s.rip) := by
  refine Safe.block e [17,18,19,20]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_total (e : Entry l s mode) :
    Safe l s (totalTrace s.rip) := by
  refine Safe.block e [21,22,23]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_header (e : Entry l s mode) :
    Safe l s (headerTrace l s.rip (stack s).base) := by
  refine Safe.block e [24,25,26,27,28]
    [] [((stack s).base,8),(l.record.base+BitVec.ofNat 64 16,8),(l.record.base+BitVec.ofNat 64 0,8),(l.record.base+BitVec.ofNat 64 8,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨local_word e,
      stage_write e.valid 16 (by decide),
      stage_write e.valid 0 (by decide),
      stage_write e.valid 8 (by decide)⟩

theorem safe_handoff (e : Entry l s mode) :
    Safe l s (handoffTrace s.rip l.item.base (stack s).base) := by
  refine Safe.block e [29,30,31,32,33,34]
    [(l.item.base+8#64,8),((stack s).base,8)] [((stack s).base-8#64,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨item_read e.valid 8 (by decide),
      .inl (local_word e)⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact child_word e

theorem safe_invoke (e : Entry l s mode) :
    Safe l s (invokeTrace l s.rip) := by
  refine Safe.block e [35,36,37,38,39]
    [] [(l.decoder.base,8),(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨decoder_write e.valid,
      link_write e.valid e.header.target⟩

theorem safe_select (e : Entry l s mode) :
    Safe l s (selectTrace s.rip) := by
  refine Safe.block e [40,41]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_endpoint (e : Entry l s mode) :
    Safe l s (endpointTrace l s.rip) := by
  refine Safe.block e [42,43,44]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_endpointBranch (e : Entry l s mode) :
    Safe l s (endpointBranchTrace s.rip) := by
  refine Safe.block e [45,46]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_port (e : Entry l s mode) :
    Safe l s (portTrace s.rip l.workspace.base) := by
  refine Safe.block e [47,48]
    [(l.workspace.base+13240#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact work_read e.valid 13240 (by decide)
  · simp

theorem safe_distance (e : Entry l s mode) :
    Safe l s (distanceTrace l s.rip) := by
  refine Safe.block e [49,50,51]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_scanStart (e : Entry l s mode) :
    Safe l s (scanStartTrace s.rip l.request.base) := by
  refine Safe.block e [52,53]
    [(l.request.base+136#64,1)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact request_count_read e.valid
  · simp

theorem safe_countBranch (e : Entry l s mode) :
    Safe l s (countBranchTrace s.rip) := by
  refine Safe.block e [54,55]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_match (e : Entry l s mode) {ptr : Address}
    (inside : OnAddNode.Inside (⟨ptr,2⟩ : Region) l.request) :
    Safe l s (matchTrace s.rip ptr) := by
  refine Safe.block e [56,57,58,59]
    [(ptr,2)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact request_half_read inside
  · simp

theorem safe_retry (e : Entry l s mode) :
    Safe l s (retryTrace s.rip) := by
  refine Safe.block e [60,61]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_equal (e : Entry l s mode) :
    Safe l s (equalTrace l s.rip) := by
  refine Safe.block e [62,63,64,65,66]
    [(l.workspace.base+8#64,8)] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact work_read e.valid 8 (by decide)
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_self (e : Entry l s mode) :
    Safe l s (selfTrace s.rip) := by
  refine Safe.block e [67,68]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_identifier (e : Entry l s mode) :
    Safe l s (identifierTrace l s.rip) := by
  refine Safe.block e [69,70,71,72,73]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_key (e : Entry l s mode) :
    Safe l s (keyTrace l s.rip) := by
  refine Safe.block e [74,75,76,77]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_lookupBranch (e : Entry l s mode) :
    Safe l s (lookupBranchTrace s.rip) := by
  refine Safe.block e [78,79]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_find (e : Entry l s mode) :
    Safe l s (findTrace l s.rip) := by
  refine Safe.block e [80,81,82]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_findBranch (e : Entry l s mode) :
    Safe l s (findBranchTrace s.rip) := by
  refine Safe.block e [83,84]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_emit (e : Entry l s mode) :
    Safe l s (emitTrace l s.rip) := by
  refine Safe.block e [85,86]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_count (e : Entry l s mode) {idx : Nat} (slot : l.lookupIndex = some idx) :
    Safe l s (countTrace l s.rip) := by
  refine Safe.block e [87]
    [(l.found.base,8)] [(l.found.base,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact .inl (counter_write e.valid slot)
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact counter_write e.valid slot

theorem safe_insert (e : Entry l s mode) :
    Safe l s (insertTrace l s.rip) := by
  refine Safe.block e [88,89,90,91]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_add (e : Entry l s mode) :
    Safe l s (addTrace l s.rip) := by
  refine Safe.block e [92,93,94,95]
    [] [(l.childSP,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact link_write e.valid e.header.target

theorem safe_finish (e : Entry l s mode) :
    Safe l s (finishTrace s) := by
  refine Safe.block e [96,97,98,99,100,101,102,103]
    [(spillAddress s 6,8),(spillAddress s 5,8),(spillAddress s 4,8),(spillAddress s 3,8),(spillAddress s 2,8),(spillAddress s 1,8),(s.regs.rsp,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      return_word e⟩
  · simp

end Discv5.NodesRecord.X86_64
