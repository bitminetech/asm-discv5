import ImportedProofs.Discv5NodesRecord.ARM64Segment

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.Bucket.ARM64 (stack)
open Discv5.OnAddNode (SpanIn)
set_option maxHeartbeats 3500000

theorem safe_prefix (e : Entry l s images) :
    Safe l s (prefixTrace l s) := by
  refine Safe.block e [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
    [(l.item.base,8)] [((stack s).base,16),((stack s).base + BitVec.ofNat 64 16,16),((stack s).base + BitVec.ofNat 64 32,16),((stack s).base + BitVec.ofNat 64 48,16),((stack s).base + BitVec.ofNat 64 64,16),((stack s).base + BitVec.ofNat 64 80,16)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact tag_read e.valid
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots]))⟩

theorem safe_length (e : Entry l s images) :
    Safe l s (lengthTrace s.pc l.item.base) := by
  refine Safe.block e [14,15,16,17]
    [(l.item.base+16#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact item_read e.valid 16 (by decide)
  · simp

theorem safe_long (e : Entry l s images) :
    Safe l s (longTrace s.pc) := by
  refine Safe.block e [18,19,20,21,22]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_total (e : Entry l s images) :
    Safe l s (totalTrace s.pc) := by
  refine Safe.block e [23,24,25]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_header (e : Entry l s images) :
    Safe l s (headerTrace l s.pc) := by
  refine Safe.block e [26,27,28,29,30,31,32]
    [] [(l.record.base+BitVec.ofNat 64 16,8),(l.record.base+BitVec.ofNat 64 0,8),(l.record.base+BitVec.ofNat 64 8,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨stage_write e.valid 16 (by decide),
      stage_write e.valid 0 (by decide),
      stage_write e.valid 8 (by decide)⟩

theorem safe_handoff (e : Entry l s images) :
    Safe l s (handoffTrace s.pc l.item.base) := by
  refine Safe.block e [33,34,35,36,37,38,39,40]
    [(l.item.base+8#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact item_read e.valid 8 (by decide)
  · simp

theorem safe_invoke (e : Entry l s images) :
    Safe l s (invokeTrace l s.pc) := by
  refine Safe.block e [41,42,43,44,45,46,47,48]
    [] [(l.decoder.base,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact decoder_write e.valid

theorem safe_select (e : Entry l s images) :
    Safe l s (selectTrace s.pc) := by
  refine Safe.block e [49]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_endpoint (e : Entry l s images) :
    Safe l s (endpointTrace s.pc) := by
  refine Safe.block e [50,51,52,53,54]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_endpointBranch (e : Entry l s images) :
    Safe l s (endpointBranchTrace s.pc) := by
  refine Safe.block e [55]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_port (e : Entry l s images) :
    Safe l s (portTrace s.pc l.workspace.base) := by
  refine Safe.block e [56,57,58,59,60]
    [(l.workspace.base+13240#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact work_read e.valid 13240 (by decide)
  · simp

theorem safe_distance (e : Entry l s images) :
    Safe l s (distanceTrace s.pc) := by
  refine Safe.block e [61,62,63,64]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_scanStart (e : Entry l s images) :
    Safe l s (scanStartTrace s.pc l.request.base) := by
  refine Safe.block e [65,66]
    [(l.request.base+136#64,1)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact request_count_read e.valid
  · simp

theorem safe_countBranch (e : Entry l s images) :
    Safe l s (countBranchTrace s.pc) := by
  refine Safe.block e [67]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_match (e : Entry l s images) {ptr : Address}
    (inside : OnAddNode.Inside (⟨ptr,2⟩ : Region) l.request) :
    Safe l s (matchTrace s.pc ptr) := by
  refine Safe.block e [68,69,70]
    [(ptr,2)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact request_half_read inside
  · simp

theorem safe_retry (e : Entry l s images) :
    Safe l s (retryTrace s.pc) := by
  refine Safe.block e [71,72]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_equal (e : Entry l s images) :
    Safe l s (equalTrace l s.pc) := by
  refine Safe.block e [73,74,75,76,77,78]
    [(l.workspace.base+8#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact work_read e.valid 8 (by decide)
  · simp

theorem safe_self (e : Entry l s images) :
    Safe l s (selfTrace s.pc) := by
  refine Safe.block e [79]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_identifier (e : Entry l s images) :
    Safe l s (identifierTrace s.pc) := by
  refine Safe.block e [80,81,82,83,84,85,86]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_key (e : Entry l s images) :
    Safe l s (keyTrace s.pc) := by
  refine Safe.block e [87,88,89,90,91]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_lookupBranch (e : Entry l s images) :
    Safe l s (lookupBranchTrace s.pc) := by
  refine Safe.block e [92]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_find (e : Entry l s images) :
    Safe l s (findTrace s.pc) := by
  refine Safe.block e [93,94,95]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_findBranch (e : Entry l s images) :
    Safe l s (findBranchTrace s.pc) := by
  refine Safe.block e [96]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_emit (e : Entry l s images) :
    Safe l s (emitTrace s.pc) := by
  refine Safe.block e [97,98]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_count (e : Entry l s images) {idx : Nat} (slot : l.lookupIndex = some idx) :
    Safe l s (countTrace l s.pc) := by
  refine Safe.block e [99,100,101]
    [(l.found.base,8)] [(l.found.base,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact .inl (counter_write e.valid slot)
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact counter_write e.valid slot

theorem safe_insert (e : Entry l s images) :
    Safe l s (insertTrace s.pc) := by
  refine Safe.block e [102,103,104,105]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_add (e : Entry l s images) :
    Safe l s (addTrace s.pc) := by
  refine Safe.block e [106,107,108,109,110,111]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_finish (e : Entry l s images) :
    Safe l s (finishTrace s) := by
  refine Safe.block e [112,113,114,115,116,117,118]
    [((stack s).base + BitVec.ofNat 64 80,16),((stack s).base + BitVec.ofNat 64 64,16),((stack s).base + BitVec.ofNat 64 48,16),((stack s).base + BitVec.ofNat 64 32,16),((stack s).base + BitVec.ofNat 64 16,16),((stack s).base,16)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots])))⟩
  · simp

end Discv5.NodesRecord.ARM64
