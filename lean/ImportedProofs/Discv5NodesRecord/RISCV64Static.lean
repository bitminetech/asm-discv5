import ImportedProofs.Discv5NodesRecord.RISCV64Segment

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

open Discv5.Bucket.RISCV64 (slotAddress)
open Discv5.OnAddNode (SpanIn)
set_option maxHeartbeats 3500000

theorem safe_prefix (e : Entry l p base s linked) :
    Safe l base (prefixTrace l s base) := by
  refine Safe.block e [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
    [(l.item.base,8)] [(slotAddress s 0,8),(slotAddress s 1,8),(slotAddress s 2,8),(slotAddress s 3,8),(slotAddress s 4,8),(slotAddress s 5,8),(slotAddress s 6,8),(slotAddress s 7,8),(slotAddress s 8,8),(slotAddress s 9,8),(slotAddress s 10,8),(slotAddress s 11,8),(slotAddress s 12,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact tag_read e.valid
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots])),
      .inl (saved_inside e _ (by simp [savedSlots]))⟩

theorem safe_length (e : Entry l p base s linked) :
    Safe l base (lengthTrace base l.item.base) := by
  refine Safe.block e [21,22,23,24]
    [(l.item.base+16#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact item_read e.valid 16 (by decide)
  · simp

theorem safe_round (e : Entry l p base s linked) :
    Safe l base (roundTrace base) := by
  refine Safe.block e [26,27,28]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_longStart (e : Entry l p base s linked) :
    Safe l base ([mark base 25]) := by
  refine Safe.block e [25]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_total (e : Entry l p base s linked) :
    Safe l base (totalTrace base) := by
  refine Safe.block e [29,30,31]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_header (e : Entry l p base s linked) :
    Safe l base (headerTrace l base) := by
  refine Safe.block e [32,33,34,35,36,37,38,39]
    [] [(l.record.base+BitVec.ofNat 64 16,8),(l.record.base+BitVec.ofNat 64 0,8),(l.record.base+BitVec.ofNat 64 8,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨stage_write e.valid 16 (by decide),
      stage_write e.valid 0 (by decide),
      stage_write e.valid 8 (by decide)⟩

theorem safe_handoff (e : Entry l p base s linked) :
    Safe l base (handoffTrace base l.item.base) := by
  refine Safe.block e [40,41,42,43,44,45,46,47,48]
    [(l.item.base+8#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact item_read e.valid 8 (by decide)
  · simp

theorem safe_invoke (e : Entry l p base s linked) :
    Safe l base (invokeTrace l base) := by
  refine Safe.block e [49,50,51,52,53,54,55,56,57,58,59]
    [] [(l.decoder.base,8)] rfl rfl rfl ?_ ?_
  · simp
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact decoder_write e.valid

theorem safe_select (e : Entry l p base s linked) :
    Safe l base (selectTrace base) := by
  refine Safe.block e [60]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_endpoint (e : Entry l p base s linked) :
    Safe l base (endpointTrace base) := by
  refine Safe.block e [61,62,63,64,65,66,67]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_endpointBranch (e : Entry l p base s linked) :
    Safe l base (endpointBranchTrace base) := by
  refine Safe.block e [68]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_port (e : Entry l p base s linked) :
    Safe l base (portTrace base l.workspace.base) := by
  refine Safe.block e [69,70,71,72,73,74]
    [((l.workspace.base+13240#64)+0#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [BitVec.add_zero]
    exact work_read e.valid 13240 (by decide)
  · simp

theorem safe_distance (e : Entry l p base s linked) :
    Safe l base (distanceTrace base) := by
  refine Safe.block e [75,76,77,78,79]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_scanStart (e : Entry l p base s linked) :
    Safe l base (scanStartTrace base l.request.base) := by
  refine Safe.block e [80,81]
    [(l.request.base+136#64,1)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact request_count_read e.valid
  · simp

theorem safe_countBranch (e : Entry l p base s linked) :
    Safe l base (countBranchTrace base) := by
  refine Safe.block e [82]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_match (e : Entry l p base s linked) {ptr : Address}
    (inside : OnAddNode.Inside (⟨ptr,2⟩ : Region) l.request) :
    Safe l base (matchTrace base ptr) := by
  refine Safe.block e [83,84,85]
    [(ptr,2)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact request_half_read inside
  · simp

theorem safe_retry (e : Entry l p base s linked) :
    Safe l base (retryTrace base) := by
  refine Safe.block e [86,87]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_equal (e : Entry l p base s linked) :
    Safe l base (equalTrace l base) := by
  refine Safe.block e [88,89,90,91,92,93,94]
    [(l.workspace.base+8#64,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact work_read e.valid 8 (by decide)
  · simp

theorem safe_self (e : Entry l p base s linked) :
    Safe l base (selfTrace base) := by
  refine Safe.block e [95]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_identifier (e : Entry l p base s linked) :
    Safe l base (identifierTrace base) := by
  refine Safe.block e [96,97,98,99,100,101,102,103,104]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_key (e : Entry l p base s linked) :
    Safe l base (keyTrace base) := by
  refine Safe.block e [105,106,107,108,109,110]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_lookupBranch (e : Entry l p base s linked) :
    Safe l base (lookupBranchTrace base) := by
  refine Safe.block e [111]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_find (e : Entry l p base s linked) :
    Safe l base (findTrace base) := by
  refine Safe.block e [112,113,114]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_findBranch (e : Entry l p base s linked) :
    Safe l base (findBranchTrace base) := by
  refine Safe.block e [115]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_emit (e : Entry l p base s linked) :
    Safe l base (emitTrace base) := by
  refine Safe.block e [116,117]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_count (e : Entry l p base s linked) {idx : Nat} (slot : l.lookupIndex = some idx) :
    Safe l base (countTrace l base) := by
  refine Safe.block e [118,119,120]
    [(l.found.base,8)] [(l.found.base,8)] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact .inl (counter_write e.valid slot)
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact counter_write e.valid slot

theorem safe_insert (e : Entry l p base s linked) :
    Safe l base (insertTrace base) := by
  refine Safe.block e [121,122,123,124]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_add (e : Entry l p base s linked) :
    Safe l base (addTrace base) := by
  refine Safe.block e [125,126,127,128,129,130,131,132]
    [] [] rfl rfl rfl ?_ ?_
  · simp
  · simp

theorem safe_finish (e : Entry l p base s linked) :
    Safe l base (exitTrace s base) := by
  refine Safe.block e [133,134,135,136,137,138,139,140,141,142,143,144,145,146,147]
    [(slotAddress s 0,8),(slotAddress s 1,8),(slotAddress s 2,8),(slotAddress s 3,8),(slotAddress s 4,8),(slotAddress s 5,8),(slotAddress s 6,8),(slotAddress s 7,8),(slotAddress s 8,8),(slotAddress s 9,8),(slotAddress s 10,8),(slotAddress s 11,8),(slotAddress s 12,8)] [] rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots]))),
      .inl (.inl (saved_inside e _ (by simp [savedSlots])))⟩
  · simp

end Discv5.NodesRecord.RISCV64
