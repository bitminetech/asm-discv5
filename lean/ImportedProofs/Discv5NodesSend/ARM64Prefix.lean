import ImportedProofs.Discv5NodesSend.ARM64Word

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {a : Id} {value : Word}

structure HeaderArgs (l : Layout) (a : Id) (value : Word) (s : State) : Prop extends AtChild l s where
  ptr : s.readReg64 .x0 = atField l a.length
  valueEq : RLPHeader.ARM64.length s = value
  isList : RLPHeader.ARM64.tag s = 192#64

theorem HeaderArgs.output (h : HeaderArgs l a value s) :
    RLPHeader.ARM64.output s = ⟨atField l a.length,(RLPHeader.reference value 192#64).length⟩ := by
  rw [RLPHeader.ARM64.output,RLPHeader.ARM64.result,h.ptr,h.valueEq,h.isList]

structure HeaderMapping (s : State) (image : Address → Prop) : Prop where
  loaded : RLPHeader.ARM64.ImageLoaded s.pc s.mem
  valid : (RLPHeader.ARM64.code s).Valid
  text : ∀ q, (RLPHeader.ARM64.code s).Contains q → image q
  write : ∀ j < (RLPHeader.ARM64.output s).size,
    s.mem.canWrite ((RLPHeader.ARM64.output s).base + BitVec.ofNat 64 j) 1 = true
  aligned : (RLPHeader.ARM64.continuation s).toNat % 4 = 0
  outside : ¬ (RLPHeader.ARM64.code s).Contains (RLPHeader.ARM64.continuation s)
  resume : s.mem.canExec (RLPHeader.ARM64.continuation s) 4 = true

theorem header_entry (g : Space l i r code) (h : HeaderArgs l a value s)
    (grant : Slice l code a (RLPHeader.reference value 192#64)) (m : HeaderMapping s code) :
    RLPHeader.ARM64.Entry s := by
  refine ⟨h.live,m.loaded,Or.inr h.isList,?_,?_,m.valid,?_,m.write,h.align g,m.aligned,m.outside,m.resume⟩
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK
  · rw [h.output]; exact grant.separate m.text

theorem header_effect {a : Id} {value : Word} {xs} (checked : Equal RLPHeader.ARM64.requirements)
    (h : HeaderArgs l a value s) (grant : Slice l code a (RLPHeader.reference value 192#64))
    (entry : RLPHeader.ARM64.Entry s)
    (run : RLPHeader.ARM64.Completed s t xs) :
    t.readReg64 .x0 = atField l (a ++ (RLPHeader.reference value 192#64)).length ∧
    Appended l code a (RLPHeader.reference value 192#64) s.mem t.mem := by
  have safe := checked.memorySafety s t xs entry run
  have outcome := checked.reference s t xs entry run
  dsimp only at outcome
  rw [h.valueEq,h.isList,RLPHeader.ethlibReference_eq _ _ (Or.inr rfl)] at outcome
  obtain ⟨written,result⟩ := outcome
  rw [h.output] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_after_write grant (s := s) written
  · intro q _ _ miss
    apply Crypto.ARM64.Imported.read8_of_cell
    exact safe.2 q (by rw [h.output]; exact miss)

end Discv5.NodesSend.ARM64
