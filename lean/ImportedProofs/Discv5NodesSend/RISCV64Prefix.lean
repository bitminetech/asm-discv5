import ImportedProofs.Discv5NodesSend.RISCV64Word

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {a : Id} {value : Word}

structure HeaderArgs (l : Layout) (a : Id) (value : Word) (s : Machine) : Prop extends AtChild l s where
  ptr : RLPHeader.RISCV64.pointer s = atField l a.length
  valueEq : RLPHeader.RISCV64.inputValue s = value
  isList : RLPHeader.RISCV64.tag s = 192#64
  tagReg : s.regs.get? .x12 = some (RLPHeader.RISCV64.tag s)
  ptrReg : s.regs.get? .x10 = some (RLPHeader.RISCV64.pointer s)
  valueReg : s.regs.get? .x11 = some (RLPHeader.RISCV64.inputValue s)
  linkReg : s.regs.get? .x1 = some (RLPHeader.RISCV64.link s)

theorem HeaderArgs.output (h : HeaderArgs l a value s) :
    RLPHeader.RISCV64.output s = ⟨atField l a.length,(RLPHeader.reference value 192#64).length⟩ := by
  rw [RLPHeader.RISCV64.output,RLPHeader.RISCV64.result,h.ptr,h.valueEq,h.isList]

structure HeaderMapping (p : Placement) (s : Machine) (pc : Address) (image : Address → Prop) : Prop where
  aligned : pc.toNat % 4 = 0
  valid : (RLPHeader.RISCV64.textRegion pc).Valid
  text : ∀ q, (RLPHeader.RISCV64.textRegion pc).Contains q → image q
  loaded : RLPHeader.RISCV64.CodeLoaded (scalarLayout p) pc s
  back : (RLPHeader.RISCV64.link s).toNat % 2 = 0
  outside : ¬(RLPHeader.RISCV64.textRegion pc).Contains (RLPHeader.RISCV64.link s)
  resume : p.executable (RLPHeader.RISCV64.link s)
  platform : RLPHeader.RISCV64.LinuxBoundary (scalarLayout p) s (RLPHeader.RISCV64.textRegion pc)
    (RLPHeader.RISCV64.output s)

theorem header_entry (g : Space l i r code) (h : HeaderArgs l a value s)
    (grant : Slice l code a (RLPHeader.reference value 192#64))
    (m : HeaderMapping p s (childPC base .header) code)
    (pc : s.regs.get? .PC = some (childPC base .header)) :
    RLPHeader.RISCV64.Entry (scalarLayout p) s (childPC base .header) := by
  refine ⟨pc,m.aligned,m.valid,?_,?_,m.loaded,Or.inr h.isList,h.ptrReg,h.valueReg,h.tagReg,⟨_,h.known,h.align g⟩,
    h.linkReg,m.back,m.outside,m.resume,m.platform⟩
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK

theorem header_effect {a : Id} {value : Word} {xs} (checked : Equal RLPHeader.RISCV64.requirements)
    (h : HeaderArgs l a value s) (grant : Slice l code a (RLPHeader.reference value 192#64))
    (g : Space l i r code) (distinct : Reply.RISCV64.Unique p l (loan l code))
    (entry : RLPHeader.RISCV64.Entry (scalarLayout p) s (childPC base .header))
    (run : RLPHeader.RISCV64.Completed (scalarLayout p) (childPC base .header) s t xs) :
    t.regs.get? .x10 = some (atField l (a ++ (RLPHeader.reference value 192#64)).length) ∧
    Appended l code a (RLPHeader.reference value 192#64) (ramView p s) (ramView p t) := by
  have safe := checked.memorySafety (scalarLayout p) s (childPC base .header) t xs entry run
  have outcome := checked.reference (scalarLayout p) s (childPC base .header) t xs entry run
  dsimp only at outcome
  rw [h.valueEq,h.isList,RLPHeader.ethlibReference_eq _ _ (Or.inr rfl)] at outcome
  obtain ⟨written,result⟩ := outcome
  rw [h.ptr] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_scalar_write g grant distinct (s := s) written
  · intro q area _ miss
    have unchanged := safe.2.1 (p.physical q).toNat (by
      rintro ⟨j,hj,eq⟩
      rw [h.output] at hj
      rw [h.ptr] at eq
      have hit := grant.byte j hj
      have same := distinct q _ area (grant.area g hit) (BitVec.eq_of_toNat_eq eq)
      exact miss (same.symm ▸ hit))
    exact congrArg (fun z : Option (BitVec 8) => z.getD 0) unchanged

end Discv5.NodesSend.RISCV64
