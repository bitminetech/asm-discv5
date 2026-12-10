import Proofs.Discv5NodeAddX86_64StackGraph

namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def noObservedWrite : Op → Bool
  | .push .q _ | .call (.rel _) | .mov _ (.mem _) _ | .un _ _ (.mem _) |
    .repstrop .rep .movs .b | .repstrop .rep .stos .b => false
  | .bin .cmp .. | .bin .test .. => true
  | .bin _ _ (.mem _) _ => false
  | _ => true

theorem no_observed_write (s : Cpu) (i : Instr) (quiet : noObservedWrite i.op = true) :
    (observe s i).write = none := by
  cases i with
  | mk op len =>
    cases op <;> try rfl
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹Bool›
    all_goals try cases ‹Bool›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹MovxKind›
    all_goals try cases ‹Size›
    all_goals try cases ‹Size›
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹RepPrefix›
    all_goals try cases ‹StringOp›
    all_goals first | rfl | contradiction

theorem observed_pc (s : Cpu) (i : Instr) : (observe s i).pc = s.rip := by
  cases i with
  | mk op len =>
    cases op <;> try rfl
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹Bool›
    all_goals try cases ‹Bool›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹MovxKind›
    all_goals try cases ‹Size›
    all_goals try cases ‹Size›
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹RepPrefix›
    all_goals try cases ‹StringOp›
    all_goals first | rfl | (simp only [observe]; split <;> rfl)

theorem frame_graph_link_fence {site : FrameSite} (member : site ∈ stackSites)
    {link : FrameLink} (linked : link ∈ site.pc.links) :
    (link.slotDepth = 96 ∧ Image.x86_64.length ≤ site.pc.offset.toNat) ∨
      noObservedWrite site.instruction.op = true := by
  let checked (site : FrameSite) := site.pc.links.all fun link =>
    (decide (link.slotDepth = 96 ∧ Image.x86_64.length ≤ site.pc.offset.toNat)) || noObservedWrite site.instruction.op
  have valid : stackSites.all checked = true := by decide +kernel
  have location := List.all_eq_true.mp valid site member
  have result := List.all_eq_true.mp location link linked
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using result

end Discv5.NodeAdd.X86_64
