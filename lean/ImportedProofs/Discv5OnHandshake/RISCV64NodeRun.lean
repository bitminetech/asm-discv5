import ImportedProofs.Discv5OnHandshake.RISCV64NodeEntry

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open LogDistance.RISCV64 (Machine link)
open Bucket.RISCV64 (Placement view savedGpr)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Machine} {p : Placement}

theorem node_run {code : Word → Prop} {u : Machine}
    (v : l.Valid d) (arch : l.isa = .riscv64) (call : AtChild base l q .node u)
    (work : q.work = l.scratch.base) (data : Searchable l i (ramView p u))
    (host : NodeFind.RISCV64.RequestEndHost code p u (childPC base (targetChild .node)))
    (text : ∀ a, code a → ¬l.stack.Contains a)
    (saved : ∀ k < 13, ∃ value, savedGpr u k = some value)
    (mapping : ∀ a b, Retained l a → l.stack.Contains b → p.physical a = p.physical b → a = b) :
    NodeFind.RISCV64.Entry p u (childPC base (targetChild .node)) ∧
    ∃ t xs, NodeFind.RISCV64.Completed (childPC base (targetChild .node)) u t xs ∧ xs.length ≤ 133521 ∧
      Resume base l q .node t ∧ fixedRegs t = fixedRegs u ∧
      t.regs.get? .x10 = some (located l i) ∧
      (∀ e ∈ xs, NodeFind.RISCV64.Granted p u (childPC base (targetChild .node)) e) ∧
      Intact l (ramView p u) (ramView p t) ∧
      SameBytes (ramView p u) (ramView p t) (OnMessagePacket.saves l) := by
  have arg := node_args call work
  have entry := node_entry v call arg data host text saved
  have root := _root_.RISCV64.discv5_node_find.equal
  obtain ⟨t,xs,run,limit,_⟩ := root.termination _ _ _ entry
  have result := root.reference _ _ _ _ _ entry run
  rw [arg.address data] at result
  obtain ⟨grant,frame⟩ := root.memorySafety _ _ _ _ _ entry run
  obtain ⟨pc,sp,regs,kept⟩ := root.abi _ _ _ _ _ entry run
  have abi : Back u t := by
    refine ⟨?_,sp,regs 11 (by decide),regs 4 (by decide),regs 2 (by decide),
      regs 3 (by decide),regs 6 (by decide),regs 5 (by decide)⟩
    rw [pc,link,call.link]
    rfl
  refine ⟨entry,t,xs,run,limit,abi.resume arch call,?_,result,grant,retained_frame v ?_⟩
  · exact Prod.ext (kept.registers .x3 rfl) (kept.registers .x4 rfl)
  · have ptr : NodeFind.RISCV64.stackPointer u = callSP l := by
      rw [NodeFind.RISCV64.stackPointer,call.sp]; rfl
    intro a h
    refine congrArg (fun z => Option.getD z 0) (frame _ ?_)
    rintro ⟨b,hb,e⟩
    have inside := (local_slice (depth := 112) v (by decide) ptr).2.2 b hb
    have eq := mapping a b h inside e
    subst b
    exact retained_outside (depth := 112) v (by decide) ptr h hb

end Discv5.OnHandshake.RISCV64
