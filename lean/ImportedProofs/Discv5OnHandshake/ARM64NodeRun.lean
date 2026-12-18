import ImportedProofs.Discv5OnHandshake.ARM64NodeEntry

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.ARM64 (fixedRegs)
open Arm64

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : State}

theorem node_run {code : Word → Prop} {u : State}
    (v : l.Valid d) (arch : l.isa = .arm64) (call : AtChild base l q .node u)
    (work : q.work = l.scratch.base) (data : Searchable l i u.mem)
    (host : NodeFind.ARM64.RequestEndHost code u)
    (text : ∀ a, code a → ¬l.stack.Contains a)
    (back : (sitePC base (resumeSite .node)).toNat % 4 = 0) :
    NodeFind.ARM64.Entry u ∧
    ∃ t xs, NodeFind.ARM64.Completed u t xs ∧ xs.length ≤ 105658 ∧
      Resume base l q .node t ∧ fixedRegs t = fixedRegs u ∧
      t.readReg64 .x0 = located l i ∧
      (∀ e ∈ xs, NodeFind.ARM64.Granted u e) ∧
      Intact l u.mem t.mem ∧
      SameBytes u.mem t.mem (OnMessagePacket.saves l) := by
  have arg := node_args call work
  have entry := node_entry v call arg data host text back
  have root := _root_.ARM64.discv5_node_find.equal
  obtain ⟨t,xs,run,limit,_⟩ := root.termination _ entry
  have result := root.reference _ _ _ entry run
  rw [arg.address data] at result
  obtain ⟨grant,frame,_⟩ := root.memorySafety _ _ _ entry run
  obtain ⟨pc,sp,kept,regs⟩ := root.abi _ _ _ entry run
  have abi : Back u t := ⟨pc,sp,(congrArg State.status kept).trans call.live,
    regs 28 rfl,regs 21 rfl,regs 19 rfl,regs 20 rfl,regs 23 rfl,regs 22 rfl⟩
  refine ⟨entry,t,xs,run,limit,abi.resume arch call,
    PacketEncode.ARM64.platform_of_kept kept (regs 18 rfl),result,grant,retained_frame v ?_⟩
  exact fun a h => Crypto.ARM64.Imported.read8_of_cell a
    (frame _ (retained_outside (depth := 96) v (by decide) call.sp h))

end Discv5.OnHandshake.ARM64
