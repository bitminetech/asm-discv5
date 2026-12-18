import ImportedProofs.Discv5OnHandshake.X86_64NodeEntry

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open OnMessagePacket (callSP local_slice retained_outside retained_frame Retained Intact)
open PacketEncode (SameBytes)
open PacketEncode.X86_64 (fixedRegs)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {s t : Cpu} {auth : NodeFind.X86_64.Authority}

theorem node_run {code : Word → Prop} {u : Cpu}
    (v : l.Valid d) (arch : l.isa = .x86_64) (call : AtChild base l q .node u)
    (work : q.work = l.scratch.base) (data : Searchable l i (byteView u.mem))
    (host : NodeFind.X86_64.RequestEndHost code auth u)
    (text : ∀ a, code a → ¬l.stack.Contains a)
    (back : canonical (sitePC base (resumeSite .node)) = true) :
    NodeFind.X86_64.Entry auth u ∧
    ∃ t xs, NodeFind.X86_64.Completed u t xs ∧ xs.length ≤ 135273 ∧
      Resume base l q .node t ∧ fixedRegs t = fixedRegs u ∧
      t.regs.rax = located l i ∧
      (∀ e ∈ xs, NodeFind.X86_64.Granted auth u e) ∧
      Intact l (byteView u.mem) (byteView t.mem) ∧
      SameBytes (byteView u.mem) (byteView t.mem) (OnMessagePacket.saves l) := by
  have arg := node_args call work
  have entry := node_entry v arch call arg data host text back
  have root := _root_.X86_64.discv5_node_find.equal
  obtain ⟨t,xs,run,limit,_⟩ := root.termination _ _ entry
  have result := root.reference _ _ _ _ entry run
  rw [arg.address data] at result
  obtain ⟨grant,frame⟩ := root.memorySafety _ _ _ _ entry run
  obtain ⟨pc,sp,bx,bp,r12,r13,r14,r15,live,df,xmm,mmx,csr,fs,gs,_⟩ := root.abi _ _ _ _ entry run
  have abi : Back u t := ⟨pc,sp,live.trans call.live,r15,r12,bx,bp,r14,r13⟩
  refine ⟨entry,t,xs,run,limit,abi.resume arch call,?_,result,grant,retained_frame v ?_⟩
  · exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))
  · exact fun a h => frame _ (retained_outside (depth := 64) v (by decide) call.sp h)

end Discv5.OnHandshake.X86_64
