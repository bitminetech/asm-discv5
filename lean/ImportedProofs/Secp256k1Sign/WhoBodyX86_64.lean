import ImportedProofs.Secp256k1Sign.WhoPlainX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.RequestMessage.X86_64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}

theorem MessageCall.leave {g tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j u) (valid : i.layout.Valid i.send)
    (first : Within ⟨(stack u).base,(stack u).size⟩ i.layout.stack)
    (second : Within ⟨(nested u).base,(nested u).size⟩ i.layout.stack)
    (en : Entry g u) (run : completed u v tr) :
    Sending s i j v ∧ v.rip = s.rip + 466 ∧
    Changes (held i) (byteView u.mem) (byteView v.mem) (messageWrites i) := by
  have root := _root_.X86_64.discv5_request_message.equal
  have safe := root.memorySafety g u v tr en run
  obtain ⟨sp,_,slot,state,header,chosen,_,work⟩ := root.abi g u v tr en run
  have top : v.regs.rsp = s.regs.rsp - 56 := by
    rw [sp,h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  refine ⟨⟨top,run.2.2,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,chosen.trans h.chosen⟩,run.2.1.trans h.back,?_⟩
  intro q seen away
  apply safe.2 q
  rintro ⟨reg,mem,hit⟩
  simp only [RequestMessage.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact off_stack valid first seen hit
  · exact off_stack valid second seen hit
  · rw [temporary,source,args.work] at hit
    exact away (.inl hit)
  · rw [output,destination,args.work] at hit
    exact away (.inr hit)

end Discv5.OnWhoareyou.X86_64
