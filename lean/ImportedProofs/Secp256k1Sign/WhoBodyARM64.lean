import ImportedProofs.Secp256k1Sign.WhoPlainARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.RequestMessage.ARM64 (Entry completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : State} {i : Input} {j : Nat} {l : LinkLayout}

theorem MessageCall.leave {tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j u) (valid : i.layout.Valid i.send)
    (first : Within ⟨(stack u).base,(stack u).size⟩ i.layout.stack)
    (second : Within ⟨(nested u).base,(nested u).size⟩ i.layout.stack)
    (en : Entry u) (run : completed u v tr) :
    Sending s i j v ∧ v.pc = s.pc + 432 ∧
    Changes (held i) u.mem v.mem (messageWrites i) := by
  have root := _root_.ARM64.discv5_request_message.equal
  have safe := root.memorySafety u v tr en run
  obtain ⟨sp,_,reg⟩ := root.abi u v tr en run
  refine ⟨⟨sp.trans h.stack,run.2.2,
    (reg 19 (by decide) (by decide)).trans h.slot,
    (reg 20 (by decide) (by decide)).trans h.state,
    (reg 28 (by decide) (by decide)).trans h.work,
    (reg 21 (by decide) (by decide)).trans h.header,
    (reg 22 (by decide) (by decide)).trans h.chosen⟩,run.2.1.trans h.back,?_⟩
  intro q seen away
  apply Crypto.ARM64.Imported.read8_of_cell
  apply safe.2.1 q
  rintro (a|b|tmp|out)
  · exact off_stack valid first seen a
  · exact off_stack valid second seen b
  · rw [temporary,source,args.work] at tmp
    exact away (.inl tmp)
  · rw [output,destination,args.work] at out
    exact away (.inr out)

end Discv5.OnWhoareyou.ARM64
