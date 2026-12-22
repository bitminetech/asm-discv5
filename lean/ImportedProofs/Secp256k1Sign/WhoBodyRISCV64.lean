import ImportedProofs.Secp256k1Sign.WhoPlainRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
open Discv5.RequestMessage.RISCV64 (Entry Completed stack nested temporary output source destination)
open SendMessage (Within Changes)

set_option maxHeartbeats 3400000
set_option maxRecDepth 40000

variable {s t u v : CPU} {i : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

theorem MessageCall.leave {tr} (h : MessageCall l s i j u)
    (args : MessageArgs i j p m) (valid : i.layout.Valid i.send)
    (first : Within ⟨(stack m).base,(stack m).size⟩ i.layout.stack)
    (second : Within ⟨(nested m).base,(nested m).size⟩ i.layout.stack)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (unique : ∀ q, held i q → ∀ b, i.layout.stack.Contains b ∨ i.layout.scratch.Contains b →
      p.physical q = p.physical b → q = b)
    (en : Entry p m (target l s.pc .message)) (run : Completed (target l s.pc .message) m n tr) :
    Sending s i j v ∧ v.pc = s.pc + 398 ∧
    Changes (held i) (ramView p m) (ramView p n) (messageWrites i) := by
  have root := _root_.RISCV64.discv5_request_message.equal
  have safe := root.memorySafety p m (target l s.pc .message) n tr en run
  obtain ⟨pc,sp,regs,_⟩ := root.abi p m (target l s.pc .message) n tr en run
  have back : m.regs.get? .x1 = some (u.reg 1) := reg_eq (start.gprs 1)
  rw [LogDistance.RISCV64.link,back,Option.getD_some] at pc
  have a2 : m.regs.get? .x2 = some (u.reg 2) := reg_eq (start.gprs 2)
  have b2 : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have a9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have b9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have a18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have b18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have a26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have b26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  have a19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.gprs 19)
  have b19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.gprs 19)
  have a20 : m.regs.get? .x20 = some (u.reg 20) := reg_eq (start.gprs 20)
  have b20 : n.regs.get? .x20 = some (v.reg 20) := reg_eq (stop.gprs 20)
  refine ⟨⟨(Option.some.inj (b2.symm.trans (sp.trans a2))).trans h.stack,
    (Option.some.inj (b9.symm.trans ((regs 2 (by decide)).trans a9))).trans h.slot,
    (Option.some.inj (b18.symm.trans ((regs 3 (by decide)).trans a18))).trans h.state,
    (Option.some.inj (b26.symm.trans ((regs 11 (by decide)).trans a26))).trans h.work,
    (Option.some.inj (b19.symm.trans ((regs 4 (by decide)).trans a19))).trans h.header,
    (Option.some.inj (b20.symm.trans ((regs 5 (by decide)).trans a20))).trans h.chosen⟩,
    (Option.some.inj (stop.pc.symm.trans pc)).trans h.back,?_⟩
  intro q seen away
  refine congrArg (fun x => Option.getD x 0) (safe.2.outside (p.physical q) ?_)
  rintro ⟨b,⟨reg,mem,hit⟩,eq⟩
  have room := valid.room
  have tmp := SendMessage.offset_within (off := 11016) (n := 37) valid.scratch.1 (by omega) (by decide)
  have out := SendMessage.offset_within (off := 5472) (n := 1304) valid.scratch.1 (by omega) (by decide)
  simp only [RequestMessage.RISCV64.owned,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact off_stack valid first seen ((unique q seen b (.inl (first.2 b hit)) eq).symm ▸ hit)
  · exact off_stack valid second seen ((unique q seen b (.inl (second.2 b hit)) eq).symm ▸ hit)
  · rw [temporary,source,args.work] at hit
    exact away (.inl ((unique q seen b (.inr (tmp.2 b hit)) eq).symm ▸ hit))
  · rw [output,destination,args.work] at hit
    exact away (.inr ((unique q seen b (.inr (out.2 b hit)) eq).symm ▸ hit))

end Discv5.OnWhoareyou.RISCV64
