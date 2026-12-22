import ImportedProofs.Secp256k1Sign.WhoPrefixRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.SendMessage.RISCV64 (PrefixEffect)
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 2200000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}
    {p : Placement} {m n : RegisterMachine}

open Discv5.StoreBE.RISCV64 (inputValue output link)
open SendMessage.Layout (atOffset)

open Discv5.PacketEncode.RISCV64 (seqPlacement)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem CounterCall.args (h : CounterCall l s i j u) (view : RegistersAgree m u) :
    StoreBE.RISCV64.pointer m = i.layout.nonce.base ∧ inputValue m = 1 ∧ (output m).size = 4 ∧
    m.regs.get? .x2 = some (frameSP s) ∧ link m = s.pc + 324 := by
  have a : m.regs.get? .x10 = some (u.reg 10) := reg_eq (view.gprs 10)
  have b : m.regs.get? .x11 = some (u.reg 11) := reg_eq (view.gprs 11)
  have c : m.regs.get? .x12 = some (u.reg 12) := reg_eq (view.gprs 12)
  have sp : m.regs.get? .x2 = some (u.reg 2) := reg_eq (view.gprs 2)
  have ret : m.regs.get? .x1 = some (u.reg 1) := reg_eq (view.gprs 1)
  simp only [Option.getD_some,StoreBE.RISCV64.pointer,inputValue,output,StoreBE.RISCV64.count,link,a,b,c,sp,ret,h.dst,h.value,h.len,h.stack,h.back,and_self]
  decide

theorem CounterCall.frame {p : Placement} {tr} (h : CounterCall l s i j u) (vld : i.layout.Valid i.send)
    (start : RegistersAgree m u)
    (unique : ∀ q, held i q → ∀ b, i.layout.scratch.Contains b → p.physical q = p.physical b → q = b)
    (run : PrefixEffect (seqPlacement p) (target l s.pc .storeCounter) m n tr) :
    SendMessage.Changes (held i) (ramView p m) (ramView p n) (atOffset i.layout.scratch 1216 4).Contains := by
  have dst := (h.args start).1
  have len := run.width
  intro q seen away
  have frame := run.frame (p.physical q).toNat
  refine congrArg (fun x => Option.getD x 0) (frame ?_)
  rintro ⟨k,hk,eq⟩
  rw [len] at hk
  have room := vld.room
  have part := SendMessage.offset_within (off := 1216) (n := 4) vld.scratch.1 (by omega) (by decide)
  have hit := caller_region_contains_offset _ part.1 k hk
  have equal : p.physical q = p.physical (i.layout.nonce.base + BitVec.ofNat 64 k) := by
    rw [← dst]
    exact BitVec.eq_of_toNat_eq eq
  exact away ((unique q seen _ (part.2 _ hit) equal).symm ▸ hit)

theorem CounterCall.leave {tr} (h : CounterCall l s i j u) (vld : i.layout.Valid i.send)
    (start : RegistersAgree m u) (stop : RegistersAgree n v)
    (unique : ∀ q, held i q → ∀ b, i.layout.scratch.Contains b → p.physical q = p.physical b → q = b)
    (run : PrefixEffect (seqPlacement p) (target l s.pc .storeCounter) m n tr) :
    Sending s i j v ∧ v.pc = s.pc + 324 ∧
    SendMessage.Changes (held i) (ramView p m) (ramView p n) (atOffset i.layout.scratch 1216 4).Contains := by
  have stack := (h.args start).2.2.2.1
  have back := (h.args start).2.2.2.2
  have reg := run.keep.protectedRegisters
  have sp : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.gprs 2)
  have s19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.gprs 19)
  have t19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.gprs 19)
  have s9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.gprs 9)
  have t9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.gprs 9)
  have s18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.gprs 18)
  have t18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.gprs 18)
  have s20 : m.regs.get? .x20 = some (u.reg 20) := reg_eq (start.gprs 20)
  have t20 : n.regs.get? .x20 = some (v.reg 20) := reg_eq (stop.gprs 20)
  have s26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.gprs 26)
  have t26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.gprs 26)
  refine ⟨⟨Option.some.inj (sp.symm.trans (run.sp.trans stack)),
    (Option.some.inj (t9.symm.trans ((reg .x9 (by decide)).trans s9))).trans h.slot,
    (Option.some.inj (t18.symm.trans ((reg .x18 (by decide)).trans s18))).trans h.state,
    (Option.some.inj (t26.symm.trans ((reg .x26 (by decide)).trans s26))).trans h.work,
    (Option.some.inj (t19.symm.trans ((reg .x19 (by decide)).trans s19))).trans h.header,
    (Option.some.inj (t20.symm.trans ((reg .x20 (by decide)).trans s20))).trans h.chosen⟩,
    Option.some.inj (stop.pc.symm.trans (run.run.returns.trans (congrArg some back))),?_⟩
  exact h.frame vld start unique run

open private actual from Equal.Discv5StoreBERISCV64

theorem CounterCall.pair {q : Placement} (a : CounterCall l s i j u) (b : CounterCall l t k j v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc)
    (one : RegistersAgree m u) (two : RegistersAgree n v)
    (left : StoreBE.RISCV64.Entry (seqPlacement p) (target l s.pc .storeCounter) m)
    (right : StoreBE.RISCV64.Entry (seqPlacement q) (target l t.pc .storeCounter) n) :
    ∃ x y tr, PrefixEffect (seqPlacement p) (target l s.pc .storeCounter) m x tr ∧
      PrefixEffect (seqPlacement q) (target l t.pc .storeCounter) n y tr ∧
      CounterBytes i (ramView p x) ∧ CounterBytes k (ramView q y) := by
  obtain ⟨d1,v1,n1,_,_⟩ := a.args one
  obtain ⟨d2,v2,n2,_,_⟩ := b.args two
  obtain ⟨x,xs,run1,first⟩ := write_counter (l := i.layout) left n1 d1 v1
  obtain ⟨y,ys,run2,second⟩ := write_counter (l := k.layout) right n2 d2 v2
  have eq : xs = ys := by
    rw [(actual left run1.run).1,
      (actual right run2.run).1,pc,d1,d2,n1,n2]
    unfold SendMessage.Layout.nonce atOffset
    rw [pub.context]
  exact ⟨x,y,xs,run1,eq.symm ▸ run2,first,second⟩

end Discv5.OnWhoareyou.RISCV64
