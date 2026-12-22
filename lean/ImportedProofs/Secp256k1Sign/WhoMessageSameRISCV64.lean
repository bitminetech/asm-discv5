import ImportedProofs.Secp256k1Sign.WhoMessagePublic
import ImportedProofs.Secp256k1Sign.WhoRecordPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoIncludeRISCV64
import ImportedProofs.Secp256k1Sign.WhoMessageRISCV64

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


open Discv5.PacketEncode.RISCV64 (view_word)
open Discv5.LogDistance.RISCV64 (link)

theorem MessageCall.same (x : MessageCall l s i j u) (y : MessageCall l t k j v)
    (a : MessageArgs i j p m) (b : MessageArgs k j p n)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : MessagePublic i k j)
    (left : RegistersAgree m u) (right : RegistersAgree n v) :
    RequestMessage.RISCV64.SamePublic p m n := by
  have cx : RequestMessage.RISCV64.context p m = i.layout.state := by
    rw [RequestMessage.RISCV64.context,a.work,← view_word]
    exact a.source.state
  have cy : RequestMessage.RISCV64.context p n = k.layout.state := by
    rw [RequestMessage.RISCV64.context,b.work,← view_word]
    exact b.source.state
  have contexts := cx.trans (pub.search.state.trans cy.symm)
  have seq : RequestMessage.RISCV64.sequence p m = RequestMessage.RISCV64.sequence p n := by
    rw [RequestMessage.RISCV64.sequence,RequestMessage.RISCV64.sequence,cx,cy,← view_word,← view_word]
    exact a.source.sequence.trans (pub.sequence.trans b.source.sequence.symm)
  have first : RequestMessage.RISCV64.requestType p m = (ramView p m).read8 (request i j + 125) := by
    rw [RequestMessage.RISCV64.requestType,a.addr]
    rfl
  have second : RequestMessage.RISCV64.requestType p n = (ramView p n).read8 (request k j + 125) := by
    rw [RequestMessage.RISCV64.requestType,b.addr]
    rfl
  have kind := first.trans (a.source.kind.trans
    (pub.kind.trans (b.source.kind.symm.trans second.symm)))
  have work := a.work.trans (pub.search.context.trans b.work.symm)
  have addr := a.addr.trans (pub.address.trans b.addr.symm)
  have sx : m.regs.get? .x2 = some (u.reg 2) := reg_eq (left.gprs 2)
  have sy : n.regs.get? .x2 = some (v.reg 2) := reg_eq (right.gprs 2)
  have rx : m.regs.get? .x1 = some (u.reg 1) := reg_eq (left.gprs 1)
  have ry : n.regs.get? .x1 = some (v.reg 1) := reg_eq (right.gprs 1)
  refine ⟨work,addr,?_,?_,kind,contexts,seq,?_⟩
  · simp only [RequestMessage.RISCV64.stackPointer,sx,sy,Option.getD_some,x.stack,y.stack,sp]
  · simp only [link,rx,ry,Option.getD_some,x.back,y.back,pc]
  · intro ne
    rw [RequestDispatch.RISCV64.read_table (p := p) a.addr,RequestDispatch.RISCV64.read_table (p := p) b.addr]
    rw [first] at ne
    exact pub.table a.source b.source vi vk wi wk ne

end Discv5.OnWhoareyou.RISCV64
