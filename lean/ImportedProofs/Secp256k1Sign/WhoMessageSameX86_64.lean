import ImportedProofs.Secp256k1Sign.WhoMessagePublic
import ImportedProofs.Secp256k1Sign.WhoMessageFrameX86_64
import ImportedProofs.Secp256k1Sign.WhoIncludeX86_64
import ImportedProofs.Secp256k1Sign.WhoMessageX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}



open Crypto.X86_64 (byteView_read64)

theorem MessageCall.same (x : MessageCall l s i j u) (y : MessageCall l t k j v)
    (a : MessageArgs i j u) (b : MessageArgs k j v)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : MessagePublic i k j)
    :
    RequestMessage.X86_64.SamePublic u v := by
  have cx : RequestMessage.X86_64.context u = i.layout.state := by
    rw [RequestMessage.X86_64.context,a.work,byteView_read64]
    exact a.source.state
  have cy : RequestMessage.X86_64.context v = k.layout.state := by
    rw [RequestMessage.X86_64.context,b.work,byteView_read64]
    exact b.source.state
  have contexts := cx.trans (pub.search.state.trans cy.symm)
  have seq : RequestMessage.X86_64.sequence u = RequestMessage.X86_64.sequence v := by
    rw [RequestMessage.X86_64.sequence,RequestMessage.X86_64.sequence,cx,cy,byteView_read64,byteView_read64]
    exact a.source.sequence.trans (pub.sequence.trans b.source.sequence.symm)
  have first : RequestMessage.X86_64.requestType u = (byteView u.mem).read8 (request i j + 125) := by
    rw [RequestMessage.X86_64.requestType,a.addr]
    rfl
  have second : RequestMessage.X86_64.requestType v = (byteView v.mem).read8 (request k j + 125) := by
    rw [RequestMessage.X86_64.requestType,b.addr]
    rfl
  have kind := first.trans (a.source.kind.trans
    (pub.kind.trans (b.source.kind.symm.trans second.symm)))
  have work := a.work.trans (pub.search.context.trans b.work.symm)
  have addr := a.addr.trans (pub.address.trans b.addr.symm)
  refine ⟨by rw [x.pc,y.pc,pc],by rw [x.stack,y.stack,sp],work,addr,?_,kind,
    fun _ => ⟨contexts,seq⟩,?_⟩
  · rw [RequestMessage.X86_64.continuation,RequestMessage.X86_64.continuation,x.back,y.back,pc]
  · intro ne
    rw [RequestDispatch.X86_64.read_table a.addr,RequestDispatch.X86_64.read_table b.addr]
    rw [first] at ne
    exact pub.table a.source b.source vi vk wi wk ne

end Discv5.OnWhoareyou.X86_64
