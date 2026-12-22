import ImportedProofs.Secp256k1Sign.WhoMessagePublic
import ImportedProofs.Secp256k1Sign.WhoMessageFrameARM64
import ImportedProofs.Secp256k1Sign.WhoIncludeARM64
import ImportedProofs.Secp256k1Sign.WhoMessageARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}





theorem MessageCall.same (x : MessageCall l s i j u) (y : MessageCall l t k j v)
    (a : MessageArgs i j u) (b : MessageArgs k j v)
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : MessagePublic i k j)
    :
    RequestMessage.ARM64.SamePublic u v := by
  have cx : RequestMessage.ARM64.context u = i.layout.state := by
    rw [RequestMessage.ARM64.context,a.work]
    exact a.source.state
  have cy : RequestMessage.ARM64.context v = k.layout.state := by
    rw [RequestMessage.ARM64.context,b.work]
    exact b.source.state
  have contexts := cx.trans (pub.search.state.trans cy.symm)
  have seq : RequestMessage.ARM64.sequence u = RequestMessage.ARM64.sequence v := by
    rw [RequestMessage.ARM64.sequence,RequestMessage.ARM64.sequence,cx,cy]
    exact a.source.sequence.trans (pub.sequence.trans b.source.sequence.symm)
  have first : RequestMessage.ARM64.requestType u = u.mem.read8 (request i j + 125) := by
    rw [RequestMessage.ARM64.requestType,a.addr]
    rfl
  have second : RequestMessage.ARM64.requestType v = v.mem.read8 (request k j + 125) := by
    rw [RequestMessage.ARM64.requestType,b.addr]
    rfl
  have kind := first.trans (a.source.kind.trans
    (pub.kind.trans (b.source.kind.symm.trans second.symm)))
  have work := a.work.trans (pub.search.context.trans b.work.symm)
  have addr := a.addr.trans (pub.address.trans b.addr.symm)
  refine ⟨by rw [x.pc,y.pc,pc],by rw [x.stack,y.stack,sp],work,addr,?_,kind,
    fun _ => ⟨contexts,seq⟩,?_⟩
  · rw [RequestMessage.ARM64.returnPC,RequestMessage.ARM64.returnPC,x.back,y.back,pc]
  · intro ne
    rw [RequestDispatch.ARM64.read_table a.addr,RequestDispatch.ARM64.read_table b.addr]
    rw [first] at ne
    exact pub.table a.source b.source vi vk wi wk ne

end Discv5.OnWhoareyou.ARM64
