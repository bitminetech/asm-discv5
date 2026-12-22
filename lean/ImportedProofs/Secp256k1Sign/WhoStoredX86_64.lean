import ImportedProofs.Secp256k1Sign.WhoStored
import ImportedProofs.Secp256k1Sign.WhoOfferX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open SendMessage (Within)
open SessionPut.ExpectedX86_64 (EntryPolicy Completed privateStack outputSlot)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2800000
set_option maxRecDepth 43000

variable {s t u : Cpu} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}

theorem InstallEntry.stored {a g f tr} (h : InstallEntry l s i j u)
    (valid : i.layout.Valid i.send) (offer : Offer i j pt k sig (byteView u.mem))
    (sub : Within ⟨(privateStack u).base,(privateStack u).size⟩ i.layout.stack)
    (entry : EntryPolicy a g f (s.rip + 282) u)
    (run : Completed (s.rip + 282) u t tr) :
    HeaderActive s i j t ∧ t.rip = s.rip + 282 ∧ t.regs.rax = (chosenSlot i).base ∧
    Stored i k (byteView u.mem) (byteView t.mem) := by
  have root := _root_.X86_64.discv5_session_put.equal
  have effect := root.reference _ _ _ _ _ _ _ entry run
  have frame := (root.memorySafety _ _ _ _ _ _ _ entry run).1
  obtain ⟨⟨_,sp,bx,bp,r12,_,r14,r15,_⟩,live⟩ := root.abi _ _ _ _ _ _ _ entry run
  refine ⟨⟨⟨?_,live,bx.trans h.slot,bp.trans h.state,r14.trans h.challenge,r15.trans h.work⟩,
    r12.trans h.header⟩,run.2,effect.1.trans (put_selected h.args offer.session),
    ⟨put_bytes h.args offer.session offer.keys effect,?_⟩⟩
  · apply sp.trans
    rw [h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · intro q seen off
    apply frame q (off_stack valid sub seen)
    unfold outputSlot
    rw [put_selected h.args offer.session]
    exact off

end Discv5.OnWhoareyou.X86_64
