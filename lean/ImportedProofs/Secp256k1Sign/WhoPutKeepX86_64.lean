import ImportedProofs.Secp256k1Sign.WhoAtPutX86_64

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


open Crypto.HMACSHA256.X86_64 (savedBase)
theorem Intact.put {a g f tr} (h : InstallEntry l s i j u)
    (old : Intact s i u) (offer : Offer i j pt k sig (byteView u.mem))
    (sub : Within ⟨(privateStack u).base,(privateStack u).size⟩ i.layout.stack)
    (entry : EntryPolicy a g f (s.rip + 282) u)
    (run : Completed (s.rip + 282) u t tr) : Intact s i t := by
  have valid := old.valid
  have slot := chosen_inside valid
  have frame := (_root_.X86_64.discv5_session_put.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  refine ⟨valid,old.free,old.actions,old.queue.trans ⟨valid.actions.1,?_⟩,?_⟩
  · intro q hit
    have off : ¬(chosenSlot i).Contains q := fun seen => valid.stateActions q ⟨slot.2 _ seen,hit⟩
    apply frame q (outside_actions valid sub hit)
    unfold outputSlot
    rw [put_selected h.args offer.session]
    exact off
  · intro b hb
    let q := savedBase s + BitVec.ofNat 64 b
    have off : ¬(chosenSlot i).Contains q := fun seen => old.free b hb (.inl (slot.2 _ seen))
    apply Eq.trans _ (old.saved b hb)
    apply frame
    · have addr : savedBase s + BitVec.ofNat 64 b = s.regs.rsp - 64 + BitVec.ofNat 64 (16+b) := by
        change s.regs.rsp - 48#64 + _ = _
        rw [BitVec.ofNat_add]
        bv_omega
      rw [privateStack,h.stack,addr]
      exact below_saved (s.regs.rsp - 64) 128 (16+b) (by omega)
    · unfold outputSlot
      rw [put_selected h.args offer.session]
      exact off

end Discv5.OnWhoareyou.X86_64
