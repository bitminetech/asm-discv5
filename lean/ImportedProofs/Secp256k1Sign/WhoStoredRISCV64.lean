import ImportedProofs.Secp256k1Sign.WhoStored
import ImportedProofs.Secp256k1Sign.WhoOfferRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.PacketEncode.RISCV64 (translation ramView)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.SessionPut.RISCV64 (Entry Completed stack outputSlot)
open SendMessage (Within)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

set_option maxHeartbeats 3200000
set_option maxRecDepth 44000

variable {s u v : CPU} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}
    {p : Placement} {m n : RegisterMachine}

theorem InstallEntry.stored {tr} {seen owned : Addr → Prop} (h : InstallEntry l s i j u)
    (valid : i.layout.Valid i.send) (init : i.Valid) (w : waiting i = some j)
    (offer : Offer i j pt k sig u.mem)
    (sub : Within ⟨(stack m).base,224⟩ i.layout.stack)
    (visible : ∀ q, held i q → seen q)
    (unique : ∀ q, held i q → ∀ b, i.layout.stack.Contains b ∨ i.layout.stateArea.Contains b →
      p.physical q = p.physical b → q = b)
    (start : VirtualState (translation p seen owned) m u)
    (stop : VirtualState (translation p seen owned) n v)
    (entry : Entry p m (target l s.pc .install))
    (run : Completed (target l s.pc .install) m n tr) :
    HeaderActive s i j v ∧ v.pc = s.pc + 272 ∧ v.reg 10 = (chosenSlot i).base ∧
    Stored i k u.mem v.mem := by
  have root := _root_.RISCV64.discv5_session_put.equal
  have effect := root.reference _ _ _ _ _ entry run
  have frame := (root.memorySafety _ _ _ _ _ entry run).2.1
  obtain ⟨pc,sp,regs,_⟩ := root.abi _ _ _ _ _ entry run
  have args := h.args start.regs
  have data : Offer i j pt k sig (ramView p m) :=
    offer.keep valid init w (fun q hit => start.ram q (visible q hit))
  have chosen := put_selected args data.session
  have output := effect.1.trans (congrArg some chosen)
  have bytes := put_bytes (t := n) args data.session data.keys effect.2.1
  have slot := chosen_inside valid
  have back : m.regs.get? .x1 = some (u.reg 1) := reg_eq (start.regs.gprs 1)
  rw [LogDistance.RISCV64.link,back,Option.getD_some] at pc
  have a2 : m.regs.get? .x2 = some (u.reg 2) := reg_eq (start.regs.gprs 2)
  have b2 : n.regs.get? .x2 = some (v.reg 2) := reg_eq (stop.regs.gprs 2)
  have a9 : m.regs.get? .x9 = some (u.reg 9) := reg_eq (start.regs.gprs 9)
  have b9 : n.regs.get? .x9 = some (v.reg 9) := reg_eq (stop.regs.gprs 9)
  have a18 : m.regs.get? .x18 = some (u.reg 18) := reg_eq (start.regs.gprs 18)
  have b18 : n.regs.get? .x18 = some (v.reg 18) := reg_eq (stop.regs.gprs 18)
  have a19 : m.regs.get? .x19 = some (u.reg 19) := reg_eq (start.regs.gprs 19)
  have b19 : n.regs.get? .x19 = some (v.reg 19) := reg_eq (stop.regs.gprs 19)
  have a21 : m.regs.get? .x21 = some (u.reg 21) := reg_eq (start.regs.gprs 21)
  have b21 : n.regs.get? .x21 = some (v.reg 21) := reg_eq (stop.regs.gprs 21)
  have a26 : m.regs.get? .x26 = some (u.reg 26) := reg_eq (start.regs.gprs 26)
  have b26 : n.regs.get? .x26 = some (v.reg 26) := reg_eq (stop.regs.gprs 26)
  have b10 : n.regs.get? .x10 = some (v.reg 10) := reg_eq (stop.regs.gprs 10)
  refine ⟨⟨⟨(Option.some.inj (b2.symm.trans (sp.trans a2))).trans h.stack,
    (Option.some.inj (b9.symm.trans ((regs 2 (by decide)).trans a9))).trans h.slot,
    (Option.some.inj (b18.symm.trans ((regs 3 (by decide)).trans a18))).trans h.state,
    (Option.some.inj (b21.symm.trans ((regs 6 (by decide)).trans a21))).trans h.challenge,
    (Option.some.inj (b26.symm.trans ((regs 11 (by decide)).trans a26))).trans h.work⟩,
    (Option.some.inj (b19.symm.trans ((regs 4 (by decide)).trans a19))).trans h.header⟩,
    (Option.some.inj (stop.regs.pc.symm.trans pc)).trans h.back,Option.some.inj (b10.symm.trans output),
    ⟨?_,?_⟩⟩
  · intro b hb
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ slot.1 b hb
    exact (stop.ram _ (visible _ (.inl (slot.2 _ hit)))).symm.trans (bytes b hb)
  · intro q hit off
    rw [← stop.ram q (visible q hit),← start.ram q (visible q hit)]
    refine congrArg (fun z => Option.getD z 0) (frame _ ?_)
    rintro ⟨b,hb,eq⟩
    rcases hb with dst|localStack
    · unfold outputSlot at dst
      rw [chosen] at dst
      have inside : (chosenSlot i).Contains b := dst
      exact off ((unique q hit b (.inr (slot.2 b inside)) eq.symm).symm ▸ inside)
    · have same := unique q hit b (.inl (sub.2 b localStack)) eq.symm
      subst b
      exact off_stack valid sub hit localStack

end Discv5.OnWhoareyou.RISCV64
