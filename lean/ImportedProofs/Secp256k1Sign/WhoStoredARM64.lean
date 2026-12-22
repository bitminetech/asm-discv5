import ImportedProofs.Secp256k1Sign.WhoStored
import ImportedProofs.Secp256k1Sign.WhoOfferARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open SendMessage (Within)
open SessionPut.ExpectedARM64 (EntryPolicy Completed)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2900000
set_option maxRecDepth 42000

variable {s t u : State} {i : Input} {j : Nat} {l : LinkLayout}
    {pt : Vector UInt8 33} {k : SessionKeys} {sig : ByteArray}

theorem InstallEntry.stored {tr} (h : InstallEntry l s i j u)
    (valid : i.layout.Valid i.send) (offer : Offer i j pt k sig u.mem)
    (first : Within (⟨u.sp - 96,96⟩ : Region) i.layout.stack)
    (second : Within (⟨u.sp - 96 - 96,96⟩ : Region) i.layout.stack)
    (entry : EntryPolicy (target l s.pc .install) (s.pc + 276) u)
    (run : Completed (target l s.pc .install) (s.pc + 276) u t tr) :
    HeaderActive s i j t ∧ t.pc = s.pc + 276 ∧ t.readReg64 .x0 = (chosenSlot i).base ∧
    Stored i k u.mem t.mem := by
  have root := _root_.ARM64.discv5_session_put.equal
  have effect := root.reference _ _ _ _ _ entry run
  have frame := (root.memorySafety _ _ _ _ _ entry run).1
  obtain ⟨live,_,pc,sp,_,regs⟩ := root.abi _ _ _ _ _ entry run
  refine ⟨⟨⟨sp.trans h.stack,live,(regs 19 (by decide)).trans h.slot,
    (regs 20 (by decide)).trans h.state,(regs 23 (by decide)).trans h.challenge,
    (regs 28 (by decide)).trans h.work⟩,(regs 21 (by decide)).trans h.header⟩,
    pc.trans h.back,effect.1.trans (put_selected h.args offer.session),⟨put_bytes h.args offer.session offer.keys effect,?_⟩⟩
  intro q seen off
  apply read8_of_cell
  apply frame.2
  · intro hit
    exact off_stack valid first seen (DeriveKeys.ARM64.ofWithin _ first.1 hit)
  · exact off_stack valid second seen
  · rw [put_selected h.args offer.session]
    exact fun hit => off (DeriveKeys.ARM64.ofWithin _ (chosen_inside valid).1 hit)

end Discv5.OnWhoareyou.ARM64
