import Proofs.Discv5HandleMessageRISCV64Link
import ImportedProofs.Discv5HandleMessage.RISCV64DecodeRun

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 380000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.RISCV64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
open Discv5.RLPDecode.RISCV64User (Input BatchLocalPath)
variable {layout : TranslatedMemory} {ram : Address → Prop} {cpu : CPU}


open PacketEncode (SameBytes)

def decodePC (pl : Rlp.Baseline.Placement) := Rlp.RISCV64.Routine.decode.address pl.code.base

def decodeCall (base : Address) (pl : Rlp.Baseline.Placement) (s : Machine) :=
  called s (decodePC pl) (sitePC base 45)

private theorem decode_registers {layout : TranslatedMemory}
    (seen : VirtualState layout (decodeCall base pl s) cpu)
    (src : s.regs.get? .x10 = some (encodedArea l).base)
    (dst : s.regs.get? .x11 = some (OnPong.itemsArea l).base) :
    cpu.pc = decodePC pl ∧ cpu.reg 10#5 = (encodedArea l).base ∧
      cpu.reg 11#5 = (OnPong.itemsArea l).base ∧ cpu.reg 1#5 = sitePC base 45 := by
  refine ⟨Option.some.inj (seen.regs.pc.symm.trans (read_put _ _ _)),?_,?_,?_⟩
  · have e := seen.regs.gprs 10#5
    change ((decodeCall base pl s).regs.get? .x10).map id = _ at e
    simp (disch := decide) only [Option.map_id,id_eq,decodeCall,called,read_put_other,src] at e
    exact Option.some.inj e.symm
  · have e := seen.regs.gprs 11#5
    change ((decodeCall base pl s).regs.get? .x11).map id = _ at e
    simp (disch := decide) only [Option.map_id,id_eq,decodeCall,called,read_put_other,dst] at e
    exact Option.some.inj e.symm
  · have e := seen.regs.gprs 1#5
    change ((decodeCall base pl s).regs.get? .x1).map id = _ at e
    simp (disch := decide) only [Option.map_id,id_eq,decodeCall,called,read_put_other,read_put] at e
    exact Option.some.inj e.symm

theorem decode_call (v : l.Valid d) (small : body.size ≤ 1279)
    (prior : SameBytes (copied l m body) (ramView p s) l.scratch)
    (space : DecoderSpace l pl auth)
    (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (ptr : s.regs.get? .x19 = some (encodedArea l).base)
    (grant : CanStore p (itemsState base l.scratch.base s) base 42 ((OnPong.itemsArea l).base + 0#64))
    (after : RegionReady p (itemsCapacityState p base (OnPong.itemsArea l).base 40984
      (itemsState base l.scratch.base s)) base stop)
    (linked : DecoderLinked p base (enterState p base l s) (decodePC pl))
    (back : pl.returnAddress = sitePC base 45)
    (aligned : Sail.BitVec.access (decodePC pl) 0 = 0#1)
    {code : Address → Prop} (unique : Reply.RISCV64.Unique p l code)
    (linear : OnPong.RISCV64.Contiguous p (OnPong.itemsArea l).base)
    (seen : VirtualState layout (decodeCall base pl (enterState p base l s)) cpu)
    (same : layout.backing = p.physical)
    (visible : ∀ q, l.scratch.Contains q → layout.observed q)
    (mapping : ParserMapping pl auth cpu)
    (sp : cpu.reg 2#5 = pl.stack.base)
    (align : (cpu.reg 2#5).toNat % 16 = 0) :
    let u := decodeCall base pl (enterState p base l s)
    ∃ trace, BodyReplay base stop s trace u ∧ trace.length ≤ 8 ∧
      trace = enterTrace base l ++ [mark base 44] ∧
      Retained l (ramView p s) (ramView p u) ∧ Prepared l m body cpu.mem.read8 ∧
      Input (decoder l body size) pl auth cpu := by
  let t := enterState p base l s
  let u := decodeCall base pl t
  obtain ⟨run,_,next⟩ := enter_run region pc work ptr grant after
  have reg : RegionReady p t base stop := fun z k eq => after z
    ((advance_kept (.refl _) (sitePC base 44) .x10 (encodedArea l).base rfl).trans k) eq
  have jump := decoder_jump (reg _ (.refl _) rfl) next linked aligned
    (reg _ (kept_put (.refl _) .nextPC _ rfl) rfl).compressed
  have hold := enter_hold (base := base) (s := s) v unique linear
  have agree := enter_agrees (base := base) prior (word_map unique linear (items_slot v).inside)
  have data : Prepared l m body (ramView p u).read8 := prepared_of_stores v small agree
  have actual := prepare_view v small same visible seen data
  obtain ⟨src,dst⟩ := enter_args p base l s
  obtain ⟨address,a,b,ret⟩ := decode_registers seen src dst
  have entered := parser_entry v size space mapping actual address a b sp align (ret.trans back.symm)
  refine ⟨_,run.append jump,?_,rfl,hold,actual,entered⟩
  change 8 ≤ 8
  decide

end Discv5.HandleMessage.RISCV64
