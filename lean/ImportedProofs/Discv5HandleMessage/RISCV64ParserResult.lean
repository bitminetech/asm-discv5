import ImportedProofs.Discv5HandleMessage.RISCV64Parser

namespace Discv5.HandleMessage.RISCV64
open SendMessage (Layout Word)
open Crypto.Baseline (Authority Region)
open Crypto.RISCV64 (CPU)
open Rlp.RISCV64 (Routine LinkedImage)

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {l : Layout} {d : SendMessage.Input} {m : Arm64.Memory} {body : ByteArray}
  {pl : Rlp.Baseline.Placement} {auth : Authority} {s : CPU}
variable {tag : UInt8} {size : RLPDecode.Site.admits .message body}
open Rlp.Baseline (Event SafeTrace)
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Rlp.RISCV64 (decodePublicEvents calleeSaved decodeBodyWrites)
open Discv5.RLPDecode.RISCV64User (Input BatchLocalPath fullEvent)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {start : RegisterMachine}

def outputView (layout : TranslatedMemory) (t : RegisterMachine) : Arm64.Memory :=
  Arm64.Memory.ofFn (fun q => (t.mem[(layout.backing q).toNat]?).getD 0)

def parseTrace (pl : Rlp.Baseline.Placement) (l : Layout) (body : ByteArray) : List Event :=
  (decodePublicEvents pl.code.base (encodedArea l) (OnPong.itemsArea l) 24 body).map
    (fullEvent pl.code.base pl.stack.base)

theorem parser_progress (v : l.Valid d) (data : Prepared l m body s.mem.read8)
    (entry : Input (decoder l body size) pl auth s)
    (initial : VirtualState layout start s) (platform : PeerPlatform layout ram start s)
    (observed : ∀ q, pl.footprint (decoder l body size).call q → layout.observed q)
    (peers : List (List (PeerWrite layout ram)))
    (count : peers.length = (parseTrace pl l body).length) :
    ∃ t asts u,
      BatchLocalPath layout ram start s peers asts (parseTrace pl l body) t u ∧
      asts.length = peers.length ∧ peers.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] (parseTrace pl l body) ∧
      (∀ e ∈ parseTrace pl l body, e.sp = pl.stack.base) ∧
      VirtualState layout t u ∧ SystemRegistersAgree start t ∧ NativeEffects start t ∧
      RAMFrame ram start t ∧ ((∀ batch ∈ peers, batch = []) → RAMFrame layout.owned start t) ∧
      u.pc = pl.returnAddress ∧ (∀ r ∈ 1#5 :: calleeSaved, u.reg r = s.reg r) ∧
      Envelope l (outputView layout t) body tag (u.reg 10#5).toNat (inspect tag body) ∧
      u.mem = Rlp.ARM64.applyDecodeWrites (OnPong.itemsArea l).base s.mem
        (decodeBodyWrites body (OnPong.itemsArea l)) ∧
      (∀ q, ¬(OnPong.itemsArea l).Contains q → u.mem.read8 q = s.mem.read8 q) ∧
      (∀ q, (Region.mk (OnPong.itemsArea l).base 8).Contains q → u.mem.read8 q = s.mem.read8 q) ∧
      (∀ q, pl.footprint (decoder l body size).call q → (outputView layout t).read8 q = u.mem.read8 q) := by
  obtain ⟨events,shape,budget,safe,stack,run⟩ := links.decode entry initial platform observed
  change events = parseTrace pl l body at shape
  subst events
  obtain ⟨t,asts,u,path,ticks,view,sys,effects,frame,own,pc,kept,result,edits,saved,header,same⟩ :=
    run peers count
  refine ⟨t,asts,u,path,ticks.trans count.symm,count ▸ budget,safe,stack,view,sys,effects,frame,own,
    Option.some.inj (view.regs.pc.symm.trans pc),?_,?_,edits,saved,header,same⟩
  · intro r hr
    exact Option.some.inj ((view.regs.gprs r).symm.trans ((kept r hr).trans (initial.regs.gprs r)))
  · rw [view.regs.gprs 10#5] at result
    apply data.path (out := outputView layout t) (size := size) v result
    intro q inside
    have foot : pl.footprint (decoder l body size).call q :=
      ⟨encodedArea l,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)),inside⟩
    exact (same q foot).trans (saved q (fun hit => decoder_separate v q ⟨inside,hit⟩))

end Discv5.HandleMessage.RISCV64
