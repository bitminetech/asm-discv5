import ImportedProofs.Discv5HandleMessage.RISCV64StartBody

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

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

open Rlp.Reference (itemAt)

open PacketEncode (SameBytes)

theorem parse (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (prior : SameBytes (copied l m body) (ramView p s) l.scratch)
    (space : DecoderSpace l pl auth)
    (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (held : Tagged l tag s)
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
    (scratch : ∀ q, l.scratch.Contains q → layout.observed q)
    (mapping : ParserMapping pl auth cpu)
    (sp : cpu.reg 2#5 = pl.stack.base)
    (align : (cpu.reg 2#5).toNat % 16 = 0)
    (platform : PeerPlatform layout ram (decodeCall base pl (enterState p base l s)) cpu)
    (observed : ∀ q, pl.footprint (decoder l body size).call q → layout.observed q)
    (visible : ∀ q, ProtectedByte l q → layout.observed q)
    (peers : List (List (PeerWrite layout ram)))
    (count : peers.length = (parseTrace pl l body).length)
    (post : ∀ t, (∀ q, layout.observed q → ¬(OnPong.itemsArea l).Contains q →
        (ramView p t).read8 q = (ramView p (decodeCall base pl (enterState p base l s))).read8 q) →
      Returned (decodeCall base pl (enterState p base l s)) t → SystemRegistersAgree (decodeCall base pl (enterState p base l s)) t →
        RAMFrame ram (decodeCall base pl (enterState p base l s)) t →
        RegionReady p t base stop ∧
        (∀ z, Kept t z → z.mem = t.mem → WordRead p z (OnPong.header l + 8#64)) ∧
        (∀ z, Kept t z → z.mem = t.mem → WordRead p z (row l 0))) :
    let call := decodeCall base pl (enterState p base l s)
    ∃ trace, BodyReplay base stop s trace call ∧ trace.length ≤ 8 ∧
      trace = enterTrace base l ++ [mark base 44] ∧
      Input (decoder l body size) pl auth cpu ∧
    ∃ t asts u,
      BatchLocalPath layout ram call cpu peers asts (parseTrace pl l body) t u ∧
      asts.length = peers.length ∧ peers.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] (parseTrace pl l body) ∧
      (∀ e ∈ parseTrace pl l body, e.sp = pl.stack.base) ∧
      VirtualState layout t u ∧ SystemRegistersAgree call t ∧ NativeEffects call t ∧
      RAMFrame ram call t ∧ ((∀ batch ∈ peers, batch = []) → RAMFrame layout.owned call t) ∧
      Returned call t ∧ t.regs.get? .x10 = some (u.reg 10#5) ∧
      Envelope l (ramView p t) body tag (u.reg 10#5).toNat (inspect tag body) ∧
      Retained l (ramView p call) (ramView p t) ∧
      (∀ q, layout.observed q → ¬(OnPong.itemsArea l).Contains q →
        (ramView p t).read8 q = (ramView p call).read8 q) ∧
      ∃ z xs, BodyReplay base stop t xs z ∧ xs.length ≤ 10 ∧
        z.mem = t.mem ∧ Carried s z ∧ Tagged l tag z ∧ Retained l (ramView p s) (ramView p z) ∧
        ((z.regs.get? .PC = some (sitePC base 95) ∧
        ((inspect tag body = .malformed ∧ xs = decodeFailedTrace base) ∨
         (inspect tag body = .nonList ∧ xs = decodeFailedTrace base ++ rootTrace base l))) ∨
       (z.regs.get? .PC = some (sitePC base 54) ∧ z.regs.get? .x26 = some l.scratch.base ∧
          xs = decodeFailedTrace base ++ rootTrace base l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (ramView p z) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (ramView p z) body tag fields (inspect tag body))) := by
  obtain ⟨trace,setup,cost,exactTrace,saved,data,input⟩ :=
    decode_call (size := size) v size.2 prior space region pc held.work ptr
      grant after linked back aligned unique linear seen same scratch mapping sp align
  obtain ⟨t,asts,u,path,ticks,bound,safe,stack,measured,sys,effects,frame,noPeer,ret,status,result,keep,bytes,
      z,xs,steps,limit,eq,carried,label,stable,decision⟩ :=
    read_root v held data input seen platform same observed visible peers count post
  exact ⟨trace,setup,cost,exactTrace,input,t,asts,u,path,ticks,bound,safe,stack,measured,sys,effects,frame,noPeer,ret,status,result,keep,bytes,
    z,xs,steps,limit,eq,carried,label,saved.trans stable,decision⟩

end Discv5.HandleMessage.RISCV64
