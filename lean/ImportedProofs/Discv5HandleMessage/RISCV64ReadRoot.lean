import ImportedProofs.Discv5HandleMessage.RISCV64ReadField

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

theorem read_root (v : l.Valid d) (held : Tagged l tag s)
    (data : Prepared l m body cpu.mem.read8) (input : Input (decoder l body size) pl auth cpu)
    (initial : VirtualState layout (decodeCall base pl (enterState p base l s)) cpu) (platform : PeerPlatform layout ram (decodeCall base pl (enterState p base l s)) cpu)
    (same : layout.backing = p.physical)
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
        z.mem = t.mem ∧ Carried s z ∧ Tagged l tag z ∧ Retained l (ramView p call) (ramView p z) ∧
        ((z.regs.get? .PC = some (sitePC base 95) ∧
        ((inspect tag body = .malformed ∧ xs = decodeFailedTrace base) ∨
         (inspect tag body = .nonList ∧ xs = decodeFailedTrace base ++ rootTrace base l))) ∨
       (z.regs.get? .PC = some (sitePC base 54) ∧ z.regs.get? .x26 = some l.scratch.base ∧
          xs = decodeFailedTrace base ++ rootTrace base l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (ramView p z) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (ramView p z) body tag fields (inspect tag body))) := by
  let call := decodeCall base pl (enterState p base l s)
  obtain ⟨t,asts,u,path,ticks,bound,safe,sp,measured,sys,effects,frame,noPeer,ret,status,result,keep,bytes⟩ :=
    decode_run v tag data input initial platform same observed visible peers count
  obtain ⟨pc,pre⟩ := decoder_carried ret
  have work := (pre.tagged held).work
  obtain ⟨reg,off,word⟩ := post t bytes ret sys frame
  obtain ⟨z,xs,steps,limit,_,eq,branch,decision⟩ :=
    decide_root reg pc work status result off word
  have carried := pre.trans (root_carried branch)
  have stable : Retained l (ramView p call) (ramView p z) := by
    simp only [ramView,view,eq]
    exact keep
  exact ⟨t,asts,u,path,ticks,bound,safe,sp,measured,sys,effects,frame,noPeer,ret,status,result,keep,bytes,
    z,xs,steps,limit,eq,carried,carried.tagged held,stable,decision⟩

end Discv5.HandleMessage.RISCV64
