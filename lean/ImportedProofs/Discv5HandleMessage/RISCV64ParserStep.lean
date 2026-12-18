import ImportedProofs.Discv5HandleMessage.RISCV64PayloadStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open Crypto.Baseline (Authority)
open Rlp.Baseline (SafeTrace)
open OnPong.RISCV64 (Returned)
open PacketEncode (SameBytes)
open Rlp.Reference (itemAt)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {access : Authority}
open Crypto.RISCV64 (CPU)

open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
open Discv5.RLPDecode.RISCV64User (Input BatchLocalPath)
variable {layout : TranslatedMemory} {ram : Address → Prop} {cpu : CPU}

variable {peers : List (List (PeerWrite layout ram))}

structure ParserHost (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (initial s : Machine)
    (pl : Rlp.Baseline.Placement) (access : Authority) (body : ByteArray) (size : RLPDecode.Site.admits .message body)
    (layout : TranslatedMemory) (ram : Address → Prop) (cpu : CPU)
    (peers : List (List (PeerWrite layout ram))) : Prop where
  space : DecoderSpace l pl access
  frame : (stack initial).base = pl.stack.base
  cover : ∀ q, code q → layout.observed q
  region : RegionReady p s base (link initial)
  grant : CanStore p (itemsState base l.scratch.base s) base 42 ((OnPong.itemsArea l).base + 0#64)
  after : RegionReady p (itemsCapacityState p base (OnPong.itemsArea l).base 40984
      (itemsState base l.scratch.base s)) base (link initial)
  linked : DecoderLinked p base (enterState p base l s) (decodePC pl)
  back : pl.returnAddress = sitePC base 45
  aligned : Sail.BitVec.access (decodePC pl) 0 = 0#1
  linear : OnPong.RISCV64.Contiguous p (OnPong.itemsArea l).base
  seen : VirtualState layout (decodeCall base pl (enterState p base l s)) cpu
  same : layout.backing = p.physical
  scratch : ∀ q, l.scratch.Contains q → layout.observed q
  mapping : ParserMapping pl access cpu
  platform : PeerPlatform layout ram (decodeCall base pl (enterState p base l s)) cpu
  observed : ∀ q, pl.footprint (decoder l body size).call q → layout.observed q
  visible : ∀ q, ProtectedByte l q → layout.observed q
  count : peers.length = (parseTrace pl l body).length
  post : ∀ t, (∀ q, layout.observed q → ¬(OnPong.itemsArea l).Contains q →
        (ramView p t).read8 q = (ramView p (decodeCall base pl (enterState p base l s))).read8 q) →
      Returned (decodeCall base pl (enterState p base l s)) t → SystemRegistersAgree (decodeCall base pl (enterState p base l s)) t →
        RAMFrame ram (decodeCall base pl (enterState p base l s)) t →
        RegionReady p t base (link initial) ∧
        (∀ z, Kept t z → z.mem = t.mem → WordRead p z (OnPong.header l + 8#64)) ∧
        (∀ z, Kept t z → z.mem = t.mem → WordRead p z (row l 0))

theorem Station.decode (here : Station p base l code initial s) (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (prior : SameBytes (copied l m body) (ramView p s) l.scratch)
    (pc : s.regs.get? .PC = some (sitePC base 37)) (held : Tagged l tag s)
    (ptr : s.regs.get? .x19 = some (encodedArea l).base)
    (host : ParserHost p base l code initial s pl access body size layout ram cpu peers) :
    let call := decodeCall base pl (enterState p base l s)
    BodyReplay base (link initial) s (toDecoder base l) call ∧
      Input (decoder l body size) pl access cpu ∧
    ∃ t asts u,
      BatchLocalPath layout ram call cpu peers asts (parseTrace pl l body) t u ∧
      asts.length = peers.length ∧ peers.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl access [] (parseTrace pl l body) ∧
      (∀ e ∈ parseTrace pl l body, e.sp = pl.stack.base) ∧
      VirtualState layout t u ∧ SystemRegistersAgree call t ∧ NativeEffects call t ∧
      RAMFrame ram call t ∧ ((∀ batch ∈ peers, batch = []) → RAMFrame layout.owned call t) ∧
      Returned call t ∧ t.regs.get? .x10 = some (u.reg 10#5) ∧
      Envelope l (ramView p t) body tag (u.reg 10#5).toNat (inspect tag body) ∧
      Retained l (ramView p call) (ramView p t) ∧
      (∀ q, layout.observed q → ¬(OnPong.itemsArea l).Contains q →
        (ramView p t).read8 q = (ramView p call).read8 q) ∧
      ∃ z, BodyReplay base (link initial) t (afterRoot base l (inspect tag body)) z ∧
        Station p base l code initial z ∧ Tagged l tag z ∧
        ((z.regs.get? .PC = some (sitePC base 95) ∧
          (inspect tag body = .malformed ∨ inspect tag body = .nonList)) ∨
         (z.regs.get? .PC = some (sitePC base 54) ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (ramView p z) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (ramView p z) body tag fields (inspect tag body))) := by
  have position : cpu.reg 2#5 = (Discv5.Bucket.RISCV64.stack initial).base := by
    have reg := host.seen.regs.gprs 2#5
    change ((decodeCall base pl (enterState p base l s)).regs.get? .x2).map id = _ at reg
    simp (disch := decide) only [Option.map_id,id_eq,decodeCall,called,read_put_other,
      enterState,decodeArgsState,itemsCapacityState,itemsState,stored_reg,advance_other,here.stack] at reg
    exact Option.some.inj reg.symm
  obtain ⟨trace,setup,_,schedule,input,t,asts,u,path,ticks,bound,safe,stackOk,measured,sys,effects,frame,noPeer,ret,status,result,keep,bytes,
      z,xs,steps,_,same,carried,label,stable,decision⟩ :=
    parse o.valid size prior host.space host.region pc held ptr
      host.grant host.after host.linked host.back host.aligned o.unique host.linear host.seen
      host.same host.scratch host.mapping (position.trans host.frame) (by rw [position]; exact o.aligned)
      host.platform host.observed host.visible peers host.count host.post
  have segment := parser_framed (base := base) (pl := pl) (t := t) o.valid o.free
    o.unique host.linear host.cover bytes same stable carried
  rw [schedule] at setup
  refine ⟨setup,input,t,asts,u,path,ticks,bound,safe,stackOk,measured,sys,effects,frame,noPeer,ret,status,result,keep,bytes,z,?_⟩
  rcases decision with ⟨done,⟨eq,r⟩ | ⟨eq,r⟩⟩ | ⟨ok,_,r,rs,fields,decoded,table,root,pick⟩
  · rw [r] at steps
    exact ⟨by rw [eq]; exact steps,here.next segment (carried.regs here.resident),label,.inl ⟨done,.inl eq⟩⟩
  · rw [r] at steps
    exact ⟨by rw [eq]; exact steps,here.next segment (carried.regs here.resident),label,.inl ⟨done,.inr eq⟩⟩
  · have normal : afterRoot base l (inspect tag body) =
        decodeFailedTrace base ++ rootTrace base l := by
      generalize inspect tag body = result at pick ⊢
      cases pick <;> rfl
    rw [← normal] at r
    rw [r] at steps
    exact ⟨steps,here.next segment (carried.regs here.resident),label,.inr ⟨ok,rs,fields,decoded,table,root,pick⟩⟩

end Discv5.HandleMessage.RISCV64
