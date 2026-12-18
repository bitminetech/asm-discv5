import ImportedProofs.Discv5HandleMessage.ARM64PayloadStep

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open Crypto.Baseline (Authority)
open Rlp.Baseline (SafeTrace)
open OnPong.ARM64 (Returned)
open PacketEncode (SameBytes)
open Rlp.Reference (itemAt)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {access : Authority}

structure ParserHost (l : Layout) (code : Word → Prop) (initial s : State)
    (pl : Rlp.Baseline.Placement) (access : Authority) (body : ByteArray) : Prop where
  space : DecoderSpace l pl access
  frame : (stack initial).base = pl.stack.base
  cover : ∀ q, code q → ¬pl.stack.Contains q
  grant : s.mem.canWrite (OnPong.itemsArea l).base 8 = true
  linked : DecoderLinked initial.pc (enterState initial.pc l s).mem (decodePC pl)
  back : pl.returnAddress = sitePC initial.pc 34
  mapping : ParserMapping pl access (decodeCall initial.pc pl (enterState initial.pc l s))
  separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q
  permissions : ∀ t events, Rlp.ARM64.target.run pl access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) (decodeCall initial.pc pl (enterState initial.pc l s)) = some (t,events) →
      (∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true) ∧
      t.mem.canRead (OnPong.header l + 8#64) 8 = true ∧ t.mem.canRead (row l 0) 8 = true

theorem Station.decode (here : Station l code initial s) (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (prior : SameBytes (copied l m body) s.mem l.scratch)
    (pc : Cursor initial 28 s) (held : Tagged l tag s)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base)
    (host : ParserHost l code initial s pl access body) :
    let call := decodeCall initial.pc pl (enterState initial.pc l s)
    Replay initial.pc (continuation initial) s (toDecoder initial l) call ∧
      Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl access call ∧
    ∃ t events, Rlp.ARM64.target.run pl access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) call = some (t,events) ∧
      Returned call t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl access [] events ∧
      Rlp.ARM64.target.callsAndEffects .decode call events ∧
      Rlp.ARM64.target.timing call events ∧
      Rlp.ARM64.target.disclosures (decoder l body size).call call t events ∧
      Envelope l t.mem body tag (t.readReg64 .x0).toNat (inspect tag body) ∧
      Retained l call.mem t.mem ∧
      (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read8 q = call.mem.read8 q) ∧
      ∃ z, Replay initial.pc (continuation initial) t (afterRoot initial l (inspect tag body)) z ∧
        Station l code initial z ∧ Tagged l tag z ∧
        ((Cursor initial 82 z ∧
          (inspect tag body = .malformed ∨ inspect tag body = .nonList)) ∨
         (Cursor initial 42 z ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l z.mem rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l z.mem body tag fields (inspect tag body))) := by
  have outsideCode (q) (hit : (callerCode initial).Contains q) :
      ¬pl.stack.Contains q ∧ ¬(OnPong.itemsArea l).Contains q :=
    ⟨host.cover q (o.image q hit),fun item => o.free q (o.image q hit) ((items_inside o.valid).2 q item)⟩
  have free := o.codeFree (items_slot o.valid)
  have align : s.spAligned = true := by
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change s.sp.toNat &&& 15 = 0
    rw [here.stack,show 15 = 2^4 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact o.aligned
  obtain ⟨trace,setup,_,schedule,input,t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
      z,xs,steps,_,same,carried,label,stable,decision⟩ :=
    parse o.valid size prior host.space o.entry pc held ptr
      host.grant free host.linked host.back host.mapping (here.stack.trans host.frame) align
      host.separate outsideCode host.permissions
  have segment := parser_framed (base := initial.pc) (pl := pl) (t := t) o.valid o.free
    held.work ptr host.cover bytes same stable carried
  rw [schedule] at setup
  refine ⟨setup,input,t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,z,?_⟩
  rcases decision with ⟨done,⟨eq,r⟩ | ⟨eq,r⟩⟩ | ⟨ok,_,r,rs,fields,decoded,table,root,pick⟩
  · rw [r] at steps
    exact ⟨by rw [eq]; exact steps,here.next segment,label,.inl ⟨done,.inl eq⟩⟩
  · rw [r] at steps
    exact ⟨by rw [eq]; exact steps,here.next segment,label,.inl ⟨done,.inr eq⟩⟩
  · have normal : afterRoot initial l (inspect tag body) =
        decodeFailedTrace initial.pc ++ rootTrace initial.pc l := by
      generalize inspect tag body = result at pick ⊢
      cases pick <;> rfl
    rw [← normal] at r
    rw [r] at steps
    exact ⟨steps,here.next segment,label,.inr ⟨ok,rs,fields,decoded,table,root,pick⟩⟩

end Discv5.HandleMessage.ARM64
