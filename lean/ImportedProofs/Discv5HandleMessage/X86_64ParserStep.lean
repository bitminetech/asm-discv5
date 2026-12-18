import ImportedProofs.Discv5HandleMessage.X86_64PayloadStep

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open Crypto.Baseline (Authority)
open Rlp.Baseline (SafeTrace)
open OnPong.X86_64 (Returned)
open PacketEncode (SameBytes)
open Rlp.Reference (itemAt)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {access : Authority}

structure ParserHost (l : Layout) (code : Word → Prop) (initial s : Cpu)
    (pl : Rlp.Baseline.Placement) (access : Authority) : Prop where
  space : DecoderSpace l pl access
  top : ((stack initial).base-8#64).toNat + 8 = pl.stack.base.toNat + 56
  link : pl.callerLink.base = (stack initial).base-8#64
  cover : ∀ q, code q → ¬pl.stack.Contains q
  linked : DecoderLinked initial.rip (enterState initial.rip l s).mem (decodePC pl)
  back : pl.returnAddress = sitePC initial.rip 27
  allowed : canonical (decodePC pl) = true
  mapping : ParserMapping pl (decodeCall initial.rip (decodePC pl) (enterState initial.rip l s))
  scratch : ∀ q, l.scratch.Contains q → canonical q = true
  separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q

theorem Station.decode (here : Station l code initial s) (o : Origin auth l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (prior : SameBytes (copied l m body) (byteView s.mem) l.scratch)
    (pc : Cursor initial 23 s) (held : Tagged l tag s)
    (ptr : s.regs.r12 = (encodedArea l).base)
    (host : ParserHost l code initial s pl access) :
    let call := decodeCall initial.rip (decodePC pl) (enterState initial.rip l s)
    Replay initial.rip (continuation initial) s (toDecoder initial l) call ∧
      Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl access call ∧
    ∃ t events, RLPDecode.X86.target.run pl access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) call = some (t,events) ∧
      Returned call t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl access [] events ∧
      RLPDecode.X86.target.callsAndEffects .decode call events ∧
      RLPDecode.X86.target.timing call events ∧
      RLPDecode.X86.target.disclosures (decoder l body size).call call t events ∧
      Envelope l (byteView t.mem) body tag t.regs.rax.toNat (inspect tag body) ∧
      Retained l (byteView call.mem) (byteView t.mem) ∧
      (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read q = call.mem.read q) ∧
      ∃ z, Replay initial.rip (continuation initial) t (afterRoot initial l (inspect tag body)) z ∧
        Station l code initial z ∧ Tagged l tag z ∧
        ((Cursor initial 71 z ∧
          (inspect tag body = .malformed ∨ inspect tag body = .nonList)) ∨
         (Cursor initial 33 z ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (byteView z.mem) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (byteView z.mem) body tag fields (inspect tag body))) := by
  have outsideCode (q) (hit : (callerCode initial).Contains q) :
      ¬pl.stack.Contains q ∧ ¬(OnPong.itemsArea l).Contains q :=
    ⟨host.cover q (o.image q hit),fun item => o.free q (o.image q hit) ((items_inside o.valid).2 q item)⟩
  have free := o.codeFree (items_slot o.valid)
  obtain ⟨align,_,sep,outside,linkFree⟩ := here.slot o
  have top := host.top
  have link := host.link
  rw [← here.stack] at top link
  have stackFree : CodeFree initial ((enterState initial.rip l s).regs.rsp-8#64) := linkFree
  obtain ⟨trace,setup,_,schedule,input,t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
      z,xs,steps,_,same,carried,label,stable,decision⟩ :=
    parse (pl := pl) rfl o.valid size prior host.space o.entry pc held ptr
      free host.linked host.back host.allowed host.mapping (here.direction o) align top link
      sep outside host.scratch stackFree host.separate outsideCode o.exitPC
  have segment := parser_framed (base := initial.rip) (pl := pl) (dest := decodePC pl) (t := t) o.valid o.free
    held.work ptr (here.link o) host.cover bytes same stable carried
  rw [here.stack] at schedule
  rw [schedule] at setup
  refine ⟨setup,input,t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,z,?_⟩
  rcases decision with ⟨done,⟨eq,r⟩ | ⟨eq,r⟩⟩ | ⟨ok,_,r,rs,fields,decoded,table,root,pick⟩
  · rw [r] at steps
    exact ⟨by rw [eq]; exact steps,here.next segment,label,.inl ⟨done,.inl eq⟩⟩
  · rw [r] at steps
    exact ⟨by rw [eq]; exact steps,here.next segment,label,.inl ⟨done,.inr eq⟩⟩
  · have normal : afterRoot initial l (inspect tag body) =
        decodeFailedTrace initial.rip ++ rootTrace initial.rip l := by
      generalize inspect tag body = result at pick ⊢
      cases pick <;> rfl
    rw [← normal] at r
    rw [r] at steps
    exact ⟨steps,here.next segment,label,.inr ⟨ok,rs,fields,decoded,table,root,pick⟩⟩

end Discv5.HandleMessage.X86_64
