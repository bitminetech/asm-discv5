import ImportedProofs.Discv5HandleMessage.X86_64StartBody

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.X86_64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

open Rlp.Reference (itemAt)

open PacketEncode (SameBytes)

theorem parse {dest : Address} (target : dest = decodePC pl)
    (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (prior : SameBytes (copied l m body) (byteView s.mem) l.scratch)
    (space : DecoderSpace l pl auth)
    (entry : SaveEntry initial) (cur : Cursor initial 23 s)
    (held : Tagged l tag s)
    (ptr : s.regs.r12 = (encodedArea l).base)
    (free : CodeFree initial (OnPong.itemsArea l).base)
    (linked : DecoderLinked initial.rip (enterState initial.rip l s).mem dest)
    (back : pl.returnAddress = sitePC initial.rip 27)
    (allowed : canonical dest = true)
    (mapping : ParserMapping pl (decodeCall initial.rip dest (enterState initial.rip l s)))
    (direction : s.flags.df = false)
    (align : (s.regs.rsp-8#64).toNat % 16 = 8)
    (top : (s.regs.rsp-8#64).toNat + 8 = pl.stack.base.toNat + 56)
    (link : pl.callerLink.base = s.regs.rsp-8#64)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (scratch : ∀ q, l.scratch.Contains q → canonical q = true)
    (stackFree : CodeFree initial ((enterState initial.rip l s).regs.rsp-8#64))
    (separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q)
    (codeFree : ∀ q, (callerCode initial).Contains q → ¬pl.stack.Contains q ∧ ¬(OnPong.itemsArea l).Contains q)
    (valid : canonical (sitePC initial.rip 71) = true) :
    let call := decodeCall initial.rip dest (enterState initial.rip l s)
    ∃ trace, Replay initial.rip (continuation initial) s trace call ∧ trace.length ≤ 8 ∧
      trace = enterTrace initial.rip l ++ [⟨sitePC initial.rip 26,5,none,some (s.regs.rsp-8,8)⟩] ∧
      Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth call ∧
    ∃ t events, RLPDecode.X86.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) call = some (t,events) ∧
      Returned call t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] events ∧
      RLPDecode.X86.target.callsAndEffects .decode call events ∧
      RLPDecode.X86.target.timing call events ∧
      RLPDecode.X86.target.disclosures (decoder l body size).call call t events ∧
      Envelope l (byteView t.mem) body tag t.regs.rax.toNat (inspect tag body) ∧
      Retained l (byteView call.mem) (byteView t.mem) ∧
      (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read q = call.mem.read q) ∧
      ∃ z xs, Replay initial.rip (continuation initial) t xs z ∧ xs.length ≤ 10 ∧
        z.mem = t.mem ∧ Carried s z ∧ Tagged l tag z ∧ Retained l (byteView s.mem) (byteView z.mem) ∧
        ((Cursor initial 71 z ∧
        ((inspect tag body = .malformed ∧ xs = decodeFailedTrace initial.rip) ∨
         (inspect tag body = .nonList ∧ xs = decodeFailedTrace initial.rip ++ rootTrace initial.rip l))) ∨
       (Cursor initial 33 z ∧ z.regs.r15 = l.scratch.base ∧
          xs = decodeFailedTrace initial.rip ++ rootTrace initial.rip l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l (byteView z.mem) rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l (byteView z.mem) body tag fields (inspect tag body))) := by
  obtain ⟨trace,setup,cost,exactTrace,saved,data,input⟩ :=
    decode_call (size := size) target v size.2 prior space entry cur held.work ptr
      free linked back allowed mapping direction align top link sep outside scratch
  have before := (enter_run entry cur held.work free).2.image
  have loaded := link_image (s := enterState initial.rip l s) entry before (sitePC initial.rip 27) stackFree
  obtain ⟨t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
      z,xs,steps,limit,eq,carried,label,stable,decision⟩ :=
    read_root v held data input separate entry loaded codeFree valid
  exact ⟨trace,setup,cost,exactTrace,input,t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
    z,xs,steps,limit,eq,carried,label,saved.trans stable,decision⟩

end Discv5.HandleMessage.X86_64
