import ImportedProofs.Discv5HandleMessage.ARM64StartBody

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.ARM64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

open Rlp.Reference (itemAt)

open PacketEncode (SameBytes)

theorem parse (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (prior : SameBytes (copied l m body) s.mem l.scratch)
    (space : DecoderSpace l pl auth)
    (entry : SaveEntry initial) (cur : Cursor initial 28 s)
    (held : Tagged l tag s)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base)
    (grant : s.mem.canWrite (OnPong.itemsArea l).base 8 = true)
    (free : CodeFree initial (OnPong.itemsArea l).base)
    (linked : DecoderLinked initial.pc (enterState initial.pc l s).mem (decodePC pl))
    (back : pl.returnAddress = sitePC initial.pc 34)
    (mapping : ParserMapping pl auth (decodeCall initial.pc pl (enterState initial.pc l s)))
    (sp : s.sp = pl.stack.base) (aligned : s.spAligned = true)
    (separate : ∀ q, ProtectedByte l q → ¬pl.stack.Contains q)
    (codeFree : ∀ q, (callerCode initial).Contains q → ¬pl.stack.Contains q ∧ ¬(OnPong.itemsArea l).Contains q)
    (permissions : ∀ t events, Rlp.ARM64.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) (decodeCall initial.pc pl (enterState initial.pc l s)) = some (t,events) →
      (∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true) ∧
      t.mem.canRead (OnPong.header l + 8#64) 8 = true ∧ t.mem.canRead (row l 0) 8 = true) :
    let call := decodeCall initial.pc pl (enterState initial.pc l s)
    ∃ trace, Replay initial.pc (continuation initial) s trace call ∧ trace.length ≤ 8 ∧
      trace = enterTrace initial.pc l ++ [mark initial.pc 33] ∧
      Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth call ∧
    ∃ t events, Rlp.ARM64.target.run pl auth (fun _ bytes => bytes)
        (2048 * (1 + body.size)) call = some (t,events) ∧
      Returned call t ∧ events.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] events ∧
      Rlp.ARM64.target.callsAndEffects .decode call events ∧
      Rlp.ARM64.target.timing call events ∧
      Rlp.ARM64.target.disclosures (decoder l body size).call call t events ∧
      Envelope l t.mem body tag (t.readReg64 .x0).toNat (inspect tag body) ∧
      Retained l call.mem t.mem ∧
      (∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
        t.mem.read8 q = call.mem.read8 q) ∧
      ∃ z xs, Replay initial.pc (continuation initial) t xs z ∧ xs.length ≤ 10 ∧
        z.mem = t.mem ∧ Carried s z ∧ Tagged l tag z ∧ Retained l s.mem z.mem ∧
        ((Cursor initial 82 z ∧
        ((inspect tag body = .malformed ∧ xs = decodeFailedTrace initial.pc) ∨
         (inspect tag body = .nonList ∧ xs = decodeFailedTrace initial.pc ++ rootTrace initial.pc l))) ∨
       (Cursor initial 42 z ∧ z.readReg64 (.gpr 28) = l.scratch.base ∧
          xs = decodeFailedTrace initial.pc ++ rootTrace initial.pc l ∧
          ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
            Table l z.mem rs body ∧ itemAt rs body 0 = .list fields ∧
            FieldPath l z.mem body tag fields (inspect tag body))) := by
  obtain ⟨trace,setup,cost,exactTrace,saved,data,input⟩ :=
    decode_call (size := size) v size.2 prior space entry cur held.work ptr
      grant free linked back mapping sp aligned
  have before := (enter_run entry cur held.work grant free).2.image
  obtain ⟨t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
      z,xs,steps,limit,eq,carried,label,stable,decision⟩ :=
    read_root v held data input separate entry before codeFree permissions
  exact ⟨trace,setup,cost,exactTrace,input,t,events,path,ret,bound,safe,effects,timing,disclosure,result,keep,bytes,
    z,xs,steps,limit,eq,carried,label,saved.trans stable,decision⟩

end Discv5.HandleMessage.ARM64
