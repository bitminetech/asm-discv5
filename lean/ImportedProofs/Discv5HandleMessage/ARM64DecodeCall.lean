import Proofs.Discv5HandleMessageARM64Link
import ImportedProofs.Discv5HandleMessage.ARM64DecodeRun

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 380000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.ARM64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}


open PacketEncode (SameBytes)

def decodePC (pl : Rlp.Baseline.Placement) := (Rlp.ARM64.nativeEntry .decode).address pl.code.base

def decodeCall (base : Address) (pl : Rlp.Baseline.Placement) (s : State) :=
  (s.writeReg64 .lr (sitePC base 34)).setPC (decodePC pl)

private theorem decode_entry (v : l.Valid d) (small : body.size ≤ 1279)
    (space : DecoderSpace l pl auth)
    (next : Cursor initial 33 s)
    (agree : SameBytes (staged l m body) s.mem l.scratch)
    (a : s.readReg64 (.gpr 0) = (encodedArea l).base)
    (b : s.readReg64 (.gpr 1) = (OnPong.itemsArea l).base)
    (back : pl.returnAddress = sitePC initial.pc 34)
    (mapping : ParserMapping pl auth (decodeCall initial.pc pl s))
    (sp : s.sp = pl.stack.base) (aligned : s.spAligned = true) :
    let u := decodeCall initial.pc pl s
    Prepared l m body u.mem.read8 ∧
      Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth u := by
  let u := decodeCall initial.pc pl s
  have data := prepared_of_stores v small agree
  have entered := parser_entry v size space mapping data next.live (show u.pc = decodePC pl from rfl) a b sp aligned back.symm
  exact ⟨data,entered⟩

theorem decode_call (v : l.Valid d) (small : body.size ≤ 1279)
    (prior : SameBytes (copied l m body) s.mem l.scratch)
    (space : DecoderSpace l pl auth)
    (entry : SaveEntry initial) (cur : Cursor initial 28 s)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base)
    (grant : s.mem.canWrite (OnPong.itemsArea l).base 8 = true)
    (free : CodeFree initial (OnPong.itemsArea l).base)
    (linked : DecoderLinked initial.pc (enterState initial.pc l s).mem (decodePC pl))
    (back : pl.returnAddress = sitePC initial.pc 34)
    (mapping : ParserMapping pl auth (decodeCall initial.pc pl (enterState initial.pc l s)))
    (sp : s.sp = pl.stack.base) (aligned : s.spAligned = true) :
    let u := decodeCall initial.pc pl (enterState initial.pc l s)
    ∃ trace, Replay initial.pc (continuation initial) s trace u ∧ trace.length ≤ 8 ∧
      trace = enterTrace initial.pc l ++ [mark initial.pc 33] ∧
      Retained l s.mem u.mem ∧ Prepared l m body u.mem.read8 ∧
      Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth u := by
  let t := enterState initial.pc l s
  let u := decodeCall initial.pc pl t
  obtain ⟨run,next⟩ := enter_run entry cur work grant free
  have jump := decoder_jump (parser := decodePC pl) entry next linked
  have hold := enter_hold (base := initial.pc) v work ptr
  have agree := enter_agrees initial.pc prior work ptr
  obtain ⟨a,b,_⟩ := enter_args initial.pc l s work ptr
  obtain ⟨data,entered⟩ := decode_entry (size := size) v small space next agree a b back mapping
    sp aligned
  refine ⟨_,run.append jump,?_,rfl,hold,data,entered⟩
  change 6 ≤ 8
  decide

end Discv5.HandleMessage.ARM64
