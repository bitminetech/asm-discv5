import ImportedProofs.Discv5HandleMessage.X86_64Parser

namespace Discv5.HandleMessage.X86_64
open SendMessage (Layout Word)
open Crypto.Baseline (Authority Region)
open X86

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {l : Layout} {d : SendMessage.Input} {m : Arm64.Memory} {body : ByteArray}
  {pl : Rlp.Baseline.Placement} {auth : Authority} {s : Cpu}
variable {tag : UInt8} {size : RLPDecode.Site.admits .message body}
open Rlp.Baseline (Event SafeTrace)

theorem parser_progress (v : l.Valid d) (data : Prepared l m body s.mem.read)
    (entry : Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth s)
    {peer : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (keep : Crypto.Baseline.Preserves (pl.footprint (decoder l body size).call) peer) :
    ∃ t events,
      RLPDecode.X86.target.run pl auth peer (2048 * (1 + body.size)) s = some (t,events) ∧
      RLPDecode.X86.target.returned pl s t ∧
      Envelope l (Crypto.X86_64.byteView t.mem) body tag t.regs.rax.toNat (inspect tag body) ∧
      events.length ≤ 2048 * (1 + body.size) ∧ SafeTrace (decoder l body size).call pl auth [] events ∧
      RLPDecode.X86.target.callsAndEffects .decode s events ∧
      RLPDecode.X86.target.timing s events ∧
      RLPDecode.X86.target.disclosures (decoder l body size).call s t events ∧
      (∀ q, (encodedArea l).Contains q → (Crypto.X86_64.byteView t.mem).read8 q = s.mem.read q) ∧
      (∀ q, pl.code.Contains q → (Crypto.X86_64.byteView t.mem).read8 q = s.mem.read q) := by
  obtain ⟨t,events,run,returned,result,budget,safe,effects,timing,discl,encoded,text⟩ :=
    links.decode.execution (decoder l body size) pl auth s peer entry keep
  exact ⟨t,events,run,returned,data.path (out := (Crypto.X86_64.byteView t.mem)) (size := size) v result encoded,
    budget,safe,effects,timing,discl,encoded,text⟩

theorem parser_frame (entry : Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth s)
    {t : Cpu} {events : List Event}
    (run : RLPDecode.X86.target.run pl auth (fun _ mem => mem) (2048 * (1 + body.size)) s = some (t,events))
    (q : Word) (stack : ¬pl.stack.Contains q) (items : ¬(OnPong.itemsArea l).Contains q) :
    (Crypto.X86_64.byteView t.mem).read8 q = s.mem.read q :=
  links.decode.frame (decoder l body size) pl auth s t events entry run q stack items

end Discv5.HandleMessage.X86_64
