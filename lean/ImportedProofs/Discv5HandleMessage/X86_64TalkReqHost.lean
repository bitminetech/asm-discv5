import Equal.Discv5OnTalkReqX86_64

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

variable {l : Layout} {i : Input} {code : Address → Prop} {initial : Cpu}
variable {auth : MsgFinish.X86_64.Authority}
variable {id : Id}
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}

/-- Platform and child mappings for calls from handle_message. The
    dispatcher establishes the incoming data and register arguments. -/
structure MessageHost (validLayout : l.Valid i) (auth : MsgFinish.X86_64.Authority) (id : Id) (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) (initial : Cpu) : Prop where
  image : ∀ a, (callerCode initial).Contains a → code a
  child : ∀ k, canonical (childPC initial.rip k) = true
  back : canonical (continuation initial) = true
  finish : ReqidOut.X86_64.TalkMapping (access auth) (first initial) code
  host : ∀ t xs, ReqidOut.X86_64.Completed (first initial) t xs →
    Reply.X86_64.TalkHost auth validLayout c (second initial.rip t)
  text : ∀ q, (callerCode initial).Contains q → auth.executable q ∧ X86.canonical q = true
  stack : ∀ q, (outer l).Contains q ∨ nested l q →
    auth.readable q ∧ auth.writable q ∧ X86.canonical q = true
  byte : auth.writable (OnTalkReq.destination l id) ∧ X86.canonical (OnTalkReq.destination l id) = true
  returnPCAllowed : auth.executable (continuation initial)
  readable : auth.readable (OnTalkReq.destination l id)

theorem message_entry {validLayout : l.Valid i} (host : MessageHost validLayout auth id c initial)
    (origin : Start l i id code initial) :
    Entry auth id c initial := by
  exact ⟨⟨origin,host.finish,host.host,host.text,host.stack,host.byte,host.returnPCAllowed⟩,host.readable⟩

end Discv5.OnTalkReq.X86_64
