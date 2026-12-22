import ImportedProofs.Secp256k1Sign.WhoHandshakePairX86_64
import ImportedProofs.Secp256k1Sign.WhoBadPairX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

structure KeyOwner where
  find : RequestFind.X86_64.Authority
  scope : Crypto.Baseline.BorrowScope
  key : Crypto.Baseline.Authority
  env : Crypto.X86_64.Environment scope
  tick : Nat

structure KeyStates where
  found : Cpu
  drawn : Cpu
  out : Cpu
  search : List RequestFind.X86_64.Access
  random : List Crypto.X86_64.Event
  key : List Crypto.X86_64.Event

structure AnswerAccess (l : LinkLayout) (K : HandshakePlan) (owner : KeyOwner) (s : Cpu) (i : Input) (j : Fin 32) (code : Address → Prop) : Prop where
  entry : AnswerEntry owner.find owner.scope owner.key l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.disp K.auth.reply.draw.wire.auth
  ret : ReturnAccess s
  saved : SavedAccess s i owner.scope owner.key
  next : ∀ {pt} {w : KeyStates}, Checked owner.find owner.scope owner.key l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.disp K.auth.reply.draw.wire.auth owner.env owner.tick
    w.found w.drawn w.out w.search w.random w.key →
    Accepted l s i j.val pt (testedKey l w.out) →
    HandshakeAccess l K s i j pt code (testedKey l w.out)

abbrev AnswerResult := Option (Vector UInt8 33 × KdfStates × DerivedResult)

structure AnswerRun (l : LinkLayout) (K : HandshakePlan) (owner : KeyOwner) (s : Cpu) (i : Input) (j : Fin 32) (code : Address → Prop)
    (w : KeyStates) (out : AnswerResult) : Prop where
  start : AnswerEntry owner.find owner.scope owner.key l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.disp K.auth.reply.draw.wire.auth
  checked : Checked owner.find owner.scope owner.key l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.disp K.auth.reply.draw.wire.auth owner.env owner.tick
    w.found w.drawn w.out w.search w.random w.key
  search : w.search.length ≤ 4053
  key : w.key.length ≤ Init.X86_64.KeyCall.budget
  outcome : match out with
    | none => Invalid l s i w.out
    | some (pt,key,result) => HandshakeRun l K s i j pt code (testedKey l w.out) key result

noncomputable def KeyStates.observations (w : KeyStates) (l : LinkLayout) (s : Cpu)
    (i : Input) (j : Fin 32) (out : AnswerResult) :=
  ((w.search,w.random,w.key),(if out.isSome then keyEvents l i s w.found w.drawn w.out else badEvents l i s w.found w.drawn w.out),
    out.map (fun z => z.2.1.observations l i j z.1 (testedKey l w.out) z.2.2))

def AnswerReleases (l : LinkLayout) (i k : Input) (j : Fin 32)
    (code : Address → Prop) (x y : AnswerResult) :=
  match x, y with
  | none, none => True
  | some (_,_,a), some (_,_,b) => DerivedReleases l i k j code a b
  | _, _ => False

end Discv5.OnWhoareyou.X86_64
