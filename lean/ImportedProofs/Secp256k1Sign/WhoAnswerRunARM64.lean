import ImportedProofs.Secp256k1Sign.WhoHandshakePairARM64
import ImportedProofs.Secp256k1Sign.WhoBadPairARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (Peer)

structure KeyStates where
  found : State
  drawn : State
  out : State
  search : List RequestFind.ARM64.Access
  random : List InstructionObservation
  key : List InstructionObservation

structure AnswerAccess (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (j : Fin 32) (code : Address → Prop) : Prop where
  entry : AnswerEntry l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.copy K.auth.reply.draw.calls
  ret : ReturnAccess s
  next : ∀ {pt} {w : KeyStates}, Checked l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.copy K.auth.reply.draw.calls
    w.found w.drawn w.out w.search w.random w.key →
    Accepted l s i j.val pt (testedKey l w.out) →
    HandshakeAccess l K s i j pt code (testedKey l w.out)

abbrev AnswerResult := Option (Vector UInt8 33 × KdfStates × DerivedResult)

structure AnswerRun (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (j : Fin 32) (code : Address → Prop)
    (w : KeyStates) (out : AnswerResult) : Prop where
  start : AnswerEntry l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.copy K.auth.reply.draw.calls
  checked : Checked l s i j.val K.auth.reply.draw.sha K.auth.reply.draw.copy K.auth.reply.draw.calls
    w.found w.drawn w.out w.search w.random w.key
  search : w.search.length ≤ 3192
  key : w.key.length ≤ Init.ARM64.KeyCall.budget
  outcome : match out with
    | none => Invalid l s i w.out
    | some (pt,key,result) => HandshakeRun l K s i j pt code (testedKey l w.out) key result

noncomputable def KeyStates.observations (w : KeyStates) (l : LinkLayout) (K : HandshakePlan) (s : State)
    (i : Input) (j : Fin 32) (out : AnswerResult) :=
  ((w.search,w.random,w.key),(if out.isSome then keyEvents l i s w.found w.drawn w.out else badEvents l i s w.found w.drawn w.out),
    out.map (fun z => z.2.1.observations l K i j z.1 (testedKey l w.out) z.2.2))

def AnswerReleases (l : LinkLayout) (i k : Input) (j : Fin 32)
    (code : Address → Prop) (x y : AnswerResult) :=
  match x, y with
  | none, none => True
  | some (_,_,a), some (_,_,b) => DerivedReleases l i k j code a b
  | _, _ => False

end Discv5.OnWhoareyou.ARM64
