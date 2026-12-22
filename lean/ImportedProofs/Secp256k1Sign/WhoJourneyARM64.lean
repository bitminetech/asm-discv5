import ImportedProofs.Secp256k1Sign.WhoAnswerPairARM64
import ImportedProofs.Secp256k1Sign.WhoIgnoredARM64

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

structure CallSchedule where
  handshake : HandshakeSchedule
  packet : ∀ scope : Crypto.Baseline.BorrowScope, Peer scope
  tick : Nat

structure Resources (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (code : Address → Prop) : Prop where
  input : Conditions i code
  opening : Opening l s i
  ret : ReturnAccess s
  active : ∀ j : Fin 32, waiting i = some j.val → AnswerAccess l K s i j code

structure IdleStates where
  found : State
  trace : List RequestFind.ARM64.Access

inductive Journey where
  | idle (w : IdleStates)
  | answer (j : Fin 32) (w : KeyStates) (out : AnswerResult)

def Performed (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (code : Address → Prop) (z : Journey) : Prop :=
  match z with
  | .idle w => Ignored l s i w.found w.trace ∧ w.trace.length ≤ 3192
  | .answer j w out => AnswerRun l K s i j code w out

def Journey.early : Journey → Option IdleStates
  | .idle w => some w
  | .answer .. => none

def Journey.active : Journey → Option (Fin 32 × KeyStates × AnswerResult)
  | .idle _ => none
  | .answer j w out => some (j,w,out)

noncomputable def Journey.observations (z : Journey) (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) :=
  (path (route i),calls (route i),
    z.early.map (fun w => (w.trace,idleEvents l i s w.found)),
    z.active.map (fun a => (a.1,a.2.1.observations l K s i a.1 a.2.2)))

def Journey.releases (x y : Journey) (l : LinkLayout) (i k : Input)
    (code : Address → Prop) :=
  match x,y with
  | .idle _, .idle _ => True
  | .answer j _ a, .answer j' _ b => j = j' ∧ AnswerReleases l i k j code a b
  | _, _ => False

end Discv5.OnWhoareyou.ARM64
