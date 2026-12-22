import ImportedProofs.Secp256k1Sign.WhoMessagedX86_64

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

variable {P : WirePlan}

structure RecordPath (l : LinkLayout) (g : Copy.X86_64.Grants) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu)
    (v : Cpu) (tr : List Copy.X86_64.Observation) : Prop where
  choice : RecordChoice s i j.val pt keys sig t
  skip : older i = false → v = t ∧ tr = []
  copy : older i = true →
    RecordStart g l s i j.val pt keys sig t ∧ Copy.X86_64.Completed (invokeSite l .copyRecord t) v tr
  cost : tr.length ≤ 304
  ready : AtMessage s i j.val pt keys sig v

structure RecordAccess (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  ok : older i = true → canonical (target l s.rip .copyRecord) = true
  clear : older i = true → PushClear s i
  entry : older i = true → Copy.X86_64.Entry P.copy (invokeSite l .copyRecord t)
  send : ∀ {v tr}, RecordPath l P.copy s i j pt keys sig t v tr →
    MessageAccess l P s i j pt keys sig code v

def recordObservations (l : LinkLayout) (i : Input) (t : Cpu) :=
  if older i then invokeEvents l .copyRecord t else []

end Discv5.OnWhoareyou.X86_64
