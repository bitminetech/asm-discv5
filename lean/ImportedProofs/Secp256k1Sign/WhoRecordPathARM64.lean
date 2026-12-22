import ImportedProofs.Secp256k1Sign.WhoMessagedARM64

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

variable {P : WirePlan}

structure RecordPath (l : LinkLayout) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State)
    (v : State) (tr : List Copy.ARM64.Observation) : Prop where
  choice : RecordChoice s i j.val pt keys sig t
  skip : older i = false → v = t ∧ tr = []
  copy : older i = true →
    RecordStart l s i j.val pt keys sig t ∧ Copy.ARM64.Completed (invokeSite l .copyRecord t) v tr
  cost : tr.length ≤ 1504
  ready : AtMessage s i j.val pt keys sig v

structure RecordAccess (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  read : older i = true → t.mem.canRead (t.readReg64 .x20 + 184) 8 = true
  write : older i = true → t.mem.canWrite (t.readReg64 .x21 + 216) 8 = true
  entry : older i = true → Copy.ARM64.Entry (invokeSite l .copyRecord t)
  send : ∀ {v tr}, RecordPath l s i j pt keys sig t v tr →
    MessageAccess l P s i j pt keys sig code v

def recordObservations (l : LinkLayout) (i : Input) (t : State) :=
  if older i then invokeEvents l .copyRecord t else []

end Discv5.OnWhoareyou.ARM64
