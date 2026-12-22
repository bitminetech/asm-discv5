import ImportedProofs.Secp256k1Sign.WhoMessagedRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {P : WirePlan}

structure RecordPath (r : Runtime layout ordinary) (P : WirePlan) (c : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m : RegisterMachine)
    (v : CPU) (n : RegisterMachine) (tr : List Copy.RISCV64.Access) : Prop where
  choice : RecordChoice r.initial i j.val pt keys sig s
  live : Running r m s
  skip : older i = false → v = s ∧ n = m ∧ tr = []
  copy : older i = true →
    ∃ z, RecordStart r i j.val pt keys sig s m z ∧ RecordRights r P.place c i z ∧
      AfterRecord r P.place c i j.val pt keys sig s z n tr ∧ v = recordResult r P.place c s n
  cost : tr.length ≤ 2102
  next : Running r n v
  ready : AtMessage r.initial i j.val pt keys sig v

structure RecordAccess (r : Runtime layout ordinary) (P : WirePlan) (c a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  free : older i = true → ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  permission : older i = true → ∀ q ∈ Segment.copyRecord.operands s, q.permitted s.mem = true
  entry : ∀ {z}, RecordStart r i j.val pt keys sig s m z → RecordRights r P.place c i z
  send : ∀ {v n tr}, RecordPath r P c i j pt keys sig s m v n tr →
    MessageAccess r P a i j pt keys sig code v n

def recordObservations (r : Runtime layout ordinary) (i : Input) (s : CPU) :=
  if older i then invokeEvents r .copyRecord s else []

end Discv5.OnWhoareyou.RISCV64
