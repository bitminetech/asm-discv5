import ImportedProofs.Secp256k1Sign.InitStatus
import ImportedProofs.Secp256k1Sign.InitDecompress
import ImportedProofs.Secp256k1Sign.RecordChangeCache

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open RecordBuild.Change (StateBytes tableByte)
open SetEndpoint (rawUpdate)
open Action (littleByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
attribute [local irreducible] Point.mul RecordBuild.build RecordBuild.reference reference

def prefixSize := 2096
def stateSize := 245392

def octet (xs : Array UInt8) (i : Nat) := (xs[i]?.getD 0).toBitVec

def Config.byte (c : Config) (i : Nat) : BitVec 8 :=
  if i < 32 then octet c.key.toArray i
  else if i < 40 then littleByte c.seq.toBitVec (i-32)
  else if i < 72 then octet c.entropy.toArray (i-40)
  else if i < 80 then littleByte c.now.toBitVec (i-72)
  else if i < 88 then littleByte (BitVec.ofNat 64 c.port.toNat) (i-80)
  else if i < 96 then littleByte c.family.toBitVec (i-88)
  else if i < 112 then octet c.address.toArray (i-96)
  else if i < 120 then littleByte c.bucketLimit.toBitVec (i-112)
  else if i < 128 then littleByte c.tableLimit.toBitVec (i-120)
  else if i < 136 then littleByte c.subnet4.toBitVec (i-128)
  else if i < 144 then littleByte c.subnet6.toBitVec (i-136)
  else littleByte c.limitLan.toBitVec (i-144)

def Node.fields (n : Node) (i : Nat) : BitVec 8 :=
  if i < 32 then octet n.privateKey.toArray i
  else if i < 65 then octet n.publicKey.data (i-32)
  else if i < 72 then 0
  else if i < 104 then octet n.nodeId.toArray (i-72)
  else if i < 112 then littleByte n.record.seq.toBitVec (i-104)
  else if i < 144 then octet n.drbgKey.toArray (i-112)
  else if i < 152 then 0
  else if i < 160 then littleByte n.now.toBitVec (i-152)
  else if i < 168 then littleByte n.nextPing.toBitVec (i-160)
  else if i < 2056 then 0
  else if i < 2064 then littleByte n.bucketLimit.toBitVec (i-2056)
  else if i < 2072 then littleByte n.tableLimit.toBitVec (i-2064)
  else if i < 2080 then littleByte n.subnet4.toBitVec (i-2072)
  else if i < 2088 then littleByte n.subnet6.toBitVec (i-2080)
  else littleByte n.limitLan.toBitVec (i-2088)

def Node.table (n : Node) (c : Config) :=
  let secp : EntrySet.Entry := ⟨"secp256k1".toUTF8.data.toList,n.publicKey.data.toList⟩
  rawUpdate [] (fun _ _ => 0) (idEntry :: secp :: c.writes)

def Node.staged (n : Node) (c : Config) : StateBytes :=
  tableByte n.fields (n.table c)

def Node.byte (n : Node) (c : Config) : StateBytes :=
  let signed := RecordBuild.stateByte (n.staged c) (some n.wire)
  fun i => if i < prefixSize then signed i else 0

def output (c : Config) (before : StateBytes) : StateBytes :=
  match (reference c).2 with
  | none => before
  | some n => n.byte c

theorem rollback {c : Config} (bad : (reference c).1 ≠ 0) (before : StateBytes) :
    output c before = before := by rw [output,failure c bad]

theorem table_exact {c : Config} {d : Fn} (ok : c.scalar = some d) (wire : ByteArray) :
    let n := start c d wire
    (n.table c).failed = false ∧ (n.table c).entries = n.record.entries := by
  have eq := SetEndpoint.raw_update_abstract [] (fun _ _ => 0) (idEntry :: publicEntry d :: c.writes)
  simp only [SetEndpoint.update,List.foldl_cons,insert_id,insert_public,Bool.false_or] at eq
  exact ⟨(congrArg Prod.fst eq).trans (room ok).1,congrArg Prod.snd eq⟩

theorem committed {c : Config} {n : Node} (ok : reference c = (0,some n)) (before : StateBytes) :
    output c before = n.byte c ∧
    ∀ i, prefixSize ≤ i → i < stateSize → output c before i = 0 := by
  rw [output,ok]
  exact ⟨rfl,fun i h _ => if_neg (Nat.not_lt_of_le h)⟩

end Discv5.Init
