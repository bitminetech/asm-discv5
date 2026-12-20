import ImportedProofs.Secp256k1Sign.SupplierPublish

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Discv5.Imported.Secp256k1Sign.Supplier (report)
open Discv5.RecordBuild (Input initial build)

structure Config where
  key : Vector UInt8 32
  seq : UInt64
  entropy : Vector UInt8 32
  now : UInt64
  port : UInt16
  family : UInt64
  address : Vector UInt8 16
  bucketLimit : UInt64
  tableLimit : UInt64
  subnet4 : UInt64
  subnet6 : UInt64
  limitLan : UInt64

def Config.Valid (c : Config) : Prop :=
  c.seq ≠ 0 ∧ c.family ∈ [0,4,6]

def Config.scalar (c : Config) : Option Fn :=
  let k := ofBytesBE c.key.toList
  if h : 0 < k ∧ k < Fn.modulus then some ⟨k,h.2⟩ else none

def Config.writes (c : Config) : List EntrySet.Entry :=
  if c.family = 4 then SetEndpoint.ipv4Entries (c.address.take 4) c.port
  else if c.family = 6 then SetEndpoint.ipv6Entries c.address c.port
  else []

def Config.record (c : Config) (d : Fn) : Input := initial d c.seq c.writes

/-- The reseed input uses the zero key in the staged prefix. -/
def seed (entropy : Vector UInt8 32) : Vector UInt8 32 :=
  let input := Vector.replicate 32 (0 : UInt8) ++ entropy
  (Crypto.Reference.sha256 { size := 88, offset := 24, bytes := ⟨input.toArray⟩ }).2

def coordinates (point : Point) : ByteArray := point.encodeUncompressed.extract 1 65

structure Node where
  privateKey : Vector UInt8 32
  publicKey : ByteArray
  nodeId : Vector UInt8 32
  drbgKey : Vector UInt8 32
  now : UInt64
  nextPing : UInt64
  record : Input
  wire : ByteArray
  bucketLimit : UInt64
  tableLimit : UInt64
  subnet4 : UInt64
  subnet6 : UInt64
  limitLan : UInt64

/-- The live fields of the new node. Its counter, refresh time, last request
    ID and the entire table region start at zero. -/
def start (c : Config) (d : Fn) (wire : ByteArray) : Node :=
  let point := Point.mul d Point.generator
  ⟨c.key,point.encodeCompressed,keccak256 (coordinates point),seed c.entropy,
   c.now,c.now + 1000,c.record d,wire,c.bucketLimit,c.tableLimit,
   min c.subnet4 32,min c.subnet6 128,if c.limitLan = 0 then 0 else 1⟩

def reference (c : Config) : Nat × Option Node :=
  match c.scalar with
  | none => (2,none)
  | some d =>
    let (status,bytes) := report (build (c.record d) d)
    (status,bytes.map (start c d))

/-- A failed call publishes no bytes, including on bounded signing failure. -/
theorem failure (c : Config) (failed : (reference c).1 ≠ 0) : (reference c).2 = none := by
  unfold reference at *
  cases h : c.scalar with
  | none => rfl
  | some d =>
    simp only [h] at failed
    dsimp only
    cases b : build (c.record d) d with
    | error => rfl
    | ok output =>
      cases output with
      | none => rfl
      | some bs => simp [b,report] at failed

end Discv5.Init
