import Reference.Discv5SetEndpoint

namespace Discv5.SetEndpoint

/-- The endpoint ABI carries a full u64. Zero suppresses the port entry;
nonzero values below 256 use one byte, and larger values use the low two
bytes, most significant first. -/
def abiPortBytes (port : BitVec 64) : List UInt8 :=
  if port = 0 then []
  else if port.toNat < 256 then [UInt8.ofBitVec (BitVec.ofNat 8 port.toNat)]
  else [UInt8.ofBitVec (BitVec.ofNat 8 (port.toNat / 256)), UInt8.ofBitVec (BitVec.ofNat 8 port.toNat)]

def abiIPv4Entries (ip : Vector UInt8 4) (port : BitVec 64) : List Discv5.EntrySet.Entry :=
  ipv4Entries ip 0 ++
    if port = 0 then [] else [⟨EthLib.Networking.Enr.KEY_UDP.data.toList, abiPortBytes port⟩]

def abiIPv6Entries (ip : Vector UInt8 16) (port : BitVec 64) : List Discv5.EntrySet.Entry :=
  ipv6Entries ip 0 ++
    if port = 0 then [] else [⟨EthLib.Networking.Enr.KEY_UDP6.data.toList, abiPortBytes port⟩]

/-- Reference state for byte-exact table updates, including inactive bytes and
padding. The failure flag accumulates while later writes still proceed. -/
structure RawTable where
  failed : Bool
  entries : List Discv5.EntrySet.Entry
  bytes : Nat → Nat → UInt8

def rawStep (state : RawTable) (entry : Discv5.EntrySet.Entry) : RawTable :=
  let (outcome, rows) := Discv5.EntrySet.update state.entries entry
  ⟨state.failed || decide (outcome = .full), rows,
    Discv5.EntrySet.outputByte outcome entry state.bytes state.entries.length⟩

def rawUpdate (entries : List Discv5.EntrySet.Entry) (bytes : Nat → Nat → UInt8)
    (writes : List Discv5.EntrySet.Entry) : RawTable :=
  writes.foldl rawStep ⟨false, entries, bytes⟩

end Discv5.SetEndpoint
