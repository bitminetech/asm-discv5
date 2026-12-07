import Init.Data.BitVec

namespace Discv5.ENREndpoint

/-- The endpoint fields of an already decoded node record. Address words
are stored in little-endian memory order so copying preserves their bytes. -/
structure RecordFields where
  presence : BitVec 64
  ip4 : BitVec 32
  port4 : BitVec 64
  ip6Low : BitVec 64
  ip6High : BitVec 64
  port6 : BitVec 64

structure Endpoint where
  port : BitVec 64
  family : BitVec 64
  low : BitVec 64
  high : BitVec 64

def Endpoint.empty : Endpoint := ⟨0, 0, 0, 0⟩

def accepts4 (r : RecordFields) : Bool :=
  r.presence.getLsbD 0 && r.presence.getLsbD 1 && (r.port4 != 0#64)

def selectedPort6 (r : RecordFields) : BitVec 64 :=
  if r.presence.getLsbD 3 then r.port6
  else if r.presence.getLsbD 1 then r.port4 else 0

def accepts6 (r : RecordFields) : Bool :=
  r.presence.getLsbD 2 && (selectedPort6 r != 0#64)

/-- The routine prefers a usable IPv4 endpoint, falls back to IPv6 and
zeroes all 32 output bytes when neither family qualifies. -/
def reference (r : RecordFields) : BitVec 64 × Endpoint :=
  if accepts4 r then (1, ⟨r.port4, 4, r.ip4.zeroExtend 64, 0⟩)
  else if accepts6 r then (1, ⟨selectedPort6 r, 6, r.ip6Low, r.ip6High⟩)
  else (0, Endpoint.empty)

end Discv5.ENREndpoint
