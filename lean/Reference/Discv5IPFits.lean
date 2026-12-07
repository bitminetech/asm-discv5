import Reference.Discv5IPLAN
import Reference.Discv5PrefixEqual

namespace Discv5.IPFits

abbrev Word := BitVec 64

structure Endpoint where
  family : Word
  address : IPLAN.AddressBytes

def Endpoint.byte (endpoint : Endpoint) (offset : Nat) : BitVec 8 :=
  if offset < 8 then endpoint.address.first.extractLsb' (offset * 8) 8
  else endpoint.address.last.extractLsb' ((offset - 8) * 8) 8

def Endpoint.isLAN (endpoint : Endpoint) : Bool :=
  IPLAN.reference endpoint.family endpoint.address == 1

structure Slot where
  pointer : Word
  active : Bool
  bucket : BitVec 8
  endpoint : Endpoint

structure Policy where
  tableLimit : Word
  bucketLimit : Word
  ipv4Prefix : Word
  ipv6Prefix : Word
  limitLAN : Bool

def Policy.prefix (policy : Policy) (endpoint : Endpoint) : Nat :=
  (if endpoint.family == 4 then policy.ipv4Prefix else policy.ipv6Prefix).toNat

def Policy.bypass (policy : Policy) (endpoint : Endpoint) : Bool :=
  (policy.tableLimit == 0 && policy.bucketLimit == 0) ||
    (!policy.limitLAN && endpoint.isLAN)

def slotMatches (policy : Policy) (candidate : Endpoint) (excluded : Word) (slot : Slot) :
    Bool :=
  slot.active && slot.pointer != excluded && slot.endpoint.family == candidate.family &&
    Discv5.Reference.prefixEqual slot.endpoint.byte candidate.byte (policy.prefix candidate) == 1 &&
    (policy.limitLAN || !slot.endpoint.isLAN)

def Counts := Nat × Nat

def countSlot (policy : Policy) (candidate : Endpoint) (bucket excluded : Word)
    (counts : Counts) (slot : Slot) : Counts :=
  if slotMatches policy candidate excluded slot then
    (counts.1 + 1, counts.2 + if slot.bucket.zeroExtend 64 == bucket then 1 else 0)
  else counts

def within (policy : Policy) (counts : Counts) : Bool :=
  (policy.tableLimit == 0 || decide (counts.1 < policy.tableLimit.toNat)) &&
  (policy.bucketLimit == 0 || decide (counts.2 < policy.bucketLimit.toNat))

/-- Test a candidate against the table and bucket subnet limits. -/
def reference (policy : Policy) (candidate : Endpoint) (bucket excluded : Word)
    (slots : List Slot) : Word :=
  if policy.bypass candidate ||
    within policy (slots.foldl (countSlot policy candidate bucket excluded) (0, 0))
  then 1 else 0

end Discv5.IPFits
