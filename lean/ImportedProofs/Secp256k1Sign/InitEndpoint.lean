import ImportedProofs.Secp256k1Sign.InitLabels

namespace Discv5.Init

open Arm64 (Memory)
open Discv5.Baseline (Address)
open RecordBuild.Change (ReadByte ipField)
open Discv5.SetEndpoint (abiIPv4Entries abiIPv6Entries abi_ipv4_ethlib abi_ipv6_ethlib)

set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

variable {read : ReadByte} {q : Address} {c : Config} {m : Memory}

structure Endpoint (read : ReadByte) (a family port : Address) (c : Config) : Prop where
  tag : family = c.family.toBitVec
  number : port = BitVec.ofNat 64 c.port.toNat
  bytes : ∀ j < 16, read (a + 16#64 + BitVec.ofNat 64 j) = octet c.address.toArray j

theorem Slice.endpoint (h : Slice m q 152 c.byte) :
    Endpoint m.read8 (q+80) (m.read64 (q+80+8#64)) (m.read64 (q+80)) c := by
  refine ⟨?_,h.loaded.port,?_⟩
  · rw [BitVec.add_assoc]; exact h.loaded.family
  intro j hj
  change m.read8 (q+80#64+16#64+BitVec.ofNat 64 j) = _
  rw [BitVec.add_assoc q,BitVec.add_assoc q,← BitVec.ofNat_add,← BitVec.ofNat_add,h _ (by omega)]
  unfold Config.byte
  repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
  rw [show 80 + 16 + j - 96 = j by omega]

variable {a family port : Address}

theorem Endpoint.ipv6 (h : Endpoint read a family port c) : ipField read a 16 = c.address := by
  apply Vector.ext
  intro j hj
  simp only [ipField,Vector.getElem_ofFn,h.bytes j hj,octet,Array.getElem?_eq_getElem (show j < c.address.toArray.size by simpa using hj),
    Option.getD_some]
  rfl

theorem Endpoint.ipv4 (h : Endpoint read a family port c) :
    ipField read a 4 = c.address.take 4 := by
  apply Vector.ext
  intro j hj
  have lt : j < 16 := by omega
  simp only [ipField,Vector.getElem_ofFn,h.bytes j lt,octet,Array.getElem?_eq_getElem (show j < c.address.toArray.size by simpa using lt),
    Option.getD_some]
  exact (Vector.getElem_take (xs := c.address) (j := 4) (i := j) hj).symm

theorem Endpoint.entries (h : Endpoint read a family port c) :
    (if family = 4#64 then abiIPv4Entries (ipField read a 4) port
     else if family = 6#64 then abiIPv6Entries (ipField read a 16) port else []) = c.writes := by
  have fit : port.toNat < 65536 := by rw [h.number];simp [BitVec.toNat_ofNat,c.port.toNat_lt]
  have same : UInt16.ofNat port.toNat = c.port := by rw [h.number];simp [BitVec.toNat_ofNat]
  have tag4 : family = 4#64 ↔ c.family = 4 := by rw [h.tag];exact UInt64.toBitVec_inj
  have tag6 : family = 6#64 ↔ c.family = 6 := by rw [h.tag];exact UInt64.toBitVec_inj
  simp only [Config.writes,tag4,tag6,abi_ipv4_ethlib _ _ fit,abi_ipv6_ethlib _ _ fit,
    h.ipv4,h.ipv6,same]

end Discv5.Init
