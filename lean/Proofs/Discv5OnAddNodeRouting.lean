import Reference.Discv5OnAddNode
import Proofs.Discv5NodeAddEthLib

namespace Discv5.OnAddNode

open EthLib.Networking.Enr
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp (encode)
open Discv5.ENRDecode

variable {decompress : Decompress} {verify : Verify} {wire : ByteArray} {r : CheckedRecord}

/-- Successful authentication supplies the digest input and the exact
transport fields used in the native record. -/
structure Authentication (decompress : Decompress) (verify : Verify) (r : CheckedRecord) : Prop where
  keySize : r.publicKey.size = 33
  scheme : r.record.get KEY_ID = some (.bytes schemeV4)
  key : r.record.get keySecp256k1 = some (.bytes r.publicKey)
  point : ∃ bytes, decompress r.publicKey.data.toList = some bytes ∧
    r.nodeId = keccak256 ⟨bytes.toArray⟩
  signature : ∃ content, encode r.record.content = .ok content ∧
    verify r.publicKey.data.toList (keccak256 content).toArray.toList
      r.record.signature.data.toList = true
  ip4 : optionalField (readAddress r.record KEY_IP 4) = r.ipv4
  ip6 : optionalField (readAddress r.record KEY_IP6 16) = r.ipv6
  port4 : optionalField (readPort r.record KEY_UDP) = r.udp4
  port6 : optionalField (readPort r.record KEY_UDP6) = r.udp6

theorem authentication {record : Enr} (ok : checkV4Using decompress verify record = some r) :
    Authentication decompress verify r := by
  obtain ⟨_, _, _, id, key, size⟩ := checkV4Using_checked ok
  unfold checkV4Using at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  simp only [key, bind, Option.bind, size, ne_eq, not_true_eq_false, if_false] at ok
  cases hp : decompress r.publicKey.data.toList with
  | none => simp [hp] at ok
  | some point =>
    cases hc : encode record.content with
    | error _ => simp [hp, hc, Except.toOption] at ok
    | ok content =>
      simp only [hp, hc, Except.toOption] at ok
      split at ok
      · contradiction
      next verified =>
        have eq := Option.some.inj ok
        rw [← eq]
        exact ⟨size, id, key, ⟨point, hp, rfl⟩, ⟨content, hc, by simpa using verified⟩,
          rfl, rfl, rfl, rfl⟩

theorem selection :
    selected decompress verify wire = some r ↔
      wire.size ≤ 300 ∧ decode wire = .ok r.record ∧ checkV4Using decompress verify r.record = some r := by
  unfold selected referenceUsing
  by_cases large : wire.size > 300
  · simp [large, Nat.not_le.mpr large]
  have bound := Nat.le_of_not_gt large
  cases h : decode wire with
  | error _ => simp [large, Except.toOption]
  | ok recd =>
    cases hc : checkV4Using decompress verify recd with
    | none =>
      simp [large, bound, Except.toOption, hc]
      intro eq
      rw [← eq, hc]
      simp
    | some out =>
      have eq := (checkV4Using_checked hc).1
      simp [large, bound, Except.toOption, hc]
      constructor
      · rintro rfl
        exact ⟨eq.symm, by rw [eq, hc]⟩
      · rintro ⟨back, check⟩
        rw [← back, hc] at check
        exact Option.some.inj check

private theorem presence_bits (a b c d : Bool) :
    let word := BitVec.ofNat 64 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat)
    word[0] = a ∧ word[2] = c ∧ word[1] = b ∧ word[3] = d := by
  decide +revert

theorem routing (h : Authentication decompress verify r) :
    NodeAdd.RoutingLayout r.record (fields r) r.ipv4 r.ipv6 r.udp4 r.udp6 := by
  obtain ⟨a,b,c,d⟩ := presence_bits r.ipv4.isSome r.udp4.isSome r.ipv6.isSome r.udp6.isSome
  refine ⟨h.ip4, h.ip6, h.port4, h.port6, a, b, c, d, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro value seen; simp [fields, seen]

theorem route_reference (h : selected decompress verify wire = some r) (table : NodeAdd.Table) :
    ∃ size, reference decompress verify table wire = NodeAdd.reference table (routed wire r size) ∧
      NodeAdd.udpProjection r.record = .ok (ENREndpoint.reference (fields r)) := by
  have auth := authentication (selection.mp h).2.2
  exact ⟨auth.keySize, by simp [reference, h, auth.keySize], NodeAdd.udp_projection_eq (routing auth)⟩

end Discv5.OnAddNode
