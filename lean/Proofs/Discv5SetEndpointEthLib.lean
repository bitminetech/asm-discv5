import Reference.Discv5SetEndpoint
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.SetEndpoint
open EthLib.Networking.Enr EthLib.Serialization
open EthLib.Base
open Discv5.RLPHeader (storeBE_eq_ethlib)

def portWidth (port : Nat) : Nat := if port < 256 then 1 else 2

theorem port_payload (port : BitVec 64) (nonzero : port ≠ 0#64) (fits : port.toNat < 65536) :
    (Rlp.bigEndian (UInt16.ofNat port.toNat).toNat).data.toList.map UInt8.toBitVec =
      Discv5.StoreBE.encode port (portWidth port.toNat) := by
  have nonzeroNat : port.toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
  have width : ByteOrder.byteLength port.toNat = portWidth port.toNat := by
    unfold ByteOrder.byteLength portWidth
    rw [if_neg nonzeroNat]
    have upper := (Nat.log2_lt nonzeroNat).mpr (show port.toNat < 2^16 from fits)
    by_cases short : port.toNat < 256
    · rw [if_pos short]
      have low := (Nat.log2_lt nonzeroNat).mpr (show port.toNat < 2^8 from short)
      omega
    · rw [if_neg short]
      have wide : ¬port.toNat.log2 < 8 := fun h => short ((Nat.log2_lt nonzeroNat).mp h)
      omega
  have value : (UInt16.ofNat port.toNat).toNat = port.toNat := by
    change port.toNat % 65536 = port.toNat
    exact Nat.mod_eq_of_lt fits
  rw [value]
  rw [← width]
  exact storeBE_eq_ethlib port _

theorem ipv4_entries (ip : Vector UInt8 4) (port : UInt16) :
    ipv4Entries ip port =
      ⟨KEY_IP.data.toList, ip.toArray.toList⟩ ::
        (if port = 0 then [] else
          [⟨KEY_UDP.data.toList, (Rlp.bigEndian port.toNat).data.toList⟩]) := by
  by_cases zero : port = 0 <;> simp [ipv4Entries,endpointPairs,endpoint,ipv6Port,zero] <;> rfl

theorem ipv6_entries (ip : Vector UInt8 16) (port : UInt16) :
    ipv6Entries ip port =
      ⟨KEY_IP6.data.toList, ip.toArray.toList⟩ ::
        (if port = 0 then [] else
          [⟨KEY_UDP6.data.toList, (Rlp.bigEndian port.toNat).data.toList⟩]) := by
  by_cases zero : port = 0 <;> simp [ipv6Entries,endpointPairs,endpoint,ipv6Port,zero] <;> rfl

end Discv5.SetEndpoint
