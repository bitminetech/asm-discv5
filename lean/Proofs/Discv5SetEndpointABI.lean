import Reference.Discv5SetEndpointABI
import Proofs.Discv5SetEndpointEthLib

namespace Discv5.SetEndpoint

open EthLib.Networking.Enr EthLib.Serialization

private theorem raw_fold_abstract (writes : List Discv5.EntrySet.Entry) (state : RawTable) :
    let result := writes.foldl rawStep state
    (result.failed, result.entries) =
      writes.foldl (fun (failed, rows) entry =>
        let (outcome, next) := Discv5.EntrySet.update rows entry
        (failed || decide (outcome = .full), next)) (state.failed, state.entries) := by
  induction writes generalizing state with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.foldl_cons]
    simpa only [rawStep] using ih (rawStep state head)

/-- The byte-exact reference has the same status and logical entries as the
original endpoint update, while also specifying every slot byte. -/
theorem raw_update_abstract (entries : List Discv5.EntrySet.Entry)
    (bytes : Nat → Nat → UInt8) (writes : List Discv5.EntrySet.Entry) :
    ((rawUpdate entries bytes writes).failed, (rawUpdate entries bytes writes).entries) = update entries writes := by
  exact raw_fold_abstract writes ⟨false, entries, bytes⟩

/-- The verified store_be reference produces the ABI bytes for every nonzero
u64 port, including values outside EthLib's UInt16 endpoint domain. -/
theorem abi_port_store (port : BitVec 64) (nonzero : port ≠ 0#64) :
    (abiPortBytes port).map UInt8.toBitVec =
      Discv5.StoreBE.encode port (portWidth port.toNat) := by
  by_cases short : port.toNat < 256
  · simp [abiPortBytes, nonzero, short, portWidth, Discv5.StoreBE.encode, Discv5.StoreBE.byteAt]
  · simp [abiPortBytes, nonzero, short, portWidth, Discv5.StoreBE.encode, Discv5.StoreBE.byteAt]

/-- On the UDP port domain, the ABI adapter agrees with pinned EthLib. -/
theorem abi_port_ethlib (port : BitVec 64) (nonzero : port ≠ 0#64) (fits : port.toNat < 65536) :
    abiPortBytes port = (Rlp.bigEndian (UInt16.ofNat port.toNat).toNat).data.toList := by
  have same := (abi_port_store port nonzero).trans (port_payload port nonzero fits).symm
  have inverse := congrArg (List.map UInt8.ofBitVec) same
  simp only [List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec] at inverse
  change List.map id (abiPortBytes port) = List.map id _ at inverse
  simpa only [List.map_id] using inverse

theorem abi_ipv4_ethlib (ip : Vector UInt8 4) (port : BitVec 64) (fits : port.toNat < 65536) :
    abiIPv4Entries ip port = ipv4Entries ip (UInt16.ofNat port.toNat) := by
  by_cases zero : port = 0#64
  · subst port
    rfl
  · have typed : UInt16.ofNat port.toNat ≠ 0 := by
      intro eq
      have val := congrArg UInt16.toNat eq
      change port.toNat % 65536 = 0 at val
      rw [Nat.mod_eq_of_lt fits] at val
      exact zero (BitVec.eq_of_toNat_eq val)
    simp [abiIPv4Entries, ipv4_entries, zero, typed, abi_port_ethlib port zero fits]

theorem abi_ipv6_ethlib (ip : Vector UInt8 16) (port : BitVec 64) (fits : port.toNat < 65536) :
    abiIPv6Entries ip port = ipv6Entries ip (UInt16.ofNat port.toNat) := by
  by_cases zero : port = 0#64
  · subst port
    rfl
  · have typed : UInt16.ofNat port.toNat ≠ 0 := by
      intro eq
      have val := congrArg UInt16.toNat eq
      change port.toNat % 65536 = 0 at val
      rw [Nat.mod_eq_of_lt fits] at val
      exact zero (BitVec.eq_of_toNat_eq val)
    simp [abiIPv6Entries, ipv6_entries, zero, typed, abi_port_ethlib port zero fits]

end Discv5.SetEndpoint
