import Proofs.Discv5SetEndpointARM64Effects

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

/-- Fifteen distinct byte-string keys, none of them "ip" or "udp". -/
def capacityExample : List Discv5.EntrySet.Entry :=
  (List.range 15).map fun i => ⟨[UInt8.ofNat (97+i)],[]⟩

theorem capacityExample_count : capacityExample.length = 15 := by decide +kernel

theorem capacityExample_sorted :
    capacityExample.Pairwise KeyBefore := by
  change capacityExample.Pairwise (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  decide +kernel

theorem capacityExample_valid : ∀ e ∈ capacityExample, e.Valid := by
  intro e membership
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp membership
  change 0<1 ∧ 1≤16 ∧ 0≤64
  decide

/-- The reference for the current native implementation commits the address
before discovering that a separate UDP entry needs another slot. -/
theorem capacityExample_reference (ip : Vector UInt8 4) :
    let changed := update capacityExample (ipv4Entries ip 81)
    changed.1 = true ∧ changed.2.length = 16 := by
  rw [ipv4_entries]
  change (update capacityExample
    [⟨EthLib.Networking.Enr.KEY_IP.data.toList,ip.toArray.toList⟩,
     ⟨EthLib.Networking.Enr.KEY_UDP.data.toList,[81]⟩]).1 = true ∧
     (update capacityExample
       [⟨EthLib.Networking.Enr.KEY_IP.data.toList,ip.toArray.toList⟩,
        ⟨EthLib.Networking.Enr.KEY_UDP.data.toList,[81]⟩]).2.length = 16
  exact ⟨rfl,rfl⟩

theorem capacityExample_native {s : State} (entry : Entry s)
    (tableProof : Equal Discv5.EntrySet.ARM64.requirements) (storeProof : Equal Discv5.StoreBE.ARM64.requirements)
    (rows : Discv5.EntrySet.ARM64.oldEntries s = capacityExample) (ipv4 : family s = 4#64)
    (udp : port s = 81#64) :
    ∃ t events, Completed s t events ∧ t.readReg64 .x0 = 1#64 ∧
      t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) = 16#64 ∧
      t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) ≠ s.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) := by
  obtain ⟨t,events,run⟩ := executed entry tableProof storeProof
  have reference := run.result
  have start : s.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) = 15#64 := by
    have count : Discv5.EntrySet.ARM64.count s = 15 := by
      have length := congrArg List.length rows
      simpa only [Discv5.EntrySet.ARM64.oldEntries,Discv5.EntrySet.ARM64.entries,
        List.length_map,List.length_range,capacityExample_count] using length
    exact BitVec.eq_of_toNat_eq count
  have entries : requestedEntries s = ipv4Entries (ipBytes s 4) 81 := by
    unfold requestedEntries
    simp [ipv4, udp, abi_ipv4_ethlib]
  unfold Result at reference
  rw [rows,entries] at reference
  obtain ⟨one,sixteen⟩ := capacityExample_reference (ipBytes s 4)
  have returned : t.readReg64 .x0 = 1#64 := by
    have code := reference.1
    rw [one] at code
    exact code
  have count := reference.2.1
  rw [sixteen] at count
  exact ⟨t,events,run.completed,returned,count,by rw [count,start]; decide⟩

end Discv5.SetEndpoint.ARM64
