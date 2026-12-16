import ImportedProofs.Discv5PacketEncode.RISCV64CipherGrant

namespace Discv5.PacketEncode.RISCV64

open Crypto.RISCV64 (Access Addr memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess EnvironmentAccess DataRace borrow_accesses_race_free)
open Discv5.Reseed.RISCV64 (nativeObservation)
open Discv5.PacketSeal.RISCV64 (MaskTrace SealTrace maskBound sealBound)
open EthLibPacket.Networking.Discv5

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {i j : Input} {a b : Authdata}
    {base link : Addr} {groups : List (List Access)}

theorem cipher_access {scope : BorrowScope}
    (allowed : ∀ group ∈ groups, ∀ a ∈ group, ∀ e ∈ nativeObservation a, CallAccess scope (memoryEvent e)) :
    ∀ group ∈ cipherObservations groups, ∀ a ∈ group, CallAccess scope (memoryEvent a) ∧
      ∀ peer, EnvironmentAccess scope peer → ¬DataRace (memoryEvent a) peer := by
  intro group atGroup a member
  obtain ⟨before,inside,rfl⟩ := List.mem_map.mp atGroup
  obtain ⟨inst,hit,part⟩ := List.mem_flatMap.mp member
  have access := allowed before inside inst hit a part
  exact ⟨access,fun peer h => borrow_accesses_race_free _ _ _ access h⟩

theorem mask_length (bound : groups.length ≤ maskBound) :
    (cipherObservations groups).length ≤ maskBound := by
  rwa [cipherObservations,List.length_map]

theorem seal_length (bound : groups.length ≤ sealBound i a) :
    (cipherObservations groups).length ≤ sealBound i a := by
  rwa [cipherObservations,List.length_map]

end Discv5.PacketEncode.RISCV64
