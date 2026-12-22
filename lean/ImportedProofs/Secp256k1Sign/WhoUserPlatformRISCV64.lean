import ImportedProofs.Discv5ReseedRISCV64.Peer
import ImportedProofs.Secp256k1Sign.WhoUserMachineRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Discv5.Reseed.RISCV64

theorem Backed.platform {layout : TranslatedMemory} {entered : RegisterMachine}
    {start : CPU} {ordinary : Addr → Prop} (map : Backed layout entered start)
    (b : Board entered) (owns : ∀ a, layout.owned a → ordinary a) :
    PeerPlatform layout ordinary entered start := by
  refine ⟨fun _ h => decode (b.transfer h), owns, ?_⟩
  intro m s sys permissions frame state
  have board := b.transfer sys
  refine ⟨map.fetch board frame state permissions, ?_⟩
  intro n
  let pc := (s.advance n).pc
  have next := board.transfer (SystemRegistersAgree.setNextPC m pc)
  have mapped : VirtualState layout (setNextPC m pc) s := ⟨state.regs.next _,state.ram⟩
  exact map.data next frame mapped permissions

def total := 4194304
def ordinary (a : Addr) := a.toNat < total
def writable (a : Addr) := a.toNat < 1048576
def executable (a : Addr) := 1048576 ≤ a.toNat ∧ ordinary a
def flat : TranslatedMemory := ⟨id, ordinary, writable⟩

def memory (bytes : Addr → BitVec 8) : Memory :=
  ⟨fun q => if q.toNat < total then
    some (some ⟨true,decide (q.toNat < 1048576),decide (1048576 ≤ q.toNat),false,true⟩,bytes q)
    else none⟩

def start (pc : Addr) (regs : Vector Addr 32) (bytes : Addr → BitVec 8) : CPU :=
  ⟨pc,regs,memory bytes⟩

theorem backed (pc : Addr) (regs : Vector Addr 32) (bytes : Addr → BitVec 8) :
    Backed flat (machine (start pc regs bytes) total) (start pc regs bytes) := by
  refine ⟨fun _ => rfl,?_,?_,?_,?_⟩
  · intro a h
    rw [machine_byte _ _ _ h]
    exact ⟨Nat.lt_of_lt_of_le h (by decide : total ≤ 0x1000000),rfl⟩
  all_goals
    intro a h
    by_cases ha : a.toNat < total
    · first
      | exact ha
      | refine ⟨ha, ?_⟩
        simp only [start, memory, Arm64.Memory.perm, if_pos ha] at h
        change decide (a.toNat < 1048576) = true at h
        change a.toNat < 1048576
        exact of_decide_eq_true h
    · simp [start,memory,Arm64.Memory.perm,ha] at h

theorem virtualState (s : CPU) : VirtualState flat (machine s total) s := by
  refine ⟨machine_agrees _ _,?_⟩
  intro a h
  change ((machine s total).mem[a.toNat]?).getD 0 = _
  rw [machine_byte _ _ _ h]
  rfl

theorem platform (pc : Addr) (regs : Vector Addr 32) (bytes : Addr → BitVec 8) :
    PeerPlatform flat ordinary (machine (start pc regs bytes) total) (start pc regs bytes) :=
  (backed pc regs bytes).platform (machine_board _ _) fun a h =>
    Nat.lt_trans h (by decide : 1048576 < total)

end Discv5.RISCV64.UserRAM
