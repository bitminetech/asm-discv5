import Models.Discv5RequestFindRISCV64Boundary
import ImportedProofs.Secp256k1Sign.WhoUserPlatformRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open LinuxRAM (RAMFrame ReadAt)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite)
open Discv5.RequestFind.RISCV64

def placement : Placement := ⟨id,executable,ordinary,writable,ordinary⟩

def Resident (m : RegisterMachine) := ∀ a, ordinary a → m.mem[a.toNat]?.isSome

theorem resident (s : CPU) : Resident (machine s total) := by
  intro a h
  rw [machine_byte s total a h]
  rfl

theorem Resident.retain {s t : RegisterMachine} {ok : Addr → Prop}
    (r : Resident s) (f : RAMFrame ok s t) : Resident t :=
  fun a h => f.present a (r a h)

theorem requestBoard {s t : RegisterMachine}
    (b : Board s) (stable : Stable placement s t) : Board t := by
  cases b
  constructor <;> rw [stable.1.registers _ (by decide)] <;> assumption

theorem requestRead {s : RegisterMachine} {a : Addr} {n : Nat} {x : MemoryAccessType mem_payload}
    (b : Board s) (r : Resident s) (positive : 0 < n) (small : n ≤ 8)
    (aligned : a.toNat % n = 0) (scalar : Scalar x)
    (inside : ∀ i < n, ordinary (a + BitVec.ofNat 64 i)) :
    ReadAt (view placement s) s a (placement.physical a) n x := by
  have h := inside 0 positive
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  change a.toNat < 4194304 at h
  apply read b ⟨positive, by omega⟩ aligned scalar
  intro i hi
  have existsByte := r _ (inside i hi)
  let p := a + BitVec.ofNat 64 i
  change s.mem[p.toNat]? = some (s.mem[p.toNat]?.getD 0)
  cases cell : s.mem[p.toNat]? with
  | none => rw [cell] at existsByte; contradiction
  | some _ => rfl

theorem requestWrite {s : RegisterMachine} {a : Addr}
    (b : Board s) (inside : writable a) (aligned : a.toNat % 8 = 0) :
    OrdinaryWordWrite s a (placement.physical a) := by
  change a.toNat < 1048576 at inside
  have w := write b ⟨by decide, by omega⟩ aligned
  exact ⟨w.trans,w.permit,w.data,w.unmasked,w.mstatus,w.user,w.translationMode⟩

end Discv5.RISCV64.UserRAM
