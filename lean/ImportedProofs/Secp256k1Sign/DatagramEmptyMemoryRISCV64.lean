import ImportedProofs.Secp256k1Sign.DatagramEmptyImageRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

def buffers : Buffers := ⟨0x60000,0x10000,0x70000,0x90000⟩

def input : Input := ⟨Vector.replicate 32 0,⟨0,6,Vector.replicate 16 0⟩,ByteArray.empty⟩

def contents (q : Addr) : BitVec 8 :=
  let n := q.toNat
  if n < 0x40000 ∨ 0x50000 ≤ n then
    if n = 0x6000a then 1 else if n = 0x90018 then 6 else 0
  else if 0x469d0 + 6266 ≤ n then literals[n - (0x469d0 + 6266)]!.toBitVec
  else if 0x469d0 ≤ n then
    let k := table (n-0x469d0)
    (k.bytes.flatMap Array.toList)[n-0x469d0-k.offset]!.toBitVec
  else if 0x44c70 ≤ n then ((bytes .linuxNode)[n-0x44c70]?.getD 0).toBitVec
  else if 0x41fc8 ≤ n then PacketDecode.RISCV64.protocolBytes[n-0x41fc8]!
  else if 0x41ac0 ≤ n then (PacketDecode.RISCV64.image .node)[n-0x41ac0]!
  else if 0x411c0 ≤ n then LoadBE.Image.riscv64Bytes[n-0x411c0]!
  else Copy.RISCV64.imageBytes[n-0x41120]!

def regs : Vector Addr 32 :=
  ((((Vector.replicate 32 0).set 1 0x40000).set 2 0xe0070).set 10 0x60000).set 11 0x90000

def executable (a : Addr) := 0x40000 ≤ a.toNat ∧ a.toNat < 0x50000
def writable (a : Addr) := ordinary a ∧ ¬executable a
def flat : TranslatedMemory := ⟨id,ordinary,writable⟩

def memory : Memory :=
  ⟨fun q => if q.toNat < total then
    some (some (if 0x40000 ≤ q.toNat ∧ q.toNat < 0x50000 then Arm64.Perm.rx else Arm64.Perm.rw),
      contents q)
    else none⟩

def cpu : CPU := ⟨0x44c70,regs,memory⟩
def entered := machine cpu total

theorem initial : VirtualState flat entered cpu :=
  ⟨(Discv5.RISCV64.UserRAM.virtualState cpu).regs,
    (Discv5.RISCV64.UserRAM.virtualState cpu).ram⟩

theorem cpu_byte (q : Addr) (lo : q.toNat < total) : cpu.mem.read8 q = contents q := by
  simp [cpu,memory,Arm64.Memory.read8,lo]

theorem text (q : Addr) (x : executable q) : (cpu.mem.perm q).x = true := by
  have lo : q.toNat < total := lt_trans x.2 (by decide)
  simp only [cpu,memory,Arm64.Memory.perm,if_pos lo,if_pos (show 0x40000 ≤ q.toNat ∧
    q.toNat < 0x50000 from x)]
  rfl

theorem backed : Backed flat entered cpu := by
  refine ⟨fun _ => rfl,?_,?_,?_,?_⟩
  · intro a h
    unfold entered
    rw [machine_byte _ _ _ h]
    exact ⟨Nat.lt_of_lt_of_le h (by decide : total ≤ 0x1000000),rfl⟩
  all_goals
    intro a h
    by_cases ha : a.toNat < total
    · first
      | exact ha
      | refine ⟨ha,ha,?_⟩
        intro x
        simp only [cpu,memory,Arm64.Memory.perm,if_pos ha,if_pos (show 0x40000 ≤ a.toNat ∧
          a.toNat < 0x50000 from x)] at h
        contradiction
    · simp [cpu,memory,Arm64.Memory.perm,ha] at h

theorem platform : PeerPlatform flat ordinary entered cpu :=
  backed.platform (machine_board _ _) (fun _ h => h.1)

end Discv5.OnDatagram.RISCV64.Example
