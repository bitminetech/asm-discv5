import ImportedProofs.Secp256k1Sign.InitConfig
import ImportedProofs.Secp256k1Sign.InitPublish

namespace Discv5.Init

open Discv5.Baseline (Address)
open RecordBuild (stateAt)
open RecordBuild.Change (StateBytes Same direct_unique)
open Action (littleByte)
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)
open Arm64 (Memory)

set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

def put (s : StateBytes) (off : Nat) (w : Address) : StateBytes :=
  fun i => if off ≤ i ∧ i < off+8 then littleByte w (i-off) else s i

def limitFields (s : StateBytes) (c : Config) :=
  let s := put s 104 c.seq.toBitVec
  let s := put s 2056 c.bucketLimit.toBitVec
  let s := put s 2064 c.tableLimit.toBitVec
  let s := put s 2072 (clamp c.subnet4.toBitVec 32)
  let s := put s 2080 (clamp c.subnet6.toBitVec 128)
  put s 2088 (flag c.limitLan.toBitVec)

def clockFields (s : StateBytes) (c : Config) :=
  put (put s 152 c.now.toBitVec) 160 (c.now.toBitVec + 1000)

def limitStores (m : Memory) (p : Address) (c : Config) :=
  let m := m.write64 (p+104) c.seq.toBitVec
  let m := m.write64 (p+2056) c.bucketLimit.toBitVec
  let m := m.write64 (p+2064) c.tableLimit.toBitVec
  let m := m.write64 (p+2072) (clamp c.subnet4.toBitVec 32)
  let m := m.write64 (p+2080) (clamp c.subnet6.toBitVec 128)
  m.write64 (p+2088) (flag c.limitLan.toBitVec)

def clockStores (m : Memory) (p : Address) (c : Config) :=
  (m.write64 (p+152) c.now.toBitVec).write64 (p+160) (c.now.toBitVec + 1000)

variable {m : Memory} {p : Address} {s : StateBytes}

theorem store (h : Same (stateAt m p) s) (off : Nat) (fit : off + 8 ≤ 2096) (w : Address) :
    Same (stateAt (m.write64 (p + BitVec.ofNat 64 off) w) p) (put s off w) := by
  intro i hi
  rw [put]
  split
  · let j : Fin 8 := ⟨i-off,by omega⟩
    have place : i = off + j.val := by dsimp [j]; omega
    rw [place,stateAt,BitVec.ofNat_add,← BitVec.add_assoc,Nat.add_sub_cancel_left]
    exact write64_byte _ _ _ j
  · rw [← h _ hi]
    apply read8_write64_outside_ne
    intro j eq
    have := direct_unique p i hi (off+j.val) (by omega) (by
      simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
    omega

theorem store_limits (h : Same (stateAt m p) s) (c : Config) :
    Same (stateAt (limitStores m p c) p) (limitFields s c) := by
  have a := store h 104 (by decide) c.seq.toBitVec
  have b := store a 2056 (by decide) c.bucketLimit.toBitVec
  have d := store b 2064 (by decide) c.tableLimit.toBitVec
  have e := store d 2072 (by decide) (clamp c.subnet4.toBitVec 32)
  have f := store e 2080 (by decide) (clamp c.subnet6.toBitVec 128)
  exact store f 2088 (by decide) (flag c.limitLan.toBitVec)

theorem store_timers (h : Same (stateAt m p) s) (c : Config) :
    Same (stateAt (clockStores m p c) p) (clockFields s c) :=
  store (store h 152 (by decide) c.now.toBitVec) 160 (by decide) (c.now.toBitVec + 1000)

theorem flag_short (f : Address) (j : Nat) (hj : j < 8) :
    littleByte (flag f) j = if j = 0 then (flag f).extractLsb' 0 8 else 0 := by
  unfold flag
  split <;> interval_cases j <;> decide +kernel

end Discv5.Init
