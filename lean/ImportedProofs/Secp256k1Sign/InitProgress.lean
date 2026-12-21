import ImportedProofs.Secp256k1Sign.InitPacked

namespace Discv5.Init

open Arm64 (Memory)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open AES128GHASH.RV64 (octets)
open RecordBuild (stateAt)
open RecordBuild.Change (Same window StateBytes ReadByte)

set_option maxRecDepth 28000
set_option maxHeartbeats 2400000
attribute [local irreducible] Point.mul nodeId

variable {m n : Memory} {p q : Address} {c : Config} {d : Fn}

def Stable (m n : Memory) (p : Address) (lo width : Nat) :=
  ∀ i < 2096, i < lo ∨ lo + width ≤ i → stateAt n p i = stateAt m p i

theorem read_offset (m : Memory) (p : Address) (i j : Nat) :
    stateAt m p (i+j) = m.read8 (p + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  rw [stateAt,BitVec.ofNat_add,BitVec.add_assoc]

theorem transferred {before : ReadByte} {physical : Address → Address}
    (zero : Cleared 2096 physical before m.read8 p)
    (kept : Stable m n p 32 33) (pk : Encoded n (p+32) d)
    {copied : Memory} (config : Slice n q 152 c.byte)
    (copy : Transfer 32 physical n.read8 copied.read8 p q)
    (separate : ∀ i < 2096, ∀ j < 2096,
      physical (p + BitVec.ofNat 64 i) = physical (p + BitVec.ofNat 64 j) → i = j) :
    Same (stateAt copied p) (keys c d) ∧ Encoded copied (p+32) d := by
  have frame (i : Nat) (hi : i < 2096) (lo : 32 ≤ i) : stateAt copied p i = stateAt n p i :=
    copy.frame _ (fun j hj eq => (Nat.ne_of_lt (show j < i by omega)) (separate i hi j (by omega) eq).symm)
  have next := pk.keep (n := copied) (by
    intro i hi
    exact (read_offset copied p 32 i).symm.trans
      ((frame (32 + i) (by omega) (by omega)).trans (read_offset n p 32 i)))
  refine ⟨keys_at (copy.secret (c := c) config) ?_ ?_,next⟩
  · intro i hi
    exact (read_offset copied p 32 i).trans (next.slice i hi)
  · intro i hi lo
    exact (frame i hi (by omega)).trans ((kept i hi (by omega)).trans (zero.zero i hi))

theorem hashed_bytes {previous : Memory}
    (h : Same (stateAt previous p) (keys c d))
    (decompressed : Same (stateAt m p) (stateAt previous p))
    (digest : octets n (p+72) 32 = (nodeId d).toList)
    (frame : Stable m n p 72 32) :
    Same (stateAt n p) (keyed c d) := by
  apply hashed (decompressed.trans h) _ frame
  intro i hi
  exact (read_offset n p 72 i).trans (octets_slice (bytes := (nodeId d).toArray) digest i hi)

theorem seed_bytes (h : Same (stateAt m p) (limitFields (keyed c d) c))
    (conf : Slice m q 152 c.byte) : SeedInput m (p+112) (q+40) c := by
  refine ⟨?_,conf.config_entropy⟩
  intro i hi
  exact (read_offset m p 112 i).symm.trans (unseeded h i hi)

theorem timers_ready (h : Same (stateAt m p) (limitFields (keyed c d) c))
    (digest : octets n (p+112) 32 = (seed c.entropy).toList)
    (frame : Stable m n p 112 32) :
    Blank (stateAt (clockStores n p c) p) (start c d ByteArray.empty).fields := by
  apply before_entries
  apply store_timers
  apply install_seed h _ frame
  intro i hi
  exact (read_offset n p 112 i).trans (octets_slice (bytes := (seed c.entropy).toArray) digest i hi)

end Discv5.Init
