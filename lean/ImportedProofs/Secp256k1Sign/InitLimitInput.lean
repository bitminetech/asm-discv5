import ImportedProofs.Secp256k1Sign.InitFields

namespace Discv5.Init

open Discv5.Baseline (Address)
open Arm64 (Memory)
open Crypto.ARM64.Imported (read8_write64_outside_ne)

structure LimitInput (m : Memory) (q p : Address) (c : Config) : Prop where
  config : Slice m q 152 c.byte
  separate : ∀ i < 152, ∀ j < 2096, q + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j

variable {m : Memory} {q p : Address} {c : Config}

theorem LimitInput.step (h : LimitInput m q p c) (off : Nat) (ok : off + 8 ≤ 2096) (v : Address) :
    LimitInput (m.write64 (p + BitVec.ofNat 64 off) v) q p c := by
  refine ⟨fun i hi => ?_, h.separate⟩
  rw [read8_write64_outside_ne,h.config i hi]
  intro k
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.separate i hi _ (by omega)

def throughSeq (m : Memory) (p : Address) (c : Config) := m.write64 (p+104) c.seq.toBitVec
def throughBucket (m : Memory) (p : Address) (c : Config) :=
  (throughSeq m p c).write64 (p+2056) c.bucketLimit.toBitVec
def throughTable (m : Memory) (p : Address) (c : Config) :=
  (throughBucket m p c).write64 (p+2064) c.tableLimit.toBitVec
def throughIPv4 (m : Memory) (p : Address) (c : Config) :=
  (throughTable m p c).write64 (p+2072) (clamp c.subnet4.toBitVec 32)
def throughIPv6 (m : Memory) (p : Address) (c : Config) :=
  (throughIPv4 m p c).write64 (p+2080) (clamp c.subnet6.toBitVec 128)

theorem LimitInput.afterSeq (h : LimitInput m q p c) :
    LimitInput (throughSeq m p c) q p c :=
  h.step 104 (by decide) c.seq.toBitVec

theorem LimitInput.afterBucket (h : LimitInput m q p c) :
    LimitInput (throughBucket m p c) q p c :=
  h.afterSeq.step 2056 (by decide) c.bucketLimit.toBitVec

theorem LimitInput.afterTable (h : LimitInput m q p c) :
    LimitInput (throughTable m p c) q p c :=
  h.afterBucket.step 2064 (by decide) c.tableLimit.toBitVec

theorem LimitInput.afterIPv4 (h : LimitInput m q p c) :
    LimitInput (throughIPv4 m p c) q p c :=
  h.afterTable.step 2072 (by decide) (clamp c.subnet4.toBitVec 32)

theorem LimitInput.afterIPv6 (h : LimitInput m q p c) :
    LimitInput (throughIPv6 m p c) q p c :=
  h.afterIPv4.step 2080 (by decide) (clamp c.subnet6.toBitVec 128)

theorem LimitInput.afterFlag (h : LimitInput m q p c) :
    LimitInput (limitStores m p c) q p c :=
  h.afterIPv6.step 2088 (by decide) (flag c.limitLan.toBitVec)

end Discv5.Init
