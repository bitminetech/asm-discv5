import ImportedProofs.Secp256k1Verify.RISCV64.Reduce
import ImportedProofs.Secp256k1Verify.RISCV64.Admission

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModPow.RISCV64 (Readable run)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem Entry.reduce_stage {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (first : Replay (images s.pc) s pre u) (off : Nat) (pc : u.pc = s.pc + BitVec.ofNat 64 off)
    (ptr : u.reg 25 = s.pc + 0x1820#64) (code : checkFragment (images s.pc) .verify off reduceOrder = true) :
    Replay (images s.pc) u (observations reduceOrder u) (run reduceOrder u) := by
  have data := data_grants (ops := reduceOrder) (s := u) (by
    rw [reduce_reads, ptr]
    intro access member
    simp only [boundReads, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨delta, atOff, rfl⟩ := member
    let read := Readable.replay h.imageRead first
    rcases atOff with eq | eq | eq | eq <;> subst delta
    · simpa [linked, BitVec.add_assoc] using read.window 0x1820 (by decide) (by change _ ≤ 0x1988; decide)
    · simpa [linked, BitVec.add_assoc] using read.window 0x1828 (by decide) (by change _ ≤ 0x1988; decide)
    · simpa [linked, BitVec.add_assoc] using read.window 0x1830 (by decide) (by change _ ≤ 0x1988; decide)
    · simpa [linked, BitVec.add_assoc] using read.window 0x1838 (by decide) (by change _ ≤ 0x1988; decide))
  exact wrapper_replay code pc (first.keeps_code h.loaded) (first.keeps_exec (h.executable .verify)) data

end Discv5.Imported.Secp256k1Verify.RISCV64
