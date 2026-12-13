import ImportedProofs.Secp256k1PublicKey.RISCV64.Rejection
import ImportedProofs.Secp256k1PointAdd.ARM64.Geometry

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Secp256k1PointDouble.RISCV64 (savedMemory savedBase)

def scalarRegion (s : CPU) : Region := ⟨s.reg 10, 32⟩
def savedRegion (s : CPU) : Region := ⟨savedBase s, 104⟩
def orderRegion (base : Addr) : Region := ⟨base + 0x2d90#64, 32⟩

structure EntryValues (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  savedValid : (savedRegion s).Valid
  scalarValid : (scalarRegion s).Valid
  orderValid : (orderRegion base).Valid
  scalarAway : (savedRegion s).Disjoint (scalarRegion s)
  orderAway : (savedRegion s).Disjoint (orderRegion base)
  orderValue : (readLimbs s.mem (orderRegion base).base).value = order

theorem saved_outside {s : CPU} (valid : (savedRegion s).Valid) (p : Addr)
    (away : ¬ (savedRegion s).Contains p) : (savedMemory s).cells p = s.mem.cells p :=
  writeWords_outside _ _ _ 13 p (caller_outside_delta _ valid p away)

private theorem scalar_agreement {m n : Arm64.Memory} (r : Region) (valid : r.Valid)
    (extent : r.bytes = 32) (kept : ∀ p, r.Contains p → m.cells p = n.cells p) :
    digestWords m r.base = digestWords n r.base := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept _ (caller_region_contains_offset _ valid _ (by rw [extent]; have := i.isLt; omega))
  simp only [digestWords, ← reverse_load_word]
  rw [word 24 (by decide), word 16 (by decide), word 8 (by decide),
    show m.read64 r.base = n.read64 r.base by simpa using word 0 (by decide)]

set_option maxRecDepth 20000 in
theorem EntryValues.dispatch {base : Addr} {s : CPU} (h : EntryValues base s) :
    Dispatched base s (dispatched s) := by
  have input : digestWords (savedMemory s) (s.reg 10) = digestWords s.mem (s.reg 10) :=
    scalar_agreement (scalarRegion s) h.scalarValid rfl
      (fun p member => saved_outside h.savedValid p (fun hit => h.scalarAway p ⟨hit, member⟩))
  let opened := execute openFrame s
  let key := runDecoded (readScalar 0) opened
  have initial := open_effect s
  have read := read_scalar 0 opened
  have table := order_address key
  have nativeAddress : (atCompare s).reg 30 = (orderRegion base).base := by
    rw [show (atCompare s).reg 30 = _ from table.2.1, show key.pc = _ from read.pc,
      show opened.pc = _ from initial.pc, h.pc]
    simp [orderRegion, BitVec.add_assoc]
  have nativeMemory : (atCompare s).mem = savedMemory s :=
    table.2.2.1.trans (read.memory.trans initial.memory)
  have limbs := Discv5.Imported.Secp256k1PointAdd.ARM64.read_limbs_eq
    (m := savedMemory s) (n := s.mem) (orderRegion base) h.orderValid 0 (by change 32 ≤ 32; decide)
    (fun p member => saved_outside h.savedValid p (fun hit => h.orderAway p ⟨hit, member⟩))
  have memory : readLimbs (savedMemory s) (orderRegion base).base = readLimbs s.mem (orderRegion base).base := by
    simpa [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, Crypto.P256.ModAdd.ARM64.wordAt] using limbs
  apply dispatch_effect h.pc _ input
  unfold orderWordsAt
  rw [nativeAddress, nativeMemory]
  change (readLimbs (savedMemory s) (orderRegion base).base).value = order
  rw [memory]
  exact h.orderValue

end Discv5.Imported.Secp256k1PublicKey.RISCV64
