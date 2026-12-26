import ImportedProofs.Secp256k1PublicKey.ARM64.Dispatch

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read
  caller_region_write codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Secp256k1PointAdd.ARM64 (Readable Writable read_block read_limbs_eq)

abbrev Addr := BitVec 64

def spills (s : State) : Region := stackRegion s.sp 96
def privateKey (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def orderTable (base : Addr) : Region := ⟨base + BitVec.ofNat 64 orderOffset, 32⟩
def text (prog : Arm64.Program) : Region := ⟨prog.base, prog.code.length⟩

structure EntryMemory (base : Addr) (s : State) : Prop where
  aligned : s.sp.toNat % 16 = 0
  available : 384 ≤ s.sp.toNat
  writable : Writable (spills s) s.mem
  readable : Readable (spills s) s.mem
  inputValid : (privateKey s).Valid
  inputRead : Readable (privateKey s) s.mem
  inputAway : (spills s).Disjoint (privateKey s)
  tableValid : (orderTable base).Valid
  tableRead : Readable (orderTable base) s.mem
  tableAway : (spills s).Disjoint (orderTable base)
  tableValue : readLimbs s.mem (orderTable base).base = orderLimbs
  textAway : (spills s).Disjoint (text (program base))

theorem spill_cells {s : State} (available : (spills s).Valid) {p : Addr}
    (away : ¬ (spills s).Contains p) : (frameMem s 96).cells p = s.mem.cells p := by
  apply writeWords_outside
  exact caller_outside_delta _ available p away

private theorem spill_reads {s : State} (r : Region) (read : Readable r s.mem) :
    Readable r (frameMem s 96) := by
  intro p within
  exact writeWords_canRead _ _ _ 12 _ _ (read p within)

private theorem digest_kept {m n : Memory} (r : Region) (valid : r.Valid)
    (span : r.bytes = 32) (cells : ∀ p, r.Contains p → m.cells p = n.cells p) :
    digestWords m r.base = digestWords n r.base := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (caller_region_contains_offset _ valid _ (by have := i.isLt; omega))
  simp only [digestWords, ← reverse_load_word]
  rw [word 24 (by decide), word 16 (by decide), word 8 (by decide),
    show m.read64 r.base = n.read64 r.base by simpa using word 0 (by decide)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem EntryMemory.dispatch {base : Addr} {s : State} (h : EntryMemory base s)
    (loaded : (program base).CodeLoaded s.mem) : DispatchMemory base s := by
  have valid : (spills s).Valid := stackRegion_valid _ _ (by have := h.available; omega)
  have pp := codeLoaded_iff.mp loaded
  have tv : (text (program base)).Valid := pp.2.1
  have kept (r : Region) (apart : (spills s).Disjoint r) :
      ∀ p, r.Contains p → (frameMem s 96).cells p = s.mem.cells p :=
    fun p hmem => spill_cells valid (fun hs => apart p ⟨hs, hmem⟩)
  refine ⟨beq_iff_eq.mpr (mask_aligned _ h.aligned), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mask_aligned _ (stackRegion_aligned _ 96 h.aligned (by decide) (by have := h.available; omega))
  · exact mask_aligned _ (stackRegion_aligned _ 384 h.aligned (by decide) h.available)
  · intro i
    exact caller_region_write _ _ valid h.writable (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    exact caller_region_read _ _ valid (spill_reads _ h.readable) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · simpa [privateKey] using read_block h.inputValid (spill_reads _ h.inputRead) 0 (by change 32 ≤ 32; exact Nat.le_refl _)
  · simpa [orderTable] using read_block h.tableValid (spill_reads _ h.tableRead) 0 (by change 32 ≤ 32; exact Nat.le_refl _)
  · have same := read_limbs_eq (orderTable base) h.tableValid 0 (by change 32 ≤ 32; exact Nat.le_refl _)
      (kept _ h.tableAway)
    simp only [BitVec.add_zero] at same
    exact same.trans h.tableValue
  · exact digest_kept (privateKey s) h.inputValid rfl (kept _ h.inputAway)
  · apply codeLoaded_iff.mpr
    refine ⟨pp.1, pp.2.1, ?_⟩
    intro i hi
    have cell := kept _ h.textAway _ (caller_region_contains_offset _ tv i hi)
    change (frameMem s 96).cells ((program base).base + BitVec.ofNat 64 i) =
      s.mem.cells ((program base).base + BitVec.ofNat 64 i) at cell
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using pp.2.2 i hi

end Discv5.Imported.Secp256k1PublicKey.ARM64
