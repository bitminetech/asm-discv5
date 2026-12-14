import ImportedProofs.Discv5ENRDecode.X86LoadResult

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

def Unchanged (before after : Mem) (start : Val) (size : Nat) :=
  ∀ i < size, after.read (start + BitVec.ofNat 64 i) = before.read (start + BitVec.ofNat 64 i)

variable {s t u : Cpu} {m m' m'' : Mem} {rows : Array Record} {start : Val} {size : Nat}

theorem Unchanged.trans (h : Unchanged m m' start size) (k : Unchanged m' m'' start size) :
    Unchanged m m'' start size :=
  fun i hi => (k i hi).trans (h i hi)

theorem Unchanged.word (h : Unchanged m m' start size) {j : Nat} (bound : j + 8 ≤ size) :
    m'.readSize .q (start + BitVec.ofNat 64 j) = m.readSize .q (start + BitVec.ofNat 64 j) := by
  apply Mem.readN_congr
  intro i inside
  change i < 8 at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Unchanged.saved (h : Unchanged t.mem u.mem (savedBase s) 56) (f : Frame s t)
    (live : u.ms = none) (stack : u.regs.get .rsp = s.regs.get .rsp - 104#64) :
    Frame s u := by
  refine ⟨live, stack, ?_, ?_⟩
  · have link := h.word (j := 48) (by decide)
    rw [show savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp by
      rw [savedBase]; exact BitVec.sub_add_cancel _ _] at link
    exact link.trans f.link
  · intro i
    have fit : ∀ k : Fin 6, savedOffset k + 8 ≤ 56 := by decide +kernel
    exact (h.word (fit i)).trans (f.saved i)

theorem Unchanged.table (h : Unchanged m m' (itemsPtr s) 9624)
    (r : Table s m rows) : Table s m' rows := by
  refine ⟨(h.word (j := 8) (by decide)).trans r.start, (h.word (j := 16) (by decide)).trans r.count,
    r.bound, ?_⟩
  intro i inside
  have bound := r.bound
  have row := r.row i inside
  have word (j : Nat) (hj : j ≤ 24) :
      m'.readSize .q (rowPtr s i + BitVec.ofNat 64 j) = m.readSize .q (rowPtr s i + BitVec.ofNat 64 j) := by
    rw [rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.word (by omega)
  have start := word 0 (by decide)
  simp at start
  exact ⟨start.trans row.kind, (word 8 (by decide)).trans row.offset,
    (word 16 (by decide)).trans row.length, (word 24 (by decide)).trans row.items⟩

theorem Unchanged.payload {wire : ByteArray} {a : Authority}
    (h : Unchanged m m' start wire.size) (p : Payload a m start wire) : Payload a m' start wire :=
  ⟨fun i hi => (h i hi).trans (p.bytes i hi), p.read⟩

structure KeepsFrame (s : Cpu) (before after : Mem) : Prop where
  locals : Unchanged before after (localBase s) 56
  saved : Unchanged before after (savedBase s) 56
  items : Unchanged before after (itemsPtr s) 9624

theorem KeepsFrame.root (h : KeepsFrame s t.mem u.mem) (r : AtRoot s t rows)
    (regs : ParseRegisters s u) (root : u.regs.get .r14 = t.regs.get .r14) : AtRoot s u rows := by
  have word := h.locals.word (j := 0) (by decide)
  simp only [BitVec.add_zero] at word
  exact ⟨regs, h.saved.saved r.frame regs.live regs.stack, h.items.table r.table,
    root.trans r.root, word.trans r.count⟩

end Discv5.ENRDecode.X86_64
