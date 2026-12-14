import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86SequenceTest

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

open Rlp.Reference (Record recordAt)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {rows : Array Record}

theorem AtRoot.empty_test (r : AtRoot s t rows) : AtRoot s (emptyTest t) rows :=
  ⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩

theorem AtRoot.byte_test (r : AtRoot s t rows) : AtRoot s (byteTest t) rows :=
  ⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩

def leadingEvents (base ptr size : Val) :=
  let first := blockEvents base .at237 {}
  if size = 0 then first else first ++ blockEvents base .at242 {rdi := ptr}

theorem leading_check (r : AtRoot s t rows) (pc : t.rip = base + 237#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (read : t.regs.get .rsi ≠ 0 → DataPermitted a ⟨false, t.regs.get .rdi, 1⟩) :
    ∃ trace u, Limited 24 (family base layout) a t trace u ∧
      trace = leadingEvents base (t.regs.get .rdi) (t.regs.get .rsi) ∧ AtRoot s u rows ∧
      u.regs = t.regs ∧ u.mem = t.mem ∧
      u.rip = if t.regs.get .rsi = 0 ∨ t.mem.read (t.regs.get .rdi) ≠ 0
        then base + 251#64 else base + 1158#64 := by
  have target : canonical (base + 251#64) = true := (code.code 251 (by rw [size_eq]; decide)).1
  have test := run_emptyTest a t r.regs.live (by rw [pc, BitVec.add_assoc]; exact target)
  have first := Run.replay (b := .at237) test pc image code
  have firstEq : parentTrace Block.at237.ops t = blockEvents base .at237 {} := trace237 r.regs.live rfl pc
  by_cases empty : t.regs.get .rsi = 0
  · refine ⟨_, _, ⟨first, by count_steps⟩,
      by simp only [leadingEvents, if_pos empty, firstEq], r.empty_test, rfl, rfl, ?_⟩
    simp only [emptyTest, if_pos empty, if_pos (Or.inl empty), pc, BitVec.add_assoc]
    rfl
  have next : (emptyTest t).rip = base + 242#64 := by
    simp only [emptyTest, if_neg empty, pc, BitVec.add_assoc]; rfl
  have bad : canonical (base + 1158#64) = true := (code.code 1158 (by rw [size_eq]; decide)).1
  have check := run_byteTest a (emptyTest t) test.live (read empty)
    (by rw [next, BitVec.add_assoc]; exact bad)
  have second := first.append (Run.replay (b := .at242) check next
    (first.keeps_code ⟨code.code, code.separate⟩ image) code)
  have lastEq : parentTrace Block.at242.ops (emptyTest t) = blockEvents base .at242 {rdi := t.regs.get .rdi} :=
    trace242 r.regs.live rfl next rfl
  refine ⟨_, _, ⟨second, by count_steps⟩,
    by simp only [leadingEvents, if_neg empty, firstEq, lastEq], r.empty_test.byte_test, rfl, rfl, ?_⟩
  simp only [byteTest, next, empty, false_or, ne_eq, ite_not, BitVec.add_assoc]
  rfl

def leadingValid (wire : ByteArray) (row : Record) :=
  row.length = 0 ∨ wire.data[row.offset]! ≠ 0

theorem leading_iff {wire : ByteArray} {row : Record} (fit : row.offset + row.length ≤ wire.size)
    (bound : wire.size ≤ 300) (count : t.regs.get .rsi = BitVec.ofNat 64 row.length)
    (payload : ∀ h : row.offset < wire.size,
      t.mem.read (t.regs.get .rdi) = wire[row.offset].toBitVec) :
    (t.regs.get .rsi = 0 ∨ t.mem.read (t.regs.get .rdi) ≠ 0) ↔ leadingValid wire row := by
  have empty : t.regs.get .rsi = 0 ↔ row.length = 0 := by
    rw [count, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [leadingValid, empty]
  by_cases zero : row.length = 0
  · simp [zero]
  · have inside : row.offset < wire.size := by omega
    have data : row.offset < wire.data.size := inside
    rw [payload inside, getElem!_pos wire.data row.offset data]
    have same : wire[row.offset].toBitVec = 0 ↔ wire.data[row.offset] = 0 := by
      change wire.data[row.offset].toBitVec = 0 ↔ _
      exact UInt8.toBitVec_inj
    exact or_congr Iff.rfl (not_congr same)

end Discv5.ENRDecode.X86_64
