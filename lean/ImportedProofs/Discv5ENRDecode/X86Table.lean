import ImportedProofs.Discv5ENRDecode.X86ParseReturn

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

open Rlp.Reference (Record recordAt WellFormed)
open Rlp.Layout (ItemsAt ByteListAt)
open Rlp.X86_64 (read_word_at)

def rowPtr (s : Cpu) (i : Nat) : Val := itemsPtr s + BitVec.ofNat 64 (24 + 32 * i)

structure RowAt (m : Mem) (ptr : Val) (r : Record) : Prop where
  kind : m.readSize .q ptr = if r.kind = .bytes then 1#64 else 2#64
  offset : m.readSize .q (ptr + 8#64) = BitVec.ofNat 64 r.offset
  length : m.readSize .q (ptr + 16#64) = BitVec.ofNat 64 r.length
  items : m.readSize .q (ptr + 24#64) = BitVec.ofNat 64 r.items

structure Table (s : Cpu) (m : Mem) (rows : Array Record) : Prop where
  start : m.readSize .q (itemsPtr s + 8#64) = 24#64
  count : m.readSize .q (itemsPtr s + 16#64) = BitVec.ofNat 64 rows.size
  bound : rows.size ≤ 300
  row : ∀ i, i < rows.size → RowAt m (rowPtr s i) (recordAt rows i)

theorem table_of_items {s : Cpu} {m : Mem} {rows : Array Record}
    (result : ItemsAt m.read (tableRegion s) 24 rows) : Table s m rows := by
  obtain ⟨⟨_, _, _, fit, start, count⟩, record⟩ := result
  change 24 + 32 * rows.size ≤ 9624 at fit
  refine ⟨read_word_at start, read_word_at count, by omega, ?_⟩
  intro i inside
  obtain ⟨kind, off, size, span⟩ := record ⟨i, inside⟩
  have eq : recordAt rows i = rows[i] := by simp [recordAt, inside]
  rw [eq]
  constructor
  · have val := read_word_at kind
    change m.readSize .q (rowPtr s i) = BitVec.ofNat 64 (if rows[i].kind = .bytes then 1 else 2) at val
    rw [val]
    split <;> rfl
  · rw [rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read_word_at off
  · rw [rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read_word_at size
  · rw [rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read_word_at span

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

theorem Parsed.table (p : Parsed base layout a s t u extent off wire len trace)
    {rows : Array Record} (ok : Discv5.RLPDecode.reference .enr wire = .ok rows) :
    Table s u.mem rows := table_of_items (p.success ok).2.1

theorem Parsed.offset (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire) :
    u.regs.get .r13 = s.regs.get .rdi + BitVec.ofNat 64 off := by
  have offset := read_word_at h.input.1.2.2.2.2.1
  have bound := h.input.1.2.2.2.1
  have lower := h.input.1.2.1
  change 24 ≤ off at lower
  change off + 1 * wire.size ≤ extent at bound
  rw [p.payload run, encodedOffset, run.length_registers.input]
  have same : (lengthState t).mem = t.mem := by unfold lengthState; split <;> rfl
  rw [same]
  have bytes : t.mem.readSize .q (s.regs.get .rdi + 8#64) =
      s.mem.readSize .q (s.regs.get .rdi + 8#64) := by
    apply Mem.readN_congr
    intro i inside
    change i < 8 at inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨out, link, saved, _⟩ := h.inputApart (8 + i) (by omega)
    exact run.initial h.toClearRights _ out link saved
  rw [bytes]
  exact congrArg (s.regs.get .rdi + ·) offset

end Discv5.ENRDecode.X86_64
