import ImportedProofs.Discv5ENRDecode.X86SequenceValue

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
open Discv5.Bucket.X86_64 (writeN_outside)

def dataBase (s : Cpu) (off : Nat) := s.regs.get .rdi + BitVec.ofNat 64 off

structure WireRights (s : Cpu) (a : Authority) (base : Val) (layout : LinkLayout)
    (off : Nat) (wire : ByteArray) : Prop where
  protectedPayload : ∀ i < wire.size, OutsideParse base layout s (dataBase s off + BitVec.ofNat 64 i)
  readable : ∀ i < wire.size, DataPermitted a ⟨false, dataBase s off + BitVec.ofNat 64 i, 1⟩
  outsideLocal : ∀ i < wire.size, ∀ j < 56,
    dataBase s off + BitVec.ofNat 64 i ≠ localBase s + BitVec.ofNat 64 j

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

theorem Parsed.wire_payload (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (w : WireRights s a base layout off wire) : Payload a u.mem (dataBase s off) wire := by
  refine ⟨?_, w.readable⟩
  intro i inside
  rw [p.keeps run h _ (w.protectedPayload i inside), dataBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit := h.input.1.2.2.2.1
  change off + 1 * wire.size ≤ extent at fit
  obtain ⟨out, link, save, _⟩ := h.inputApart (off + i) (by omega)
  exact (run.initial h.toClearRights _ out link save).trans (h.input.2 ⟨i, inside⟩)

theorem WireRights.store (w : WireRights s a base layout off wire) {m : Mem}
    (payload : Payload a m (dataBase s off) wire) {slot : Nat}
    (fit : slot + 8 ≤ 56) (v : Val) :
    Payload a (localWrite s m slot v) (dataBase s off) wire := by
  refine ⟨?_, payload.read⟩
  intro i hi
  rw [← payload.bytes i hi]
  apply writeN_outside
  intro j hj
  change j < 8 at hj
  rw [BitVec.add_assoc (localBase s), ← BitVec.ofNat_add]
  exact w.outsideLocal i hi _ (by omega)

def prefixMemory (s : Cpu) (m : Mem) (rows : Array Record) :=
  localWrite s (localWrite s m 0 (BitVec.ofNat 64 rows.size)) 40 (rowPtr s 1)

theorem WireRights.prefix_payload (w : WireRights s a base layout off wire) {m : Mem}
    (payload : Payload a m (dataBase s off) wire) (rows : Array Record) :
    Payload a (prefixMemory s m rows) (dataBase s off) wire :=
  w.store (w.store payload (slot := 0) (by decide) _) (slot := 40) (by decide) _

end Discv5.ENRDecode.X86_64
