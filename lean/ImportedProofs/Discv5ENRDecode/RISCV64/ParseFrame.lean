import ImportedProofs.Discv5ENRDecode.RISCV64.ParseNative

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Rlp.ARM64 (DecodeWrite DecodeByte applyDecodeWrites putWord storeRecord)
open Rlp.Layout (slotOffset)
open Rlp.RISCV64 (decodeBodyWrites decode_store_extent)
open Crypto.ARM64.Imported (address_reconstruct write64_cells_outside canRead_write64)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m out : RegisterMachine}
  {s t u : CPU} {linked : LinkedImage} {size : Nat} {input : ByteList}
  {ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300}
  {peers : List (Option (PeerWrite layout ram))}

theorem put_preserved (m : Memory) (base a : Addr) (off n : Nat)
    (apart : ¬DecodeByte base off 8 a) : (putWord m base off n).cells a = m.cells a := by
  apply write64_cells_outside
  by_contra! close
  exact apart ⟨_, close, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, address_reconstruct]⟩

theorem edit_preserved (m : Memory) (base a : Addr) (op : DecodeWrite)
    (apart : ¬op.touches base a) : (op.apply base m).cells a = m.cells a := by
  cases op with
  | close i n => exact put_preserved _ _ _ _ _ apart
  | publish n =>
    have lo : ¬DecodeByte base 8 8 a := by
      rintro ⟨i, bound, eq⟩
      exact apart ⟨i, by omega, eq⟩
    have hi : ¬DecodeByte base 16 8 a := by
      rintro ⟨i, bound, eq⟩
      exact apart ⟨8 + i, by omega, by rwa [show 8+(8 + i) = 16 + i by omega]⟩
    exact (put_preserved _ _ _ _ _ hi).trans (put_preserved _ _ _ _ _ lo)
  | record i row =>
    have word (d : Nat) (fit : d+8 ≤ 32) : ¬DecodeByte base (slotOffset i + d) 8 a :=
      fun hit => apart (Rlp.ARM64.DecodeByte.slice fit hit)
    simp only [DecodeWrite.apply, storeRecord, put_preserved _ _ _ _ _ (word 24 (by decide)),
      put_preserved _ _ _ _ _ (word 16 (by decide)), put_preserved _ _ _ _ _ (word 8 (by decide))]
    exact put_preserved _ _ _ _ _ (by simpa using word 0 (by decide))

theorem writes_preserved (m : Memory) (base a : Addr) (writes : List DecodeWrite)
    (apart : ∀ op ∈ writes, ¬op.touches base a) :
    (applyDecodeWrites base m writes).cells a = m.cells a := by
  induction writes generalizing m with
  | nil => rfl
  | cons op tail ih =>
    exact (ih _ (fun _ h => apart _ (List.mem_cons_of_mem _ h))).trans
      (edit_preserved _ _ _ _ (apart _ List.mem_cons_self))

theorem ParseRun.cells (run : ParseRun layout ram linked s input ok m t peers out u)
    {a : Addr} (apart : ¬(tableRegion s).Contains a) : u.mem.cells a = t.mem.cells a := by
  rw [run.edits]
  apply writes_preserved
  intro op h hit
  exact apart (Rlp.ARM64.decode_write_permitted run.entry.sized.1
    (decode_store_extent _ _ h) hit).1

theorem edits_read (m : Memory) (base a : Addr) (edits : List DecodeWrite)
    (prior : m.canRead a 1 = true) : (applyDecodeWrites base m edits).canRead a 1 = true := by
  induction edits generalizing m with
  | nil => exact prior
  | cons op tail ih =>
    apply ih (op.apply base m)
    cases op <;> simp only [DecodeWrite.apply, storeRecord, putWord]
    all_goals repeat first | exact prior | apply canRead_write64

end Discv5.ENRDecode.RISCV64
