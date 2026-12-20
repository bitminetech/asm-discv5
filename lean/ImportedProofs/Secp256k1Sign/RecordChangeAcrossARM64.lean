import ImportedProofs.Secp256k1Sign.RecordChangeResidentARM64
import ImportedProofs.Secp256k1Sign.RecordChangeSaveARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild.Change
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded


variable {live : Discv5.Baseline.Address → Prop}

open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_perm writeWords_outside)

private theorem reads_through_write {m : Memory} (addr : Address) (len : Nat) (xs : List (BitVec 8))
    (p : Address) (read : m.canRead addr len = true) :
    (m.writeBytes p xs).canRead addr len = true := by
  induction xs generalizing m p with
  | nil => exact read
  | cons _ _ ih => exact ih _ (canRead_write8 _ _ _ _ _ read)

theorem copy_reads {s t : State} {tr} (a : Entry s) (h : Completed s t tr) :
    ∀ q k, s.mem.canRead q k = true → t.mem.canRead q k = true := by
  obtain ⟨v,path,pc,regs,mem,_⟩ := wholeCall a.cursor rfl
  have witness : Completed s v _ := ⟨path,pc,(kept_status regs).trans a.cursor.live.running⟩
  obtain ⟨u,events,_,_,_,_,unique,_⟩ := _root_.ARM64.discv5_copy.equal.termination s a
  rw [(unique t tr h).1,← (unique v _ witness).1,mem]
  exact fun _ _ read => reads_through_write _ _ _ _ read

theorem Saved.resident {s t : State} {tr} (g : SaveGrant s) (h : Saved s t tr)
    (code : ∀ q, (s.mem.perm q).x = true → live q)
    (outside : ∀ q, live q → 96 ≤ (q - (s.sp - 96)).toNat)
    (apart : ∀ q, live q → ∀ j < 1544, q ≠ tmpPtr s + BitVec.ofNat 64 j) :
    Resident live s.mem t.mem := by
  have call := at_save g
  have entry := call.entry g
  have perm := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ entry h.1.1).2.2
  have read := copy_reads entry h.1.1
  have transfer := h.1.2.2
  rw [call.dst,call.memory] at transfer
  rw [call.memory] at perm read
  refine ⟨fun q => (perm q).trans (writeWords_perm _ _ _ 12 _),
    fun q k r => read q k (writeWords_canRead _ _ _ 12 _ _ r),code,?_⟩
  intro q hq
  exact (transfer.frame _ (apart q hq)).trans
    (read8_of_cell _ (writeWords_outside _ _ _ 12 _ (outside q hq)))

end Discv5.RecordChange.ARM64
