import ImportedProofs.Discv5ChallengeNew.RISCV64.SlotWrite

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Reseed.RISCV64 (read64_of_bytes)
variable {t u v : CPU} {limit offset width : Nat}

/-- Previously filled fields and the trailing byte of caller storage survive. -/
structure Retains (s t u : CPU) (limit : Nat) : Prop where
  bytes : ∀ i < limit, u.mem.read8 (cell s i) = t.mem.read8 (cell s i)
  padding : u.mem.read8 (cell s 135) = t.mem.read8 (cell s 135)

theorem Retains.trans {more : Nat} (a : Retains s t u limit) (b : Retains s u v more)
    (enough : limit ≤ more) : Retains s t v limit :=
  ⟨fun i hi => (b.bytes i (Nat.lt_of_lt_of_le hi enough)).trans (a.bytes _ hi),
    b.padding.trans a.padding⟩

theorem Retains.of_mem (limit : Nat) (same : u.mem = t.mem) : Retains s t u limit :=
  ⟨fun _ _ => by rw [same], by rw [same]⟩

theorem SlotWrite.retain (write : SlotWrite s t u offset width)
    (entry : Entry layout ordinary p linked s initial) : Retains s t u offset := by
  have bound := write.bound
  exact ⟨fun i h => write.unchanged entry i (by omega) (.inl h),
    write.unchanged entry 135 (by decide) (.inr bound)⟩

theorem FieldResult.retains {field : Field} (result : FieldResult linked s t u field)
    (entry : Entry layout ordinary p linked s initial) : Retains s t u field.offset :=
  SlotWrite.retain (width := field.width) ⟨Nat.le_trans field.bounds (by decide), result.kept⟩ entry

theorem DrawRun.retains {plan : Timeline layout ordinary} {start copy draw out code events}
    (result : DrawRun plan start copy linked s initial m t draw out code events u) :
    Retains s t (Discv5.MessageDecrypt.RISCV64.restoreRights t u) draw.offset := by
  have fit := draw.fit
  exact ⟨fun i hi => result.retain i (by omega) (.inl hi),
    result.retain 135 (by decide) (.inr (by omega))⟩

theorem Retains.word (keep : Retains s t u limit) {i : Nat} (fit : i + 8 ≤ limit) :
    u.mem.read64 (cell s i) = t.mem.read64 (cell s i) := by
  apply read64_of_bytes
  intro j
  rw [cell_at]
  exact keep.bytes _ (by omega)

theorem Retains.sectionBytes (keep : Retains s t u limit) {i : Nat} {bytes : List Byte}
    (fit : i + bytes.length ≤ limit) (before : BytesAt t.mem (cell s i) bytes) :
    BytesAt u.mem (cell s i) bytes := by
  apply before.retain
  intro j hj
  rw [cell_at]
  exact keep.bytes _ (by omega)

theorem IdentityFields.lift (fields : IdentityFields s t) (keep : Retains s t u limit)
    (fit : 64 ≤ limit) : IdentityFields s u := by
  refine ⟨fun i => (keep.bytes i.val (by omega)).trans (fields.sender i),
    fun i => (keep.bytes (32 + i.val) (by omega)).trans (fields.endpoint i),
    keep.padding.trans fields.padding⟩

structure Stamped (s t : CPU) : Prop extends IdentityFields s t where
  time : t.mem.read64 (cell s 64) = (cpuInput s).clock + 1#64

theorem Stamped.lift (data : Stamped s t) (keep : Retains s t u limit) (fit : 72 ≤ limit) :
    Stamped s u :=
  ⟨data.toIdentityFields.lift keep (by omega), (keep.word (i := 64) fit).trans data.time⟩

structure WithIV (s t : CPU) : Prop extends Stamped s t where
  iv : BytesAt t.mem (cell s 72) (drawBytes (cpuInput s).randomKey (cpuInput s).randomCounter)

theorem WithIV.lift (data : WithIV s t) (keep : Retains s t u limit) (fit : 88 ≤ limit) :
    WithIV s u :=
  ⟨data.toStamped.lift keep (by omega), keep.sectionBytes (by simpa [drawBytes] using fit) data.iv⟩

end Discv5.ChallengeNew.RISCV64
