import ImportedProofs.Discv5PacketEncode.RISCV64Fields
import ImportedProofs.Discv5PacketEncode.RISCV64PayloadRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}


variable {l : Layout} {i : Input}

theorem Filling.stack {t : Machine} (h : Filling s t) :
    t.regs.get? .x2 = s.regs.get? .x2 := by
  induction h with
  | start => rfl
  | dst _ _ _ ih | src _ _ _ ih | count _ _ _ ih =>
    unfold advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),ih]

theorem field_copy (proof : Equal Copy.RISCV64.requirements) (f : Field)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (start : s.regs.get? .PC = some (sitePC linked base (fieldSite f)))
    (head : s.regs.get? .x9 = some l.head) (out : s.regs.get? .x21 = some l.packet.base)
    (before : previous l s f) (v : l.Valid i) (loan : f.Loan l)
    (source : InputBytes (ramView p s) l i) (use : f.active l i)
    (rights : CopyRights linked p base (setupField l base s f) (nativeRegion l.inputArea) (nativeRegion (f.owner l)) (fieldTransfer f)) :
    let q := setupField l base s f
    let u := copyStart linked base (fieldTransfer f) q
    BodyReplay linked base stop s (fieldSetupTrace linked l base s f ++ [(q,siteAt linked (fieldTransfer f).site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base (fieldTransfer f).resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (f.dst l + f.count) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Bytes (ramView p t) (f.dst l) (f.bytes i) := by
  let q := setupField l base s f
  obtain ⟨path,pc,d,r,n,fill⟩ := field_path f region start head out before
  have dest : (fieldTransfer f).offset linked = -3216 := by cases f <;> rfl
  have mem : q.mem = s.mem := fill.same
  have stack := fill.stack
  have same : ramView p q = ramView p s := by unfold ramView view;rw [mem]
  have held := rights
  have payload : Payload (ramView p q) (nativeRegion l.inputArea) (nativeRegion (f.owner l)) (f.dst l) (f.src l) f.count (f.bytes i) := by
    rw [same]
    exact Payload.field v loan source use
  obtain ⟨jump,t,trace,effect,resume,loaded,endPtr,sp,bytes⟩ :=
    payload_run proof (region _ fill) pc dest held d r n payload
  exact ⟨path.append jump,t,trace,effect,resume,loaded,endPtr,sp.trans stack,bytes⟩

end Discv5.PacketEncode.RISCV64
