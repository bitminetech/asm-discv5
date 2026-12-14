import ImportedProofs.Discv5PacketDecode.RISCV64.VirtualLocal
import ImportedProofs.Discv5PacketDecode.RISCV64.Linear

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

def excludesWrite (p : Addr) : Access → Prop
  | .write address width => ∀ i < width.bytes, address + BitVec.ofNat 64 i ≠ p
  | _ => True

private theorem step_preserves_cell (op : Op) (width : Nat) (s : CPU) (p : Addr)
    (untouched : ∀ a ∈ op.accesses s, excludesWrite p a) :
    ((⟨op,width⟩ : Instruction).step s).mem.cells p = s.mem.cells p := by
  cases op <;> try rfl
  case branch =>
    simp only [Instruction.step]
    split <;> rfl
  case store w src r off =>
    have noWrite := untouched (.write (s.reg r + off) w) (by simp [Op.accesses])
    apply Discv5.Reseed.RISCV64.store_outside
    by_contra! inside
    exact noWrite (p - (s.reg r + off)).toNat inside (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel])

theorem LogicalLocalPath.preserves_cell {linked : LinkedImage} {base : Addr} {before after : CPU}
    {block : List Site} (path : LogicalLocalPath linked base before block after)
    (p : Addr) (untouched : ∀ a ∈ wrapperObservations before block, excludesWrite p a) :
    after.mem.cells p = before.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons s out site tail op onSite rest ih =>
    have obs : wrapperObservations s (site :: tail) =
        Discv5.Reseed.RISCV64.fetchGranules s.pc site.encoding.width ++ op.accesses s ++
          wrapperObservations ((⟨op, site.encoding.width⟩ : Instruction).step s) tail := by
      simp [wrapperObservations, onSite.projection]
    rw [obs] at untouched
    have here : ∀ a ∈ op.accesses s, excludesWrite p a := fun a h =>
      untouched a (List.mem_append_left _ (List.mem_append_right _ h))
    have later : ∀ a ∈ wrapperObservations ((⟨op, site.encoding.width⟩ : Instruction).step s) tail,
        excludesWrite p a := fun a h => untouched a (List.mem_append_right _ h)
    exact (ih later).trans (step_preserves_cell op _ s p here)

theorem LogicalLocalPath.preserves_cell_of_data {linked : LinkedImage} {base : Addr} {before after : CPU}
    {block : List Site} (path : LogicalLocalPath linked base before block after) (p : Addr)
    (untouched : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace (block.filterMap projectedInstruction) before,
      excludesWrite p a) :
    after.mem.cells p = before.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons s out site tail op onSite rest ih =>
    have projected : projectedInstruction site = some ⟨op, site.encoding.width⟩ := by
      simp [projectedInstruction, onSite.projection]
    rw [List.filterMap_cons, projected] at untouched
    simp only [Discv5.Reseed.RISCV64.dataTrace] at untouched
    exact (ih (fun a h => untouched a (List.mem_append_right _ h))).trans
      (step_preserves_cell op _ s p (fun a h => untouched a (List.mem_append_left _ h)))

end Discv5.PacketDecode.RISCV64
