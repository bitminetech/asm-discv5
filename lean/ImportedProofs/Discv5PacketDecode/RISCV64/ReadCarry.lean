import ImportedProofs.Discv5PacketDecode.RISCV64.LocalFrame
import ImportedProofs.Discv5PacketDecode.RISCV64.CtrReady

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

def ReadCarry (before after : Memory) : Prop :=
  ∀ p count, before.canRead p count = true → after.canRead p count = true

theorem ReadCarry.trans {a b c : Memory} (ab : ReadCarry a b) (bc : ReadCarry b c) : ReadCarry a c :=
  fun p count permission => bc p count (ab p count permission)

private theorem read_step (op : Op) (width : Nat) (s : CPU) :
    ReadCarry s.mem ((⟨op, width⟩ : Instruction).step s).mem := by
  intro p n grant
  cases op <;> try exact grant
  case branch =>
    simp only [Instruction.step]
    split <;> exact grant
  case store w src r off =>
    change (w.store s.mem (s.reg r + off) (s.reg src)).canRead p n = true
    cases w
    · exact Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ grant
    · exact Crypto.ARM64.Imported.canRead_write32 _ _ _ _ _ grant
    · exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ grant

theorem LogicalLocalPath.read_carry {linked : LinkedImage} {base : Addr} {before after : CPU}
    {block : List Site} (path : LogicalLocalPath linked base before block after) :
    ReadCarry before.mem after.mem := by
  induction path with
  | nil => exact fun _ _ h => h
  | @cons s out site tail op onSite rest ih =>
    exact (read_step op site.encoding.width s).trans ih

theorem raw_perm_read_carry {before after : Memory} (raw : ∀ p, after.rawPerm p = before.rawPerm p)
    (permission : ∀ p, after.perm p = before.perm p) : ReadCarry before after := by
  have lazy_raw (m : Memory) (p : Addr) :
      m.isLazyFree p = ((m.rawPerm p).map Arm64.Perm.lazyFree).getD false := by
    cases h : m.cells p with
    | none => simp [Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, h]
    | some pair =>
      rcases pair with ⟨pair, byte⟩
      cases pair <;> simp [Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, h]
  have eager (p : Addr) : after.isLazyFree p = before.isLazyFree p := by
    rw [lazy_raw, lazy_raw, raw]
  have read (p : Addr) (n : Nat) : after.canRead p n = before.canRead p n := by
    have cells : after.allPerm (·.r) p n = before.allPerm (·.r) p n ∧
        after.allNoLazyFree p n = before.allNoLazyFree p n := by
      induction n generalizing p with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        obtain ⟨readable, ready⟩ := ih (p + 1#64)
        simp [Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, permission, eager, readable, ready]
    simp [Arm64.Memory.canRead, cells.1, cells.2]
  exact fun p n allowed => (read p n).trans allowed

theorem ctr_readable_of_entry {linked : LinkedImage} {initial s : CPU}
    {packet : Crypto.Reference.ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    (entry : Entry linked initial packet node)
    (readable : ReadCarry initial.mem s.mem)
    (permission : Discv5.Reseed.RISCV64.SamePermission initial s) : CtrReadable linked initial s where
  stack := fun p inside => readable p 1 (entry.stackAccess.bytes p inside)
  stackWrite := by
    intro p inside
    have grant := entry.stackAccess.writes p inside
    simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, permission p] using grant
  key := fun p inside => readable p 1 (entry.nodeIdAccess.bytes p inside)
  header := fun p inside => readable p 1 (entry.headerAccess.bytes p inside)
  constants := fun p inside => readable p 1 (entry.constAccess.bytes p inside)

end Discv5.PacketDecode.RISCV64
