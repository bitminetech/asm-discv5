import Proofs.Discv5DeriveKeysX86_64Resume

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Crypto.ARM64.Imported (write64_cells_outside)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

theorem Edge.pushed (edge : Edge) (layout : LinkLayout) (base : Val) (t : Cpu)
    {lo hi : Nat} (fit : hi ≤ 816) :
    Retains (byteView t.mem) (byteView (edge.enter layout base t).mem) (work t) lo hi := by
  apply Retains.ofOutside (by omega)
  intro p _ high
  simp only [Edge.enter, byteView_write64]
  rw [write64_cells_outside]
  unfold work at high
  bv_omega

theorem Edge.link (edge : Edge) (layout : LinkLayout) (base : Val) (t : Cpu) :
    returnPC (edge.enter layout base t) = base + BitVec.ofNat 64 (edge.offset + 5) := by
  change (t.mem.writeSize .q (t.regs.get .rsp - 8#64) _).readSize .q (t.regs.get .rsp - 8#64) = _
  exact read64_write64 _ _ _

theorem Edge.saved (edge : Edge) (layout : LinkLayout) (s t : Cpu)
    (frame : t.regs.get .rsp = frameSP s) (spills : Saved s t.mem) :
    Saved s (edge.enter layout s.rip t).mem := by
  apply spills.keep
  rw [← frame]
  exact edge.pushed layout _ _ (by decide)

end Discv5.DeriveKeys.X86_64
