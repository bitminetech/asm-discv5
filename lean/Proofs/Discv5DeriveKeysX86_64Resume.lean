import Proofs.Discv5DeriveKeysX86_64Admission

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.ARM64.Imported (write64_cells_outside)

variable {layout : LinkLayout} {s u t : Cpu} {auth : Crypto.Baseline.Authority} {events : List Crypto.X86_64.Event}

structure Resumed (s t : Cpu) : Prop extends AfterECDH s t where
  header : Header (byteView t.mem) (workspace s) 64 33
  spills : Saved s t.mem

theorem Entered.afterPush (e : Entered s u) (layout : LinkLayout) {lo hi : Nat}
    (fit : hi ≤ 816) :
    Retains (byteView u.mem) (byteView (ecdhEntry layout s u).mem) (frameSP s) lo hi := by
  apply Retains.ofOutside (by omega)
  intro p _ high
  change (byteView (u.mem.writeSize .q (u.regs.get .rsp - 8#64) (s.rip + 0x4a#64))).cells p = _
  rw [byteView_write64, e.stack, write64_cells_outside]
  bv_omega

theorem Entered.resume (e : Entered s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.X86_64.Call (ecdhEntry layout s u) t auth events (inputs s)) :
    Resumed s t := by
  obtain ⟨afterChild, kept, restore⟩ := (e.dispatch h layout).returned h call
  have point : Header (byteView u.mem) (work u) 64 33 := e.metadata.initialized
  have origin : work u = workspace s := by simp only [work, workspace, e.stack]
  rw [origin] at point
  have saved : Saved s u.mem := by rw [e.memory]; exact entered_saved s
  refine ⟨afterChild, point.keep ?_, saved.keep ((e.afterPush layout (by decide)).trans restore)⟩
  intro i
  exact ((e.afterPush layout (by decide)).trans kept) i.val (by omega) (by omega)

end Discv5.DeriveKeys.X86_64
