import Proofs.Discv5DeriveKeysARM64Admission

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {layout : LinkLayout} {s u t : State} {events : List Crypto.ARM64.Imported.InstructionObservation}

structure Resumed (s t : State) : Prop extends AfterECDH s t where
  header : Header t.mem (workspace s) 64 33
  spills : Saved s t.mem

theorem Entered.resume (e : Entered s u) (h : Layout s)
    (call : Discv5.Imported.Secp256k1ECDH.ARM64.Call (ecdhEntry layout s u) t events (inputs s)) :
    Resumed s t := by
  obtain ⟨afterChild, kept, restore⟩ := (e.dispatch h layout).returned h call
  have point : Header u.mem (work u) 64 33 := e.metadata.initialized
  have origin : work u = workspace s := by simp only [work, workspace, e.stack]
  rw [origin] at point
  have saved : Saved s u.mem := by rw [e.memory]; exact entered_saved s
  refine ⟨afterChild, point.keep ?_, saved.keep restore⟩
  intro i
  exact kept i.val (by omega) (by omega)

end Discv5.DeriveKeys.ARM64
