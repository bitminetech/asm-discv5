import ImportedProofs.Discv5SendMessage.ARM64Open

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 650000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.Bucket.ARM64 (pushed stack saved_length savedBytes setupTrace)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

def firstTrace (s : State) (work : Address) :=
  setupTrace s ++ (contextTrace s.pc work ++ flagTrace s.pc work)

def firstState (s : State) (l : Layout) :=
  flagged (contextState s (pushed s 6) l.state) s.pc l.scratch.base


theorem readable_after_saves (m : Memory) (addr : Address) (xs : List (BitVec 8))
    {p : Address} {n : Nat} (read : m.canRead p n = true) :
    (m.writeBytes addr xs).canRead p n = true := by
  induction xs generalizing m addr with
  | nil => exact read
  | cons b bs ih =>
    exact ih (m.write8 addr b) (addr+1) (Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ read)

theorem opening (entry : SaveEntry s)
    (v : l.Valid i) (a : l.isa = .arm64) (sp : l.sp = s.sp)
    (sep : CodeSeparate l code) (input : Inputs s.mem l i)
    (work : s.readReg64 .x0 = l.scratch.base) (peer : s.readReg64 .x1 = l.target.base)
    (ep : s.readReg64 .x2 = l.endpoint.base)
    (read : ∀ q, (stack s).Contains q → s.mem.canRead q 1 = true)
    (context : s.mem.canRead (l.scratch.base+8) 8 = true)
    (write : s.mem.canWrite (l.header.base+32) 8 = true)
    (image : ∀ q, (callerCode s).Contains q → code q) :
    let t := firstState s l
    Replay s.pc (continuation s) s (firstTrace s l.scratch.base) t ∧
      Cursor s 15 t ∧ Live t l ∧
      Opening l i code s.mem (pushed s 6).mem t.mem := by
  obtain ⟨same,ptr⟩ := save_data entry v a sp code input
  let c := contextState s (pushed s 6) l.state
  have effect := flag_effect (s := c) (held := (scope l code).protected) s.pc l.scratch.base
  have size : (savedBytes s 6).length ≤ 96 := by rw [saved_length]
  have loaded := caller_image_after_pushes entry size
  have ready : AfterCursor s 7 (pushed s 6) := by
    have start := setup_cursor s
    refine ⟨start.1,start.2.2.2.1.trans entry.running,?_,start.2.1⟩
    rw [start.2.2.1]
    apply saved_after entry loaded
    · intro q _
      exact congrArg (fun m : Memory => m.cells q)
        (show s.mem.writeBytes (stack s).base (savedBytes s 6) = spilled s from rfl)
    intro q h
    exact readable_after_saves _ _ _ (read q h)
  have readCtx : (pushed s 6).mem.canRead (l.scratch.base+8) 8 = true := by
    rw [(setup_cursor s).2.2.1]
    exact readable_after_saves _ _ _ context
  have store : c.mem.canWrite (l.header.base+32) 8 = true := by
    change (pushed s 6).mem.canWrite _ _ = _
    rw [(setup_cursor s).2.2.1]
    unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact write
  obtain ⟨run,cc⟩ := context_run entry ready ((setup_cursor s).2.2.2.2.1.trans work) readCtx ptr
  have current : Cursor s 11 c := ⟨cc.pc,cc.live,cc.saved.loaded⟩
  have loadedWork : c.readReg64 (.gpr 28) = l.scratch.base := work
  obtain ⟨endRun,next⟩ := flag_run entry current loadedWork store
    (fun z hz e => flag_outside v sep z hz (image _ e))
  have top : (stack s).base = l.childSP := by
    unfold Layout.childSP Layout.own Layout.linkBytes
    rw [a,sp]
    rfl
  exact ⟨(setup entry).append (run.append endRun),next,⟨work,peer,ep,rfl,rfl,top⟩,
    open_flag v sep input same effect⟩

end Discv5.SendMessage.ARM64
