import Proofs.Discv5ShellReceiveMacOSArm64InstallBlock

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

def saveQueue (s : State) :=
  (s.setMem (s.mem.write32 (s.sp+208) ((s.readReg64 .x0).truncate 32))).advancePC

def threadReply (c : Context) (s : State) : ServiceReturn := ⟨c.process.thread,s.mem⟩

def ThreadRun (c : Context) (s : State) (abi : ABICompletion) (tr : List Observation) (t : State) :=
  ∃ path stub, tr = path ++ [observe (invocationInstruction Service.thread.image) (saveQueue s)] ++ stub ∧
    Segment c.base c.stop s path (saveQueue s) ∧
    Invocation c Service.thread (saveQueue s) (.common .self) abi (threadReply c (saveQueue s)) stub t

theorem thread_run (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 46)
    (writable : s.mem.canWrite c.sp 272 = true) (abi : ABICompletion) :
    ∃ trace t, ThreadRun c s abi trace t ∧ trace.length = 5 ∧ Active c t ∧
      t.pc = sitePC c.base 48 ∧ Kept s t ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
      t.mem = s.mem.write32 (c.sp+208) ((s.readReg64 .x0).truncate 32) ∧
      t.readReg64 .x0 = c.process.thread ∧ t.mem.canWrite c.sp 272 = true := by
  have grant : Access c s.mem := ⟨h.loans,writable⟩
  have write : s.mem.canWrite (s.sp+208) 4 = true := by
    rw [h.stack]; exact grant.part 208 4 (by decide)
  let ins : Instr := .str .W32 .x0 (.Offset .sp 208)
  have step := h.step pc ins (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst ins s = saveQueue s :=
    localStore c.base s .W32 .x0 208 h.aligned write
  rw [effect] at step
  have space : WritableSpan c.base (s.sp+208) 4 := by
    rw [h.stack]; exact a.frame.subspan 208 4 (by decide)
  have saved : Access c (saveQueue s).mem := grant.word _ space
  have nextPC : (saveQueue s).pc = sitePC c.base 47 := advance pc
  have active : Active c (saveQueue s) := h.replace rfl ⟨rfl,rfl,rfl⟩ h.live saved.loans
  obtain ⟨stub,v,n,call,post⟩ := invoke Service.thread active nextPC (.common .self) rfl abi
    (threadReply c (saveQueue s))
  obtain ⟨act,f⟩ := active.unchanged post rfl
  refine ⟨_,v,⟨_,stub,rfl,step,call⟩,?_,act,post.pc,(show Kept s (saveQueue s) from
    ⟨rfl,rfl,rfl⟩).trans f.args,post.tick,?_,post.value,?_⟩
  · simp [n]
  · rw [f.memory,← h.stack]; rfl
  · rw [f.memory]; exact saved.frame

theorem same_offsets {off width dst count : Nat} (sp : Address) (left : off+width ≤ 272)
    (right : dst+count ≤ 272) (apart : off+width ≤ dst ∨ dst+count ≤ off)
    (i : Nat) (small : i < width) :
    Apart (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i) (sp + BitVec.ofNat 64 dst) count := by
  intro j hj eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have value := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at value
  omega

theorem preserve_mode {old : CancelState} (saved : SavedMode c s old) (word : BitVec 32)
    (store : t.mem = s.mem.write32 (c.sp+208) word) : SavedMode c t old := by
  constructor <;> rw [store]
  · exact readable_word saved.grant _ _
  · refine Eq.trans (Discv5.ENREndpoint.ARM64.read32_same _ ?_) saved.value
    intro i hi
    exact word_outside _ _ (same_offsets (off := 224) (width := 4) (dst := 208) c.sp
      (by decide) (by decide) (by decide) i hi)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
