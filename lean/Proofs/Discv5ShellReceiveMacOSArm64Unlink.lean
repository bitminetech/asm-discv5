import Proofs.Discv5ShellReceiveMacOSArm64DirectClose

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

def unlinkThread (s : State) :=
  (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+256))).advancePC

def closeReady (s : State) := ((restoredHead s).writeReg64 .x0 (s.sp+208)).advancePC

def unlinkState (s : State) : Nat → State
  | 0 => s
  | 1 => unlinkThread s
  | 2 => loadUnlinkFields s
  | 3 => restoredHead s
  | _ => closeReady s

def unlinkInsn (i : Fin 4) := unlinkInstructions[i.val]'i.isLt

structure PopSpace (c : Context) (m : Memory) : Prop where
  thread : m.read64 (c.sp+256) = c.process.thread
  readOwner : m.canRead (c.sp+256) 8 = true
  readHead : m.canRead (c.sp+248) 8 = true
  write : m.canWrite (c.process.thread+8) 8 = true
  allowed : WritableSpan c.base (c.process.thread+8) 8

def unlinked (c : Context) (m : Memory) :=
  m.write64 (c.process.thread+8) (m.read64 (c.sp+248))

theorem pop_mem (h : Active c s) (p : PopSpace c s.mem) :
    (restoredHead s).mem = unlinked c s.mem := by
  unfold restoredHead
  dsimp only
  rw [set_mem,h.stack,p.thread]
  rfl

theorem pop_loans (h : Active c s) (p : PopSpace c s.mem) :
    ErrorLoans c.base c.stop c.exports c.process c.sp c.event (restoredHead s).mem := by
  rw [pop_mem h p,unlinked,Discv5.Bucket.ARM64.write64_bytes]
  exact h.loans.bytes _ p.allowed

theorem quad_cases (i : Fin 4) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 :=
  by have := i.isLt; omega

theorem unlink_block (h : Active c s) (pc : s.pc = sitePC c.base 150) (p : PopSpace c s.mem) :
    Block c.base 150 4 (unlinkState s) unlinkInsn := by
  have code : ∀ i : Fin 4, decode (Linked.words[150+i.val]'(by rw [Linked.length]; have := i.isLt; omega))
      = some (unlinkInsn i) := by decide +kernel
  refine ⟨by decide,pc,h.live,?_,code,?_,?_⟩
  · rintro ⟨i,hi⟩
    rcases quad_cases ⟨i,hi⟩ with rfl|rfl|rfl|rfl
    · exact h.loans.idle.image
    · exact h.loans.idle.image
    · exact h.loans.idle.image
    · exact (pop_loans h p).idle.image
  · rintro ⟨i,hi⟩
    rcases quad_cases ⟨i,hi⟩ with rfl|rfl|rfl|rfl
    · exact stackLoad64 c.base s (.gpr 10) 256 h.aligned (by rw [h.stack]; exact p.readOwner)
    · exact stackLoad64 c.base (unlinkThread s) (.gpr 9) 248 h.aligned
        (by change s.mem.canRead (s.sp+248) 8 = true; rw [h.stack]; exact p.readHead)
    · have access : (loadUnlinkFields s).mem.canWrite
          ((loadUnlinkFields s).readReg64 (.gpr 10) + 8) 8 = true := by
        change s.mem.canWrite (s.mem.read64 (s.sp+256) + 8) 8 = true
        rw [h.stack,p.thread]; exact p.write
      exact threadStore64 c.base (loadUnlinkFields s) 9 10 8 access
    · exact addImmediate c.base (restoredHead s) .x0 .sp 208
  · rintro ⟨i,hi⟩
    rcases quad_cases ⟨i,hi⟩ with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem unlink_run (h : Active c s) (pc : s.pc = sitePC c.base 150) (p : PopSpace c s.mem) :
    let v := closeReady s
    ∃ tr, tr.length = 4 ∧ Segment c.base c.stop s tr v ∧ Active c v ∧
      v.pc = sitePC c.base 154 ∧ v.readReg64 .x0 = c.sp+208 ∧
      Kept s v ∧ v.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      v.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ v.mem = unlinked c s.mem := by
  obtain ⟨tr,len,path,site,live⟩ := (unlink_block h pc p).run h.loans.idle.outside 4 (by decide)
  have args : Kept s (closeReady s) := ⟨rfl,rfl,rfl⟩
  refine ⟨tr,len,path,h.replace rfl args live (pop_loans h p),site,?_,args,rfl,rfl,pop_mem h p⟩
  rw [← h.stack]; rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
