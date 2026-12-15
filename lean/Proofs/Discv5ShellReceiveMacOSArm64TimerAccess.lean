import Proofs.Discv5ShellReceiveMacOSArm64TimedEntry
import Proofs.Discv5ShellReceiveMacOSArm64Cleanup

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

open Discv5.Bucket.ARM64 (write64_bytes)

structure Access (c : Context) (m : Memory) : Prop where
  loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event m
  frame : m.canWrite c.sp 272 = true

namespace Access

variable {m t : Memory} {p : Address} {off n : Nat}

theorem part (h : Access c m) (off n : Nat) (bound : off+n ≤ 272) :
    m.canWrite (c.sp + BitVec.ofNat 64 off) n = true :=
  Discv5.Action.ARM64.slice_write _ _ 272 off n h.frame bound

theorem word (h : Access c m) (value : BitVec 32) (space : WritableSpan c.base p 4) :
    Access c (m.write32 p value) := by
  refine ⟨h.loans.word space _,?_⟩
  have mem := (Changes.refl (fun _ => True) m).word value (a := p) (fun _ _ => trivial)
  exact (mem.writable _ _).trans h.frame

theorem store (h : Access c m) (value : Address) (space : WritableSpan c.base p 8) :
    Access c (m.write64 p value) := by
  rw [write64_bytes]
  exact ⟨h.loans.bytes _ space,(Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _).trans h.frame⟩

theorem storePair (h : Access c m) (left right : Address) (space : WritableSpan c.base p 16) :
    Access c ((m.write64 p left).write64 (p+8) right) :=
  (h.store left (fun i hi => space i (by omega))).store right (space.subspan 8 8 (by decide))

theorem read_after_store (v : Address) (q a : Address) (read : m.canRead a n = true) :
    (m.write64 q v).canRead a n = true := by
  rw [write64_bytes]
  exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ read

theorem write_after_store (v : Address) (q a : Address) (write : m.canWrite a n = true) :
    (m.write64 q v).canWrite a n = true := by
  rw [write64_bytes]
  exact (Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _).trans write

end Access

structure Thread (c : Context) (s : State) : Prop where
  read : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  write : s.mem.canWrite (s.readReg64 .x0 + 8) 8 = true
  space : WritableSpan c.base (s.readReg64 .x0 + 8) 8
  apart : ∀ j < 272, Apart (c.sp + BitVec.ofNat 64 j) (s.readReg64 .x0 + 8) 8

end Timer

end Discv5.ShellReceive.MacOS.ARM64
