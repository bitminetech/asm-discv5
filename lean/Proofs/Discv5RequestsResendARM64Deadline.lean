import Proofs.Discv5RequestsResendARM64Word

namespace Discv5.RequestsResend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def deadlineTrace (base work slot : Address) : List Access :=
  [⟨sitePC base 42,some (work+24,8),none⟩,mark base 43,⟨sitePC base 44,none,some (slot+128,8)⟩]

def refreshed (base slot now : Address) (s : State) :=
  let t := update s 9 now (sitePC base 43)
  let u := update t 9 (now+1000) (sitePC base 44)
  putWord u (sitePC base 45) (slot+128) (now+1000)

theorem deadline_run {initial s : State} {work slot now : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 42 s)
    (arg : s.readReg64 (.gpr 28) = work) (dst : s.readReg64 (.gpr 20) = slot)
    (read : s.mem.canRead (work+24) 8 = true) (time : s.mem.read64 (work+24) = now)
    (write : s.mem.canWrite (slot+128) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (slot+128 + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (deadlineTrace initial.pc work slot) (refreshed initial.pc slot now s) ∧
      Cursor initial 45 (refreshed initial.pc slot now s) := by
  let t := update s 9 now (sitePC initial.pc 43)
  obtain ⟨a,ct⟩ := cur.load (j := 43) entry 9 28 24 (work+24) now (by decide)
    (by rw [arg]) time rfl rfl read
  obtain ⟨b,cu⟩ := ct.reg (j := 44) entry 9 (now+1000)
    (add_imm initial.pc t (.gpr 9) (.gpr 9) 1000) rfl rfl
  obtain ⟨d,cv⟩ := cu.store (j := 45) entry 9 20 128 (slot+128) (now+1000)
    (congrArg (· + 128) dst) rfl rfl rfl write sep
  exact ⟨a.append (b.append d),cv⟩

end Discv5.RequestsResend.ARM64
