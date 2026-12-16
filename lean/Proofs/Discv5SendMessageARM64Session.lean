import Proofs.Discv5SendMessageARM64Buffers

namespace Discv5.SendMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Action.ARM64 (load_gpr)

def sequenceTrace (base slot : Address) : List Access :=
  [⟨sitePC base 29,some ((slot+104),8),none⟩,mark base 30,
   ⟨sitePC base 31,none,some ((slot+104),8)⟩]

def sequenceUpdate (base slot n : Address) (s : State) :=
  let a := update s 9 n (sitePC base 30)
  let b := update a 9 (n+1#64) (sitePC base 31)
  putWord b (sitePC base 32) (slot+104) (n+1#64)

theorem sequence_run {initial s : State} {slot n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 29 s) (session : s.readReg64 (.gpr 21) = slot)
    (grant : s.mem.canRead (slot+104) 8 = true)
    (data : s.mem.read64 (slot+104) = n)
    (write : s.mem.canWrite (slot+104) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((slot+104) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (sequenceTrace initial.pc slot) (sequenceUpdate initial.pc slot n s) ∧
    Cursor initial 32 (sequenceUpdate initial.pc slot n s) := by
  let a := update s 9 n (sitePC initial.pc 30)
  have addr : s.readReg64 (.gpr 21)+104#64 = (slot+104) := by rw [session]; rfl
  have target : s.readReg64 (.gpr 21)+104#64 = (slot+104) := by rw [session]; rfl
  have load : (program initial.pc).evalInst instructions[29]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 104#64)) s = _
    rw [load_gpr _ _ _ _ _ (by rw [addr]; exact grant),addr,data]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ 29 30 _ rfl]
    rfl
  have obs : observe s instructions[29]! = ⟨sitePC initial.pc 29,some ((slot+104),8),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 21)+104#64,8),none⟩ : Access) = _
    rw [addr,cursor.pc]
  have ra := retire_at entry 29 cursor.image cursor.live cursor.pc load
  change Replay _ _ s [observe s instructions[29]!] a at ra
  rw [obs] at ra
  have ca : Cursor initial 30 a := ⟨rfl,cursor.live,cursor.image⟩
  obtain ⟨rb,cb⟩ := ca.reg (j := 31) entry 9 (n+1#64)
    (add_imm initial.pc a (.gpr 9) (.gpr 9) 1) rfl rfl
  obtain ⟨rc,cc⟩ := cb.store (j := 32) entry (.gpr 9) 21 104 (slot+104) (n+1#64)
    target rfl rfl rfl write sep
  exact ⟨ra.append (rb.append rc),cc⟩

def stampTrace (base slot work : Address) : List Access :=
  [⟨sitePC base 32,some ((work+24),8),none⟩,mark base 33,
   ⟨sitePC base 34,none,some ((slot+64),8)⟩]

def stampUpdate (base slot n : Address) (s : State) :=
  let a := update s 10 n (sitePC base 33)
  let b := update a 10 (n+1#64) (sitePC base 34)
  putWord b (sitePC base 35) (slot+64) (n+1#64)

theorem stamp_run {initial s : State} {slot work n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 32 s) (session : s.readReg64 (.gpr 21) = slot)
    (scratch : s.readReg64 (.gpr 28) = work)
    (grant : s.mem.canRead (work+24) 8 = true)
    (data : s.mem.read64 (work+24) = n)
    (write : s.mem.canWrite (slot+64) 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((slot+64) + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (stampTrace initial.pc slot work) (stampUpdate initial.pc slot n s) ∧
    Cursor initial 35 (stampUpdate initial.pc slot n s) := by
  let a := update s 10 n (sitePC initial.pc 33)
  have addr : s.readReg64 (.gpr 28)+24#64 = (work+24) := by rw [scratch]; rfl
  have target : s.readReg64 (.gpr 21)+64#64 = (slot+64) := by rw [session]; rfl
  have load : (program initial.pc).evalInst instructions[32]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 28) 24#64)) s = _
    rw [load_gpr _ _ _ _ _ (by rw [addr]; exact grant),addr,data]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ 32 33 _ rfl]
    rfl
  have obs : observe s instructions[32]! = ⟨sitePC initial.pc 32,some ((work+24),8),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 28)+24#64,8),none⟩ : Access) = _
    rw [addr,cursor.pc]
  have ra := retire_at entry 32 cursor.image cursor.live cursor.pc load
  change Replay _ _ s [observe s instructions[32]!] a at ra
  rw [obs] at ra
  have ca : Cursor initial 33 a := ⟨rfl,cursor.live,cursor.image⟩
  obtain ⟨rb,cb⟩ := ca.reg (j := 34) entry 10 (n+1#64)
    (add_imm initial.pc a (.gpr 10) (.gpr 10) 1) rfl rfl
  obtain ⟨rc,cc⟩ := cb.store (j := 35) entry (.gpr 10) 21 64 (slot+64) (n+1#64)
    target rfl rfl rfl write sep
  exact ⟨ra.append (rb.append rc),cc⟩

end Discv5.SendMessage.ARM64
