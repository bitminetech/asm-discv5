import Proofs.Discv5ShellOpenARM64WindowsPrologue

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (loadPair load_offset)

def returnStatus (t : State) : State := (t.writeReg64 .x0 0).advancePC
def released (t : State) : State := ((returnStatus t).writeReg64 .sp (t.sp + 560)).advancePC
def restored23 (t : State) : State := (loadPair t (t.sp + 48#64) (.gpr 23) (.gpr 24)).advancePC
def restored21 (t : State) : State := (loadPair (restored23 t) (t.sp + 32#64) (.gpr 21) (.gpr 22)).advancePC
def restored19 (t : State) : State := (loadPair (restored21 t) (t.sp + 16#64) (.gpr 19) (.gpr 20)).advancePC
def restoredLink (t : State) : State :=
  (loadPair ((restored19 t).writeReg64 .sp (t.sp + 64#64)) t.sp (.gpr 29) .lr).advancePC
def returnState (t : State) : State := (restoredLink t).setPC (continuation (restoredLink t))

private theorem load_last_pair (base : Address) (t : State)
    (aligned : t.spAligned = true) (left : t.mem.canRead t.sp 8 = true)
    (right : t.mem.canRead (t.sp + 8) 8 = true) :
    (userProgram base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64)) t =
      (loadPair (t.writeReg64 .sp (t.sp + 64)) t.sp (.gpr 29) .lr).advancePC := by
  change (if !t.spAligned then _ else _) = _
  rw [aligned]
  change (if !(t.mem.canRead t.sp 8 && t.mem.canRead (t.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem pc_step {base : Address} {i : Slot} {off : Nat} (adjacent : i.val * 4 + 4 = off) :
    pcAt base i + 4#64 = base + BitVec.ofNat 64 off := by
  rw [pcAt, BitVec.add_assoc]
  change base + (BitVec.ofNat 64 (i.val * 4) + BitVec.ofNat 64 4) = _
  rw [← BitVec.ofNat_add, adjacent]

theorem reload {ep s t} {native : Environment} (e : Entry ep s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = saveBase s)
    (position : t.pc = pcAt s.pc 109) (resumed : (returnState t).pc = continuation s) :
    ∃ trace, Guided s native t trace [] (returnState t) ∧ trace.length = 5 := by
  have rgrant (off : Nat) (fits : off + 8 ≤ 64) :
      t.mem.canRead (t.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [stack]
    exact (save_read_loan e stable (off := off) fits).2
  have aligned : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [stack]
    exact save_aligned e
  have r0 : t.mem.canRead t.sp 8 = true := by
    have first := rgrant 0 (by decide)
    change t.mem.canRead (t.sp + 0#64) 8 = true at first
    rwa [BitVec.add_zero] at first
  have r8 : t.mem.canRead (t.sp + 8#64) 8 = true := rgrant 8 (by decide)
  have r16 : t.mem.canRead (t.sp + 16#64) 8 = true := rgrant 16 (by decide)
  have r24 : t.mem.canRead (t.sp + 16#64 + 8#64) 8 = true := by rw [BitVec.add_assoc]; exact rgrant 24 (by decide)
  have r32 : t.mem.canRead (t.sp + 32#64) 8 = true := rgrant 32 (by decide)
  have r40 : t.mem.canRead (t.sp + 32#64 + 8#64) 8 = true := by rw [BitVec.add_assoc]; exact rgrant 40 (by decide)
  have r48 : t.mem.canRead (t.sp + 48#64) 8 = true := rgrant 48 (by decide)
  have r56 : t.mem.canRead (t.sp + 48#64 + 8#64) 8 = true := by rw [BitVec.add_assoc]; exact rgrant 56 (by decide)
  have p109 := position
  have p110 : (restored23 t).pc = pcAt s.pc 110 := by
    change t.pc + 4#64 = _
    rw [p109]
    exact pc_step (by decide)
  have p111 : (restored21 t).pc = pcAt s.pc 111 := by
    change (restored23 t).pc + 4#64 = _
    rw [p110]
    exact pc_step (by decide)
  have p112 : (restored19 t).pc = pcAt s.pc 112 := by
    change (restored21 t).pc + 4#64 = _
    rw [p111]
    exact pc_step (by decide)
  have p113 : (restoredLink t).pc = pcAt s.pc 113 := by
    change (restored19 t).pc + 4#64 = _
    rw [p112]
    exact pc_step (by decide)
  have b := retire (c := native) e (u := t) stable p109 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48))
      t = restored23 t from load_offset s.pc t 48#64 (.gpr 23) (.gpr 24) aligned r48 r56) (by
      change ReadLoan s t (t.sp + 48) 16
      rw [stack]
      exact save_read_loan e stable (off := 48) (by decide)) (by
      change t.sp + 48#64 = saveBase s + 48#64
      rw [stack])
  have c := retire (c := native) e (u := restored23 t) stable p110 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32))
      (restored23 t) = restored21 t from load_offset s.pc (restored23 t) 32#64 (.gpr 21) (.gpr 22) aligned r32 r40) (by
      change ReadLoan s t (t.sp + 32) 16
      rw [stack]
      exact save_read_loan e stable (off := 32) (by decide)) (by
      change t.sp + 32#64 = saveBase s + 32#64
      rw [stack])
  have d := retire (c := native) e (u := restored21 t) stable p111 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16))
      (restored21 t) = restored19 t from load_offset s.pc (restored21 t) 16#64 (.gpr 19) (.gpr 20) aligned r16 r24) (by
      change ReadLoan s t (t.sp + 16) 16
      rw [stack]
      exact save_read_loan e stable (off := 16) (by decide)) (by
      change t.sp + 16#64 = saveBase s + 16#64
      rw [stack])
  have k := retire (c := native) e (u := restored19 t) stable p112 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64))
      (restored19 t) = restoredLink t from load_last_pair s.pc (restored19 t) aligned r0 r8) (by
      change ReadLoan s t t.sp 16
      rw [stack]
      simpa only [BitVec.add_zero] using save_read_loan e stable (off := 0) (width := 16) (by decide)) stack
  have ret := retire (c := native) e (u := restoredLink t) stable p113 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.ret .lr) (restoredLink t) = returnState t from rfl) (progress := resumed)
  exact ⟨_, (((b.append c).append d).append k).append ret, rfl⟩

theorem released_sp {s t : State} (stack : t.sp = localBase s) :
    (released t).sp = saveBase s := by
  change t.sp + 560 = saveBase s
  rw [stack, localBase, saveBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem epilogue {ep s t} {native : Environment} (e : Entry ep s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (position : t.pc = pcAt s.pc 107) (resumed : (returnState (released t)).pc = continuation s) :
    ∃ trace, Guided s native t trace [] (returnState (released t)) ∧ trace.length = 7 := by
  have p108 : (returnStatus t).pc = pcAt s.pc 108 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have p109 : (released t).pc = pcAt s.pc 109 := by
    change (returnStatus t).pc + 4#64 = _
    rw [p108]
    exact pc_step (by decide)
  have a := retire (c := native) e stable (i := 107) position running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ .x0 0 0) t = returnStatus t from rfl)
  have b := retire (c := native) e (u := returnStatus t) stable p108 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .sp .sp 560 false) (returnStatus t) =
      released t from Discv5.Bucket.ARM64.add_imm s.pc (returnStatus t) .sp .sp 560)
  obtain ⟨_, tail, len⟩ := reload (native := native) (t := released t) e stable running
    (released_sp stack) p109 resumed
  exact ⟨_, (a.append b).append tail, by rw [List.length_append, len]; rfl⟩

end Discv5.ShellOpen.ARM64.Windows
