import ImportedProofs.Secp256k1Decompress.X86_64.Accept
import Proofs.AES128CTR.X86FrameTrace

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter execute_append move move_effect entered_caller_state
  caller_enter_execution)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_enter_public caller_return_public)
open Crypto.P256.ModPow.X86_64 (checkForm linear)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  link : Secp256k1LiftX.X86_64.returnPC s = Secp256k1LiftX.X86_64.returnPC t
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t

private theorem observations_match (ops : List Instr) (s : Cpu)
    (opsMatch : ∀ i ∈ ops, ∀ u, (Crypto.P256.PointLoad.X86_64.Image.parent.observes u i).getD [] =
      (ctrAccesses u i).getD []) : parentTrace ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [parentTrace, observations, opsMatch op List.mem_cons_self s]
    rw [ih _ (fun i hi => opsMatch i (List.mem_cons_of_mem _ hi))]

private theorem frame_entry_matches (s : Cpu) :
    parentTrace (callerEnter 168 7) s = observations (callerEnter 168 7) s := by
  apply observations_match
  intro i member u
  simp only [callerEnter, Crypto.HMACSHA256.X86_64.saveSlots, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem frame_exit_matches (s : Cpu) : parentTrace leave s = observations leave s := by
  apply observations_match
  intro i member u
  simp only [leave, Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : parentTrace leave s = parentTrace leave t := by
  rw [frame_exit_matches, frame_exit_matches]
  exact caller_return_public 168 7 pc sp liveS liveT

private theorem trace_append (ops tail : List Instr) (s : Cpu) :
    parentTrace (ops ++ tail) s = parentTrace ops s ++ parentTrace tail (execute ops s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change _ :: parentTrace (rest ++ tail) (step op s) =
      _ :: (parentTrace rest (step op s) ++ parentTrace tail (execute rest (step op s)))
    rw [ih]

private theorem plain_trace {s t : Cpu} {ops : List Instr} (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (plain : ∀ i ∈ ops, checkForm i = true ∧ linear i = true ∧
      ∀ u, Crypto.Poly1305.X86_64.localAccesses u i = some [] ∧
        Crypto.P256.PointLoad.X86_64.Image.parent.observes u i = some []) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨shape, line, reads⟩ := plain op List.mem_cons_self
    have head : s.rip = t.rip := pc
    simp only [parentTrace, (reads s).2, (reads t).2, Option.getD_some, head]
    congr 1
    have l := Crypto.Poly1305.X86_64.execute_live_before _ s liveS
    have r := Crypto.Poly1305.X86_64.execute_live_before _ t liveT
    apply ih
    · rw [Crypto.P256.ModPow.X86_64.next_pc shape l
      (Crypto.Poly1305.X86_64.execute_live_before tail (step op s) liveS) line,
        Crypto.P256.ModPow.X86_64.next_pc shape r
      (Crypto.Poly1305.X86_64.execute_live_before tail (step op t) liveT) line, pc]
    · exact liveS
    · exact liveT
    · exact fun i hi => plain i (List.mem_cons_of_mem _ hi)

theorem lift_prefix_public {s t : Cpu} (same : SamePublic s t) (liveS : s.ms = none) (liveT : t.ms = none) :
    liftCallEvents s = liftCallEvents t := by
  have es := entry_effect s liveS
  have et := entry_effect t liveT
  have framed : parentTrace (callerEnter 168 7) s = parentTrace (callerEnter 168 7) t := by
    rw [frame_entry_matches, frame_entry_matches]
    exact caller_enter_public 168 7 same.pc same.sp liveS liveT
  have pc : (execute (callerEnter 168 7) s).rip = (execute (callerEnter 168 7) t).rip := by
    rw [caller_enter_execution _ _ _ liveS, caller_enter_execution _ _ _ liveT,
      (entered_caller_state s 168 7).2.1, (entered_caller_state t 168 7).2.1, same.pc]
  have a : parentTrace arguments (execute (callerEnter 168 7) s) =
      parentTrace arguments (execute (callerEnter 168 7) t) := by
    apply plain_trace pc
    · rw [← execute_append]; exact es.live
    · rw [← execute_append]; exact et.live
    · intro i present
      simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  unfold liftCallEvents entry
  rw [trace_append, trace_append, framed, a]
  change _ ++ [((execute entry s).rip, liftBranch, [(⟨true, (execute entry s).regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)])] =
    _ ++ [((execute entry t).rip, liftBranch, [(⟨true, (execute entry t).regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)])]
  rw [es.pc, et.pc, es.stack, et.stack, same.pc, same.sp]


theorem dispatch_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace dispatch s = parentTrace dispatch t := by
  change [(s.rip, testStatus, []), ((step testStatus s).rip, branchReject, [])] =
    [(t.rip, testStatus, []), ((step testStatus t).rip, branchReject, [])]
  have after (u : Cpu) (live : u.ms = none) : (step testStatus u).ms = none := by
    simp [testStatus, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.setFlags, Cpu.setRip, Cpu.undefBit]
  rw [Crypto.P256.ModPow.X86_64.next_pc (by decide : checkForm testStatus = true) liveS (after s liveS)
        (by decide : linear testStatus = true),
    Crypto.P256.ModPow.X86_64.next_pc (by decide : checkForm testStatus = true) liveT (after t liveT)
        (by decide : linear testStatus = true), pc]

theorem affine_prefix_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : affineCallEvents s = affineCallEvents t := by
  have es := prepare_affine_effect s liveS
  have et := prepare_affine_effect t liveT
  have arg : parentTrace prepareAffine s = parentTrace prepareAffine t := by
    apply plain_trace pc es.live et.live
    intro i hit
    simp only [prepareAffine, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  unfold affineCallEvents
  rw [arg, es.pc, et.pc, es.stack, et.stack, pc, sp]

end Discv5.Imported.Secp256k1Decompress.X86_64
