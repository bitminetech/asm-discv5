import ImportedProofs.Secp256k1ECDH.X86_64.PublicLift

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (localAccesses execute_append callerEnter enteredCaller entered_caller_state
  caller_enter_execution dataEvents)
open Crypto.P256.ModPow.X86_64 (checkForm linear)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe restore_observe)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction releaseFrame release_step)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.P256.PointLoad.X86_64 (parentTrace coordinate_observations inputReads modulusReads)
open Crypto.Baseline (Authority)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (plain_public)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem arguments_plain :
    ∀ i ∈ arguments, checkForm i = true ∧ linear i = true ∧ ∀ u, localAccesses u i = some [] := by
  intro i member
  simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩

theorem enter_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents entry s = publicEvents entry t := by
  have pushes (slots : List (GPR × Nat)) (u : Cpu) :
      publicEvents (slots.map pushInstruction) u = observe (slots.map pushInstruction) u := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot tail ih =>
      simp only [List.map_cons, publicEvents, observe, ih]
      rfl
  have afterPC (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map pushInstruction) u).rip = u.rip + 10#64 := by
    change (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers saveSlots u live]
    simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  have reserve : publicEvents (callerEnter 296 7) s = publicEvents (callerEnter 296 7) t := by
    change publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩]) s =
      publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩]) t
    rw [publicEvents_append, publicEvents_append, pushes, pushes, push_observe saveSlots liveS liveT pc sp]
    change _ ++ [((execute (saveSlots.map pushInstruction) s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩ : Instr), [])] =
      _ ++ [((execute (saveSlots.map pushInstruction) t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩ : Instr), [])]
    rw [afterPC s liveS, afterPC t liveT, pc]
  unfold entry
  rw [publicEvents_append, publicEvents_append, reserve]
  congr 1
  have argsS : (execute arguments (execute (callerEnter 296 7) s)).ms = none := by
    rw [← execute_append]
    exact (entry_effect s liveS).live
  have argsT : (execute arguments (execute (callerEnter 296 7) t)).ms = none := by
    rw [← execute_append]
    exact (entry_effect t liveT).live
  apply plain_public _ argsS argsT arguments_plain
  rw [caller_enter_execution _ _ _ liveS, caller_enter_execution _ _ _ liveT]
  rw [(entered_caller_state s 296 7).2.1, (entered_caller_state t 296 7).2.1, pc]

private theorem gate_pc (s : Cpu) (live : s.ms = none) :
    (step testStatus s).rip = s.rip + 3#64 := by
  simp [testStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]

private theorem gate_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none) :
    publicEvents dispatch s = publicEvents dispatch t := by
  change [(s.rip, testStatus, []), ((step testStatus s).rip, branchReject, [])] =
    [(t.rip, testStatus, []), ((step testStatus t).rip, branchReject, [])]
  rw [gate_pc _ l, gate_pc _ r, pc]

theorem PeerTrace.public {s t u v : Cpu} {a b : Authority} {left right : List Event}
    (ls : PeerTrace s u a left) (lt : PeerTrace t v b right)
    (p : PublicInputs s t) (hs : Resources s a) (ht : Resources t b) :
    left = right := by
  obtain ⟨l, _, resS, childS, formS, _⟩ := ls
  obtain ⟨r, _, resT, childT, formT, _⟩ := lt
  have initial : liftCallEvents s = liftCallEvents t := by
    have one := entry_effect s hs.entry.live
    have two := entry_effect t ht.entry.live
    rw [liftCallEvents, liftCallEvents, enter_public p.pc p.stack hs.entry.live ht.entry.live,
      one.pc, two.pc, one.stack, two.stack, p.pc, p.stack]
  have pair := p.lift hs ht initial childS childT resS.pc resT.pc
  have pc : l.rip = r.rip := by rw [resS.pc, resT.pc, p.pc]
  rw [formS, formT, pair, gate_public pc resS.live resT.live]

end Discv5.Imported.Secp256k1ECDH.X86_64
