import ImportedProofs.Secp256k1LiftX.X86_64.RootSquare

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (slotWords parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

structure SquareDecision (s before t : Cpu) (a : Authority) : Prop where
  accepted : squareMatches (coordinate s).value → t.rip = s.rip + 0x14b#64
  rejected : ¬ squareMatches (coordinate s).value → t.rip = s.rip + 0x234#64
  context : BodyContext s t
  status : t.regs.get .rax = 5#64
  parity : t.regs.get .r12 = (tagByte s).zeroExtend 64
  trace : ∃ c : SquarePower s a,
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (rootTrace c ++ parentTrace squareCode before) t

theorem Invocation.test_square {s t : Cpu} {a : Authority} (h : Invocation s a)
    (sq : RootSquared s t a) :
    SquareDecision s t (execute squareCode t) a ∧
      (execute squareCode t).mem = t.mem ∧ slotWords (execute squareCode t) 64 = slotWords t 64 := by
  have target : canonical (t.rip + 293#64) = true := by
    rw [sq.location, BitVec.add_assoc]
    exact h.near 0x234 (by change _ < 0x14e8; decide)
  obtain ⟨pc, mem, status, stack, output, table, parity, live⟩ := square_gate t sq.context.live target
  have ctx : BodyContext s (execute squareCode t) := ⟨live, stack.trans sq.context.stack,
    output.trans sq.context.output, (square_keeps_input _ sq.context.live target).trans sq.context.input,
    table.trans sq.context.table⟩
  let restricted := h.restrict
  obtain ⟨c, prefixReplay, _, _, _, _⟩ := sq.trace
  have executable := restricted.executable .lift
  have loaded := prefixReplay.keeps_code executable (restricted.code .lift)
  have address : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [address] at executable loaded
  have checks := wrapper_checks.2.2.2.2.1
  have suffixReplay := path_replay_exact checks sq.location loaded
    ⟨executable.code, executable.separate⟩ (restricted.square_data sq.context) live
  refine ⟨⟨?_, ?_, ctx, status, parity.trans sq.parity, c, prefixReplay.append suffixReplay⟩, mem, ?_⟩
  · intro accepted
    rw [pc, if_pos (sq.square.mpr accepted), sq.location, BitVec.add_assoc]
    rfl
  · intro rejected
    rw [pc, if_neg (fun equal => rejected (sq.square.mp equal)), sq.location, BitVec.add_assoc]
    rfl
  · simp only [slotWords, mem, stack]

end Discv5.Imported.Secp256k1LiftX.X86_64
