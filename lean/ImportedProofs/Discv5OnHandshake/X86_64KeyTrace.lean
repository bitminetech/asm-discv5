import ImportedProofs.Discv5OnHandshake.X86_64KeyEntry
import ImportedProofs.Discv5MessageDecrypt.X86_64.Open

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (read8_of_cell)
open MessageDecrypt.X86_64 (noPeer)
open Crypto.X86_64 (byteView_read)

variable {k : LinkLayout} {s t u : Cpu} {a : Authority} {tick : Nat}
  {xs : List InstructionObservation}

theorem Schedule.serial {b : BorrowScope} (run : Schedule k s a (noPeer b) tick t xs u)
    (other : BorrowScope) : Schedule k s a (noPeer other) tick t xs u := by
  induction run with
  | nil => exact .nil _ _
  | cons head _ ih => exact .cons head ih

/-- Only enlarge the set of bytes tracked for equality in the stationary
    replay. Writable addresses and the callee authority are unchanged. -/
theorem Invocation.serial (c : Invocation k) :
    ∃ out xs, c.Scheduled (noPeer (scope k c.cpu)) 0 xs out ∧
      ∀ p, ¬(scope k c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p := by
  obtain ⟨t,⟨m⟩⟩ := c.entry.sequence
  let b : BorrowScope := ⟨fun p => ¬(scope k c.cpu).exclusive p,(scope k c.cpu).exclusive⟩
  have tracked (p : Address) : b.protected p := or_comm.mp (Classical.em _)
  have rights : ScopedAuthority b c.authority :=
    ⟨fun p _ => tracked p,c.rights.write,fun p _ => tracked p⟩
  have path := m.safe (w := c.entry) rights
  obtain ⟨mem,run,cells⟩ := path.schedule (noPeer b) 0 _ (fun _ _ => rfl)
  refine ⟨{t with mem := mem},m.events,⟨run.serial _,m.completed.pc⟩,?_⟩
  intro p outside
  apply (cells p (tracked p)).trans
  exact read8_of_cell _ (m.completed.outcome.outside p (fun h => outside (.inl h))
    (fun _ h => outside (.inr h)))

end Discv5.DeriveKeys.X86_64
