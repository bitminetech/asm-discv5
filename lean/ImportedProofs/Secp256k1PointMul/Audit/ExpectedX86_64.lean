import ImportedProofs.Secp256k1PointMul.X86_64.Equal

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Discv5.Imported.Secp256k1PointMul.X86_64

example : Stateless.Equal X86_64.crypto_secp256k1_point_mul.requirements :=
  X86_64.crypto_secp256k1_point_mul.equal

example : privateBytes = 912 := rfl
example : instructionCount = 2032211 := by decide +kernel

example {base : Val} (inv : Invocation base) (env : Peer inv) :
    ∃ (events : List Event) (out : Cpu),
      NativeSchedule inv env events out ∧ ScheduledResult inv out ∧ events.length = instructionCount ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  obtain ⟨events, _, run, steps, proved, _⟩ := callable inv
  obtain ⟨out, ran, result, first, accesses⟩ := scheduled run proved env 0
  exact ⟨events, out, ⟨ran, result.returned.pc, first⟩, result, steps, accesses⟩
