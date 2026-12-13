import ImportedProofs.Secp256k1PublicKey.X86_64.Serial
import ImportedProofs.Secp256k1PublicKey.X86_64.Scheduled

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event platformState byteView ReportedAccess savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside savedBase)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

def outputAddress (s : Cpu) (i : Fin 33) : Val := s.regs.get .rsi + BitVec.ofNat 64 i.val

structure ObservableReturn (base : Val) (a : Authority) {scope : BorrowScope}
    (env : Environment scope) (tick : Nat) (s t : Cpu) (events : List Event) : Prop where
  schedule : LinkedSchedule (familyAt base) a env tick s events t
  first : ∀ e ∈ events, e.1 ≠ s.mem.readSize .q (s.regs.get .rsp)
  accesses : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)
  platform : platformState t = platformState s
  readOnly : ∀ p, scope.protected p → ¬ a.writable p → t.mem.read p = s.mem.read p

theorem scheduled_success {base : Val} {a : Authority} {scope : BorrowScope} {s : Cpu}
    (env : Environment scope) (auth : ScheduleAuthority base a scope s)
    (output : ∀ i : Fin 33, scope.protected (outputAddress s i))
    (admitted : DispatchAdmission base s a) (valid : validScalar (scalarOf s))
    (stages : SuccessStages base a s (dispatched s) (preparedAt s) (multiplyAt s)) (tick : Nat) :
    ∃ events t, ObservableReturn base a env tick s t events ∧ ReturnedSuccess s t (scalarOf s) := by
  obtain ⟨events, serial, run, result⟩ := successful_serial admitted valid stages
  obtain ⟨m, schedule, kept, platform, readOnly, first, accesses⟩ := scheduled_return env auth run tick
  refine ⟨events, { serial with mem := m }, ⟨schedule, first, accesses, platform, readOnly⟩, ?_⟩
  refine ⟨result.status, result.pc, result.stack, result.live, result.saved, ?_⟩
  change Matches (scalarOf s) (.valid (compressedAt (byteView m) (s.regs.get .rsi)))
  rw [compressed_view_agree (fun i => kept _ (output i))]
  exact result.output

theorem scheduled_rejection {base : Val} {a : Authority} {scope : BorrowScope} {s : Cpu}
    (env : Environment scope) (auth : ScheduleAuthority base a scope s)
    (output : ∀ i : Fin 33, scope.protected (outputAddress s i))
    (outsideSaves : ∀ i : Fin 33, 48 ≤ (outputAddress s i - savedBase s).toNat)
    (admitted : RejectionAdmission base s a) (invalid : ¬ validScalar (scalarOf s)) (tick : Nat) :
    ∃ events t, ObservableReturn base a env tick s t events ∧ events.length = 42 ∧
      t.regs.get .rax = 4#64 ∧ t.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ t.ms = none ∧
      (∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      compressedAt (byteView t.mem) (s.regs.get .rsi) = compressedAt (byteView s.mem) (s.regs.get .rsi) := by
  obtain ⟨events, serial, run, count, result⟩ := reject_replay admitted invalid
  obtain ⟨m, schedule, kept, platform, readOnly, first, accesses⟩ := scheduled_return env auth run tick
  refine ⟨events, { serial with mem := m }, ⟨schedule, first, accesses, platform, readOnly⟩,
    count, result.status, result.rip, result.stack, result.alive, result.saved, ?_⟩
  apply compressed_view_agree
  intro i
  change m.read (outputAddress s i) = s.mem.read (outputAddress s i)
  rw [kept _ (output i), result.memory]
  exact frame_saved_outside .finish s _ (outsideSaves i)

end Discv5.Imported.Secp256k1PublicKey.X86_64
