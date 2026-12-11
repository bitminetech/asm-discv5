import ImportedProofs.Discv5MessageDecrypt.X86_64.Complete

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (authorized_event)
open Crypto.Keccak256 (byteLength)

theorem images_protected {base copy gcm : Val} {wc wg : UInt32} {a : Authority}
    {s : Cpu} {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap) :
    ∀ r : Routine, ∀ j < byteLength ((fullFamily base copy gcm wc wg).bytes r),
      (parentScope base copy gcm s packet cap).protected
        ((fullFamily base copy gcm wc wg).address r + BitVec.ofNat 64 j) := by
  intro r j bound
  cases r with
  | inl r =>
    cases r with
    | inl w =>
      have wfit : j < extent := by
        change j < byteLength (chunks wc wg) at bound
        rwa [chunks_length] at bound
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (contains_at h.codeValid j wfit))))))
    | inr c =>
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, contains_at (h.gcmValid c) j bound⟩)))))))
  | inr c =>
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (contains_at h.copyValid j bound)))))))

theorem native_access {base copy gcm : Val} {wc wg : UInt32} {a : Authority}
    {s initial out : Cpu} {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap)
    {events : List Event}
    (run : LinkedReplay (fullFamily base copy gcm wc wg) a initial events out) :
    ∀ e ∈ events, CallAccess (parentScope base copy gcm s packet cap) (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step live fetched form seen rights tail ih =>
    intro e member
    rcases List.mem_cons.mp member with here | next
    · subst e
      exact authorized_event h.scopeRights (fun p hit => (rights.1 p hit).2)
        (fun item present p hit => (rights.2 item present p hit).2)
    · exact ih e next

theorem schedule_concurrent {base copy gcm : Val} {wc wg : UInt32} {a : Authority}
    {s : Cpu} {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap)
    (env : Environment (parentScope base copy gcm s packet cap)) (clock : Nat)
    (m : Mem) (compatible : KeepsBorrowed (parentScope base copy gcm s packet cap) s.mem.read m.read) :
    ∃ events serial out,
      LinkedReplay (fullFamily base copy gcm wc wg) a s events serial ∧
      LinkedSchedule (fullFamily base copy gcm wc wg) a env clock {s with mem := m} events out ∧
      NativeResult s serial cap (sealed packet.bytes header).size (openMessage packet.bytes header key cap) ∧
      events.length ≤ openBudget packet.bytes header ∧
      Returned s out ∧ platformState out = platformState s ∧
      out.regs.get .rax = BitVec.ofNat 64 (openMessage packet.bytes header key cap).1 ∧
      (∀ value, (openMessage packet.bytes header key cap).2 = some value →
        value.WellFormed ∧ value.size ≤ cap ∧
          EncodedByteList (byteView out.mem) (messageBuffer s cap).base value) ∧
      (∀ p, (messageBuffer s cap).Contains p →
        ¬(outputWrites s cap (sealed packet.bytes header).size (openMessage packet.bytes header key cap).1).Contains p →
          out.mem.read p = s.mem.read p) ∧
      (∀ p, (parentScope base copy gcm s packet cap).protected p →
        ¬(parentScope base copy gcm s packet cap).exclusive p → out.mem.read p = s.mem.read p) ∧
      (∀ e ∈ events, CallAccess (parentScope base copy gcm s packet cap) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  obtain ⟨events, serial, executed, result, budget⟩ := native_serial h
  obtain ⟨finalMemory, run, borrowed⟩ := executed.scheduled env h.scopeRights (images_protected h) clock m compatible
  let actual := {serial with mem := finalMemory}
  refine ⟨events, serial, actual, executed, run, result, budget, ⟨result.abi.pc, result.abi.stack, result.abi.live, result.abi.saved⟩, result.platform, result.status, ?_, ?_, ?_,
    native_access h executed⟩
  · intro v obtained
    obtain ⟨valid, size, encoded⟩ := result.output v obtained
    refine ⟨valid, size, encoded.preserved valid size h.messageAccess.valid ?_⟩
    intro p owned
    change some (none, finalMemory.read p) = some (none, serial.mem.read p)
    exact congrArg (fun b => some (none, b)) (borrowed p (Or.inr (Or.inr owned)))
  · intro p owned unwritten
    exact (borrowed p (Or.inr (Or.inr owned))).trans (result.outputFrame p owned unwritten)
  · intro p held readonly
    exact (borrowed p held).trans (executed.keeps_unwritable p (fun write => readonly (h.scopeRights.write p write)))

end Discv5.MessageDecrypt.X86_64
