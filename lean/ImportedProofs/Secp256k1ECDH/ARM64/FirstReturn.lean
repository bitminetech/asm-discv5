import ImportedProofs.Secp256k1ECDH.ARM64.Geometry

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)

private def text (p : Arm64.Program) : Region := ⟨p.base, p.code.length⟩

private theorem fetch_inside {prog : Arm64.Program} {pc : BitVec 64} {op : Arm64.Instr}
    (valid : (text prog).Valid) (fetched : prog.fetch pc = some op) : (text prog).Contains pc := by
  let off := (pc - prog.base).toNat
  have inside : off < prog.code.length := by
    by_contra outside
    have dropped : prog.code.drop off = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if (prog.externAt? pc).isSome then none else
      (if off % 4 ≠ 0 then none else match prog.code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some op at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  have restore : (text prog).base + BitVec.ofNat 64 off = pc := by
    change prog.base + BitVec.ofNat 64 (pc - prog.base).toNat = pc
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← restore]
  exact caller_region_contains_offset _ valid off inside

theorem before_return {base continuation : BitVec 64} {s t : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution (images base) s events t)
    (valid : ∀ i, (text (images base i)).Valid)
    (outside : ∀ i, ¬ (text (images base i)).Contains continuation) :
    ∀ e ∈ events, e.pc ≠ continuation := by
  induction run with
  | nil => simp
  | @step before _ _ i _ _ _ site _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · intro hit
      change before.pc = continuation at hit
      exact outside i (hit ▸ fetch_inside (valid i) site)
    · exact ih _ tail

theorem Entry.before_return {s t : Arm64.State} {events : List InstructionObservation}
    {link : BitVec 64} (h : Entry s) (run : LinkedExecution (images s.pc) s events t)
    (outside : ¬ (linked s).Contains link) : ∀ e ∈ events, e.pc ≠ link := by
  have eq (i : Image) : text (images s.pc i) = routine s.pc i := actual s.pc i
  apply Secp256k1ECDH.ARM64.before_return run
  · intro i
    rw [eq]
    exact (h.routineBound i).1
  · intro i
    rw [eq]
    exact fun hit => outside ((h.routineBound i).2 _ hit)

end Discv5.Imported.Secp256k1ECDH.ARM64
