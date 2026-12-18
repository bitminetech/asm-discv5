import Proofs.Discv5DeriveKeysRISCV64Pointers

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.Reference
open Crypto.HMACSHA256.RISCV64 (shaAddress localBodies shaInstructionEvents)
open Crypto.HMACSHA256 (Routine)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

private def clean (code : List Instruction) :=
  code.all fun i => pointerFree i.op.destination

private theorem join {xs ys : List Instruction} (a : clean xs = true) (b : clean ys = true) :
    clean (xs ++ ys) = true := by
  simp only [clean, List.all_append, Bool.and_eq_true] at *
  exact ⟨a, b⟩

private theorem loop_clean (f : Nat → List Instruction) (body : List Instruction)
    (zero : f 0 = []) (more : ∀ n, f (n+1) = f n ++ body)
    (ok : clean body = true) (n : Nat) : clean (f n) = true := by
  induction n with
  | zero => rw [zero]; rfl
  | succ n ih => rw [more]; exact join ih ok

private theorem block_clean : clean blockCode = true := by
  have loads := loop_clean loadCode loadCycle rfl (fun _ => rfl) (by decide +kernel) 16
  have expansion := loop_clean expansionCode expansionCycle rfl (fun _ => rfl) (by decide +kernel) 48
  have rounds := loop_clean roundCode roundCycle rfl (fun _ => rfl) (by decide +kernel) 64
  simp only [blockCode, List.append_assoc, clean, List.all_append, Bool.and_eq_true]
  exact ⟨by decide, loads, expansion, by decide, rounds, by decide, by decide⟩

attribute [local irreducible] loadCode expansionCode roundCode blockLoop

private theorem call_clean (n : Nat) : clean (callCode n) = true := by
  have blocks (k : Nat) : clean (blockLoop k) = true := by
    induction k with
    | zero => simp [blockLoop, clean]
    | succ k ih => rw [blockLoop]; exact join ih block_clean
  have tail : clean (tailCode (n % 64)) = true :=
    join (loop_clean tailPrefix tailCycle rfl (fun _ => rfl) (by decide) _)
      (show clean (tailCode 0) = true by decide)
  have marker (rem : Nat) : clean (markerCode rem) = true := by
    unfold markerCode
    split <;> decide +kernel
  simp only [callCode, callBeforeReturn, List.append_assoc, clean, List.all_append, Bool.and_eq_true]
  exact ⟨by decide, by decide, by decide, by decide, tail, marker _, by decide, by decide,
    blocks _, by decide, by decide, by decide, blocks _, by decide, by decide, by decide, by decide⟩

private theorem sha_local (b pc : Addr) (h : (pc - shaAddress b).toNat ≤ codeEnd) :
    localBodies.all (localOK (pc - b)) = true := by
  have far (off : Addr) (small : off.toNat ≤ 992) :
      490 ≤ (pc - b - off).toNat := by
    change (pc - (b + (-2912 : Addr))).toNat ≤ 1046 at h
    have eq : pc - (b + (-2912 : Addr)) = (pc - b) + 2912#64 := by bv_omega
    rw [eq] at h
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
    omega
  apply List.all_eq_true.mpr
  intro routine found
  have pair : routine.image.size ≤ 490 ∧ (BitVec.ofInt 64 routine.offset).toNat ≤ 992 := by
    simp only [localBodies, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  simp only [localOK, Bool.or_eq_true, decide_eq_true_eq]
  exact .inl (pair.1.trans (far _ pair.2))

private theorem sha_steps {b : Addr} {s out : CPU} {code : List Instruction}
    (h : ImageExecution (shaAddress b) s code out) (ok : clean code = true) :
    ∀ e ∈ shaInstructionEvents code s, SafeEvent b e := by
  induction h with
  | nil => simp [shaInstructionEvents]
  | @cons s out i tail decoded last rest ih =>
    simp only [clean, List.all_cons, Bool.and_eq_true] at ok
    have localSites := sha_local b s.pc (Nat.le_trans (Nat.le_add_right _ _) (decodeAt_range decoded).2)
    have securePC : secure (s.pc - b) = true := by
      have delta : s.pc - b - (-2912 : Addr) = s.pc - shaAddress b := by
        change _ = s.pc - (b + (-2912 : Addr))
        bv_omega
      simp only [secure, localSites, Bool.true_and, shaOK, delta, decoded,
        Option.map_some, Option.getD_some]
      exact ok.1
    rw [shaInstructionEvents, List.forall_mem_cons]
    refine ⟨?_, ih ok.2⟩
    intro pc width hit
    rw [Instruction.observations, List.mem_cons] at hit
    rcases hit with hit | hit
    · cases hit; exact securePC
    · cases kind : i.op <;> simp [kind, Op.accesses] at hit

theorem sha_safe {b : Addr} {s : CPU} {msg : ByteList} {n : Nat}
    (c : CallerEntry (shaAddress b) s msg n) :
    ∀ e ∈ shaInstructionEvents (callCode msg.bytes.size) s, SafeEvent b e := by
  obtain ⟨inputs, _⟩ := c.decoded_layout
  obtain ⟨out, constructed, _⟩ := serial_sha256 (shaAddress b) s msg.bytes inputs c.output_outside
  exact sha_steps constructed.decoded (call_clean _)

end Discv5.DeriveKeys.RISCV64
